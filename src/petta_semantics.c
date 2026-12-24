#include "petta_semantics.h"
#include "petta_numeric.h"
#include "tensor_dense_v1.h"

int cetta_dense_tensor_v1_compare(const CettaDenseTensorV1 *, const CettaDenseTensorV1 *) __attribute__((weak));
#include "fallible_alloc.h"
#include "grounded.h"
#include "numeric_bounds.h"

#include "space.h"
#include "stats.h"
#include "symbol.h"
#include "term_graph.h"
#include "term_universe.h"
#include "transform_core.h"

#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The rational-term module (term_graph.c).  A link unit without it builds
 * no graph, so no node reaches the code that calls these. */
#pragma weak term_graph_assume
#pragma weak term_graph_assumption_key
#pragma weak term_graph_assumptions_free

/* Standalone semantic tools have no imported native operation provider. */
extern uint32_t eval_current_pattern_operation_arity(SymbolId head)
    __attribute__((weak));

/* One dialect elaborator consumes the generated operation descriptors. */
CettaControlOperationPlan petta_semantics_elaborate_control(
        SymbolId head, PeTTaForm form, CettaExprLen arity) {
#define CETTA_PETTA_VARIADIC_FORM(native_form, op) \
    if (form == (native_form)) \
        return (CettaControlOperationPlan){arity ? (op) : CETTA_CONTROL_FAILURE, \
            CETTA_CONTROL_OPERAND_ABSENT, CETTA_CONTROL_OPERAND_ABSENT, CETTA_CONTROL_OPERAND_ABSENT};
    CETTA_PETTA_VARIADIC_FORM_ROWS(CETTA_PETTA_VARIADIC_FORM)
#undef CETTA_PETTA_VARIADIC_FORM
#define CETTA_PETTA_CONTROL_FORM(native_form, count, op, source_arg, first_arg, last_arg) \
    if (form == (native_form) && arity == (count)) \
        return (CettaControlOperationPlan){(op), (source_arg), (first_arg), (last_arg)};
    CETTA_PETTA_CONTROL_FORM_ROWS(CETTA_PETTA_CONTROL_FORM)
#undef CETTA_PETTA_CONTROL_FORM
    if (form == PETTA_FORM_IF)
        head = g_builtin_syms.if_text;
    else if (form == PETTA_FORM_LET || form == PETTA_FORM_VALUE_LET)
        head = g_builtin_syms.let;
    else if (form == PETTA_FORM_CHAIN)
        head = g_builtin_syms.chain;
    else if (form == PETTA_FORM_EVAL)
        head = g_builtin_syms.eval;
    else if (head != g_builtin_syms.let_star &&
             head != g_builtin_syms.superpose && head != g_builtin_syms.empty_form &&
             head != g_builtin_syms.collapse && head != g_builtin_syms.once &&
             head != g_builtin_syms.case_text)
        return (CettaControlOperationPlan){0};
    CettaControlOperationPlan plan = {0};
    cetta_control_operation_decode(head, arity, &plan, &g_builtin_syms);
    return plan;
}

CettaInvocationPlan petta_semantics_elaborate_invocation(
        SymbolId head, PeTTaForm form, CettaExprLen arity) {
#define CETTA_PETTA_INVOCATION_FORM(native_form, count, body, first, last) \
    if (form == (native_form) && arity == (count)) \
        return (CettaInvocationPlan){(body), (first), (last)};
    CETTA_PETTA_INVOCATION_FORM_ROWS(CETTA_PETTA_INVOCATION_FORM)
#undef CETTA_PETTA_INVOCATION_FORM
    if (arity == 1u && petta_semantics_is_sort(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_UNARY, 0u, 1u};
    if (arity == 3u && petta_semantics_is_sort(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_SET, 0u, 3u};
    if (arity == 2u && petta_semantics_is_atom_concat(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_SET, 0u, 2u};
    if (arity == 1u && petta_semantics_is_atom_chars(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_UNARY, 0u, 1u};
    if (arity == 1u && petta_semantics_is_copy_term(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_UNARY, 0u, 1u};
    if (arity == 1u && petta_semantics_is_term_hash(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_UNARY, 0u, 1u};
    if (arity == 3u && petta_semantics_is_term_hash(head))
        return (CettaInvocationPlan){CETTA_INVOCATION_LIST_SET, 0u, 3u};
    CettaInvocationPlan plan = {0};
    cetta_invocation_plan_decode(head, arity, &plan, &g_builtin_syms);
    return plan;
}

CettaComputationPlan petta_semantics_elaborate_computation(
        SymbolId head, PeTTaForm form, CettaExprLen arity) {
    CettaComputationPlan plan = {
        .control = petta_semantics_elaborate_control(head, form, arity)};
    if (!cetta_control_operation_is_control_form(plan.control))
        plan.invocation = petta_semantics_elaborate_invocation(head, form, arity);
    return plan;
}

#define PETTA_FORM_DENSE_CAP 4096u
#define PETTA_FORM_OVERFLOW_CAP 128u

_Static_assert(PETTA_FORM_OR_ELSE <= UINT8_MAX,
               "PeTTa semantic forms must fit in the dense fact byte");
_Static_assert(
    (PETTA_FORM_OVERFLOW_CAP & (PETTA_FORM_OVERFLOW_CAP - 1u)) == 0u,
    "PeTTa semantic-form overflow capacity must be a power of two");

typedef struct {
    SymbolId symbol;
    PeTTaForm form;
} PeTTaFormOverflowSlot;

/* Room for every special form whose symbol lies above the dense range. */
#define PETTA_RUNTIME_HEAD_OVERFLOW_CAP 48u
enum {
    PETTA_RUNTIME_HEAD_VALUE_MASK = 3u,
    PETTA_RUNTIME_HEAD_NATIVE_LIBRARY = 4u,
    /* The same of a library whose names are any program's until it is
     * imported (cetta_transform_waits_name). */
    PETTA_RUNTIME_HEAD_WAITING_LIBRARY = 8u,
};

typedef struct {
    SymbolId symbol;
    PeTTaRuntimeHead head;
} PeTTaRuntimeHeadOverflow;

typedef struct {
    const SymbolTable *table;
    uint64_t table_instance_id;
    uint8_t form_by_symbol[PETTA_FORM_DENSE_CAP];
    PeTTaFormOverflowSlot form_overflow[PETTA_FORM_OVERFLOW_CAP];
    bool form_by_symbol_ready;
    bool cons_shape_facts_ready;
    SymbolId true_text;
    SymbolId not_equal;
    SymbolId false_text;
    SymbolId test;
    SymbolId progn;
    SymbolId prog1;
    SymbolId foldall;
    SymbolId forall;
    SymbolId maplist;
    SymbolId foldl;
    SymbolId id;
    SymbolId append;
    SymbolId cons;
    /* #+ #- #* #div #// #mod #min #max #< #> #= #\= */
    SymbolId integer_constraint[12];
    SymbolId stream_unique;
    SymbolId stream_alpha_unique;
    SymbolId stream_union;
    SymbolId stream_intersection;
    SymbolId stream_subtraction;
    SymbolId length;
    SymbolId msort;
    SymbolId sort_atom;
    SymbolId sort;
    SymbolId atom_concat;
    SymbolId atom_chars;
    SymbolId copy_term;
    SymbolId term_hash;
    SymbolId first_from_pair;
    SymbolId first;
    SymbolId second_from_pair;
    SymbolId is_var;
    SymbolId is_ground;
    SymbolId is_expr;
    SymbolId is_space;
    SymbolId is_member;
    SymbolId is_alpha_member;
    SymbolId alpha_unique_atom;
    SymbolId list_to_set;
    SymbolId exclude_item;
    SymbolId repra;
    SymbolId sread;
    SymbolId call;
    SymbolId eval;
    SymbolId predicate;
    SymbolId translate_predicate;
    SymbolId import_prolog_function;
    SymbolId process_metta_string;
    SymbolId call_predicate;
    SymbolId asserta_predicate;
    SymbolId assertz_predicate;
    SymbolId retract_predicate;
    SymbolId tabled;
    SymbolId tabled_lattice;
    SymbolId add_translator_rule;
    SymbolId remove_translator_rule;
    SymbolId cut;
    SymbolId catch_text;
    SymbolId lambda;
    SymbolId canonical_lam;
    SymbolId library;
    SymbolId value_let;
    SymbolId value_chain;
    SymbolId and_then;
    SymbolId or_else;
    SymbolId mm2_exec;
    SymbolId mork_space;
    uint8_t runtime_head_by_symbol[PETTA_FORM_DENSE_CAP];
    PeTTaRuntimeHeadOverflow runtime_head_overflow[
        PETTA_RUNTIME_HEAD_OVERFLOW_CAP];
    uint8_t runtime_head_overflow_len;
    uint32_t open_cons_tag_arena_id;
    uint64_t open_cons_tag_arena_reset_epoch;
    Atom *open_cons_tag;
} PeTTaSymbolIds;

static _Thread_local PeTTaSymbolIds g_petta_symbol_ids;

static bool petta_form_overflow_insert(
    PeTTaSymbolIds *ids, SymbolId symbol, PeTTaForm form) {
    uint32_t slot =
        ((uint32_t)symbol * UINT32_C(2654435761)) &
        (PETTA_FORM_OVERFLOW_CAP - 1u);
    for (uint32_t probe = 0u;
         probe < PETTA_FORM_OVERFLOW_CAP; probe++) {
        PeTTaFormOverflowSlot *entry = &ids->form_overflow[slot];
        if (entry->form == PETTA_FORM_NONE) {
            entry->symbol = symbol;
            entry->form = form;
            return true;
        }
        if (entry->symbol == symbol)
            return true;
        slot = (slot + 1u) & (PETTA_FORM_OVERFLOW_CAP - 1u);
    }
    return false;
}

static PeTTaForm petta_form_overflow_lookup(
    const PeTTaSymbolIds *ids, SymbolId symbol) {
    uint32_t slot =
        ((uint32_t)symbol * UINT32_C(2654435761)) &
        (PETTA_FORM_OVERFLOW_CAP - 1u);
    for (uint32_t probe = 0u;
         probe < PETTA_FORM_OVERFLOW_CAP; probe++) {
        const PeTTaFormOverflowSlot *entry =
            &ids->form_overflow[slot];
        if (entry->form == PETTA_FORM_NONE)
            return PETTA_FORM_NONE;
        if (entry->symbol == symbol)
            return entry->form;
        slot = (slot + 1u) & (PETTA_FORM_OVERFLOW_CAP - 1u);
    }
    return PETTA_FORM_NONE;
}

#define PETTA_SEMANTIC_FORM_ROWS(X)                                      \
    X(ids->test, PETTA_FORM_TEST);                                       \
    X(g_builtin_syms.if_text, PETTA_FORM_IF);                            \
    X(ids->progn, PETTA_FORM_PROGN);                                     \
    X(ids->prog1, PETTA_FORM_PROG1);                                     \
    X(g_builtin_syms.trace_bang, PETTA_FORM_TRACE);                       \
    X(ids->foldall, PETTA_FORM_FOLDALL);                                 \
    X(ids->forall, PETTA_FORM_FORALL);                                   \
    X(ids->maplist, PETTA_FORM_MAPLIST);                                 \
    X(g_builtin_syms.map_atom, PETTA_FORM_MAP_ATOM);                     \
    X(ids->foldl, PETTA_FORM_FOLDL);                                     \
    X(ids->id, PETTA_FORM_ID);                                           \
    X(ids->append, PETTA_FORM_APPEND);                                   \
    X(ids->cons, PETTA_FORM_CONS);                                       \
    X(ids->integer_constraint[0], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[1], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[2], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[3], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[4], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[5], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[6], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[7], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[8], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[9], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[10], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->integer_constraint[11], PETTA_FORM_INTEGER_CONSTRAINT);       \
    X(ids->stream_unique, PETTA_FORM_STREAM_UNIQUE);                     \
    X(ids->stream_alpha_unique, PETTA_FORM_STREAM_ALPHA_UNIQUE);         \
    X(ids->stream_union, PETTA_FORM_STREAM_UNION);                       \
    X(ids->stream_intersection, PETTA_FORM_STREAM_INTERSECTION);         \
    X(ids->stream_subtraction, PETTA_FORM_STREAM_SUBTRACTION);           \
    X(ids->length, PETTA_FORM_LENGTH);                                   \
    X(ids->msort, PETTA_FORM_MSORT);                                     \
    X(ids->sort_atom, PETTA_FORM_MSORT);                                 \
    X(ids->first_from_pair, PETTA_FORM_FIRST_FROM_PAIR);                 \
    X(ids->first, PETTA_FORM_FIRST_FROM_PAIR);                           \
    X(ids->second_from_pair, PETTA_FORM_SECOND_FROM_PAIR);               \
    X(ids->is_var, PETTA_FORM_IS_VAR);                                   \
    X(ids->is_ground, PETTA_FORM_IS_GROUND);                             \
    X(ids->is_expr, PETTA_FORM_IS_EXPR);                                 \
    X(ids->is_space, PETTA_FORM_IS_SPACE);                               \
    X(ids->is_member, PETTA_FORM_IS_MEMBER);                             \
    X(ids->is_alpha_member, PETTA_FORM_IS_ALPHA_MEMBER);                 \
    X(ids->alpha_unique_atom, PETTA_FORM_ALPHA_UNIQUE);                  \
    X(ids->list_to_set, PETTA_FORM_LIST_TO_SET);                         \
    X(ids->exclude_item, PETTA_FORM_EXCLUDE_ITEM);                       \
    X(ids->repra, PETTA_FORM_REPRA);                                     \
    X(ids->sread, PETTA_FORM_SREAD);                                     \
    X(g_builtin_syms.bind_bang, PETTA_FORM_BIND_STATE);                  \
    X(g_builtin_syms.get_state, PETTA_FORM_GET_STATE);                   \
    X(g_builtin_syms.change_state_bang, PETTA_FORM_CHANGE_STATE);        \
    X(g_builtin_syms.new_state, PETTA_FORM_NEW_STATE);                   \
    X(ids->call, PETTA_FORM_CALL);                                       \
    X(ids->eval, PETTA_FORM_EVAL);                                       \
    X(g_builtin_syms.reduce, PETTA_FORM_REDUCE);                         \
    X(ids->predicate, PETTA_FORM_PREDICATE);                             \
    X(ids->translate_predicate, PETTA_FORM_TRANSLATE_PREDICATE);         \
    X(ids->import_prolog_function, PETTA_FORM_IMPORT_PROLOG_FUNCTION);   \
    X(ids->process_metta_string, PETTA_FORM_PROCESS_METTA_STRING);       \
    X(ids->call_predicate, PETTA_FORM_CALL_PREDICATE);                   \
    X(ids->asserta_predicate, PETTA_FORM_ASSERTA_PREDICATE);             \
    X(ids->assertz_predicate, PETTA_FORM_ASSERTZ_PREDICATE);             \
    X(ids->retract_predicate, PETTA_FORM_RETRACT_PREDICATE);             \
    X(ids->tabled, PETTA_FORM_TABLED);                                   \
    X(ids->tabled_lattice, PETTA_FORM_TABLED_LATTICE);                   \
    X(ids->add_translator_rule, PETTA_FORM_ADD_TRANSLATOR_RULE);         \
    X(ids->remove_translator_rule, PETTA_FORM_REMOVE_TRANSLATOR_RULE);   \
    X(ids->cut, PETTA_FORM_CUT);                                         \
    X(ids->catch_text, PETTA_FORM_CATCH);                                \
    X(ids->lambda, PETTA_FORM_LAMBDA);                                   \
    X(g_builtin_syms.let, PETTA_FORM_LET);                               \
    X(g_builtin_syms.chain, PETTA_FORM_CHAIN);                           \
    X(ids->and_then, PETTA_FORM_AND_THEN);                               \
    X(ids->or_else, PETTA_FORM_OR_ELSE);                                 \
    X(ids->value_let, PETTA_FORM_VALUE_LET)

static bool petta_form_dense_build(PeTTaSymbolIds *ids) {
    bool ready = true;
#define PETTA_DENSE_FORM(symbol_expression, semantic_form)               \
    do {                                                                 \
        SymbolId symbol = (symbol_expression);                           \
        if (symbol == SYMBOL_ID_NONE) {                                  \
            ready = false;                                               \
        } else if (symbol < PETTA_FORM_DENSE_CAP &&                      \
                   ids->form_by_symbol[symbol] == PETTA_FORM_NONE) {     \
            ids->form_by_symbol[symbol] = (uint8_t)(semantic_form);      \
        } else if (symbol >= PETTA_FORM_DENSE_CAP &&                     \
                   !petta_form_overflow_insert(                          \
                       ids, symbol, (semantic_form))) {                  \
            ready = false;                                               \
        }                                                                \
    } while (0)
    PETTA_SEMANTIC_FORM_ROWS(PETTA_DENSE_FORM);
#undef PETTA_DENSE_FORM
    return ready;
}

static PeTTaForm petta_form_lookup_ids(
    const PeTTaSymbolIds *ids, SymbolId head) {
    if (head == SYMBOL_ID_NONE || !ids || !ids->table)
        return PETTA_FORM_NONE;
    if (ids->form_by_symbol_ready) {
        return head < PETTA_FORM_DENSE_CAP
            ? (PeTTaForm)ids->form_by_symbol[head]
            : petta_form_overflow_lookup(ids, head);
    }
#define PETTA_MATCH_FORM(symbol_expression, semantic_form)               \
    do {                                                                 \
        if (head == (symbol_expression))                                 \
            return (semantic_form);                                      \
    } while (0)
    PETTA_SEMANTIC_FORM_ROWS(PETTA_MATCH_FORM);
#undef PETTA_MATCH_FORM
    return PETTA_FORM_NONE;
}

static bool petta_cons_shape_facts_ready(
    const PeTTaSymbolIds *ids) {
    SymbolId cons_preimage = SYMBOL_ID_NONE;
    uint32_t cons_preimage_count = 0u;
#define PETTA_CAPTURE_CONS_PREIMAGE(symbol_expression, semantic_form)    \
    do {                                                                 \
        if ((semantic_form) == PETTA_FORM_CONS) {                        \
            SymbolId symbol = (symbol_expression);                       \
            if (symbol != SYMBOL_ID_NONE &&                              \
                symbol != cons_preimage &&                               \
                petta_form_lookup_ids(ids, symbol) ==                    \
                    PETTA_FORM_CONS) {                                   \
                cons_preimage = symbol;                                  \
                cons_preimage_count++;                                   \
            }                                                            \
        }                                                                \
    } while (0)
    PETTA_SEMANTIC_FORM_ROWS(PETTA_CAPTURE_CONS_PREIMAGE);
#undef PETTA_CAPTURE_CONS_PREIMAGE
    return ids && ids->table && ids->table_instance_id != 0u &&
           ids->cons != SYMBOL_ID_NONE &&
           cons_preimage_count == 1u &&
           cons_preimage == ids->cons;
}

static void petta_runtime_head_note(
    PeTTaSymbolIds *ids, SymbolId symbol, PeTTaRuntimeHead head) {
    if (symbol == SYMBOL_ID_NONE)
        return;
    if (symbol < PETTA_FORM_DENSE_CAP) {
        ids->runtime_head_by_symbol[symbol] = (uint8_t)head;
        return;
    }
    for (uint8_t index = 0u;
         index < ids->runtime_head_overflow_len; index++) {
        if (ids->runtime_head_overflow[index].symbol == symbol) {
            ids->runtime_head_overflow[index].head = head;
            return;
        }
    }
    if (ids->runtime_head_overflow_len < PETTA_RUNTIME_HEAD_OVERFLOW_CAP) {
        ids->runtime_head_overflow[ids->runtime_head_overflow_len++] =
            (PeTTaRuntimeHeadOverflow){.symbol = symbol, .head = head};
    }
}

/* The special forms of SWI-PeTTa's translator, and its stream rewrites.  Of
 * these, PeTTa defines a function of the same name only for the ones marked
 * FUNCTION; every other one, reached at run time, is data.  SWI-PeTTa also
 * registers `let` and `let*` as functions without defining one, which makes
 * their run-time application a partial that no argument completes; here
 * they are data like the other binding forms. */
static void petta_runtime_heads_build(PeTTaSymbolIds *ids) {
    const SymbolId data[] = {
        g_builtin_syms.quote, g_builtin_syms.if_text,
        g_builtin_syms.case_text, g_builtin_syms.let,
        g_builtin_syms.let_star, g_builtin_syms.chain,
        g_builtin_syms.collapse, g_builtin_syms.once,
        g_builtin_syms.hyperpose, g_builtin_syms.sealed_text,
        g_builtin_syms.unify, g_builtin_syms.trace_bang,
        g_builtin_syms.petta_transaction, g_builtin_syms.petta_with_mutex,
        ids->progn, ids->prog1, ids->catch_text, ids->lambda,
        ids->foldall, ids->forall, ids->call, ids->cut,
        ids->translate_predicate, ids->and_then, ids->or_else,
        ids->stream_unique, ids->stream_alpha_unique,
        ids->stream_union, ids->stream_intersection,
        ids->stream_subtraction,
    };
    const SymbolId function[] = {
        g_builtin_syms.eval, g_builtin_syms.reduce,
        g_builtin_syms.superpose, g_builtin_syms.match,
        g_builtin_syms.add_atom, g_builtin_syms.remove_atom,
        g_builtin_syms.map_atom, g_builtin_syms.filter_atom,
        g_builtin_syms.foldl_atom, ids->test,
    };
    for (size_t index = 0u; index < sizeof(data) / sizeof(data[0]);
         index++) {
        petta_runtime_head_note(
            ids, data[index], PETTA_RUNTIME_HEAD_DATA);
    }
    for (size_t index = 0u;
         index < sizeof(function) / sizeof(function[0]); index++) {
        petta_runtime_head_note(
            ids, function[index], PETTA_RUNTIME_HEAD_FUNCTION);
    }
    /* Library hosts are ordinary/data/function exactly as before.  The extra
     * internal bit lets dispatch exempt them from its ordinary-call exit
     * without probing each library's names on every user function call. */
    static const char *const native_library[] = {
        "transform", "tf:split", "tf:propose", "tf:fire",
        "tf:fire-into", "tf:run", "tf:saturate", "saturate", "tf:prepare-view", "support:open", "support:assert",
        "support:retract", "support:why", "view:assert", "view:retract", "view:why",
    };
    static const char *const waiting_library[] = {
        "await", "whenever", "choose", "else", "waiting", "par", "tf:wake",
    };
    for (size_t index = 0u;
         index < sizeof(native_library) / sizeof(native_library[0]); index++) {
        petta_runtime_head_note(ids,
            symbol_intern_cstr(g_symbols, native_library[index]),
            (PeTTaRuntimeHead)PETTA_RUNTIME_HEAD_NATIVE_LIBRARY);
    }
    for (size_t index = 0u;
         index < sizeof(waiting_library) / sizeof(waiting_library[0]); index++) {
        petta_runtime_head_note(ids,
            symbol_intern_cstr(g_symbols, waiting_library[index]),
            (PeTTaRuntimeHead)PETTA_RUNTIME_HEAD_WAITING_LIBRARY);
    }
}

static const PeTTaSymbolIds *petta_symbol_ids_refresh(void) {
    uint64_t table_instance_id = symbol_table_instance_id(g_symbols);
    PeTTaSymbolIds ids = {
        .table = g_symbols,
        .table_instance_id = table_instance_id,
    };
    if (g_symbols) {
        ids.true_text = symbol_intern_cstr(g_symbols, "true");
        ids.not_equal = symbol_intern_cstr(g_symbols, "!=");
        ids.false_text = symbol_intern_cstr(g_symbols, "false");
        ids.test = symbol_intern_cstr(g_symbols, "test");
        ids.progn = symbol_intern_cstr(g_symbols, "progn");
        ids.prog1 = symbol_intern_cstr(g_symbols, "prog1");
        ids.foldall = symbol_intern_cstr(g_symbols, "foldall");
        ids.forall = symbol_intern_cstr(g_symbols, "forall");
        ids.maplist = symbol_intern_cstr(g_symbols, "maplist");
        ids.foldl = symbol_intern_cstr(g_symbols, "foldl");
        ids.id = symbol_intern_cstr(g_symbols, "id");
        ids.append = symbol_intern_cstr(g_symbols, "append");
        ids.cons = symbol_intern_cstr(g_symbols, "cons");
        {
            static const char *const integer_constraints[12] = {
                "#+", "#-", "#*", "#div", "#//", "#mod", "#min", "#max",
                "#<", "#>", "#=", "#\\=",
            };
            for (size_t k = 0u; k < 12u; k++)
                ids.integer_constraint[k] = symbol_intern_cstr(
                    g_symbols, integer_constraints[k]);
        }
        ids.stream_unique = symbol_intern_cstr(g_symbols, "unique");
        ids.stream_alpha_unique =
            symbol_intern_cstr(g_symbols, "alpha-unique");
        ids.stream_union = symbol_intern_cstr(g_symbols, "union");
        ids.stream_intersection =
            symbol_intern_cstr(g_symbols, "intersection");
        ids.stream_subtraction =
            symbol_intern_cstr(g_symbols, "subtraction");
        ids.length = symbol_intern_cstr(g_symbols, "length");
        ids.msort = symbol_intern_cstr(g_symbols, "msort");
        ids.sort_atom = symbol_intern_cstr(g_symbols, "sort-atom");
        ids.sort = symbol_intern_cstr(g_symbols, "sort");
        ids.atom_concat = symbol_intern_cstr(g_symbols, "atom_concat");
        ids.atom_chars = symbol_intern_cstr(g_symbols, "atom_chars");
        ids.copy_term = symbol_intern_cstr(g_symbols, "copy_term");
        ids.term_hash = symbol_intern_cstr(g_symbols, "term_hash");
        ids.first_from_pair =
            symbol_intern_cstr(g_symbols, "first-from-pair");
        ids.first = symbol_intern_cstr(g_symbols, "first");
        ids.second_from_pair =
            symbol_intern_cstr(g_symbols, "second-from-pair");
        ids.is_var = symbol_intern_cstr(g_symbols, "is-var");
        ids.is_ground = symbol_intern_cstr(g_symbols, "is-ground");
        ids.is_expr = symbol_intern_cstr(g_symbols, "is-expr");
        ids.is_space = symbol_intern_cstr(g_symbols, "is-space");
        ids.is_member = symbol_intern_cstr(g_symbols, "is-member");
        ids.is_alpha_member =
            symbol_intern_cstr(g_symbols, "is-alpha-member");
        ids.alpha_unique_atom =
            symbol_intern_cstr(g_symbols, "alpha-unique-atom");
        ids.list_to_set =
            symbol_intern_cstr(g_symbols, "list_to_set");
        ids.exclude_item =
            symbol_intern_cstr(g_symbols, "exclude-item");
        ids.repra = symbol_intern_cstr(g_symbols, "repra");
        ids.sread = symbol_intern_cstr(g_symbols, "sread");
        ids.call = symbol_intern_cstr(g_symbols, "call");
        ids.eval = symbol_intern_cstr(g_symbols, "eval");
        ids.predicate =
            symbol_intern_cstr(g_symbols, "Predicate");
        ids.translate_predicate =
            symbol_intern_cstr(g_symbols, "translatePredicate");
        ids.import_prolog_function =
            symbol_intern_cstr(
                g_symbols, "import_prolog_function");
        ids.process_metta_string =
            symbol_intern_cstr(
                g_symbols, "process_metta_string");
        ids.call_predicate =
            symbol_intern_cstr(g_symbols, "callPredicate");
        ids.asserta_predicate =
            symbol_intern_cstr(g_symbols, "assertaPredicate");
        ids.assertz_predicate =
            symbol_intern_cstr(g_symbols, "assertzPredicate");
        ids.retract_predicate =
            symbol_intern_cstr(g_symbols, "retractPredicate");
        ids.tabled = symbol_intern_cstr(g_symbols, "tabled");
        ids.tabled_lattice = symbol_intern_cstr(g_symbols, "tabled-lattice");
        ids.add_translator_rule =
            symbol_intern_cstr(g_symbols, "add-translator-rule!");
        ids.remove_translator_rule =
            symbol_intern_cstr(g_symbols, "remove-translator-rule!");
        ids.cut = symbol_intern_cstr(g_symbols, "cut");
        ids.catch_text = symbol_intern_cstr(g_symbols, "catch");
        ids.lambda = symbol_intern_cstr(g_symbols, "|->");
        ids.canonical_lam = symbol_intern_cstr(g_symbols, "Lam");
        ids.library = symbol_intern_cstr(g_symbols, "library");
        ids.value_let =
            symbol_intern_cstr(g_symbols, "PeTTa.ValueLetV1");
        ids.value_chain =
            symbol_intern_cstr(g_symbols, "PeTTa.ValueChainV1");
        ids.and_then = symbol_intern_cstr(g_symbols, "and-then");
        ids.or_else = symbol_intern_cstr(g_symbols, "or-else");
        ids.mm2_exec = symbol_intern_cstr(g_symbols, "mm2-exec");
        ids.mork_space = symbol_intern_cstr(g_symbols, "&mork");
        petta_runtime_heads_build(&ids);
    }
    ids.form_by_symbol_ready = petta_form_dense_build(&ids);
    ids.cons_shape_facts_ready =
        petta_cons_shape_facts_ready(&ids);
    g_petta_symbol_ids = ids;
    return &g_petta_symbol_ids;
}

/*
 * Keep the table-identity guard inline.  The cold symbol-interning path is
 * deliberately split out so a semantic-form query is only two comparisons
 * after the per-thread table has been initialized.
 */
static inline const PeTTaSymbolIds *petta_symbol_ids(void) {
    uint64_t table_instance_id =
        symbol_table_instance_id(g_symbols);
    if (g_petta_symbol_ids.table == g_symbols &&
        g_petta_symbol_ids.table_instance_id ==
            table_instance_id) {
        return &g_petta_symbol_ids;
    }
    return petta_symbol_ids_refresh();
}

bool petta_semantics_cons_shape_facts(PeTTaConsShapeFacts *facts) {
    if (!facts)
        return false;
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    *facts = (PeTTaConsShapeFacts){
        .symbol_table = ids->table,
        .symbol_table_instance_id = ids->table_instance_id,
        .cons = ids->cons,
    };
    return ids->form_by_symbol_ready
        ? ids->cons_shape_facts_ready
        : petta_cons_shape_facts_ready(ids);
}

bool petta_semantics_cons_shape_facts_current(
    const PeTTaConsShapeFacts *facts) {
    return facts && facts->symbol_table &&
           facts->symbol_table == g_symbols &&
           facts->symbol_table_instance_id != 0u &&
           facts->symbol_table_instance_id ==
               symbol_table_instance_id(g_symbols);
}

PeTTaForm petta_semantics_form(SymbolId head) {
    return petta_form_lookup_ids(petta_symbol_ids(), head);
}

bool petta_semantics_special_form_reads(SymbolId head, CettaExprLen nargs) {
    if (head == g_builtin_syms.if_text)
        return nargs == 2u || nargs == 3u;
    if (head == g_builtin_syms.trace_bang ||
        head == g_builtin_syms.case_text || head == g_builtin_syms.let_star ||
        head == g_builtin_syms.sealed_text)
        return nargs == 2u;
    if (head == g_builtin_syms.let || head == g_builtin_syms.chain)
        return nargs == 3u;
    if (head == g_builtin_syms.collapse || head == g_builtin_syms.once ||
        head == g_builtin_syms.quote || head == g_builtin_syms.hyperpose)
        return nargs == 1u;
    return true;
}

static uint8_t petta_runtime_head_raw(const PeTTaSymbolIds *ids,
                                      SymbolId head) {
    if (head == SYMBOL_ID_NONE || !ids->table)
        return PETTA_RUNTIME_HEAD_ORDINARY;
    if (head < PETTA_FORM_DENSE_CAP)
        return ids->runtime_head_by_symbol[head];
    for (uint8_t index = 0u;
         index < ids->runtime_head_overflow_len; index++) {
        if (ids->runtime_head_overflow[index].symbol == head)
            return ids->runtime_head_overflow[index].head;
    }
    return PETTA_RUNTIME_HEAD_ORDINARY;
}

PeTTaRuntimeHead petta_semantics_runtime_head(SymbolId head) {
    return (PeTTaRuntimeHead)(petta_runtime_head_raw(petta_symbol_ids(), head) &
                              PETTA_RUNTIME_HEAD_VALUE_MASK);
}

static bool petta_runtime_head_is_library(uint8_t raw, SymbolId head) {
    return (raw & PETTA_RUNTIME_HEAD_NATIVE_LIBRARY) != 0u ||
        ((raw & PETTA_RUNTIME_HEAD_WAITING_LIBRARY) != 0u &&
         cetta_transform_waits_name && cetta_transform_waits_name(head));
}

bool petta_semantics_native_library_head(SymbolId head) {
    return petta_runtime_head_is_library(
        petta_runtime_head_raw(petta_symbol_ids(), head), head);
}

PeTTaForm petta_semantics_form_and_native_library(
    SymbolId head, bool *native_library_out) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (native_library_out)
        *native_library_out = petta_runtime_head_is_library(
            petta_runtime_head_raw(ids, head), head);
    return petta_form_lookup_ids(ids, head);
}

PeTTaNamedArity petta_semantics_named_arity(
    Space *space, Arena *scratch, Atom *head_atom,
    CettaExprLen supplied) {
    PeTTaNamedArity info = {0};
    if (!space || !scratch || !head_atom ||
        head_atom->kind != ATOM_SYMBOL) {
        return info;
    }

    SymbolId head = atom_symbol_current_id(head_atom);
    CettaExprLen minimum = 0u;
    CettaExprLen maximum = 0u;
    bool has_exact = false;
    bool found = space_equation_head_arity_bounds(
        space, head, &minimum, &maximum, &has_exact, supplied);
    info.known = found;
    info.exact = has_exact;
    info.larger = found && maximum > supplied;
    info.smaller = found && minimum < supplied;

    /* A special form's intrinsic arity is the form's.  Once the program
     * defines equations of the form's name, the name has the arities of
     * those equations, as any function the program defines. */
    bool program_names_form =
        found && petta_semantics_runtime_head(head) ==
                     PETTA_RUNTIME_HEAD_DATA;
    CettaExprLen intrinsic = 0u;
    if (!program_names_form &&
        petta_semantics_intrinsic_partial_arity(
            head, &intrinsic)) {
        info.known = true;
        info.exact = info.exact || intrinsic == supplied;
        info.larger = info.larger || intrinsic > supplied;
        info.smaller = info.smaller || intrinsic < supplied;
    }

    /* A declaration describes a callable; it installs no arity.  An
     * application's kind (call, partial application, over-application or
     * data) comes from the name's definitions alone (P-APP-1); its
     * declarations then type it (petta_program_type_calls).  A declaration of
     * one input does not make the unary application of a binary function a
     * call, and a forward declaration alone manufactures no partial.  The one
     * definition whose arity the language records nowhere else is a
     * library's native operation: its library's declarations state the
     * arities it implements, beside any equations the library adds. */
    if (!info.known || !grounded_op_is_library_native(head))
        return info;

    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, scratch, head_atom, &types);
    for (uint32_t index = 0u; index < count; index++) {
        Atom *type = types[index];
        if (!type || type->kind != ATOM_EXPR ||
            type->expr.len < 2u ||
            !atom_is_symbol_id(
                type->expr.elems[0], g_builtin_syms.arrow)) {
            continue;
        }
        CettaExprLen arity = type->expr.len - 2u;
        info.exact = info.exact || arity == supplied;
        info.larger = info.larger || arity > supplied;
        info.smaller = info.smaller || arity < supplied;
    }
    free(types);
    return info;
}

Atom *petta_semantics_function_overapplication_error(
    Arena *arena, Atom *head,
    const CettaExprLen *known_input_arities,
    size_t known_arity_count, CettaExprLen actual_input_arity) {
    if (!arena || !head ||
        (known_arity_count > 0u && !known_input_arities) ||
        known_arity_count > SIZE_MAX / sizeof(Atom *) ||
        actual_input_arity > (CettaExprLen)INT64_MAX) {
        return NULL;
    }

    Atom **arity_atoms = known_arity_count
        ? arena_alloc(arena, sizeof(*arity_atoms) * known_arity_count)
        : NULL;
    if (known_arity_count > 0u && !arity_atoms)
        return NULL;
    for (size_t index = 0u; index < known_arity_count; index++) {
        if (known_input_arities[index] > (CettaExprLen)INT64_MAX)
            return NULL;
        arity_atoms[index] = atom_int(
            arena, (int64_t)known_input_arities[index]);
        if (!arity_atoms[index])
            return NULL;
    }

    Atom *known = atom_expr(
        arena, arity_atoms, (CettaExprLen)known_arity_count);
    Atom *arity_domain = known
        ? atom_expr3(
              arena, atom_symbol(arena, "function_input_arities"),
              head, known)
        : NULL;
    Atom *domain_error = arity_domain
        ? atom_expr3(
              arena, atom_symbol(arena, "domain_error"),
              arity_domain,
              atom_int(arena, (int64_t)actual_input_arity))
        : NULL;
    return domain_error
        ? atom_error(arena, domain_error, atom_symbol(arena, "none"))
        : NULL;
}

bool petta_semantics_is_cons_constraint(const Atom *atom) {
    return petta_semantics_is_open_cons_value(atom) ||
           (atom && atom->kind == ATOM_EXPR &&
            atom->expr.len == 3u &&
            atom->expr.elems[0]->kind == ATOM_SYMBOL &&
            petta_semantics_form(atom_symbol_current_id(atom->expr.elems[0])) ==
                PETTA_FORM_CONS);
}

bool petta_semantics_is_open_cons_value(const Atom *atom) {
    return atom && atom->kind == ATOM_EXPR &&
           atom->expr.len == 3u &&
           atom_is_internal_tag(
               atom->expr.elems[0],
               CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
}

void petta_semantics_logical_list_cursor_init(
    PeTTaLogicalListCursor *cursor, Atom *list) {
    if (!cursor)
        return;
    *cursor = (PeTTaLogicalListCursor){
        .rest = list,
    };
}

PeTTaLogicalListStep petta_semantics_logical_list_cursor_next(
    PeTTaLogicalListCursor *cursor, Atom **item) {
    if (item)
        *item = NULL;
    if (!cursor || !item || cursor->invalid)
        return PETTA_LOGICAL_LIST_INVALID;

    if (cursor->in_flat_tail) {
        if (!cursor->rest || cursor->rest->kind != ATOM_EXPR) {
            cursor->invalid = true;
            return PETTA_LOGICAL_LIST_INVALID;
        }
        if (cursor->flat_index < cursor->flat_end) {
            *item = cursor->rest->expr.elems[cursor->flat_index++];
            return PETTA_LOGICAL_LIST_ITEM;
        }
        if (atom_is_list_rest(cursor->rest)) {
            /* [x... | r] continues as r. */
            cursor->rest = cursor->rest->expr.elems[cursor->flat_end];
            cursor->in_flat_tail = false;
            return petta_semantics_logical_list_cursor_next(cursor, item);
        }
        cursor->end_list_kind = atom_is_list(cursor->rest);
        cursor->rest = NULL;
        return PETTA_LOGICAL_LIST_END;
    }

    if (!cursor->rest) {
        cursor->invalid = true;
        return PETTA_LOGICAL_LIST_INVALID;
    }
    if (petta_semantics_is_open_cons_value(cursor->rest)) {
        *item = cursor->rest->expr.elems[1];
        cursor->rest = cursor->rest->expr.elems[2];
        return PETTA_LOGICAL_LIST_ITEM;
    }
    if (cursor->rest->kind != ATOM_EXPR ||
        petta_semantics_is_nonlist_carrier(cursor->rest)) {
        cursor->invalid = true;
        return PETTA_LOGICAL_LIST_INVALID;
    }

    /* An expression is read from its first element, a list or list pattern
     * from the element after its tag. */
    cursor->in_flat_tail = true;
    cursor->flat_index = atom_is_list_form(cursor->rest) ? 1u : 0u;
    cursor->flat_end = atom_is_list_rest(cursor->rest)
        ? cursor->rest->expr.len - 1u : cursor->rest->expr.len;
    return petta_semantics_logical_list_cursor_next(cursor, item);
}

PeTTaListRead petta_semantics_read_list(
    Atom *list, CettaExprLen length, Atom **elements) {
    PeTTaLogicalListCursor cursor;
    petta_semantics_logical_list_cursor_init(&cursor, list);
    for (CettaExprLen index = 0u;; index++) {
        Atom *item = NULL;
        PeTTaLogicalListStep step =
            petta_semantics_logical_list_cursor_next(&cursor, &item);
        if (step == PETTA_LOGICAL_LIST_INVALID)
            return PETTA_LIST_READ_UNDECIDED;
        if (step == PETTA_LOGICAL_LIST_END)
            return index == length
                ? PETTA_LIST_READ_EXACT : PETTA_LIST_READ_OTHER_LENGTH;
        if (index == length)
            return PETTA_LIST_READ_OTHER_LENGTH;
        if (elements)
            elements[index] = item;
    }
}

bool petta_semantics_logical_list_length(
    Atom *list, CettaExprLen *length) {
    if (length)
        *length = 0u;
    if (!list || !length)
        return false;

    PeTTaLogicalListCursor cursor;
    petta_semantics_logical_list_cursor_init(&cursor, list);
    for (;;) {
        Atom *item = NULL;
        PeTTaLogicalListStep step =
            petta_semantics_logical_list_cursor_next(
                &cursor, &item);
        if (step == PETTA_LOGICAL_LIST_END)
            return true;
        if (step == PETTA_LOGICAL_LIST_INVALID ||
            *length == UINT64_MAX) {
            *length = 0u;
            return false;
        }
        (*length)++;
    }
}

/*
 * A logical list is cells, list patterns [x... | r] continued into r, and
 * the atom it ends in.  An expression ends a list of the expression kind,
 * a list value one of the list kind; any other end leaves the list open.
 * Collecting keeps the elements in order and returns that end.
 */
typedef struct {
    Atom **items;
    size_t length;
    size_t capacity;
} PeTTaListItems;

static bool petta_list_items_append(PeTTaListItems *items,
                                    Atom *const *elems, size_t count) {
    if (count > SIZE_MAX / sizeof(Atom *) - items->length)
        return false;
    size_t needed = items->length + count;
    if (needed > items->capacity) {
        size_t next = items->capacity ? items->capacity : 16u;
        while (next < needed) {
            if (next > SIZE_MAX / 2u / sizeof(Atom *))
                return false;
            next *= 2u;
        }
        Atom **grown = realloc(items->items, sizeof(Atom *) * next);
        if (!grown)
            return false;
        items->items = grown;
        items->capacity = next;
    }
    if (count > 0u)
        memcpy(items->items + items->length, elems, sizeof(Atom *) * count);
    items->length = needed;
    return true;
}

/* Collects the elements before the end, reading cells; a value spelled
 * `(cons h t)` is data, an expression.  NULL when the list is too long to
 * hold. */
static Atom *petta_logical_list_collect(Atom *list, PeTTaListItems *items) {
    while (list) {
        if (petta_semantics_is_open_cons_value(list)) {
            if (!petta_list_items_append(items, &list->expr.elems[1], 1u))
                return NULL;
            cetta_runtime_stats_add(
                CETTA_RUNTIME_COUNTER_PETTA_LIST_CELLS_FLATTENED, 1u);
            list = list->expr.elems[2];
            continue;
        }
        if (atom_is_list_rest(list)) {
            if (!petta_list_items_append(items, list->expr.elems + 1u,
                                         (size_t)list->expr.len - 2u))
                return NULL;
            list = list->expr.elems[list->expr.len - 1u];
            continue;
        }
        return list;
    }
    return NULL;
}

/* The closed list whose end is `end`, an expression or a list value: the
 * collected elements then the end's, of the end's kind. */
static Atom *petta_logical_list_close(Arena *arena, PeTTaListItems *items,
                                      Atom *end) {
    Atom *const *elems;
    CettaExprLen len;
    if (!petta_semantics_sequence_view(end, &elems, &len) ||
        (uint64_t)len > (uint64_t)SIZE_MAX ||
        !petta_list_items_append(items, elems, (size_t)len) ||
        !cetta_expr_len_fits_size((CettaExprLen)items->length))
        return NULL;
    return atom_is_list(end)
        ? atom_list(arena, items->items, (CettaExprLen)items->length)
        : atom_expr(arena, items->items, (CettaExprLen)items->length);
}

bool petta_semantics_is_closed_list(Atom *atom) {
    for (;;) {
        if (atom && petta_semantics_is_open_cons_value(atom))
            atom = atom->expr.elems[2];
        else if (atom_is_list_rest(atom))
            atom = atom->expr.elems[atom->expr.len - 1u];
        else
            return atom && atom->kind == ATOM_EXPR &&
                   !petta_semantics_is_nonlist_carrier(atom);
    }
}

Atom *petta_semantics_closed_list(Arena *arena, Atom *list) {
    if (!arena || !list)
        return NULL;
    if (!petta_semantics_is_open_cons_value(list) && !atom_is_list_rest(list))
        return list->kind == ATOM_EXPR &&
               !petta_semantics_is_nonlist_carrier(list) ? list : NULL;
    PeTTaListItems items = {0};
    Atom *end = petta_logical_list_collect(list, &items);
    Atom *closed = end && end->kind == ATOM_EXPR
        ? petta_logical_list_close(arena, &items, end)
        : NULL;
    free(items.items);
    return closed;
}

static Atom *petta_error_term(Arena *arena, Atom *formal, Atom *context) {
    return formal && context ? atom_error(arena, formal, context) : NULL;
}

Atom *petta_semantics_empty_head_error(Arena *arena) {
    return arena ? petta_error_term(arena, atom_symbol(arena, "car_atom_empty"),
                                   atom_symbol(arena, "car-atom")) : NULL;
}

static Atom *petta_error_unbound_context(Arena *arena) {
    return atom_var_with_id(arena, "_", fresh_var_id());
}

Atom *petta_semantics_arithmetic_operand_error(Arena *arena, Atom *value) {
    if (!arena || !value)
        return NULL;
    Atom *formal = atom_expr3(arena, atom_symbol(arena, "type_error"),
                             atom_symbol(arena, "evaluable"), value);
    return petta_error_term(arena, formal, petta_error_unbound_context(arena));
}

/* context(Indicator, _), the indicator Name/Arity or Module:Name/Arity. */
Atom *petta_semantics_predicate_context(
    Arena *arena, const char *module, const char *name, int64_t arity) {
    Atom *slash = atom_symbol(arena, "/");
    Atom *indicator = slash
        ? atom_expr3(arena, slash, atom_symbol(arena, name),
                     atom_int(arena, arity))
        : NULL;
    if (indicator && module) {
        Atom *colon = atom_symbol(arena, ":");
        indicator = colon
            ? atom_expr3(arena, colon, atom_symbol(arena, module), indicator)
            : NULL;
    }
    Atom *context = atom_symbol(arena, "context");
    Atom *unbound = petta_error_unbound_context(arena);
    return indicator && context && unbound
        ? atom_expr3(arena, context, indicator, unbound) : NULL;
}

Atom *petta_semantics_list_error(Arena *arena, SymbolId operation,
                                 Atom *culprit) {
    if (!arena || !culprit)
        return NULL;
    PeTTaForm form = petta_semantics_form(operation);
    Atom *context = NULL;
    if (form == PETTA_FORM_LENGTH || operation == g_builtin_syms.size_atom)
        context = petta_semantics_predicate_context(arena, NULL, "length", 2);
    else if (form == PETTA_FORM_MSORT)
        context = petta_semantics_predicate_context(arena, "system", "msort", 2);
    else if (operation == g_builtin_syms.petta_sort)
        context = petta_semantics_predicate_context(arena, "system", "sort", 2);
    else if (form == PETTA_FORM_LIST_TO_SET || form == PETTA_FORM_APPEND)
        context = petta_error_unbound_context(arena);
    else
        return NULL;
    Atom *tail = culprit;
    while (petta_semantics_is_open_cons_value(tail))
        tail = tail->expr.elems[2];
    Atom *formal = NULL;
    if (tail->kind == ATOM_VAR) {
        formal = atom_symbol(arena, "instantiation_error");
    } else {
        Atom *type_error = atom_symbol(arena, "type_error");
        Atom *list = atom_symbol(arena, "list");
        formal = type_error && list
            ? atom_expr3(arena, type_error, list, culprit) : NULL;
    }
    return petta_error_term(arena, formal, context);
}

/* permission_error(modify, TYPE, [MODULE:]NAME/ARITY). */
static Atom *petta_modify_permission_formal(
    Arena *arena, const char *type, const char *module, SymbolId name,
    int64_t arity) {
    if (!arena || !type || name == SYMBOL_ID_NONE)
        return NULL;
    Atom *slash = atom_symbol(arena, "/");
    Atom *indicator = slash
        ? atom_expr3(arena, slash, atom_symbol_id(arena, name),
                     atom_int(arena, arity))
        : NULL;
    if (indicator && module)
        indicator = atom_expr3(arena, atom_symbol(arena, ":"),
                              atom_symbol(arena, module), indicator);
    return indicator
        ? atom_expr(arena, (Atom *[]){
              atom_symbol(arena, "permission_error"),
              atom_symbol(arena, "modify"),
              atom_symbol(arena, type), indicator}, 4u)
        : NULL;
}

static Atom *petta_static_procedure_error_with_context(
    Arena *arena, const char *module, SymbolId name, int64_t arity,
    const char *predicate, int64_t predicate_arity) {
    if (!arena || name == SYMBOL_ID_NONE || !predicate)
        return NULL;
    Atom *formal = petta_modify_permission_formal(
        arena, "static_procedure", module, name, arity);
    Atom *context = petta_semantics_predicate_context(
        arena, "system", predicate, predicate_arity);
    return petta_error_term(arena, formal, context);
}

Atom *petta_semantics_private_procedure_formal(
    Arena *arena, SymbolId name, int64_t arity) {
    return petta_modify_permission_formal(
        arena, "private_procedure", NULL, name, arity);
}

Atom *petta_semantics_private_procedure_error(
    Arena *arena, SymbolId name, int64_t arity, const char *predicate) {
    if (!arena || !predicate)
        return NULL;
    return petta_error_term(
        arena, petta_semantics_private_procedure_formal(arena, name, arity),
        petta_semantics_predicate_context(arena, "system", predicate, 1));
}

Atom *petta_semantics_static_procedure_error(
    Arena *arena, SymbolId name, int64_t arity, const char *predicate) {
    return petta_static_procedure_error_with_context(
        arena, NULL, name, arity, predicate, 1);
}

Atom *petta_semantics_static_procedure_formal(
    Arena *arena, SymbolId name, int64_t arity) {
    return petta_modify_permission_formal(
        arena, "static_procedure", NULL, name, arity);
}

Atom *petta_semantics_import_into_formal(
    Arena *arena, Atom *destination, SymbolId name, int64_t arity) {
    if (!arena || !destination || name == SYMBOL_ID_NONE)
        return NULL;
    Atom *indicator = atom_expr3(arena, atom_symbol(arena, "/"),
                                 atom_symbol_id(arena, name),
                                 atom_int(arena, arity));
    Atom *action = atom_expr2(arena, atom_symbol(arena, "import_into"),
                              destination);
    return indicator && action
        ? atom_expr(arena, (Atom *[]){
              atom_symbol(arena, "permission_error"), action,
              atom_symbol(arena, "procedure"), indicator}, 4u)
        : NULL;
}

Atom *petta_semantics_import_into_error(
    Arena *arena, Atom *destination, SymbolId name, int64_t arity) {
    if (!arena)
        return NULL;
    return petta_error_term(
        arena,
        petta_semantics_import_into_formal(arena, destination, name, arity),
        petta_semantics_predicate_context(arena, "system", "import", 1));
}

Atom *petta_semantics_state_existence_error(Arena *arena, Atom *name) {
    if (!arena || !name)
        return NULL;
    Atom *formal = atom_expr3(
        arena, atom_symbol(arena, "existence_error"),
        atom_symbol(arena, "variable"), name);
    return petta_error_term(
        arena, formal,
        petta_semantics_predicate_context(arena, "system", "nb_getval", 2));
}

bool petta_semantics_state_name(const Atom *name) {
    return name && name->kind == ATOM_SYMBOL;
}

Atom *petta_semantics_state_name_error(Arena *arena, Atom *name, bool write) {
    if (!arena || !name)
        return NULL;
    const char *predicate = write ? "nb_setval" : "nb_getval";
    Atom *formal = name->kind == ATOM_VAR
        ? atom_symbol(arena, "instantiation_error")
        : atom_expr3(arena, atom_symbol(arena, "type_error"),
                     atom_symbol(arena, "atom"), name);
    return petta_error_term(
        arena, formal,
        petta_semantics_predicate_context(arena, "system", predicate, 2));
}

Atom *petta_semantics_instantiation_error(
    Arena *arena, const char *module, const char *name, int64_t arity) {
    if (!arena || !name)
        return NULL;
    return petta_error_term(
        arena, atom_symbol(arena, "instantiation_error"),
        petta_semantics_predicate_context(arena, module, name, arity));
}

Atom *petta_semantics_remove_pattern_error(Arena *arena, Atom *pattern) {
    if (!arena || !pattern)
        return NULL;
    bool unbound = pattern->kind == ATOM_VAR;
    if (pattern->kind == ATOM_EXPR && pattern->expr.len == 3u &&
        atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.equals)) {
        Atom *left = pattern->expr.elems[1];
        PeTTaLogicalListCursor cursor;
        petta_semantics_logical_list_cursor_init(&cursor, left);
        Atom *head = NULL;
        unbound = left->kind == ATOM_VAR ||
            (petta_semantics_logical_list_cursor_next(&cursor, &head) ==
                 PETTA_LOGICAL_LIST_ITEM && head->kind == ATOM_VAR);
    }
    return unbound
        ? petta_error_term(arena, atom_symbol(arena, "instantiation_error"),
                           petta_error_unbound_context(arena))
        : NULL;
}

Atom *petta_semantics_unbound_atom_error(Arena *arena) {
    return arena
        ? petta_error_term(arena, atom_symbol(arena, "instantiation_error"),
                           petta_error_unbound_context(arena))
        : NULL;
}

Atom *petta_semantics_must_be_integer_error(Arena *arena, Atom *value) {
    if (!arena || !value)
        return NULL;
    Atom *formal = value->kind == ATOM_VAR
        ? atom_symbol(arena, "instantiation_error")
        : atom_expr3(arena, atom_symbol(arena, "type_error"),
                     atom_symbol(arena, "integer"), value);
    return formal ? petta_error_term(arena, formal,
                                     petta_error_unbound_context(arena))
                  : NULL;
}

/* The reference keeps the atoms of a space under predicates named after the
 * space (src/spaces.pl): a nonempty expression under the predicate =../2
 * names from the space's name and the expression's head symbol, any other
 * atom under space_primitive/2 with the space's name, which must_be/2 checks
 * to be a symbol.  An operand that is no symbol fails the first of these
 * checks the operation reaches, with that predicate's term: (type_error atom
 * X), or instantiation_error when the operand is unbound, in =../2's
 * context, or in none for must_be/2. */
Atom *petta_semantics_space_name_error(Arena *arena, Atom *location,
                                       bool nonempty_expression) {
    if (!arena || !location)
        return NULL;
    Atom *formal = location->kind == ATOM_VAR
        ? atom_symbol(arena, "instantiation_error")
        : atom_expr3(arena, atom_symbol(arena, "type_error"),
                     atom_symbol(arena, "atom"), location);
    Atom *context = nonempty_expression
        ? petta_semantics_predicate_context(arena, "system", "=..", 2)
        : petta_error_unbound_context(arena);
    return petta_error_term(arena, formal, context);
}

Atom *petta_semantics_space_atom_error(Arena *arena, Atom *location,
                                       const Atom *atom) {
    return petta_semantics_space_name_error(
        arena, location,
        atom && atom->kind == ATOM_EXPR && atom->expr.len > 0u);
}

Atom *petta_semantics_space_write_error(Arena *arena, Atom *location,
                                        Atom *atom, bool removal) {
    if (!arena || !location || !atom)
        return NULL;
    if (atom->kind == ATOM_VAR)
        return petta_semantics_unbound_atom_error(arena);
    Atom *refused = removal
        ? petta_semantics_remove_pattern_error(arena, atom) : NULL;
    return refused ? refused
                   : petta_semantics_space_atom_error(arena, location, atom);
}

Atom *petta_semantics_space_atoms_error(Arena *arena, Atom *location) {
    if (!arena || !location)
        return NULL;
    if (location->kind == ATOM_VAR)
        return petta_semantics_unbound_atom_error(arena);
    Atom *indicator = atom_expr3(arena, atom_symbol(arena, "/"), location,
                                 petta_error_unbound_context(arena));
    Atom *formal = indicator
        ? atom_expr3(arena, atom_symbol(arena, "type_error"),
                     atom_symbol(arena, "predicate_indicator"), indicator)
        : NULL;
    return petta_error_term(
        arena, formal,
        petta_semantics_predicate_context(arena, "system", "current_predicate", 1));
}

Atom *petta_semantics_space_read_error(Arena *arena, Atom *location,
                                       Atom *pattern) {
    if (pattern && pattern->kind == ATOM_EXPR && pattern->expr.len >= 2u &&
        atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma))
        pattern = pattern->expr.elems[1];
    if (!pattern || pattern->kind == ATOM_VAR)
        return petta_semantics_space_atoms_error(arena, location);
    return petta_semantics_space_atom_error(arena, location, pattern);
}

/* The elements of the list `value` spells, in order, whatever its form: a
 * list value, an expression, cons cells, or a list pattern with a rest, each
 * ending in the next.  `end` is where the walk stopped when the list is not
 * proper: a variable (a partial list) or another atom (an improper one). */
typedef enum {
    PETTA_LIST_WALK_PROPER = 0,
    PETTA_LIST_WALK_PARTIAL,
    PETTA_LIST_WALK_IMPROPER,
    PETTA_LIST_WALK_NONE,
    PETTA_LIST_WALK_CAPACITY,
} PeTTaListWalk;

static bool petta_list_walk_push(Arena *arena, Atom ***items, size_t *count,
                                 size_t *capacity, Atom *item) {
    if (*count == *capacity) {
        size_t next = *capacity ? *capacity * 2u : 8u;
        if (next <= *capacity || next > SIZE_MAX / sizeof(Atom *))
            return false;
        Atom **grown = arena_alloc(arena, sizeof(Atom *) * next);
        if (!grown)
            return false;
        if (*count)
            memcpy(grown, *items, sizeof(Atom *) * *count);
        *items = grown;
        *capacity = next;
    }
    (*items)[(*count)++] = item;
    return true;
}

static PeTTaListWalk petta_list_walk(Arena *arena, Atom *value,
                                     Atom ***items, size_t *count,
                                     Atom **end) {
    size_t capacity = 0u;
    bool cells = false;
    *items = NULL;
    *count = 0u;
    *end = NULL;
    Atom *cursor = value;
    for (;;) {
        if (petta_semantics_is_open_cons_value(cursor)) {
            if (!petta_list_walk_push(arena, items, count, &capacity,
                                      cursor->expr.elems[1]))
                return PETTA_LIST_WALK_CAPACITY;
            cursor = cursor->expr.elems[2];
            cells = true;
            continue;
        }
        if (atom_is_list_rest(cursor)) {
            for (CettaExprIndex i = 1u; i + 1u < cursor->expr.len; i++)
                if (!petta_list_walk_push(arena, items, count, &capacity,
                                          cursor->expr.elems[i]))
                    return PETTA_LIST_WALK_CAPACITY;
            cursor = cursor->expr.elems[cursor->expr.len - 1u];
            cells = true;
            continue;
        }
        break;
    }
    Atom *const *elems = NULL;
    CettaExprLen len = 0u;
    if (petta_semantics_sequence_view(cursor, &elems, &len)) {
        for (CettaExprIndex i = 0u; i < len; i++)
            if (!petta_list_walk_push(arena, items, count, &capacity,
                                      elems[i]))
                return PETTA_LIST_WALK_CAPACITY;
        return PETTA_LIST_WALK_PROPER;
    }
    *end = cursor;
    if (cursor->kind == ATOM_VAR)
        return PETTA_LIST_WALK_PARTIAL;
    return cells ? PETTA_LIST_WALK_IMPROPER : PETTA_LIST_WALK_NONE;
}

PeTTaPredicateTerm petta_semantics_predicate_term(
    Arena *arena, Atom *value, Atom **term) {
    if (term)
        *term = NULL;
    if (!arena || !value || !term)
        return PETTA_PREDICATE_TERM_CAPACITY;
    if (petta_semantics_value_contains_observable_open_cons(value)) {
        value = petta_semantics_materialize_value(arena, value);
        if (!value)
            return PETTA_PREDICATE_TERM_CAPACITY;
    }
    Atom **items = NULL;
    size_t count = 0u;
    Atom *end = NULL;
    Atom *formal = NULL;
    switch (petta_list_walk(arena, value, &items, &count, &end)) {
    case PETTA_LIST_WALK_CAPACITY:
        return PETTA_PREDICATE_TERM_CAPACITY;
    case PETTA_LIST_WALK_NONE:
        /* No list, so no [F|Args]: no answer. */
        return PETTA_PREDICATE_TERM_NONE;
    case PETTA_LIST_WALK_PARTIAL:
        /* An unbound value or tail: [F|Args] with F or Args unbound. */
        formal = atom_symbol(arena, "instantiation_error");
        break;
    case PETTA_LIST_WALK_IMPROPER: {
        Atom *type_error = atom_symbol(arena, "type_error");
        Atom *list = atom_symbol(arena, "list");
        formal = type_error && list
            ? atom_expr3(arena, type_error, list, value) : NULL;
        break;
    }
    case PETTA_LIST_WALK_PROPER: {
        if (count == 0u)
            return PETTA_PREDICATE_TERM_NONE;
        Atom *first = items[0];
        if (first->kind == ATOM_VAR) {
            formal = atom_symbol(arena, "instantiation_error");
        } else if (count == 1u) {
            *term = first;
            return PETTA_PREDICATE_TERM_VALUE;
        } else if (first->kind == ATOM_SYMBOL) {
            Atom *body = count <= (size_t)UINT32_MAX
                ? atom_expr(arena, items, (CettaExprLen)count) : NULL;
            *term = body ? atom_petta_prolog_compound(arena, body) : NULL;
            return *term ? PETTA_PREDICATE_TERM_VALUE
                         : PETTA_PREDICATE_TERM_CAPACITY;
        } else {
            Atom *type_error = atom_symbol(arena, "type_error");
            Atom *atom = atom_symbol(arena, "atom");
            formal = type_error && atom
                ? atom_expr3(arena, type_error, atom, first) : NULL;
        }
        break;
    }
    }
    Atom *context = petta_semantics_predicate_context(arena, "system", "=..", 2);
    *term = petta_error_term(arena, formal, context);
    return *term ? PETTA_PREDICATE_TERM_ERROR
                 : PETTA_PREDICATE_TERM_CAPACITY;
}

bool petta_semantics_parameter_declared_atom(
    Space *space, Arena *arena, Atom *head, CettaExprLen arity,
    CettaExprIndex index) {
    if (!space || !arena || !head || head->kind != ATOM_SYMBOL ||
        index >= arity ||
        !space_head_has_arrow_signature(space, atom_symbol_current_id(head), arity))
        return false;
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, arena, head, &types);
    bool declared = false;
    for (uint32_t t = 0u; t < count && !declared; t++) {
        Atom *type = types[t];
        if (!type || type->kind != ATOM_EXPR ||
            type->expr.len != arity + 2u ||
            !atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow))
            continue;
        Atom *domain = type->expr.elems[index + 1u];
        if (domain->kind == ATOM_EXPR && domain->expr.len == 3u &&
            atom_is_symbol_id(domain->expr.elems[0], g_builtin_syms.colon) &&
            domain->expr.elems[1]->kind == ATOM_VAR)
            domain = domain->expr.elems[2];
        declared = atom_is_symbol_id(domain, g_builtin_syms.atom);
    }
    free(types);
    return declared;
}

Atom *petta_semantics_cyclic_term_error(
    Arena *arena, const char *module, const char *name, int64_t arity) {
    if (!arena)
        return NULL;
    Atom *representation_error = atom_symbol(arena, "representation_error");
    Atom *cyclic_term = atom_symbol(arena, "cyclic_term");
    Atom *formal = representation_error && cyclic_term
        ? atom_expr2(arena, representation_error, cyclic_term) : NULL;
    Atom *context = name
        ? petta_semantics_predicate_context(arena, module, name, arity)
        : petta_error_unbound_context(arena);
    return formal && context ? petta_error_term(arena, formal, context) : NULL;
}

Atom *petta_semantics_type_mismatch_error(Arena *arena, Atom *value,
                                          Atom *type) {
    if (!arena || !value || !type)
        return NULL;
    Atom *head = atom_symbol(arena, "literal_type_mismatch");
    Atom *formal = head ? atom_expr3(arena, head, value, type) : NULL;
    return petta_error_term(arena, formal, atom_symbol(arena, "typecheck"));
}

bool petta_semantics_contract_error(Atom *error) {
    if (!atom_is_error(error) || error->expr.len != 3u)
        return false;
    Atom *formal = error->expr.elems[1];
    return formal->kind == ATOM_EXPR && formal->expr.len == 3u &&
        atom_is_symbol(formal->expr.elems[0], "literal_type_mismatch") &&
        atom_is_symbol(error->expr.elems[2], "typecheck");
}

Atom *petta_semantics_missing_import_error(Arena *arena, Atom *file) {
    if (!arena || !file)
        return NULL;
    Atom *existence = atom_symbol(arena, "existence_error");
    Atom *sink = atom_symbol(arena, "source_sink");
    Atom *formal = existence && sink
        ? atom_expr3(arena, existence, sink, file) : NULL;
    Atom *context = atom_symbol(arena, "context");
    Atom *import = atom_symbol(arena, "import!");
    Atom *where = context && import
        ? atom_expr3(arena, context, import, file) : NULL;
    return petta_error_term(arena, formal, where);
}

static bool petta_document_blank(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\v' || c == '\f' ||
           c == '\r';
}

/* syntax_error(Message) in the context the reference's loader gives an error
 * that has none of its own: context(Path, 'while loading MeTTa file'). */
static Atom *petta_document_error(Arena *arena, const char *path,
                                  const char *message, size_t message_len) {
    char *text = arena_alloc(arena, message_len + 1u);
    if (!text)
        return NULL;
    memcpy(text, message, message_len);
    text[message_len] = '\0';
    Atom *formal = atom_expr2(arena, atom_symbol(arena, "syntax_error"),
                              atom_symbol(arena, text));
    Atom *where = atom_expr3(arena, atom_symbol(arena, "context"),
                             atom_symbol(arena, path),
                             atom_symbol(arena, "while loading MeTTa file"));
    return petta_error_term(arena, formal, where);
}

/* The message for the form that starts at `line`, followed by the rest of
 * its line from `rest` (the reference's string_without("\n", Rest)): `what`
 * is the message up to the line number, "expected '(' or '!(', line" or
 * "missing ')', starting at line". */
static Atom *petta_document_scan_error(Arena *arena, const char *path,
                                       const char *what, long line,
                                       const char *rest, size_t available) {
    const char *end = memchr(rest, '\n', available);
    size_t rest_len = end ? (size_t)(end - rest) : available;
    int head = snprintf(NULL, 0, "%s %ld:\n", what, line);
    if (head < 0 || rest_len > SIZE_MAX - (size_t)head - 1u)
        return NULL;
    size_t length = (size_t)head + rest_len;
    char *message = malloc(length + 1u);
    if (!message)
        return NULL;
    snprintf(message, (size_t)head + 1u, "%s %ld:\n", what, line);
    memcpy(message + head, rest, rest_len);
    Atom *error = petta_document_error(arena, path, message, length);
    free(message);
    return error;
}

Atom *petta_semantics_document_syntax_error(
    Arena *arena, const char *bytes, size_t length, const char *path,
    PettaDocumentFormReads reads, void *context) {
    if (!arena || (!bytes && length) || !path)
        return NULL;
    /* strip/3: a comment outside a string goes with its line end. */
    char *text = malloc(length + 1u);
    if (!text)
        return NULL;
    size_t n = 0u;
    bool in_string = false;
    for (size_t i = 0u; i < length; i++) {
        unsigned char c = (unsigned char)bytes[i];
        if (in_string && c == '\\' && i + 1u < length) {
            text[n++] = (char)c;
            text[n++] = bytes[++i];
            continue;
        }
        if (c == '"') {
            in_string = !in_string;
        } else if (c == ';' && !in_string) {
            const char *line_end =
                memchr(bytes + i + 1u, '\n', length - i - 1u);
            if (!line_end)
                break;
            i = (size_t)(line_end - bytes);
            continue;
        }
        text[n++] = (char)c;
    }
    text[n] = '\0';
    /* top_forms//2: each form starts with "(" or "!(" on the line counted
     * through the blanks before it, and ends at the ")" that balances it,
     * outside strings, whose escapes are skipped. */
    size_t *forms = NULL;
    size_t form_count = 0u, form_capacity = 0u;
    Atom *error = NULL;
    bool failed = false;
    size_t pos = 0u;
    long line = 1;
    for (;;) {
        size_t start = pos;
        while (pos < n && petta_document_blank((unsigned char)text[pos]))
            pos++;
        if (pos == n)
            break;
        for (size_t k = start; k < pos; k++)
            if (text[k] == '\n')
                line++;
        if (text[pos] == '!')
            pos++;
        if (pos >= n || text[pos] != '(') {
            error = petta_document_scan_error(
                arena, path, "expected '(' or '!(', line", line,
                text + pos, n - pos);
            failed = true;
            break;
        }
        size_t open = pos++;
        size_t at = pos;
        long depth = 1, form_line = line;
        bool string = false, closed = false;
        while (at < n) {
            unsigned char c = (unsigned char)text[at];
            if (string && c == '\\') {
                if (at + 1u >= n)
                    break;
                if (text[at + 1u] == '\n')
                    form_line++;
                at += 2u;
                continue;
            }
            if (!string && c == '(')
                depth++;
            else if (!string && c == ')')
                depth--;
            if (c == '"')
                string = !string;
            if (c == '\n')
                form_line++;
            at++;
            if (depth == 0 && !string) {
                closed = true;
                break;
            }
        }
        if (!closed) {
            error = petta_document_scan_error(
                arena, path, "missing ')', starting at line", line,
                text + pos, n - pos);
            failed = true;
            break;
        }
        if (form_count == form_capacity) {
            size_t grown = form_capacity ? form_capacity * 2u : 16u;
            size_t *more = realloc(forms, grown * 2u * sizeof(size_t));
            if (!more) {
                failed = true;
                break;
            }
            forms = more;
            form_capacity = grown;
        }
        forms[2u * form_count] = open;
        forms[2u * form_count + 1u] = at - open;
        form_count++;
        line = form_line;
        pos = at;
    }
    /* parse_form/2: every form is read, in order, as sread reads it. */
    for (size_t i = 0u; !failed && reads && i < form_count; i++) {
        const char *form = text + forms[2u * i];
        size_t form_length = forms[2u * i + 1u];
        if (reads(context, form, form_length))
            continue;
        static const char prefix[] = "Parse error in form: ";
        char *message = malloc(sizeof(prefix) + form_length);
        if (message) {
            memcpy(message, prefix, sizeof(prefix) - 1u);
            memcpy(message + sizeof(prefix) - 1u, form, form_length);
            error = petta_document_error(
                arena, path, message, sizeof(prefix) - 1u + form_length);
            free(message);
        }
        failed = true;
    }
    free(forms);
    free(text);
    return error;
}

bool petta_semantics_error_message(Arena *arena, Atom *error, char *out,
                                   size_t capacity) {
    if (!arena || !out || capacity == 0u || !atom_is_error(error) ||
        error->expr.len < 2u)
        return false;
    Atom *formal = error->expr.elems[1];
    if (!formal || formal->kind != ATOM_EXPR || formal->expr.len < 2u)
        return false;
    Atom *kind = formal->expr.elems[0];
    if (atom_is_symbol(kind, "literal_type_mismatch") &&
        formal->expr.len == 3u) {
        char *value = atom_to_string(arena, formal->expr.elems[1]);
        char *type = atom_to_string(arena, formal->expr.elems[2]);
        if (!value || !type)
            return false;
        snprintf(out, capacity, "Type mismatch: got %s but expected %s",
                 value, type);
        return true;
    }
    if (atom_is_symbol(kind, "no_matching_overload") &&
        formal->expr.len == 2u) {
        char *function = atom_to_string(arena, formal->expr.elems[1]);
        if (!function)
            return false;
        snprintf(out, capacity, "No matching typed overload for %s",
                 function);
        return true;
    }
    return false;
}

Atom *petta_semantics_syntax_error(Arena *arena, const char *text) {
    if (!arena || !text)
        return NULL;
    static const char prefix[] = "Parse error in form: ";
    size_t length = strlen(text);
    if (length > SIZE_MAX - sizeof(prefix))
        return NULL;
    char *message = arena_alloc(arena, sizeof(prefix) + length);
    if (!message)
        return NULL;
    memcpy(message, prefix, sizeof(prefix) - 1u);
    memcpy(message + sizeof(prefix) - 1u, text, length + 1u);
    Atom *syntax_error = atom_symbol(arena, "syntax_error");
    Atom *formal = syntax_error
        ? atom_expr2(arena, syntax_error, atom_symbol(arena, message))
        : NULL;
    return petta_error_term(arena, formal, atom_symbol(arena, "none"));
}

Atom *petta_semantics_sort_value(Arena *arena, Atom *value, bool total,
                                 bool *type_error) {
    *type_error = false;
    if (!arena || !value)
        return NULL;
    /* A Prolog compound is no list: non_list/1 for sort-atom, a type error
     * for msort. */
    if (petta_semantics_is_nonlist_carrier(value)) {
        if (total)
            return atom_unit(arena);
        *type_error = true;
        return NULL;
    }
    if (petta_semantics_is_open_cons_value(value)) {
        Atom *flat = petta_semantics_closed_list(arena, value);
        if (!flat) {
            *type_error = true;
            return NULL;
        }
        return petta_semantics_msort(arena, flat);
    }
    if (value->kind == ATOM_EXPR)
        return petta_semantics_msort(arena, value);
    if (total && value->kind != ATOM_VAR)
        return atom_unit(arena);
    *type_error = true;
    return NULL;
}

bool petta_semantics_is_sort(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == g_builtin_syms.petta_sort;
}

/* A sorted sequence with each run of equal elements kept once, in the
 * sequence's own representation; the sequence itself when it has no run. */
static Atom *petta_sorted_unique(Arena *arena, Atom *sorted) {
    if (!sorted || sorted->kind != ATOM_EXPR)
        return sorted;
    bool list = atom_is_list(sorted);
    Atom *const *elems = list ? atom_list_elems(sorted) : sorted->expr.elems;
    CettaExprLen length = list ? atom_list_len(sorted) : sorted->expr.len;
    Atom **items = NULL;
    CettaExprLen kept = 0u;
    for (CettaExprLen index = 0u; index < length; index++) {
        if (index > 0u) {
            int ordering = 0;
            if (!petta_semantics_term_compare(elems[index - 1u],
                                              elems[index], &ordering))
                return NULL;
            if (ordering == 0) {
                if (!items) {
                    items = arena_alloc(arena, sizeof(*items) * (size_t)length);
                    if (!items)
                        return NULL;
                    memcpy(items, elems, sizeof(*items) * (size_t)index);
                    kept = index;
                }
                continue;
            }
        }
        if (items)
            items[kept++] = elems[index];
    }
    if (!items)
        return sorted;
    return list ? atom_list(arena, items, kept)
                : atom_expr(arena, items, kept);
}

Atom *petta_semantics_sort_unique_value(Arena *arena, Atom *value,
                                        bool *type_error) {
    Atom *sorted = petta_semantics_sort_value(arena, value, false, type_error);
    return sorted ? petta_sorted_unique(arena, sorted) : NULL;
}

static Atom *petta_sort4_error(Arena *arena, Atom *formal) {
    return petta_error_term(
        arena, formal,
        petta_semantics_predicate_context(arena, "system", "sort", 4));
}

Atom *petta_semantics_sort_keyed_value(Arena *arena, Atom *key_atom,
                                       Atom *order_atom, Atom *list_atom,
                                       Atom **error_out) {
    if (error_out)
        *error_out = NULL;
    if (!arena || !key_atom || !order_atom || !list_atom)
        return NULL;

    /* 1. Validate Key (0 = whole element, 1..2 = cons-cell arg, >=3 = missing
     * arg on non-empty list elements, symbol = dict key). */
    bool dict_key = false;
    int64_t key = 0;
    if (key_atom->kind == ATOM_VAR) {
        if (error_out)
            *error_out = petta_sort4_error(
                arena, atom_symbol(arena, "instantiation_error"));
        return NULL;
    }
    if (key_atom->kind == ATOM_GROUNDED &&
        key_atom->ground.gkind == GV_INT) {
        if (key_atom->ground.ival < 0) {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "domain_error"),
                    atom_symbol(arena, "not_less_than_one"), key_atom);
                *error_out = petta_sort4_error(arena, formal);
            }
            return NULL;
        }
        key = key_atom->ground.ival;
    } else if (key_atom->kind == ATOM_GROUNDED &&
               key_atom->ground.gkind == GV_BIGINT) {
        const char *digits = atom_bigint_cstr(key_atom);
        if (!digits)
            return NULL;
        if (digits[0] == '-') {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "domain_error"),
                    atom_symbol(arena, "not_less_than_one"), key_atom);
                *error_out = petta_sort4_error(arena, formal);
            }
            return NULL;
        }
        key = 3;
    } else if (key_atom->kind == ATOM_SYMBOL ||
               (key_atom->kind == ATOM_EXPR && key_atom->expr.len > 0u)) {
        dict_key = true;
    } else {
        if (error_out) {
            Atom *formal = atom_expr3(
                arena, atom_symbol(arena, "type_error"),
                atom_symbol(arena, "sort_key"), key_atom);
            *error_out = petta_sort4_error(arena, formal);
        }
        return NULL;
    }

    /* 2. Validate Order (@<, <, @>, >, @=<, =<, @>=, >=). */
    if (order_atom->kind == ATOM_VAR) {
        if (error_out)
            *error_out = petta_sort4_error(
                arena, atom_symbol(arena, "instantiation_error"));
        return NULL;
    }
    if (order_atom->kind != ATOM_SYMBOL) {
        if (error_out) {
            Atom *formal = atom_expr3(
                arena, atom_symbol(arena, "type_error"),
                atom_symbol(arena, "atom"), order_atom);
            *error_out = petta_sort4_error(arena, formal);
        }
        return NULL;
    }
    const char *ord_bytes = atom_symbol_bytes(order_atom);
    size_t ord_len = atom_symbol_length(order_atom);
    bool descending = false;
    bool unique = false;
    if ((ord_len == 2u && memcmp(ord_bytes, "@<", 2u) == 0) ||
        (ord_len == 1u && ord_bytes[0] == '<')) {
        descending = false;
        unique = true;
    } else if ((ord_len == 2u && memcmp(ord_bytes, "@>", 2u) == 0) ||
               (ord_len == 1u && ord_bytes[0] == '>')) {
        descending = true;
        unique = true;
    } else if ((ord_len == 3u && memcmp(ord_bytes, "@=<", 3u) == 0) ||
               (ord_len == 2u && memcmp(ord_bytes, "=<", 2u) == 0)) {
        descending = false;
        unique = false;
    } else if ((ord_len == 3u && memcmp(ord_bytes, "@>=", 3u) == 0) ||
               (ord_len == 2u && memcmp(ord_bytes, ">=", 2u) == 0)) {
        descending = true;
        unique = false;
    } else {
        if (error_out) {
            Atom *formal = atom_expr3(
                arena, atom_symbol(arena, "domain_error"),
                atom_symbol(arena, "order"), order_atom);
            *error_out = petta_sort4_error(arena, formal);
        }
        return NULL;
    }

    /* 3. Validate List and obtain closed element sequence. */
    Atom *closed = petta_semantics_closed_list(arena, list_atom);
    if (!closed) {
        if (error_out) {
            Atom *tail = list_atom;
            for (;;) {
                if (petta_semantics_is_open_cons_value(tail))
                    tail = tail->expr.elems[2];
                else if (atom_is_list_rest(tail))
                    tail = tail->expr.elems[tail->expr.len - 1u];
                else
                    break;
            }
            Atom *formal = tail && tail->kind == ATOM_VAR
                ? atom_symbol(arena, "instantiation_error")
                : atom_expr3(arena, atom_symbol(arena, "type_error"),
                             atom_symbol(arena, "list"), list_atom);
            *error_out = petta_sort4_error(arena, formal);
        }
        return NULL;
    }

    bool list_output = atom_is_list(closed);
    Atom *const *elems = list_output ? atom_list_elems(closed)
                                     : closed->expr.elems;
    CettaExprLen length = list_output ? atom_list_len(closed)
                                      : closed->expr.len;
    if (length == 0u)
        return list_output ? atom_list(arena, NULL, 0u) : atom_unit(arena);

    if ((uint64_t)length > (uint64_t)(SIZE_MAX / sizeof(Atom *)) ||
        (uint64_t)length > (uint64_t)(SIZE_MAX / sizeof(size_t)))
        return NULL;

    /* 4. Extract sort keys for every element (validating even for length 1). */
    Atom **keys = arena_alloc(arena, sizeof(*keys) * (size_t)length);
    if (!keys)
        return NULL;
    for (CettaExprLen i = 0u; i < length; i++) {
        Atom *elem = elems[i];
        if (!dict_key && key == 0) {
            keys[i] = elem;
            continue;
        }
        if (elem->kind == ATOM_VAR) {
            if (error_out)
                *error_out = petta_sort4_error(
                    arena, atom_symbol(arena, "instantiation_error"));
            return NULL;
        }
        Atom *head_part = NULL;
        Atom *tail_part = NULL;
        bool is_compound = false;
        if (petta_semantics_is_open_cons_value(elem)) {
            is_compound = true;
            head_part = elem->expr.elems[1];
            tail_part = elem->expr.elems[2];
        } else if (atom_is_list_rest(elem)) {
            is_compound = true;
            head_part = elem->expr.elems[1];
            if (elem->expr.len == 3u) {
                tail_part = elem->expr.elems[2];
            } else {
                CettaExprLen rest_len = elem->expr.len - 1u;
                Atom **rest_elems = arena_alloc(
                    arena, sizeof(*rest_elems) * (size_t)rest_len);
                if (!rest_elems)
                    return NULL;
                rest_elems[0] = elem->expr.elems[0];
                memcpy(rest_elems + 1u, elem->expr.elems + 2u,
                       sizeof(*rest_elems) * (size_t)(rest_len - 1u));
                tail_part = atom_expr(arena, rest_elems, rest_len);
                if (!tail_part)
                    return NULL;
            }
        } else if (elem->kind == ATOM_EXPR &&
                   !petta_semantics_is_nonlist_carrier(elem)) {
            Atom *const *sub_elems = NULL;
            CettaExprLen sub_len = 0u;
            if (petta_semantics_sequence_view(elem, &sub_elems, &sub_len) &&
                sub_len > 0u) {
                is_compound = true;
                head_part = sub_elems[0];
                tail_part = sub_len == 1u
                    ? atom_unit(arena)
                    : atom_sequence_like(
                          arena, elem, sub_elems + 1u, sub_len - 1u);
                if (!tail_part)
                    return NULL;
            }
        }
        if (!is_compound) {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "type_error"),
                    atom_symbol(arena, "compound"), elem);
                *error_out = petta_sort4_error(arena, formal);
            }
            return NULL;
        }
        if (dict_key) {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "type_error"),
                    atom_symbol(arena, "dict"), elem);
                *error_out = petta_sort4_error(arena, formal);
            }
            return NULL;
        }
        if (key == 1) {
            keys[i] = head_part;
        } else if (key == 2) {
            keys[i] = tail_part;
        } else {
            if (error_out) {
                Atom *formal = atom_expr(
                    arena, (Atom *[]){
                        atom_symbol(arena, "existence_error"),
                        atom_symbol(arena, "argument"),
                        key_atom, elem}, 4u);
                *error_out = petta_sort4_error(arena, formal);
            }
            return NULL;
        }
    }

    /* 5. Bottom-up iterative stable merge sort on element indices. */
    size_t n = (size_t)length;
    size_t *indices = arena_alloc(arena, sizeof(*indices) * n);
    size_t *scratch = arena_alloc(arena, sizeof(*scratch) * n);
    if (!indices || !scratch)
        return NULL;
    for (size_t i = 0u; i < n; i++)
        indices[i] = i;

    size_t *src = indices;
    size_t *dst = scratch;
    for (size_t width = 1u; width < n;) {
        size_t start = 0u;
        while (start < n) {
            size_t middle = n - start < width ? n : start + width;
            size_t remaining = n - middle;
            size_t right_width = remaining < width ? remaining : width;
            size_t end = middle + right_width;
            size_t l = start;
            size_t r = middle;
            size_t out = start;
            while (l < middle && r < end) {
                int ordering = 0;
                if (!petta_semantics_term_compare(
                        keys[src[l]], keys[src[r]], &ordering))
                    return NULL;
                int directed = descending ? -ordering : ordering;
                dst[out++] = directed <= 0 ? src[l++] : src[r++];
            }
            while (l < middle)
                dst[out++] = src[l++];
            while (r < end)
                dst[out++] = src[r++];
            start = end;
        }
        size_t *swap = src;
        src = dst;
        dst = swap;
        width = width > n / 2u ? n : width * 2u;
    }

    /* 6. Materialize output, stably deduplicating equal-key runs if strict. */
    Atom **result_items = arena_alloc(arena, sizeof(*result_items) * n);
    if (!result_items)
        return NULL;
    CettaExprLen kept = 0u;
    size_t prev_idx = 0u;
    for (size_t i = 0u; i < n; i++) {
        size_t cur_idx = src[i];
        if (unique && kept > 0u) {
            int ordering = 0;
            if (!petta_semantics_term_compare(
                    keys[prev_idx], keys[cur_idx], &ordering))
                return NULL;
            if (ordering == 0)
                continue;
        }
        result_items[kept++] = elems[cur_idx];
        prev_idx = cur_idx;
    }
    return list_output ? atom_list(arena, result_items, kept)
                       : atom_expr(arena, result_items, kept);
}

bool petta_semantics_is_atom_concat(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == petta_symbol_ids()->atom_concat;
}

bool petta_semantics_is_atom_chars(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == petta_symbol_ids()->atom_chars;
}

bool petta_semantics_is_copy_term(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == petta_symbol_ids()->copy_term;
}

bool petta_semantics_is_term_hash(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == petta_symbol_ids()->term_hash;
}

bool petta_semantics_is_native_stdlib_call(SymbolId head, CettaExprLen arity) {
    return ((arity == 1u || arity == 3u) && petta_semantics_is_sort(head)) ||
           (arity == 2u && petta_semantics_is_atom_concat(head)) ||
           (arity == 1u && petta_semantics_is_atom_chars(head)) ||
           (arity == 1u && petta_semantics_is_copy_term(head)) ||
           ((arity == 1u || arity == 3u) &&
            petta_semantics_is_term_hash(head));
}

static bool petta_atomic_text_span(Arena *arena, const Atom *value,
                                   const char **bytes_out, size_t *len_out) {
    if (!arena || !value || !bytes_out || !len_out)
        return false;
    if (value->kind == ATOM_SYMBOL) {
        *bytes_out = atom_symbol_bytes(value);
        *len_out = atom_symbol_length(value);
        return true;
    }
    if (value->kind != ATOM_GROUNDED)
        return false;
    switch (value->ground.gkind) {
    case GV_STRING:
        *bytes_out = value->ground.sval ? value->ground.sval : "";
        *len_out = value->ground.slen;
        return true;
    case GV_BOOL:
        *bytes_out = value->ground.bval ? "true" : "false";
        *len_out = value->ground.bval ? 4u : 5u;
        return true;
    case GV_INT:
    case GV_FLOAT:
    case GV_BIGINT:
    case GV_RATIONAL: {
        char *rendered = cetta_petta_number_to_string(arena, value);
        if (!rendered)
            return false;
        *bytes_out = rendered;
        *len_out = strlen(rendered);
        return true;
    }
    default:
        return false;
    }
}

static size_t petta_utf8_codepoint_len(const char *bytes, size_t pos,
                                       size_t len) {
    unsigned char lead = (unsigned char)bytes[pos];
    if ((lead & 0x80u) == 0u)
        return 1u;
    if ((lead & 0xE0u) == 0xC0u && pos + 2u <= len &&
        ((unsigned char)bytes[pos + 1u] & 0xC0u) == 0x80u)
        return 2u;
    if ((lead & 0xF0u) == 0xE0u && pos + 3u <= len &&
        ((unsigned char)bytes[pos + 1u] & 0xC0u) == 0x80u &&
        ((unsigned char)bytes[pos + 2u] & 0xC0u) == 0x80u)
        return 3u;
    if ((lead & 0xF8u) == 0xF0u && pos + 4u <= len &&
        ((unsigned char)bytes[pos + 1u] & 0xC0u) == 0x80u &&
        ((unsigned char)bytes[pos + 2u] & 0xC0u) == 0x80u &&
        ((unsigned char)bytes[pos + 3u] & 0xC0u) == 0x80u)
        return 4u;
    return 1u;
}

Atom *petta_semantics_atom_concat(Arena *arena, Atom *left, Atom *right,
                                  Atom **error_out) {
    if (error_out)
        *error_out = NULL;
    if (!arena || !left || !right)
        return NULL;
    Atom *args[2] = {left, right};
    const char *spans[2] = {NULL, NULL};
    size_t lens[2] = {0u, 0u};
    for (int i = 0; i < 2; i++) {
        if (args[i]->kind == ATOM_VAR) {
            if (error_out) {
                *error_out = petta_error_term(
                    arena, atom_symbol(arena, "instantiation_error"),
                    petta_semantics_predicate_context(arena, "system",
                                                  "atom_concat", 3));
            }
            return NULL;
        }
        if (!petta_atomic_text_span(arena, args[i], &spans[i], &lens[i])) {
            if (error_out) {
                const char *expected =
                    (args[i]->kind == ATOM_EXPR && args[i]->expr.len == 0u)
                        ? "atom" : "atomic";
                Atom *formal = atom_expr3(arena, atom_symbol(arena, "type_error"),
                                          atom_symbol(arena, expected), args[i]);
                *error_out = petta_error_term(
                    arena, formal,
                    petta_semantics_predicate_context(arena, "system",
                                                  "atom_concat", 3));
            }
            return NULL;
        }
    }
    if (lens[0] > (size_t)UINT32_MAX - lens[1])
        return NULL;
    size_t total = lens[0] + lens[1];
    if (total == 0u) {
        SymbolId empty = symbol_intern_bytes(g_symbols, (const uint8_t *)"", 0u);
        return empty != SYMBOL_ID_NONE ? atom_symbol_id(arena, empty) : NULL;
    }
    char stack_buf[256];
    char *joined = total <= sizeof(stack_buf)
        ? stack_buf
        : (char *)arena_alloc(arena, total);
    if (!joined)
        return NULL;
    if (lens[0] > 0u)
        memcpy(joined, spans[0], lens[0]);
    if (lens[1] > 0u)
        memcpy(joined + lens[0], spans[1], lens[1]);
    SymbolId id = symbol_intern_bytes(g_symbols, (const uint8_t *)joined,
                                      (uint32_t)total);
    return id != SYMBOL_ID_NONE ? atom_symbol_id(arena, id) : NULL;
}

Atom *petta_semantics_atom_chars(Arena *arena, Atom *value, Atom **error_out) {
    if (error_out)
        *error_out = NULL;
    if (!arena || !value)
        return NULL;
    if (value->kind == ATOM_VAR) {
        if (error_out) {
            *error_out = petta_error_term(
                arena, atom_symbol(arena, "instantiation_error"),
                petta_semantics_predicate_context(arena, "system",
                                              "atom_chars", 2));
        }
        return NULL;
    }
    const char *bytes = NULL;
    size_t len = 0u;
    if (!petta_atomic_text_span(arena, value, &bytes, &len)) {
        if (error_out) {
            Atom *formal = atom_expr3(arena, atom_symbol(arena, "type_error"),
                                      atom_symbol(arena, "atom"), value);
            *error_out = petta_error_term(
                arena, formal,
                petta_semantics_predicate_context(arena, NULL, "atom_chars", 2));
        }
        return NULL;
    }
    if (len == 0u)
        return atom_unit(arena);
    size_t count = 0u;
    for (size_t pos = 0u; pos < len;) {
        pos += petta_utf8_codepoint_len(bytes, pos, len);
        count++;
    }
    if (!cetta_expr_len_fits_size((CettaExprLen)count) ||
        count > (size_t)(SIZE_MAX / sizeof(Atom *)))
        return NULL;
    Atom **elems = arena_alloc(arena, sizeof(*elems) * count);
    if (!elems)
        return NULL;
    size_t index = 0u;
    for (size_t pos = 0u; pos < len;) {
        size_t step = petta_utf8_codepoint_len(bytes, pos, len);
        SymbolId id = symbol_intern_bytes(
            g_symbols, (const uint8_t *)(bytes + pos), (uint32_t)step);
        if (id == SYMBOL_ID_NONE)
            return NULL;
        Atom *ch = atom_symbol_id(arena, id);
        if (!ch)
            return NULL;
        elems[index++] = ch;
        pos += step;
    }
    return atom_expr(arena, elems, (CettaExprLen)count);
}

Atom *petta_semantics_copy_term(Arena *arena, Atom *value) {
    if (!arena || !value)
        return NULL;
    if (!atom_has_vars(value))
        return value;
    Atom *unit = atom_unit(arena);
    return unit ? rename_vars_except(arena, value, unit) : NULL;
}

static inline uint64_t petta_th_mix_u8(uint64_t state, uint8_t byte) {
    state ^= (uint64_t)byte;
    state *= UINT64_C(1099511628211);
    return state;
}

static inline uint64_t petta_th_mix_bytes(uint64_t state, const void *data,
                                          size_t len) {
    const uint8_t *bytes = (const uint8_t *)data;
    for (size_t i = 0u; i < len; i++)
        state = petta_th_mix_u8(state, bytes[i]);
    return state;
}

static inline uint64_t petta_th_mix_u64(uint64_t state, uint64_t value) {
    uint8_t buf[8];
    for (int i = 0; i < 8; i++)
        buf[i] = (uint8_t)((value >> (i * 8)) & UINT64_C(0xFF));
    return petta_th_mix_bytes(state, buf, sizeof(buf));
}

static inline uint64_t petta_th_finalize(uint64_t state) {
    state ^= state >> 30;
    state *= UINT64_C(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state *= UINT64_C(0x94d049bb133111eb);
    state ^= state >> 31;
    return state;
}

typedef struct {
    const Atom *atom;
    int64_t depth;
} PeTTaTermHashFrame;

static Atom *petta_term_hash_error(Arena *arena, Atom *formal) {
    return petta_error_term(
        arena, formal,
        petta_semantics_predicate_context(arena, "system", "term_hash", 4));
}

Atom *petta_semantics_term_hash(Arena *arena, Atom *term, Atom *depth_atom,
                                Atom *range_atom, Atom **error_out) {
    if (error_out)
        *error_out = NULL;
    if (!arena || !term)
        return NULL;

    int64_t max_depth = -1;
    bool has_range = (depth_atom != NULL || range_atom != NULL);
    uint64_t range = UINT64_C(4294967296); /* 2^32 for term_hash/1 */

    if (has_range) {
        if (!depth_atom || !range_atom)
            return NULL;
        if (depth_atom->kind == ATOM_VAR) {
            if (error_out)
                *error_out = petta_term_hash_error(
                    arena, atom_symbol(arena, "instantiation_error"));
            return NULL;
        }
        if (depth_atom->kind == ATOM_GROUNDED &&
            depth_atom->ground.gkind == GV_INT) {
            if (depth_atom->ground.ival < -1) {
                if (error_out) {
                    Atom *formal = atom_expr3(
                        arena, atom_symbol(arena, "domain_error"),
                        atom_symbol(arena, "not_less_than_zero"), depth_atom);
                    *error_out = petta_term_hash_error(arena, formal);
                }
                return NULL;
            }
            max_depth = depth_atom->ground.ival;
        } else if (depth_atom->kind == ATOM_GROUNDED &&
                   depth_atom->ground.gkind == GV_BIGINT) {
            const char *digits = atom_bigint_cstr(depth_atom);
            if (!digits)
                return NULL;
            if (digits[0] == '-') {
                if (error_out) {
                    Atom *formal = atom_expr3(
                        arena, atom_symbol(arena, "domain_error"),
                        atom_symbol(arena, "not_less_than_zero"), depth_atom);
                    *error_out = petta_term_hash_error(arena, formal);
                }
                return NULL;
            }
            max_depth = -1;
        } else {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "type_error"),
                    atom_symbol(arena, "integer"), depth_atom);
                *error_out = petta_term_hash_error(arena, formal);
            }
            return NULL;
        }

        if (range_atom->kind == ATOM_VAR) {
            if (error_out)
                *error_out = petta_term_hash_error(
                    arena, atom_symbol(arena, "instantiation_error"));
            return NULL;
        }
        if (range_atom->kind == ATOM_GROUNDED &&
            range_atom->ground.gkind == GV_INT) {
            if (range_atom->ground.ival < (int64_t)INT32_MIN ||
                range_atom->ground.ival > (int64_t)INT32_MAX) {
                if (error_out) {
                    Atom *formal = atom_expr2(
                        arena, atom_symbol(arena, "representation_error"),
                        atom_symbol(arena, "int"));
                    *error_out = petta_term_hash_error(arena, formal);
                }
                return NULL;
            }
            if (range_atom->ground.ival < 1) {
                if (error_out) {
                    Atom *formal = atom_expr3(
                        arena, atom_symbol(arena, "domain_error"),
                        atom_symbol(arena, "not_less_than_one"), range_atom);
                    *error_out = petta_term_hash_error(arena, formal);
                }
                return NULL;
            }
            range = (uint64_t)range_atom->ground.ival;
        } else if (range_atom->kind == ATOM_GROUNDED &&
                   range_atom->ground.gkind == GV_BIGINT) {
            if (error_out) {
                Atom *formal = atom_expr2(
                    arena, atom_symbol(arena, "representation_error"),
                    atom_symbol(arena, "int"));
                *error_out = petta_term_hash_error(arena, formal);
            }
            return NULL;
        } else {
            if (error_out) {
                Atom *formal = atom_expr3(
                    arena, atom_symbol(arena, "type_error"),
                    atom_symbol(arena, "integer"), range_atom);
                *error_out = petta_term_hash_error(arena, formal);
            }
            return NULL;
        }
    }

    uint64_t state = UINT64_C(14695981039346656037);
    PeTTaTermHashFrame inline_stack[64];
    PeTTaTermHashFrame *stack = inline_stack;
    size_t sp = 0u;
    size_t cap = sizeof(inline_stack) / sizeof(inline_stack[0]);
    stack[sp++] = (PeTTaTermHashFrame){.atom = term, .depth = max_depth};

    bool nonground = false;
    bool oom = false;

#define PETTA_TH_PUSH(child_atom, child_depth) do {                            \
    if (sp == cap) {                                                           \
        if (cap > SIZE_MAX / 2u || cap * 2u > SIZE_MAX / sizeof(*stack)) {     \
            oom = true;                                                        \
            goto th_done;                                                      \
        }                                                                      \
        size_t next_cap = cap * 2u;                                            \
        PeTTaTermHashFrame *grown = stack == inline_stack                      \
            ? (PeTTaTermHashFrame *)malloc(sizeof(*stack) * next_cap)          \
            : (PeTTaTermHashFrame *)realloc(stack, sizeof(*stack) * next_cap); \
        if (!grown) {                                                          \
            oom = true;                                                        \
            goto th_done;                                                      \
        }                                                                      \
        if (stack == inline_stack)                                             \
            memcpy(grown, inline_stack, sizeof(*stack) * sp);                  \
        stack = grown;                                                         \
        cap = next_cap;                                                        \
    }                                                                          \
    stack[sp++] = (PeTTaTermHashFrame){                                        \
        .atom = (child_atom), .depth = (child_depth)};                         \
} while (0)

    while (sp > 0u) {
        PeTTaTermHashFrame frame = stack[--sp];
        const Atom *node = frame.atom;
        int64_t depth = frame.depth;
        if (!node) {
            oom = true;
            goto th_done;
        }
        if (depth == 0) {
            state = petta_th_mix_u8(state, 0x00u);
            continue;
        }
        switch (node->kind) {
        case ATOM_VAR:
            nonground = true;
            goto th_done;
        case ATOM_SYMBOL: {
            const char *bytes = atom_symbol_bytes(node);
            size_t len = atom_symbol_length(node);
            state = petta_th_mix_u8(state, 0x01u);
            state = petta_th_mix_u64(state, (uint64_t)len);
            if (len > 0u && bytes)
                state = petta_th_mix_bytes(state, bytes, len);
            break;
        }
        case ATOM_GROUNDED:
            switch (node->ground.gkind) {
            case GV_BOOL: {
                const char *text = node->ground.bval ? "true" : "false";
                size_t len = node->ground.bval ? 4u : 5u;
                state = petta_th_mix_u8(state, 0x01u);
                state = petta_th_mix_u64(state, (uint64_t)len);
                state = petta_th_mix_bytes(state, text, len);
                break;
            }
            case GV_STRING: {
                size_t len = node->ground.slen;
                state = petta_th_mix_u8(state, 0x02u);
                state = petta_th_mix_u64(state, (uint64_t)len);
                if (len > 0u && node->ground.sval)
                    state = petta_th_mix_bytes(state, node->ground.sval, len);
                break;
            }
            case GV_INT: {
                char buf[32];
                int n = snprintf(buf, sizeof(buf), "%" PRId64,
                                 node->ground.ival);
                if (n < 0 || (size_t)n >= sizeof(buf)) {
                    oom = true;
                    goto th_done;
                }
                state = petta_th_mix_u8(state, 0x03u);
                state = petta_th_mix_u64(state, (uint64_t)n);
                state = petta_th_mix_bytes(state, buf, (size_t)n);
                break;
            }
            case GV_BIGINT: {
                const char *digits = atom_bigint_cstr(node);
                if (!digits) {
                    oom = true;
                    goto th_done;
                }
                size_t len = strlen(digits);
                state = petta_th_mix_u8(state, 0x03u);
                state = petta_th_mix_u64(state, (uint64_t)len);
                state = petta_th_mix_bytes(state, digits, len);
                break;
            }
            case GV_FLOAT: {
                double f = node->ground.fval;
                uint64_t bits = 0u;
                if (isnan(f))
                    bits = UINT64_C(0x7FF8000000000000);
                else
                    memcpy(&bits, &f, sizeof(bits));
                state = petta_th_mix_u8(state, 0x04u);
                state = petta_th_mix_u64(state, bits);
                break;
            }
            case GV_RATIONAL: {
                const char *digits = atom_rational_cstr(node);
                if (!digits) {
                    oom = true;
                    goto th_done;
                }
                size_t len = strlen(digits);
                state = petta_th_mix_u8(state, 0x05u);
                state = petta_th_mix_u64(state, (uint64_t)len);
                state = petta_th_mix_bytes(state, digits, len);
                break;
            }
            case GV_SEAL:
                state = petta_th_mix_u8(state, 0x06u);
                state = petta_th_mix_u64(state, atom_seal_identity(node));
                break;
            case GV_INTERNAL_TAG:
                state = petta_th_mix_u8(state, 0x07u);
                state = petta_th_mix_u64(state, (uint64_t)node->ground.ival);
                break;
            case GV_TERM_GRAPH:
                if (atom_has_vars(node)) {
                    nonground = true;
                    goto th_done;
                }
                state = petta_th_mix_u8(state, 0x08u);
                state = petta_th_mix_u64(state, (uint64_t)node->ground.gkind);
                break;
            default:
                state = petta_th_mix_u8(state, 0x08u);
                state = petta_th_mix_u64(state, (uint64_t)node->ground.gkind);
                break;
            }
            break;
        case ATOM_EXPR: {
            if (petta_semantics_is_open_cons_value(node) ||
                atom_is_list_rest(node)) {
                Atom *closed = petta_semantics_closed_list(
                    arena, (Atom *)node);
                if (closed) {
                    node = closed;
                } else {
                    state = petta_th_mix_u8(state, 0x0Bu);
                    if (depth != 1) {
                        int64_t next_depth = depth < 0 ? -1 : depth - 1;
                        if (petta_semantics_is_open_cons_value(node)) {
                            PETTA_TH_PUSH(node->expr.elems[2], next_depth);
                            PETTA_TH_PUSH(node->expr.elems[1], next_depth);
                        } else {
                            for (CettaExprLen i = node->expr.len; i > 1u; i--)
                                PETTA_TH_PUSH(node->expr.elems[i - 1u],
                                              next_depth);
                        }
                    }
                    break;
                }
            }
            Atom *const *elems = NULL;
            CettaExprLen len = 0u;
            if (!petta_semantics_sequence_view(node, &elems, &len)) {
                elems = node->expr.elems;
                len = node->expr.len;
            }
            if (len == 0u) {
                state = petta_th_mix_u8(state, 0x09u);
            } else {
                state = petta_th_mix_u8(state, 0x0Au);
                state = petta_th_mix_u64(state, (uint64_t)len);
                if (depth != 1) {
                    int64_t next_depth = depth < 0 ? -1 : depth - 1;
                    for (CettaExprLen i = len; i > 0u; i--)
                        PETTA_TH_PUSH(elems[i - 1u], next_depth);
                }
            }
            break;
        }
        }
    }

th_done:
#undef PETTA_TH_PUSH
    if (stack != inline_stack)
        free(stack);
    if (oom)
        return NULL;
    if (nonground)
        return atom_var_with_id(arena, "_", fresh_var_id());

    uint64_t digest = petta_th_finalize(state);
    if (!has_range)
        return atom_int(arena, (int64_t)(digest & UINT64_C(0xFFFFFFFF)));
    return atom_int(arena, (int64_t)(digest % range));
}

/* A Prolog compound Name(A) or Name(A, B, C): SWI's terms are compounds
 * in a carrier, never lists. */
static Atom *petta_sort_compound(Arena *arena, const char *name, Atom *a,
                                 Atom *b, Atom *c) {
    Atom *items[4] = {atom_symbol(arena, name), a, b, c};
    CettaExprLen len = c ? 4u : b ? 3u : 2u;
    Atom *body = atom_expr(arena, items, len);
    return body ? atom_petta_prolog_compound(arena, body) : NULL;
}

/* error(Formal, context(system:sort/4, _)); an unbound culprit of a type
 * error is SWI's instantiation_error. */
static Atom *petta_sort_error(Arena *arena, Atom *formal) {
    Atom *indicator = petta_sort_compound(
        arena, "/", atom_symbol(arena, "sort"), atom_int(arena, 4), NULL);
    Atom *qualified = petta_sort_compound(
        arena, ":", atom_symbol(arena, "system"), indicator, NULL);
    Atom *context = petta_sort_compound(
        arena, "context", qualified, petta_error_unbound_context(arena), NULL);
    return formal && context ? atom_error(arena, formal, context) : NULL;
}

static Atom *petta_sort_type_error(Arena *arena, const char *type,
                                   Atom *culprit) {
    if (culprit->kind == ATOM_VAR)
        return petta_sort_error(arena,
                                atom_symbol(arena, "instantiation_error"));
    return petta_sort_error(arena, petta_sort_compound(
        arena, "type_error", atom_symbol(arena, type), culprit, NULL));
}

/* One step of a sort key: argument `index` of a compound, or an atom,
 * which names a dict key (PeTTa has no dicts). */
typedef struct {
    bool atom;
    int64_t index;
} PeTTaSortKeyStep;

typedef enum {
    PETTA_SORT_KEY_OK,
    PETTA_SORT_KEY_FAILS,
    PETTA_SORT_KEY_RAISES,
} PeTTaSortKeyStatus;

/* SWI's get_key_arg_ex: a positive integer that fits a tagged integer or
 * an atom is a step; zero is one only at the top (the whole element); a
 * non-positive integer is domain_error(not_less_than_one, K); a positive
 * integer too large to tag fails; anything else is no step (-1). */
static int petta_sort_key_step(Arena *arena, Atom *key, bool zero_ok,
                               PeTTaSortKeyStep *step, Atom **raised) {
    if (key->kind == ATOM_SYMBOL ||
        (key->kind == ATOM_GROUNDED && key->ground.gkind == GV_BOOL) ||
        (key->kind == ATOM_EXPR && key->expr.len == 0u)) {
        step->atom = true;
        return PETTA_SORT_KEY_OK;
    }
    if (key->kind != ATOM_GROUNDED ||
        (key->ground.gkind != GV_INT && key->ground.gkind != GV_BIGINT))
        return -1;
    bool positive = false;
    bool tagged = key->ground.gkind == GV_INT &&
        key->ground.ival <= (INT64_C(1) << 56) - 1;
    if (key->ground.gkind == GV_INT) {
        positive = key->ground.ival > 0;
        if (key->ground.ival == 0 && zero_ok) {
            step->atom = false;
            step->index = 0;
            return PETTA_SORT_KEY_OK;
        }
    } else {
        const char *text = atom_bigint_cstr(key);
        positive = text && text[0] != '-';
    }
    if (positive && tagged) {
        step->atom = false;
        step->index = key->ground.ival;
        return PETTA_SORT_KEY_OK;
    }
    if (positive)
        return PETTA_SORT_KEY_FAILS;
    *raised = petta_sort_error(arena, petta_sort_compound(
        arena, "domain_error", atom_symbol(arena, "not_less_than_one"), key,
        NULL));
    return PETTA_SORT_KEY_RAISES;
}

/* The arguments of `term` as SWI sees it: a nonempty expression is the
 * list cell '[|]'(Head, Rest), an open cell its head and tail, a Prolog
 * compound its own arguments.  False for a term that is no compound. */
static bool petta_sort_compound_arg(Arena *arena, Atom *term, int64_t index,
                                    Atom **arg, int64_t *arity) {
    Atom *body = NULL;
    if (atom_petta_prolog_compound_body(term, &body)) {
        *arity = (int64_t)body->expr.len - 1;
        *arg = index >= 1 && index <= *arity ? body->expr.elems[index] : NULL;
        return true;
    }
    if (petta_semantics_is_open_cons_value(term)) {
        *arity = 2;
        *arg = index == 1 ? term->expr.elems[1]
             : index == 2 ? term->expr.elems[2] : NULL;
        return true;
    }
    if (term->kind == ATOM_EXPR && term->expr.len > 0u &&
        !petta_semantics_is_nonlist_carrier(term)) {
        bool list = atom_is_list(term);
        Atom *const *elems = list ? atom_list_elems(term) : term->expr.elems;
        CettaExprLen length = list ? atom_list_len(term) : term->expr.len;
        *arity = 2;
        if (index == 1)
            *arg = elems[0];
        else if (index == 2)
            *arg = list ? atom_list(arena, (Atom **)elems + 1, length - 1u)
                        : atom_expr_suffix(arena, term, 1u);
        else
            *arg = NULL;
        return true;
    }
    return false;
}

typedef struct {
    Atom *item;
    Atom *key;
    size_t position;
    bool descending;
} PeTTaSortEntry;

static int petta_sort_entry_compare(const void *left, const void *right) {
    const PeTTaSortEntry *a = left, *b = right;
    int ordering = 0;
    (void)petta_semantics_term_compare(a->key, b->key, &ordering);
    if (a->descending)
        ordering = -ordering;
    if (ordering != 0)
        return ordering;
    return (a->position > b->position) - (a->position < b->position);
}

Atom *petta_semantics_sort_keyed(Arena *arena, Atom *key, Atom *order,
                                 Atom *list, Atom **raised) {
    *raised = NULL;
    if (!arena || !key || !order || !list)
        return NULL;
    /* The key: one step, or a list of steps. */
    PeTTaSortKeyStep single;
    PeTTaSortKeyStep *steps = NULL;
    size_t step_count = 0u;
    if (key->kind == ATOM_VAR) {
        *raised = petta_sort_error(arena,
                                   atom_symbol(arena, "instantiation_error"));
        return NULL;
    }
    int status = petta_sort_key_step(arena, key, true, &single, raised);
    if (status == PETTA_SORT_KEY_FAILS || status == PETTA_SORT_KEY_RAISES)
        return NULL;
    if (status == PETTA_SORT_KEY_OK) {
        if (single.atom || single.index > 0) {
            steps = &single;
            step_count = 1u;
        }
    } else if (key->kind == ATOM_EXPR &&
               !petta_semantics_is_nonlist_carrier(key) &&
               !petta_semantics_is_open_cons_value(key)) {
        bool keys_list = atom_is_list(key);
        Atom *const *keys = keys_list ? atom_list_elems(key)
                                      : key->expr.elems;
        step_count = keys_list ? atom_list_len(key) : key->expr.len;
        steps = arena_alloc(arena, sizeof(*steps) * step_count);
        if (!steps)
            return NULL;
        for (size_t k = 0u; k < step_count; k++) {
            int each = petta_sort_key_step(arena, keys[k], false, &steps[k],
                                           raised);
            if (each != PETTA_SORT_KEY_OK)
                return NULL;
        }
    } else {
        *raised = petta_sort_type_error(arena, "sort_key", key);
        return NULL;
    }
    /* The order. */
    bool atom_order = order->kind == ATOM_SYMBOL ||
        (order->kind == ATOM_GROUNDED && order->ground.gkind == GV_BOOL) ||
        (order->kind == ATOM_EXPR && order->expr.len == 0u);
    if (!atom_order) {
        *raised = petta_sort_type_error(arena, "atom", order);
        return NULL;
    }
    static const struct {
        const char *name;
        bool descending;
        bool remove_dups;
    } orders[] = {
        {"<", false, true}, {"@<", false, true},
        {"=<", false, false}, {"@=<", false, false},
        {">", true, true}, {"@>", true, true},
        {">=", true, false}, {"@>=", true, false},
    };
    const char *order_name = order->kind == ATOM_SYMBOL
        ? symbol_bytes(g_symbols, atom_symbol_current_id(order)) : NULL;
    int chosen = -1;
    for (size_t k = 0u; order_name && k < sizeof(orders) / sizeof(orders[0]);
         k++)
        if (strcmp(order_name, orders[k].name) == 0)
            chosen = (int)k;
    if (chosen < 0) {
        *raised = petta_sort_error(arena, petta_sort_compound(
            arena, "domain_error", atom_symbol(arena, "order"), order, NULL));
        return NULL;
    }
    /* The list: proper, or an error naming it. */
    Atom *tail = list;
    while (petta_semantics_is_open_cons_value(tail))
        tail = tail->expr.elems[2];
    if (tail->kind == ATOM_VAR) {
        *raised = petta_sort_error(arena,
                                   atom_symbol(arena, "instantiation_error"));
        return NULL;
    }
    Atom *closed = petta_semantics_is_open_cons_value(list)
        ? petta_semantics_closed_list(arena, list)
        : (list->kind == ATOM_EXPR &&
           !petta_semantics_is_nonlist_carrier(list) ? list : NULL);
    if (!closed) {
        *raised = petta_sort_type_error(arena, "list", list);
        return NULL;
    }
    bool list_form = atom_is_list(closed);
    Atom *const *elems = list_form ? atom_list_elems(closed)
                                   : closed->expr.elems;
    size_t length = list_form ? atom_list_len(closed) : closed->expr.len;
    if (length == 0u)
        return closed;
    /* Every element's key, in order, before any comparison. */
    PeTTaSortEntry *entries = arena_alloc(arena, sizeof(*entries) * length);
    if (!entries)
        return NULL;
    for (size_t at = 0u; at < length; at++) {
        Atom *term = elems[at];
        for (size_t k = 0u; k < step_count; k++) {
            Atom *arg = NULL;
            int64_t arity = 0;
            bool compound = term->kind != ATOM_VAR &&
                petta_sort_compound_arg(arena, term, steps[k].index, &arg,
                                        &arity);
            if (!compound) {
                *raised = petta_sort_type_error(arena, "compound", term);
                return NULL;
            }
            if (steps[k].atom) {
                *raised = petta_sort_type_error(arena, "dict", term);
                return NULL;
            }
            if (!arg) {
                *raised = petta_sort_error(arena, petta_sort_compound(
                    arena, "existence_error", atom_symbol(arena, "argument"),
                    atom_int(arena, steps[k].index), term));
                return NULL;
            }
            term = arg;
        }
        entries[at] = (PeTTaSortEntry){
            .item = elems[at], .key = term, .position = at,
            .descending = orders[chosen].descending,
        };
    }
    qsort(entries, length, sizeof(*entries), petta_sort_entry_compare);
    Atom **items = arena_alloc(arena, sizeof(*items) * length);
    if (!items)
        return NULL;
    size_t kept = 0u;
    for (size_t at = 0u; at < length; at++) {
        if (orders[chosen].remove_dups && kept > 0u) {
            int ordering = 0;
            if (petta_semantics_term_compare(entries[at - 1u].key,
                                             entries[at].key, &ordering) &&
                ordering == 0)
                continue;
        }
        items[kept++] = entries[at].item;
    }
    return list_form ? atom_list(arena, items, kept)
                     : atom_expr(arena, items, (CettaExprLen)kept);
}

Atom *petta_semantics_materialize_closed_logical_list(
    Arena *arena, Atom *list) {
    if (!arena || !list)
        return NULL;
    if (!petta_semantics_is_open_cons_value(list))
        return list->kind == ATOM_EXPR &&
               !petta_semantics_is_nonlist_carrier(list) ? list : NULL;
    PeTTaListItems items = {0};
    Atom *end = petta_logical_list_collect(list, &items);
    Atom *closed = end && end->kind == ATOM_EXPR
        ? petta_logical_list_close(arena, &items, end)
        : NULL;
    free(items.items);
    return closed;
}

/* The depth to which the index's reading of a pattern looks for cells; a
 * part below it that may still hold one is read as a wildcard. */
enum { PETTA_MATCH_INDEX_DEPTH = 256u };

/* The index's reading of PART, a part of a match pattern at DEPTH
 * (match_index_selector).  A part that holds no cell is
 * itself.  A closed chain of cells is the flat list it spells, read in turn,
 * since its elements may be chains too.  A chain whose tail is not a complete
 * list may spell lists of any length, so it is read as a fresh wildcard of
 * its own, as is a part past the depth bound; either clears *EXACT.  The
 * pattern's other parts select atoms as they would in a flat key.  NULL only
 * when allocation fails. */
static Atom *petta_match_index_part(Arena *arena, Atom *part,
                                    uint32_t depth, bool *exact) {
    if (part->kind != ATOM_EXPR ||
        !atom_structural_may_have_list_carrier(part))
        return part;
    if (depth >= PETTA_MATCH_INDEX_DEPTH)
        goto wildcard;
    if (petta_semantics_is_open_cons_value(part)) {
        Atom *flat = petta_semantics_materialize_closed_logical_list(arena,
                                                                     part);
        if (!flat)
            goto wildcard;
        part = flat;
        if (!atom_structural_may_have_list_carrier(part))
            return part;
    }
    Atom **rebuilt = NULL;
    for (CettaExprIndex index = 0u; index < part->expr.len; index++) {
        Atom *child = part->expr.elems[index];
        Atom *read = petta_match_index_part(arena, child, depth + 1u, exact);
        if (!read)
            return NULL;
        if (!rebuilt && read != child) {
            rebuilt = arena_alloc(arena, sizeof(*rebuilt) * part->expr.len);
            if (!rebuilt)
                return NULL;
            memcpy(rebuilt, part->expr.elems, sizeof(*rebuilt) * index);
        }
        if (rebuilt)
            rebuilt[index] = read;
    }
    return rebuilt ? atom_expr(arena, rebuilt, part->expr.len) : part;
wildcard:
    /* The wildcard is the index's alone: the atoms it offers are unified
     * with the original pattern, whose cells keep their bindings
     * (MatchIndexProjection). */
    *exact = false;
    return atom_var_with_literal(arena, "__match_index", fresh_var_id());
}

Atom *match_index_selector(
    Arena *arena, Atom *pattern, bool *exact) {
    if (exact)
        *exact = false;
    if (!arena || !pattern)
        return NULL;
    bool same = true;
    Atom *query = petta_match_index_part(arena, pattern, 0u, &same);
    if (exact)
        *exact = query && same;
    return query;
}

Atom *petta_semantics_materialize_logical_list(
    Arena *arena, Atom *list) {
    if (!arena || !list)
        return NULL;
    if (!petta_semantics_is_open_cons_value(list))
        return list->kind == ATOM_EXPR &&
               !petta_semantics_is_nonlist_carrier(list) ? list : NULL;

    PeTTaListItems items = {0};
    Atom *end = petta_logical_list_collect(list, &items);
    Atom *result = NULL;
    if (end && end->kind == ATOM_EXPR &&
        !petta_semantics_is_nonlist_carrier(end)) {
        result = petta_logical_list_close(arena, &items, end);
    } else if (end) {
        /* An open end, or an improper one such as a Prolog compound, stays a
         * chain of cells: a value, never the spelling `(cons h t)`, which is
         * data (SWI-PeTTa's [H|T] against its [cons, H, T]). */
        result = end;
        for (size_t index = items.length; result && index > 0u; index--)
            result = petta_semantics_open_cons_value(
                arena, items.items[index - 1u], result);
    }
    free(items.items);
    return result;
}

/* A chain of cells whose end is no complete list stays a chain, but its
 * items and its end may hold closed chains: [[a|[b]]|T] is [[a,b]|T].  The
 * chain is walked along its cells, not recursed into, so its length does
 * not bound the walk; each item and the end are flattened, and the cells
 * from the first changed one back to the front are rebuilt. */
static Atom *petta_flatten_open_chain_parts(Arena *arena, Atom *chain) {
    PeTTaListItems cells = {0};
    Atom *end = chain;
    while (petta_semantics_is_open_cons_value(end)) {
        if (!petta_list_items_append(&cells, &end, 1u)) {
            free(cells.items);
            return chain;
        }
        end = end->expr.elems[2];
    }
    Atom *rest = petta_semantics_flatten_closed_open_cons(arena, end);
    for (size_t index = cells.length; rest && index > 0u; index--) {
        Atom *cell = cells.items[index - 1u];
        Atom *head = petta_semantics_flatten_closed_open_cons(
            arena, cell->expr.elems[1]);
        rest = head == cell->expr.elems[1] && rest == cell->expr.elems[2]
            ? cell
            : head ? atom_expr3(arena, cell->expr.elems[0], head, rest) : NULL;
    }
    free(cells.items);
    return rest ? rest : chain;
}

Atom *petta_semantics_flatten_closed_open_cons(Arena *arena, Atom *atom) {
    if (!arena || !atom || atom->kind != ATOM_EXPR)
        return atom;
    /* An open cons needs an internal tag. Constructor-derived absence proves
     * this entire subtree unchanged; unknown metadata keeps the exact walk. */
    if (!atom_structural_may_have_internal_tag(atom))
        return atom;
    if (petta_semantics_is_open_cons_value(atom)) {
        Atom *flat =
            petta_semantics_materialize_closed_logical_list(
                arena, atom);
        if (!flat)
            return petta_flatten_open_chain_parts(arena, atom);
        atom = flat;
    }
    Atom **rebuilt = NULL;
    for (CettaExprIndex index = 0u; index < atom->expr.len; index++) {
        Atom *child = petta_semantics_flatten_closed_open_cons(
            arena, atom->expr.elems[index]);
        if (!rebuilt && child != atom->expr.elems[index]) {
            rebuilt = arena_alloc(
                arena, sizeof(Atom *) * atom->expr.len);
            if (!rebuilt)
                return atom;
            for (CettaExprIndex prior = 0u; prior < index; prior++)
                rebuilt[prior] = atom->expr.elems[prior];
        }
        if (rebuilt)
            rebuilt[index] = child;
    }
    return rebuilt
        ? atom_expr(arena, rebuilt, atom->expr.len) : atom;
}

/* Whether an open-cons carrier has been built in this process.  Until one
 * has, no value holds one, so structural matching agrees with list
 * unification on every value (ListCells.subst_eq_iff_unifies).  Carriers
 * built by other threads reach this one's values only through a
 * synchronization that also publishes the flag. */
atomic_bool g_petta_open_cons_built;

Atom *petta_semantics_open_cons_value(
    Arena *arena, Atom *head, Atom *tail) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!arena || !head || !tail || !ids->table)
        return NULL;

    /* The carrier tag is immutable structural data.  Sharing one tag within
     * an arena epoch avoids allocating an identical Atom for every logical
     * list cell.  Arena identity plus reset epoch is the lifetime proof: a
     * reset or a different arena forces a fresh tag before reuse. */
    if (g_petta_symbol_ids.open_cons_tag_arena_id != arena->identity ||
        g_petta_symbol_ids.open_cons_tag_arena_reset_epoch !=
            arena->reset_epoch ||
        !g_petta_symbol_ids.open_cons_tag) {
        g_petta_symbol_ids.open_cons_tag =
            atom_internal_tag(
                arena, CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
        if (!g_petta_symbol_ids.open_cons_tag)
            return NULL;
        g_petta_symbol_ids.open_cons_tag_arena_id = arena->identity;
        g_petta_symbol_ids.open_cons_tag_arena_reset_epoch =
            arena->reset_epoch;
    }
    if (!atomic_load_explicit(&g_petta_open_cons_built,
                              memory_order_relaxed))
        atomic_store_explicit(&g_petta_open_cons_built, true,
                              memory_order_relaxed);
    return atom_expr3(
        arena, g_petta_symbol_ids.open_cons_tag,
        head, tail);
}

/* A list has one representation once it is complete: the flat expression.
 * A cell stands only for a list whose tail is not yet a complete flat list:
 * an unbound tail, another cell, a list value or pattern, or a carrier that
 * is no list.  A complete list kept as cells would be converted back to its
 * flat expression by every reader that consumes values. */
bool petta_semantics_cons_tail_is_flat_list(const Atom *tail) {
    return tail && tail->kind == ATOM_EXPR &&
           (tail->expr.len == 0u ||
            tail->expr.elems[0]->kind != ATOM_GROUNDED ||
            tail->expr.elems[0]->ground.gkind != GV_INTERNAL_TAG) &&
           !petta_semantics_is_open_cons_value(tail) &&
           !petta_semantics_is_nonlist_carrier(tail);
}

Atom *petta_semantics_cons_value(Arena *arena, Atom *head, Atom *tail) {
    if (!arena || !head || !tail)
        return NULL;
    /* The prepend claims the free slot below the tail's elements when there
     * is one (PrefixBuffer.claimable_iff_free_below), so a list built by
     * repeated cons costs its length, as a chain of cells would. */
    return petta_semantics_cons_tail_is_flat_list(tail)
        ? atom_expr_prepend(arena, head, tail)
        : petta_semantics_open_cons_value(arena, head, tail);
}

Atom *petta_semantics_cons_onto_list(Arena *arena, Atom *head, Atom *tail) {
    if (!arena || !head || !tail)
        return NULL;
    PeTTaListItems items = {0};
    Atom *list = tail;
    while (petta_semantics_is_open_cons_value(list) &&
           petta_list_items_append(&items, &list->expr.elems[1], 1u))
        list = list->expr.elems[2];
    if (petta_semantics_cons_tail_is_flat_list(list)) {
        for (size_t index = items.length; list && index > 0u; index--)
            list = atom_expr_prepend(arena, items.items[index - 1u], list);
    } else {
        list = tail;
    }
    free(items.items);
    return petta_semantics_cons_value(arena, head, list);
}

/*
 * CeTTa's term-language natives (the langdef module: LanguageDef terms,
 * grammars and their parse forests, codepoint sequences, deterministic
 * equations) write a sequence (cons Head Tail) ... nil with one
 * constructor.  PeTTa has two values that print so: the cell its cons
 * builds and the data (cons Head Tail).  Into such a native a cell goes as
 * the term (cons Head Tail), or as its flat expression once the list it
 * stands for is complete; back out, a term (cons Head Tail) comes as the
 * value PeTTa's cons builds from its parts.  So a PeTTa program builds and
 * takes apart the natives' sequences with cons, as it does its own lists.
 *
 * Both walks keep their own stack and remember each node they finish, so
 * neither the depth of a term nor the sharing in it bounds them, and they
 * rebuild only the nodes on a path to a change.
 */
struct PeTTaTermBoundarySlot {
    const Atom *key;
    Atom *value;
};

typedef struct {
    Atom *source;
    /* The finished children, allocated when the first one changes. */
    Atom **children;
    CettaExprIndex next;
} PeTTaTermBoundaryFrame;

typedef enum {
    PETTA_TERM_BOUNDARY_EXPORT,
    PETTA_TERM_BOUNDARY_IMPORT,
} PeTTaTermBoundaryDirection;

static size_t petta_term_boundary_hash(const Atom *key) {
    uint64_t bits = (uint64_t)(uintptr_t)key;
    bits ^= bits >> 33;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    bits ^= bits >> 33;
    return (size_t)bits;
}

static Atom *petta_term_boundary_memo_get(
    const PeTTaTermBoundaryMemo *memo, const Atom *key) {
    if (memo->cap == 0u)
        return NULL;
    size_t mask = memo->cap - 1u;
    for (size_t index = petta_term_boundary_hash(key) & mask;;
         index = (index + 1u) & mask) {
        if (!memo->slots[index].key)
            return NULL;
        if (memo->slots[index].key == key)
            return memo->slots[index].value;
    }
}

static bool petta_term_boundary_memo_put(
    PeTTaTermBoundaryMemo *memo, const Atom *key, Atom *value) {
    if ((memo->used + 1u) * 2u > memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2u : 64u;
        PeTTaTermBoundarySlot *slots = calloc(cap, sizeof(*slots));
        if (!slots)
            return false;
        for (size_t old = 0u; old < memo->cap; old++) {
            if (!memo->slots[old].key)
                continue;
            size_t index =
                petta_term_boundary_hash(memo->slots[old].key) & (cap - 1u);
            while (slots[index].key)
                index = (index + 1u) & (cap - 1u);
            slots[index] = memo->slots[old];
        }
        free(memo->slots);
        memo->slots = slots;
        memo->cap = cap;
    }
    size_t mask = memo->cap - 1u;
    size_t index = petta_term_boundary_hash(key) & mask;
    while (memo->slots[index].key)
        index = (index + 1u) & mask;
    memo->slots[index] = (PeTTaTermBoundarySlot){.key = key, .value = value};
    memo->used++;
    return true;
}

/* Whether the walk may leave a subterm as it is without looking inside:
 * a leaf, or, going out, a term holding no cell. */
static bool petta_term_boundary_keeps(
    PeTTaTermBoundaryDirection direction, const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return true;
    return direction == PETTA_TERM_BOUNDARY_EXPORT &&
           !atom_structural_may_have_list_carrier(atom);
}

/* A tail with which a cell's list is complete: an expression that is
 * neither a cell nor a carrier that is no list.  Judged on the tail as it
 * was, before the walk spelled the cells in it. */
static bool petta_term_boundary_tail_completes(const Atom *tail) {
    return tail && tail->kind == ATOM_EXPR &&
           (tail->expr.len == 0u ||
            tail->expr.elems[0]->kind != ATOM_GROUNDED ||
            tail->expr.elems[0]->ground.gkind != GV_INTERNAL_TAG) &&
           !petta_semantics_is_nonlist_carrier(tail);
}

static Atom *petta_term_boundary_finish(
    Arena *arena, PeTTaTermBoundaryDirection direction, Atom *source,
    Atom **children, Atom *cons) {
    Atom *const *elems = children ? children : source->expr.elems;
    if (direction == PETTA_TERM_BOUNDARY_EXPORT) {
        if (petta_semantics_is_open_cons_value(source))
            return petta_term_boundary_tail_completes(source->expr.elems[2])
                ? atom_expr_prepend(arena, elems[1], elems[2])
                : atom_expr3(arena, cons, elems[1], elems[2]);
    } else if (source->expr.len == 3u &&
               elems[0]->kind == ATOM_SYMBOL &&
               atom_symbol_current_id(elems[0]) == atom_symbol_current_id(cons)) {
        return petta_semantics_cons_value(arena, elems[1], elems[2]);
    }
    return children ? atom_expr(arena, children, source->expr.len) : source;
}

static bool petta_term_boundary_deliver(
    Arena *arena, PeTTaTermBoundaryFrame *frame, Atom *value) {
    Atom *original = frame->source->expr.elems[frame->next];
    if (value != original && !frame->children) {
        frame->children = arena_alloc(
            arena, sizeof(Atom *) * (size_t)frame->source->expr.len);
        if (!frame->children)
            return false;
        memcpy(frame->children, frame->source->expr.elems,
               sizeof(Atom *) * (size_t)frame->next);
    }
    if (frame->children)
        frame->children[frame->next] = value;
    frame->next++;
    return true;
}

static Atom *petta_term_boundary_walk(
    Arena *arena, Atom *root, PeTTaTermBoundaryDirection direction) {
    if (!arena || !root)
        return NULL;
    if (petta_term_boundary_keeps(direction, root))
        return root;
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!ids->table || ids->cons == SYMBOL_ID_NONE)
        return root;
    Atom *cons = atom_symbol_id(arena, ids->cons);
    if (!cons)
        return NULL;

    PeTTaTermBoundaryMemo memo = {0};
    PeTTaTermBoundaryFrame *stack = NULL;
    size_t depth = 0u;
    size_t cap = 0u;
    Atom *result = NULL;
    Atom *pending = root;
    for (;;) {
        if (pending) {
            if (depth == cap) {
                size_t grown = cap ? cap * 2u : 64u;
                PeTTaTermBoundaryFrame *frames =
                    realloc(stack, grown * sizeof(*frames));
                if (!frames)
                    goto fail;
                stack = frames;
                cap = grown;
            }
            stack[depth++] = (PeTTaTermBoundaryFrame){.source = pending};
            pending = NULL;
        }
        PeTTaTermBoundaryFrame *frame = &stack[depth - 1u];
        if (frame->next < frame->source->expr.len) {
            Atom *child = frame->source->expr.elems[frame->next];
            Atom *done = petta_term_boundary_keeps(direction, child)
                ? child : petta_term_boundary_memo_get(&memo, child);
            if (!done) {
                pending = child;
                continue;
            }
            if (!petta_term_boundary_deliver(arena, frame, done))
                goto fail;
            continue;
        }
        Atom *finished = petta_term_boundary_finish(
            arena, direction, frame->source, frame->children, cons);
        if (!finished ||
            !petta_term_boundary_memo_put(&memo, frame->source, finished))
            goto fail;
        if (--depth == 0u) {
            result = finished;
            break;
        }
        if (!petta_term_boundary_deliver(arena, &stack[depth - 1u], finished))
            goto fail;
    }
    free(stack);
    free(memo.slots);
    return result;
fail:
    free(stack);
    free(memo.slots);
    return NULL;
}

Atom *petta_semantics_term_export(Arena *arena, Atom *atom) {
    return petta_term_boundary_walk(arena, atom, PETTA_TERM_BOUNDARY_EXPORT);
}

Atom *petta_semantics_term_import(Arena *arena, Atom *atom) {
    return petta_term_boundary_walk(arena, atom, PETTA_TERM_BOUNDARY_IMPORT);
}

/*
 * A list value or a list pattern with a rest meets a cons as a chain of
 * cells, converted once so that each later tail is a cell of the same
 * spine.  (A plain expression needs no chain: its rest is a suffix view of
 * its storage.)
 */
Atom *petta_semantics_flat_list_spine(
    Arena *arena, Atom *flat_list) {
    if (!arena || !flat_list ||
        flat_list->kind != ATOM_EXPR) {
        return NULL;
    }
    /* A list value's cells end in the empty list and a list pattern's in
     * its rest, so every tail keeps the list's kind; an expression's end
     * in (). */
    CettaExprIndex first = 0u;
    CettaExprIndex end = flat_list->expr.len;
    Atom *tail;
    if (atom_is_list(flat_list)) {
        first = 1u;
        tail = atom_list(arena, NULL, 0u);
    } else if (atom_is_list_rest(flat_list)) {
        first = 1u;
        end = flat_list->expr.len - 1u;
        tail = flat_list->expr.elems[end];
    } else {
        tail = atom_unit(arena);
    }
    if (end == first)
        return flat_list;
    if (!tail)
        return NULL;
    for (CettaExprIndex index = end; index > first; index--) {
        tail = petta_semantics_open_cons_value(
            arena, flat_list->expr.elems[index - 1u], tail);
        if (!tail)
            return NULL;
    }
    return tail;
}

bool petta_semantics_construct_value_allocation_bound(
    CettaExprLen length, size_t *bytes_out) {
    if (!atom_expr_allocation_bound(length, bytes_out))
        return false;
    /* A Cons is one three-place cell, and the first in an arena epoch also
     * allocates its internal carrier tag.  Charging the tag on every
     * three-child construction is conservative independently of the tag
     * cache and of the actual head symbol. */
    if (length == 3u) {
        size_t tag_bytes = (sizeof(Atom) + 7u) & ~(size_t)7u;
        if (*bytes_out > SIZE_MAX - tag_bytes)
            return false;
        *bytes_out += tag_bytes;
    }
    return true;
}

Atom *petta_semantics_construct_value(
    Arena *arena, Atom **elements, CettaExprLen length) {
    if (!arena || (length > 0u && !elements))
        return NULL;
    if (length == 3u && elements[0] &&
        elements[0]->kind == ATOM_SYMBOL &&
        petta_semantics_form(atom_symbol_current_id(elements[0])) == PETTA_FORM_CONS) {
        /* A Cons is a cell sharing its tail, in constant time: a list built
         * by repeated Cons shares every suffix, so copying it anywhere
         * copies only its new cells.  Every reader takes a closed chain of
         * cells as the flat list it spells. */
        return petta_semantics_open_cons_value(
            arena, elements[1], elements[2]);
    }
    return atom_expr(arena, elements, length);
}

bool petta_semantics_construct_value_is_expression(
    const Atom *head, CettaExprLen length) {
    return !(length == 3u && head && head->kind == ATOM_SYMBOL &&
             petta_semantics_form(atom_symbol_current_id(head)) == PETTA_FORM_CONS);
}

bool petta_semantics_is_opaque_runtime_value(const Atom *value) {
    if (!value || value->kind != ATOM_EXPR || value->expr.len == 0u)
        return false;
    Atom *body = NULL;
    return petta_semantics_lambda_body(value, &body) ||
           petta_semantics_nullary_lambda_body(value, &body) ||
           petta_semantics_partial_view(value, NULL, NULL);
}

static bool petta_materialize_opaque_value(const Atom *value) {
    if (!value || value->kind != ATOM_EXPR || value->expr.len == 0u)
        return false;
    return petta_semantics_is_opaque_runtime_value(value) ||
           atom_is_symbol_id(value->expr.elems[0], g_builtin_syms.quote);
}

typedef struct {
    AtomDeepCopySession *opaque;
    PeTTaTermBoundaryMemo spines;
    /* The source outlives the image, as a call's arguments outlive the call.
     * A part without list cells is then its own image, so preparing an
     * argument costs its cells, not everything its elements contain. */
    bool source_outlives_image;
} PeTTaMaterializeContext;

/* Prepare each improper spine once. Rebuilding every suffix before the
 * graph copier visits it would allocate quadratically. Unchanged cells
 * stay their own view; list-pattern prefixes get shared cell views. */
Atom *petta_semantics_materialize_spine_view(Arena *arena, Atom *source,
                                            PeTTaTermBoundaryMemo *memo) {
    Atom *known = petta_term_boundary_memo_get(memo, source);
    if (known)
        return known;
    PeTTaListItems spine = {0};
    Atom *tail = source;
    bool prepared = false;
    while (petta_semantics_is_open_cons_value(tail) || atom_is_list_rest(tail)) {
        known = petta_term_boundary_memo_get(memo, tail);
        if (known) {
            tail = known;
            prepared = true;
            break;
        }
        if (!petta_list_items_append(&spine, &tail, 1u))
            goto failed;
        tail = tail->expr.elems[petta_semantics_is_open_cons_value(tail)
            ? 2u : tail->expr.len - 1u];
    }
    if (!tail)
        goto failed;
    if (!prepared && tail->kind == ATOM_EXPR &&
        !petta_semantics_is_nonlist_carrier(tail)) {
        free(spine.items);
        return petta_semantics_materialize_logical_list(arena, source);
    }
    for (size_t index = spine.length; index > 0u; index--) {
        Atom *node = spine.items[index - 1u];
        CettaExprLen end = petta_semantics_is_open_cons_value(node)
            ? 2u : node->expr.len - 1u;
        for (CettaExprLen child = end; child > 1u; child--) {
            tail = petta_semantics_is_open_cons_value(node) &&
                   tail == node->expr.elems[2]
                ? node : petta_semantics_open_cons_value(
                    arena, node->expr.elems[child - 1u], tail);
            if (!tail || (!petta_term_boundary_memo_get(memo, tail) &&
                          !petta_term_boundary_memo_put(memo, tail, tail)))
                goto failed;
        }
        known = petta_term_boundary_memo_get(memo, node);
        if (known ? known != tail
                  : !petta_term_boundary_memo_put(memo, node, tail))
            goto failed;
    }
    free(spine.items);
    return tail;
failed:
    free(spine.items);
    return NULL;
}

static bool petta_materialize_node_view(Arena *arena, Atom *source,
        Atom **view, bool *complete, void *context) {
    PeTTaMaterializeContext *materialize = context;
    *complete = false;
    if (materialize->source_outlives_image &&
        !atom_structural_may_have_list_carrier(source)) {
        *view = source;
        *complete = true;
        return true;
    }
    *view = petta_semantics_is_open_cons_value(source)
        ? petta_semantics_materialize_spine_view(arena, source, &materialize->spines) : source;
    if (!*view)
        return false;
    if (petta_materialize_opaque_value(*view)) {
        if (materialize->source_outlives_image) {
            *complete = true;
            return true;
        }
        /* Quoted syntax and closures have a different observation policy.
         * Copy their entire graph without normalizing the enclosed carriers. */
        AtomDeepCopySession **opaque = &materialize->opaque;
        if (!*opaque)
            *opaque = atom_deep_copy_session_new(arena);
        *view = *opaque ? atom_deep_copy_session_copy(*opaque, *view) : NULL;
        *complete = true;
    }
    return *view != NULL;
}

static Atom *petta_materialize_value_as(Arena *arena, Atom *value,
                                       bool source_outlives_image) {
    if (value->kind != ATOM_EXPR || petta_materialize_opaque_value(value))
        return source_outlives_image ? value : atom_deep_copy(arena, value);
    ArenaMark mark = arena_mark(arena);
    size_t spare_before = arena->spare_bytes;
    /* Opaque syntax shares a copy context of its own: a previously normalized
     * image must never replace the same source inside a quote or closure. */
    PeTTaMaterializeContext materialize = {
        .source_outlives_image = source_outlives_image,
    };
    Atom *out = atom_deep_copy_observed(arena, value,
        petta_materialize_node_view, &materialize);
    atom_deep_copy_session_free(materialize.opaque);
    free(materialize.spines.slots);
    if (!out) {
        arena_reset(arena, mark);
        arena_release_spare(arena, spare_before);
    }
    return out;
}

Atom *petta_semantics_materialize_value(Arena *arena, Atom *value) {
    return arena && value ? petta_materialize_value_as(arena, value, false) : NULL;
}

/* An argument without list cells is passed as it stands, so the call already
 * relies on its arguments' own storage; the parts of the others do too. */
Atom *const *petta_semantics_materialize_arguments(
        Arena *arena, Atom *const *arguments, CettaExprLen arity) {
    if (!arena || (!arguments && arity > 0u))
        return NULL;
    if (arity == 0u) {
        static Atom *const empty[] = {NULL};
        return arguments ? arguments : empty;
    }
    Atom **observed = NULL;
    for (CettaExprLen index = 0u; index < arity; ++index) {
        if (!petta_semantics_value_contains_observable_open_cons(arguments[index]))
            continue;
        if (!observed) {
            if (arity > SIZE_MAX / sizeof(*observed))
                return NULL;
            observed = arena_alloc(arena, (size_t)arity * sizeof(*observed));
            memcpy(observed, arguments, (size_t)arity * sizeof(*observed));
        }
        observed[index] = petta_materialize_value_as(arena, arguments[index], true);
        if (!observed[index])
            return NULL;
    }
    return observed ? observed : arguments;
}

/* ── Observed equality ─────────────────────────────────────────────────────
 *
 * Whether two values are equal as observed: whether their materialized
 * values (petta_semantics_materialize_value) are atom_value_eq, decided without
 * building either.  A closed chain of cons cells reads as the list it
 * spells; quotes and closures keep what they hold, as written; every other
 * node keeps its shape.  An improper or open chain, a chain whose spelled
 * expression would be a quote or a closure, a rational term, a resource with
 * identity, or a value whose structural facts are unknown leaves the answer
 * UNDECIDED, and the caller materializes. */

typedef struct {
    Atom *left;
    Atom *right;
    bool left_raw;
    bool right_raw;
} PeTTaObservedPair;

typedef struct {
    PeTTaObservedPair *items;
    size_t length;
    size_t capacity;
} PeTTaObservedStack;

static bool petta_observed_push(PeTTaObservedStack *stack,
                                PeTTaObservedPair pair) {
    if (stack->length == stack->capacity) {
        size_t capacity = stack->capacity ? stack->capacity * 2u : 32u;
        if (capacity > SIZE_MAX / sizeof(*stack->items))
            return false;
        PeTTaObservedPair *items = cetta_fallible_realloc(
            stack->items, capacity * sizeof(*items));
        if (!items)
            return false;
        stack->items = items;
        stack->capacity = capacity;
    }
    stack->items[stack->length++] = pair;
    return true;
}

/* A node's materialized shape: whether it is a list value (its tag first),
 * the elements after that tag, and whether its children are copied as
 * written.  `items` owns a closed chain's elements. */
typedef struct {
    Atom *const *elems;
    CettaExprLen len;
    bool list;
    bool raw_children;
    PeTTaListItems items;
} PeTTaObservedView;

static bool petta_observed_view(Atom *node, bool raw, PeTTaObservedView *view) {
    *view = (PeTTaObservedView){0};
    if (!raw && petta_semantics_is_open_cons_value(node)) {
        Atom *end = petta_logical_list_collect(node, &view->items);
        Atom *const *tail = NULL;
        CettaExprLen tail_len = 0u;
        if (!end || end->kind != ATOM_EXPR ||
            !petta_semantics_sequence_view(end, &tail, &tail_len) ||
            (uint64_t)tail_len > (uint64_t)SIZE_MAX ||
            !petta_list_items_append(&view->items, tail, (size_t)tail_len) ||
            !cetta_expr_len_fits_size((CettaExprLen)view->items.length))
            return false;
        view->elems = view->items.items;
        view->len = (CettaExprLen)view->items.length;
        view->list = atom_is_list(end);
        if (!view->list) {
            /* The expression the chain spells, read in place. */
            Atom spelled;
            atom_init_expr_view(&spelled, view->items.items, view->len);
            if (petta_materialize_opaque_value(&spelled))
                return false;
        }
        return true;
    }
    view->list = atom_is_list(node);
    view->elems = node->expr.elems + (view->list ? 1u : 0u);
    view->len = node->expr.len - (view->list ? 1u : 0u);
    view->raw_children = raw || petta_materialize_opaque_value(node);
    return true;
}

static inline bool petta_observed_root_admitted(const Atom *value) {
    return (value->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u &&
           !atom_structural_has_rational(value) &&
           !atom_is_rational_node(value) &&
           !(value->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                             ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE));
}

/* Within a side copied as written, or a subtree with no private tag, the
 * materialized value is the value itself. */
static inline bool petta_observed_as_written(const Atom *value, bool raw) {
    return raw || !atom_structural_may_have_internal_tag(value);
}

PeTTaObservedEquality petta_semantics_observed_equal(Atom *left,
                                                     Atom *right) {
    if (!left || !right || !petta_observed_root_admitted(left) ||
        !petta_observed_root_admitted(right))
        return PETTA_OBSERVED_UNDECIDED;
    PeTTaObservedStack stack = {0};
    PeTTaObservedEquality result = PETTA_OBSERVED_EQUAL;
    if (!petta_observed_push(&stack, (PeTTaObservedPair){left, right, false, false}))
        return PETTA_OBSERVED_UNDECIDED;
    while (stack.length && result == PETTA_OBSERVED_EQUAL) {
        PeTTaObservedPair pair = stack.items[--stack.length];
        if (petta_observed_as_written(pair.left, pair.left_raw) &&
            petta_observed_as_written(pair.right, pair.right_raw)) {
            if (!atom_value_eq(pair.left, pair.right))
                result = PETTA_OBSERVED_DIFFERENT;
            continue;
        }
        if (pair.left->kind != ATOM_EXPR || pair.right->kind != ATOM_EXPR) {
            /* A leaf is copied as itself, and an expression stays one. */
            if (pair.left->kind == ATOM_EXPR || pair.right->kind == ATOM_EXPR ||
                !atom_value_eq(pair.left, pair.right))
                result = PETTA_OBSERVED_DIFFERENT;
            continue;
        }
        PeTTaObservedView left_view;
        PeTTaObservedView right_view;
        bool left_known = petta_observed_view(pair.left, pair.left_raw, &left_view);
        bool right_known = left_known &&
            petta_observed_view(pair.right, pair.right_raw, &right_view);
        if (!left_known || !right_known) {
            free(left_view.items.items);
            if (left_known)
                free(right_view.items.items);
            result = PETTA_OBSERVED_UNDECIDED;
            break;
        }
        if (left_view.list != right_view.list ||
            left_view.len != right_view.len) {
            result = PETTA_OBSERVED_DIFFERENT;
        } else {
            for (CettaExprLen index = left_view.len; index > 0u; index--) {
                if (!petta_observed_push(&stack, (PeTTaObservedPair){
                        left_view.elems[index - 1u],
                        right_view.elems[index - 1u],
                        left_view.raw_children, right_view.raw_children})) {
                    result = PETTA_OBSERVED_UNDECIDED;
                    break;
                }
            }
        }
        free(left_view.items.items);
        free(right_view.items.items);
    }
    free(stack.items);
    return result;
}

typedef struct {
    BindingValue left;
    BindingValue right;
    /* The left is the pattern's own syntax, where a written `(cons h t)` is
     * a cell pattern.  What a binding holds, and every value on the right,
     * is data, where `(cons h t)` is an expression. */
    bool left_authored;
} PeTTaConsMatchPair;

typedef struct {
    const Atom *pattern;
    const Atom *value;
    /* An element of a cons spine: head data, matched literally. */
    bool data;
} PeTTaConsShapePair;

static bool petta_cons_match_pair_push(
    PeTTaConsMatchPair **pairs, size_t *length, size_t *capacity,
    BindingValue left, BindingValue right, bool left_authored) {
    if (*length == *capacity) {
        size_t next = *capacity ? *capacity * 2u : 32u;
        if (next <= *capacity ||
            next > SIZE_MAX / sizeof(**pairs)) {
            return false;
        }
        *pairs = *pairs
            ? cetta_realloc(*pairs, sizeof(**pairs) * next)
            : cetta_malloc(sizeof(**pairs) * next);
        *capacity = next;
    }
    (*pairs)[(*length)++] =
        (PeTTaConsMatchPair){left, right, left_authored};
    return true;
}

static bool petta_cons_shape_pair_push(
    PeTTaConsShapePair **pairs, size_t *length, size_t *capacity,
    PeTTaConsShapePair *inline_buf,
    const Atom *pattern, const Atom *value, bool data) {
    if (*length == *capacity) {
        size_t next = *capacity ? *capacity * 2u : 32u;
        if (next <= *capacity ||
            next > SIZE_MAX / sizeof(**pairs)) {
            return false;
        }
        if (*pairs == inline_buf) {
            PeTTaConsShapePair *heap = cetta_malloc(sizeof(*heap) * next);
            memcpy(heap, inline_buf, sizeof(*heap) * (*length));
            *pairs = heap;
        } else {
            *pairs = *pairs
                ? cetta_realloc(*pairs, sizeof(**pairs) * next)
                : cetta_malloc(sizeof(**pairs) * next);
        }
        *capacity = next;
    }
    (*pairs)[(*length)++] =
        (PeTTaConsShapePair){
            .pattern = pattern,
            .value = value,
            .data = data,
        };
    return true;
}

bool petta_semantics_cons_pattern_may_match(
    const Atom *pattern, const Atom *value) {
    if (!pattern || !value ||
        pattern->kind != ATOM_EXPR || pattern->expr.len == 0u ||
        value->kind == ATOM_VAR)
        return true;
    PeTTaConsShapeFacts facts;
    if (!petta_semantics_cons_shape_facts(&facts))
        return true;

    PeTTaConsShapePair inline_pairs[32];
    PeTTaConsShapePair *pairs = inline_pairs;
    size_t length = 1u;
    size_t capacity = 32u;
    inline_pairs[0] = (PeTTaConsShapePair){
        .pattern = pattern,
        .value = value,
        .data = false,
    };

    while (length > 0u) {
        PeTTaConsShapePair pair = pairs[--length];
        pattern = pair.pattern;
        value = pair.value;
        if (!pattern || !value ||
            pattern->kind == ATOM_VAR ||
            value->kind == ATOM_VAR) {
            continue;
        }

        if (petta_semantics_facts_is_cons_constraint(
                &facts, pattern)) {
            if (petta_semantics_facts_is_cons_constraint(
                    &facts, value))
                continue;
            if (value->kind != ATOM_EXPR || value->expr.len == 0u)
                goto impossible;
            if (petta_semantics_facts_is_open_cons_value(&facts, pattern))
                continue;
            /* An authored spine meets the expression element by element,
             * and a spine closed by () fixes its length. */
            const Atom *spine = pattern;
            CettaExprIndex at = 0u;
            while (at < value->expr.len &&
                   petta_semantics_facts_is_cons_constraint(&facts, spine) &&
                   !petta_semantics_facts_is_open_cons_value(&facts, spine)) {
                if (!petta_cons_shape_pair_push(
                        &pairs, &length, &capacity, inline_pairs,
                        spine->expr.elems[1], value->expr.elems[at], true)) {
                    if (pairs != inline_pairs)
                        free(pairs);
                    return true;
                }
                spine = spine->expr.elems[2];
                at++;
            }
            bool closed = spine->kind == ATOM_EXPR && spine->expr.len == 0u;
            if ((closed && at != value->expr.len) ||
                (at == value->expr.len &&
                 petta_semantics_facts_is_cons_constraint(&facts, spine) &&
                 !petta_semantics_facts_is_open_cons_value(&facts, spine)))
                goto impossible;
            continue;
        }

        /* A literal element of a spine matches only itself. */
        bool literal_pattern = pattern->kind == ATOM_SYMBOL ||
            pattern->kind == ATOM_GROUNDED ||
            (pattern->kind == ATOM_EXPR && pattern->expr.len == 0u);
        if (pair.data && literal_pattern && !atom_eq((Atom *)pattern, (Atom *)value))
            goto impossible;

        /*
         * Descend only through aligned expression positions.  A shape or
         * arity mismatch outside a cons constraint may be handled by
         * relational heads or over-application, so it is deliberately
         * classified as unknown rather than impossible.
         */
        if (pattern->kind != ATOM_EXPR ||
            value->kind != ATOM_EXPR ||
            pattern->expr.len != value->expr.len) {
            continue;
        }
        for (CettaExprIndex index = pattern->expr.len;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            const Atom *pchild = pattern->expr.elems[child];
            const Atom *vchild = value->expr.elems[child];
            if (!pchild || !vchild ||
                pchild->kind != ATOM_EXPR || pchild->expr.len == 0u ||
                vchild->kind == ATOM_VAR)
                continue;
            if (!petta_cons_shape_pair_push(
                    &pairs, &length, &capacity, inline_pairs,
                    pchild, vchild, false)) {
                if (pairs != inline_pairs)
                    free(pairs);
                return true;
            }
        }
    }

    if (pairs != inline_pairs)
        free(pairs);
    return true;

impossible:
    if (pairs != inline_pairs)
        free(pairs);
    return !petta_semantics_cons_shape_facts_current(&facts);
}

/* Field zero can itself be an alias. Observe its root while retaining the
 * independent lexical context of each list's borrowed children. */
static bool petta_semantics_match_value_cons(
    const Bindings *bindings, BindingValue value, bool authored_cons, bool *cons_out) {
    *cons_out = false;
    if (value.skeleton->kind != ATOM_EXPR || value.skeleton->expr.len != 3u)
        return true;
    Atom *field = value.skeleton->expr.elems[0];
    /* A pattern's `cons` is the symbol written there (SWI-PeTTa's
     * translator reads `cons` itself, never a variable bound to it). */
    if (authored_cons && field->kind == ATOM_SYMBOL &&
        petta_semantics_form(atom_symbol_current_id(field)) == PETTA_FORM_CONS) {
        *cons_out = true;
        return true;
    }
    value.skeleton = field;
    BindingValue head;
    if (!bindings_resolve_value_preview((Bindings *)bindings, value, &head))
        return false;
    *cons_out = atom_is_internal_tag(
        head.skeleton, CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
    return true;
}

/* The cells a pattern's syntax spells: each `(cons h t)` written in it
 * becomes the cell [h|t], as SWI-PeTTa's translator turns `cons` in a
 * pattern into a list cell before matching.  The atom itself when it writes
 * no `cons`; NULL when out of memory. */
static Atom *petta_lower_authored_cons(Arena *arena, Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return atom;
    CettaExprLen len = atom->expr.len;
    Atom **children = NULL;
    for (CettaExprIndex index = 0u; index < len; index++) {
        Atom *child = petta_lower_authored_cons(arena, atom->expr.elems[index]);
        if (!child) {
            free(children);
            return NULL;
        }
        if (child != atom->expr.elems[index] && !children) {
            children = cetta_malloc(sizeof(*children) * len);
            memcpy(children, atom->expr.elems, sizeof(*children) * index);
        }
        if (children)
            children[index] = child;
    }
    Atom *const *elements = children ? children : atom->expr.elems;
    Atom *result = atom;
    if (len == 3u && elements[0]->kind == ATOM_SYMBOL &&
        petta_semantics_form(atom_symbol_current_id(elements[0])) == PETTA_FORM_CONS)
        result = petta_semantics_open_cons_value(arena, elements[1], elements[2]);
    else if (children)
        result = atom_expr(arena, children, len);
    free(children);
    return result;
}

/* Whether cells, read through the list patterns they pass, end in an
 * expression that is no list: a list of the expression kind, which a list
 * pattern never opens.  An end still unknown is not one. */
static bool petta_cons_cells_end_in_expression(Atom *cells) {
    for (;;) {
        if (cells && petta_semantics_is_cons_constraint(cells))
            cells = cells->expr.elems[2];
        else if (atom_is_list_rest(cells))
            cells = cells->expr.elems[cells->expr.len - 1u];
        else
            return cells && cells->kind == ATOM_EXPR && !atom_is_list(cells);
    }
}

static bool petta_semantics_match_cons_constraint_mode(
    Arena *arena, BindingValue constraint, BindingValue value,
    BindingsBuilder *builder, bool authored_cons) {
    if (!arena || !constraint.skeleton || !value.skeleton || !builder)
        return false;
    uint32_t entry_mark = bindings_builder_save(builder);
    PeTTaConsMatchPair *pairs = NULL;
    size_t length = 0u;
    size_t capacity = 0u;
    CettaTermGraphAssumptions assumed = {0};
    if (!petta_cons_match_pair_push(
            &pairs, &length, &capacity, constraint, value, authored_cons)) {
        return false;
    }

    while (length > 0u) {
        PeTTaConsMatchPair pair = pairs[--length];
        const Bindings *current =
            bindings_builder_bindings(builder);
        BindingValue left_value, right_value;
        if (!bindings_resolve_value_preview((Bindings *)current, pair.left, &left_value) ||
            !bindings_resolve_value_preview((Bindings *)current, pair.right, &right_value))
            goto fail;
        Atom *left = left_value.skeleton;
        Atom *right = right_value.skeleton;
        /* What a pattern variable is bound to is data, as values are. */
        bool left_authored = pair.left_authored && pair.left.skeleton &&
                             pair.left.skeleton->kind != ATOM_VAR;
        /*
         * A sibling's cell does not turn closed data into a list pattern.
         * These constructor facts exclude even nested cells, list rests and
         * rational graphs; with no variables, there is no live image to
         * inspect. Reuse the ordinary matcher on the whole subtree (it can
         * decide shared ground data without walking to every leaf).
         */
        if (!left_authored && left->kind == ATOM_EXPR &&
            right->kind == ATOM_EXPR &&
            !atom_has_vars(left) && !atom_has_vars(right) &&
            !atom_structural_may_have_list_carrier(left) &&
            !atom_structural_may_have_list_carrier(right) &&
            !atom_structural_may_have_open_list(left) &&
            !atom_structural_may_have_open_list(right) &&
            !atom_structural_has_rational(left) &&
            !atom_structural_has_rational(right)) {
            if (!match_binding_values_builder(left_value, right_value, builder, arena))
                goto fail;
            continue;
        }
        bool left_cons = false;
        bool right_cons = false;
        if (!petta_semantics_match_value_cons(
                current, left_value, left_authored, &left_cons) ||
            !petta_semantics_match_value_cons(
                current, right_value, false, &right_cons)) {
            goto fail;
        }
        /*
         * An open PeTTa list is represented by a variable whose binding is a
         * cons spine.  Bind that variable to the spine before attempting
         * structural decomposition; otherwise the first relational
         * `member/2` clause could inspect closed lists but could never
         * construct an open one.
         */
        if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
            /* A value's variable meeting the pattern's syntax is bound to
             * the cells that syntax spells, not to its spelling. */
            if (left_authored && left->kind != ATOM_VAR) {
                Atom *cells = petta_lower_authored_cons(arena, left);
                if (!cells)
                    goto fail;
                left_value.skeleton = cells;
            }
            /* A later pair may revisit either variable. Reject a cycle
             * before its substitution can be expanded by that next pair. */
            if (!match_binding_values_builder(left_value, right_value, builder, arena)) {
                goto fail;
            }
            continue;
        }
        /*
         * A rational term's node meets the other side as its term one level
         * open.  Two nodes met again are a pair being unified already, which
         * holds by the assumption made when it was first met, as in
         * unification of rational trees: a failure anywhere fails the whole
         * unification, assumption and all.
         */
        if (atom_is_rational_value(left) || atom_is_rational_value(right)) {
            if (atom_is_rational_value(left) &&
                atom_is_rational_value(right)) {
                bool fresh = false;
                const void *left_key = term_graph_assumption_key(
                    &assumed, left,
                    binding_value_epoch(left_value).word);
                const void *right_key = term_graph_assumption_key(
                    &assumed, right,
                    binding_value_epoch(right_value).word);
                if (!left_key || !right_key ||
                    !term_graph_assume(&assumed, left_key, right_key,
                                       &fresh))
                    goto fail;
                if (!fresh)
                    continue;
            }
            BindingValue open_left = left_value;
            BindingValue open_right = right_value;
            open_left.skeleton = atom_rational_open(arena, left);
            open_right.skeleton = atom_rational_open(arena, right);
            if (!open_left.skeleton || !open_right.skeleton ||
                !petta_cons_match_pair_push(
                    &pairs, &length, &capacity, open_left, open_right,
                    left_authored))
                goto fail;
            continue;
        }
        if (!atom_petta_decomposition_compatible(left, right))
            goto fail;
        /* Two expressions of one kind meet element by element; a list and a
         * list pattern, or a list and an expression, meet as the general
         * matcher decides. */
        if (!left_cons && !right_cons &&
            left->kind == ATOM_EXPR &&
            right->kind == ATOM_EXPR &&
            left->expr.len == right->expr.len &&
            atom_is_list(left) == atom_is_list(right) &&
            atom_is_list_rest(left) == atom_is_list_rest(right)) {
            for (CettaExprIndex index = left->expr.len;
                 index > 0u; index--) {
                CettaExprIndex child = index - 1u;
                BindingValue left_child = left_value, right_child = right_value;
                left_child.skeleton = left->expr.elems[child];
                right_child.skeleton = right->expr.elems[child];
                if (!petta_cons_match_pair_push(
                        &pairs, &length, &capacity, left_child, right_child,
                        left_authored)) {
                    goto fail;
                }
            }
            continue;
        }
        if (!left_cons && !right_cons) {
            if (!match_binding_values_builder(left_value, right_value, builder, arena)) {
                goto fail;
            }
            continue;
        }

        /*
         * A cons against a non-empty flat list meets the list's first
         * element and its rest, a suffix view sharing the list's storage
         * (ListCells.unifies_cell_flat_rest).  The rest stays the flat list
         * it is, so it meets flat patterns later as one, and a walk down the
         * list allocates no element array.  A list value or a list pattern
         * keeps its kind in its tails: it meets the cons as its chain of
         * cells, ending in the empty list or in its rest.
         */
        if (left_cons && !right_cons &&
            (atom_is_list(right) || atom_is_list_rest(right))) {
            if (atom_is_list_rest(right) &&
                petta_cons_cells_end_in_expression(left))
                goto fail;
            right = petta_semantics_flat_list_spine(arena, right);
            if (!right || !petta_semantics_is_open_cons_value(right))
                goto fail;
            right_cons = true;
        } else if (right_cons && !left_cons &&
                   (atom_is_list(left) || atom_is_list_rest(left))) {
            if (atom_is_list_rest(left) &&
                petta_cons_cells_end_in_expression(right))
                goto fail;
            left = petta_semantics_flat_list_spine(arena, left);
            if (!left || !petta_semantics_is_open_cons_value(left))
                goto fail;
            left_cons = true;
        }

        Atom *left_head = NULL;
        Atom *left_tail = NULL;
        Atom *right_head = NULL;
        Atom *right_tail = NULL;
        if (left_cons) {
            left_head = left->expr.elems[1];
            left_tail = left->expr.elems[2];
        } else if (left->kind == ATOM_EXPR && left->expr.len > 0u) {
            left_head = left->expr.elems[0];
            left_tail = atom_expr_suffix(arena, left, 1u);
            if (!left_tail)
                goto fail;
        } else {
            goto fail;
        }
        if (right_cons) {
            right_head = right->expr.elems[1];
            right_tail = right->expr.elems[2];
        } else if (right->kind == ATOM_EXPR && right->expr.len > 0u) {
            right_head = right->expr.elems[0];
            right_tail = atom_expr_suffix(arena, right, 1u);
            if (!right_tail)
                goto fail;
        } else {
            goto fail;
        }
        if (!petta_cons_match_pair_push(
                &pairs, &length, &capacity,
                binding_value_with_skeleton(left_value, left_tail),
                binding_value_with_skeleton(right_value, right_tail),
                left_authored) ||
            !petta_cons_match_pair_push(
                &pairs, &length, &capacity,
                binding_value_with_skeleton(left_value, left_head),
                binding_value_with_skeleton(right_value, right_head),
                left_authored)) {
            goto fail;
        }
    }

    free(pairs);
    if (assumed.slots || assumed.carriers)
        term_graph_assumptions_free(&assumed);
    return true;

fail:
    free(pairs);
    if (assumed.slots || assumed.carriers)
        term_graph_assumptions_free(&assumed);
    bindings_builder_rollback(builder, entry_mark);
    return false;
}

bool petta_semantics_match_cons_constraint(
    Arena *arena, Atom *constraint, Atom *value,
    BindingsBuilder *builder) {
    return petta_semantics_match_cons_constraint_mode(
        arena, binding_value_from_atom(constraint), binding_value_from_atom(value),
        builder, true);
}

bool petta_semantics_match_cons_constraint_value(
    Arena *arena, Atom *constraint, BindingValue value,
    BindingsBuilder *builder) {
    return petta_semantics_match_cons_constraint_mode(
        arena, binding_value_from_atom(constraint), value, builder, true);
}

bool petta_semantics_match_cons_constraint_values(
    Arena *arena, BindingValue constraint, BindingValue value,
    BindingsBuilder *builder) {
    return petta_semantics_match_cons_constraint_mode(
        arena, constraint, value, builder, true);
}

bool petta_semantics_match_list_values(
    Arena *arena, BindingValue left, BindingValue right,
    BindingsBuilder *builder) {
    return petta_semantics_match_cons_constraint_mode(
        arena, left, right, builder, false);
}

bool petta_semantics_match_lowered_head(
    Arena *arena, Atom *head, Atom *value, BindingsBuilder *builder) {
    return petta_semantics_match_list_values(
        arena, binding_value_from_atom(head), binding_value_from_atom(value), builder);
}

bool petta_semantics_match_lowered_head_epoch(
    Arena *arena, Atom *head, Atom *value,
    BindingsBuilder *builder, CettaFrameIdentity epoch) {
    BindingValue source = cetta_frame_identity_is_none(epoch)
        ? binding_value_from_atom(head)
        : binding_value_from_context(head, epoch);
    return petta_semantics_match_list_values(
        arena, source, binding_value_from_atom(value), builder);
}

typedef struct {
    Atom *atom;
} PeTTaConsWalkItem;

static bool petta_semantics_contains_cons_walk(
    const Atom *root, bool observable_open_only) {
    if (!root)
        return false;
    if (observable_open_only &&
        !atom_structural_may_have_list_carrier(root)) {
        return false;
    }
    bool root_matches = observable_open_only
        ? petta_semantics_is_open_cons_value(root)
        : petta_semantics_is_cons_constraint(root);
    if (root_matches)
        return true;
    if (root->kind != ATOM_EXPR ||
        (observable_open_only &&
         petta_materialize_opaque_value(root))) {
        return false;
    }
    /* Small values walk on the stack; a larger one grows onto the heap. */
    PeTTaConsWalkItem inline_stack[32];
    PeTTaConsWalkItem *stack = inline_stack;
    size_t length = 0u;
    size_t capacity = 32u;
    bool found = false;
#define PETTA_CONS_WALK_PUSH(pushed) do { \
    if (length == capacity) { \
        size_t next = capacity * 2u; \
        if (next <= capacity || next > SIZE_MAX / sizeof(*stack)) { \
            /* Unknown must take the conservative cons-capable route. */ \
            found = true; \
            goto done; \
        } \
        PeTTaConsWalkItem *grown = stack == inline_stack \
            ? cetta_malloc(sizeof(*stack) * next) \
            : cetta_realloc(stack, sizeof(*stack) * next); \
        if (stack == inline_stack) \
            memcpy(grown, inline_stack, sizeof(*stack) * length); \
        stack = grown; \
        capacity = next; \
    } \
    stack[length++] = (PeTTaConsWalkItem){ .atom = (pushed) }; \
} while (0)
    for (CettaExprIndex index = root->expr.len; index > 0u; index--)
        PETTA_CONS_WALK_PUSH(root->expr.elems[index - 1u]);
    while (length > 0u) {
        Atom *atom = stack[--length].atom;
        bool matches = observable_open_only
            ? petta_semantics_is_open_cons_value(atom)
            : petta_semantics_is_cons_constraint(atom);
        if (matches) {
            found = true;
            goto done;
        }
        if (!atom || atom->kind != ATOM_EXPR ||
            (observable_open_only &&
             (!atom_structural_may_have_list_carrier(atom) ||
              petta_materialize_opaque_value(atom)))) {
            continue;
        }
        for (CettaExprIndex index = atom->expr.len; index > 0u; index--)
            PETTA_CONS_WALK_PUSH(atom->expr.elems[index - 1u]);
    }
done:
#undef PETTA_CONS_WALK_PUSH
    if (stack != inline_stack)
        free(stack);
    return found;
}

bool petta_semantics_value_contains_observable_open_cons(
    const Atom *value) {
    return petta_semantics_contains_cons_walk(value, true);
}

bool petta_semantics_contains_cons_constraint(const Atom *root) {
    return petta_semantics_contains_cons_walk(root, false);
}

static uint32_t petta_unique_capacity(CettaExprLen len) {
    if (len > UINT32_MAX / 2u)
        return 0u;
    uint32_t needed = len == 0u ? 1u : (uint32_t)len * 2u;
    uint32_t capacity = 1u;
    while (capacity < needed) {
        if (capacity > UINT32_MAX / 2u)
            return 0u;
        capacity <<= 1u;
    }
    return capacity;
}

/* Both uniqueness operations index semantic keys. A declined hash switches
 * the entire inventory to equality: a later finite key can equal an earlier
 * graph view. Compaction changes only private key order, not output order. */
typedef struct {
    Atom **slots;
    uint32_t capacity;
    uint32_t length;
    bool hashed;
} PettaUniqueKeys;

static bool petta_unique_key_insert(PettaUniqueKeys *keys, Atom *key) {
    uint64_t hash = 0u;
    if (keys->hashed && !atom_spread_hash(key, &hash)) {
        uint32_t write = 0u;
        for (uint32_t read = 0u; read < keys->capacity; read++)
            if (keys->slots[read])
                keys->slots[write++] = keys->slots[read];
        keys->hashed = false;
    }
    if (!keys->hashed) {
        for (uint32_t i = 0u; i < keys->length; i++) {
            if (atom_eq(keys->slots[i], key))
                return false;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TABLE_KEY_PROBE);
        }
        keys->slots[keys->length++] = key;
        return true;
    }
    uint32_t slot = (uint32_t)hash & (keys->capacity - 1u);
    while (keys->slots[slot] && !atom_eq(keys->slots[slot], key)) {
        slot = (slot + 1u) & (keys->capacity - 1u);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TABLE_KEY_PROBE);
    }
    if (keys->slots[slot])
        return false;
    keys->slots[slot] = key;
    keys->length++;
    return true;
}

Atom *petta_semantics_alpha_unique(Arena *arena, Atom *list) {
    if (!arena || !list || list->kind != ATOM_EXPR ||
        !cetta_expr_len_fits_u32(list->expr.len)) {
        return NULL;
    }

    uint32_t capacity =
        petta_unique_capacity(list->expr.len);
    if (capacity == 0u)
        return NULL;

    Arena scratch;
    arena_init(&scratch);
    arena_set_hashcons(&scratch, NULL);
    Atom **slots = arena_alloc(
        &scratch, sizeof(*slots) * (size_t)capacity);
    memset(slots, 0, sizeof(*slots) * (size_t)capacity);

    Atom **unique = arena_alloc(
        arena, sizeof(*unique) * (size_t)list->expr.len);
    CettaExprLen unique_len = 0u;
    PettaUniqueKeys keys = {slots, capacity, 0u, true};

    for (CettaExprIndex index = 0u;
         index < list->expr.len; index++) {
        Atom *candidate = list->expr.elems[index];
        Atom *key = term_universe_alpha_canonicalize_atom(
            &scratch, candidate);
        if (!key) {
            arena_free(&scratch);
            return NULL;
        }

        if (!petta_unique_key_insert(&keys, key))
            continue;
        unique[unique_len++] = candidate;
    }

    Atom *result = atom_expr(arena, unique, unique_len);
    arena_free(&scratch);
    return result;
}

Atom *petta_semantics_list_to_set(Arena *arena, Atom *list) {
    if (!arena || !list || list->kind != ATOM_EXPR ||
        !cetta_expr_len_fits_u32(list->expr.len)) {
        return NULL;
    }

    uint32_t capacity = petta_unique_capacity(list->expr.len);
    if (capacity == 0u)
        return NULL;
    Atom **slots = arena_alloc(
        arena, sizeof(*slots) * (size_t)capacity);
    Atom **unique = arena_alloc(
        arena, sizeof(*unique) * (size_t)list->expr.len);
    if (!slots || (list->expr.len > 0u && !unique))
        return NULL;
    memset(slots, 0, sizeof(*slots) * (size_t)capacity);

    CettaExprLen unique_len = 0u;
    PettaUniqueKeys keys = {slots, capacity, 0u, true};
    for (CettaExprIndex index = 0u;
         index < list->expr.len; index++) {
        Atom *candidate = list->expr.elems[index];
        if (!candidate)
            return NULL;
        if (!petta_unique_key_insert(&keys, candidate))
            continue;
        unique[unique_len++] = candidate;
    }
    return atom_expr(arena, unique, unique_len);
}

Atom *petta_semantics_exclude_item(
    Arena *arena, Atom *item, Atom *list) {
    if (!arena || !item || !list ||
        list->kind != ATOM_EXPR) {
        return NULL;
    }
    Atom **retained = list->expr.len
        ? arena_alloc(
              arena,
              sizeof(*retained) * (size_t)list->expr.len)
        : NULL;
    if (list->expr.len > 0u && !retained)
        return NULL;
    CettaExprLen retained_len = 0u;
    for (CettaExprIndex index = 0u;
         index < list->expr.len; index++) {
        Atom *candidate = list->expr.elems[index];
        if (!atom_eq(item, candidate))
            retained[retained_len++] = candidate;
    }
    return atom_expr(arena, retained, retained_len);
}

bool petta_semantics_boolean_relation_arity(
    SymbolId head, uint32_t *arity) {
    uint32_t result = 0u;
    if (head == g_builtin_syms.op_not) {
        result = 1u;
    } else if (head == g_builtin_syms.op_and ||
               head == g_builtin_syms.op_or ||
               head == g_builtin_syms.op_xor ||
               head == g_builtin_syms.petta_implies) {
        result = 2u;
    } else {
        return false;
    }
    if (arity)
        *arity = result;
    return true;
}

bool petta_semantics_intrinsic_partial_arity(
    SymbolId head, CettaExprLen *arity) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (head >= g_builtin_syms.pat_solve && head <= g_builtin_syms.pat_is_variant &&
        eval_current_pattern_operation_arity) {
        uint32_t imported = eval_current_pattern_operation_arity(head);
        if (imported) {
            if (arity) *arity = imported;
            return true;
        }
    }
    bool binary =
        head == g_builtin_syms.op_plus ||
        head == g_builtin_syms.op_minus ||
        head == g_builtin_syms.op_mul ||
        head == g_builtin_syms.op_div ||
        head == g_builtin_syms.op_floor_div ||
        head == g_builtin_syms.op_mod ||
        head == g_builtin_syms.op_lt ||
        head == g_builtin_syms.op_gt ||
        head == g_builtin_syms.op_le ||
        head == g_builtin_syms.op_ge ||
        head == g_builtin_syms.term_lt ||
        head == g_builtin_syms.term_le ||
        head == g_builtin_syms.term_gt ||
        head == g_builtin_syms.term_ge ||
        head == g_builtin_syms.op_eq ||
        head == g_builtin_syms.alpha_eq ||
        head == g_builtin_syms.equals ||
        petta_semantics_numeric_extremum(head) ||
        petta_semantics_form(head) == PETTA_FORM_INTEGER_CONSTRAINT;
    if (binary) {
        if (arity)
            *arity = 2u;
        return true;
    }
    if (head == g_builtin_syms.op_not ||
        head == ids->id ||
        head == ids->length ||
        head == ids->list_to_set ||
        head == ids->repra ||
        head == ids->sread ||
        head == ids->predicate ||
        head == ids->import_prolog_function ||
        head == ids->process_metta_string ||
        head == ids->call_predicate ||
        head == ids->asserta_predicate ||
        head == ids->assertz_predicate ||
        head == ids->retract_predicate) {
        if (arity)
            *arity = 1u;
        return true;
    }
    if (head == ids->exclude_item) {
        if (arity)
            *arity = 2u;
        return true;
    }
    if (head == ids->foldl) {
        if (arity)
            *arity = 3u;
        return true;
    }
    /* SWI-PeTTa registers `let` and `let*` as functions (and `chain` not),
     * so either one written at an arity its translator does not read is a
     * partial. */
    if (head == g_builtin_syms.let) {
        if (arity)
            *arity = 3u;
        return true;
    }
    if (head == g_builtin_syms.let_star) {
        if (arity)
            *arity = 2u;
        return true;
    }
    return false;
}

/* The functions SWI-PeTTa's prelude registers (fun/1, register_fun/1 in
 * metta.pl), each with the input arities its registration records
 * (arity/2): those of the predicates of that name when the prelude loads,
 * less the result argument, in the configuration its run script uses, with
 * the MORK bridge loaded (which gives mm2-exec its arity).  A name
 * registered with none recorded, such as sqrt, is partial at every
 * application (RegisteredArity.reference). */
#define PETTA_ARITY(n) ((uint16_t)(1u << (n)))
static const struct {
    const char *name;
    uint16_t arities;
} petta_registered_builtins[] = {
    {"superpose", PETTA_ARITY(1)},
    {"empty", PETTA_ARITY(0)},
    {"let", 0u},
    {"let*", 0u},
    {"+", PETTA_ARITY(2)},
    {"-", PETTA_ARITY(2)},
    {"*", PETTA_ARITY(2)},
    {"/", PETTA_ARITY(2) | PETTA_ARITY(3) | PETTA_ARITY(4) | PETTA_ARITY(5) | PETTA_ARITY(6) | PETTA_ARITY(7) | PETTA_ARITY(8)},
    {"%", PETTA_ARITY(2)},
    {"min", PETTA_ARITY(2)},
    {"max", PETTA_ARITY(2)},
    {"change-state!", PETTA_ARITY(2)},
    {"get-state", PETTA_ARITY(1)},
    {"bind!", PETTA_ARITY(2)},
    {"<", PETTA_ARITY(2)},
    {">", PETTA_ARITY(2)},
    {"==", PETTA_ARITY(2)},
    {"!=", PETTA_ARITY(2)},
    {"=", PETTA_ARITY(2)},
    {"=?", PETTA_ARITY(2)},
    {"<=", PETTA_ARITY(2)},
    {">=", PETTA_ARITY(2)},
    {"@<", PETTA_ARITY(2)},
    {"@<=", PETTA_ARITY(2)},
    {"@>", PETTA_ARITY(2)},
    {"@>=", PETTA_ARITY(2)},
    {"and", PETTA_ARITY(2)},
    {"or", PETTA_ARITY(2)},
    {"xor", PETTA_ARITY(2)},
    {"implies", PETTA_ARITY(2)},
    {"not", PETTA_ARITY(0) | PETTA_ARITY(1)},
    {"sqrt", 0u},
    {"exp", PETTA_ARITY(1)},
    {"log", 0u},
    {"cos", 0u},
    {"sin", 0u},
    {"first-from-pair", PETTA_ARITY(1)},
    {"second-from-pair", PETTA_ARITY(1)},
    {"car-atom", PETTA_ARITY(1)},
    {"cdr-atom", PETTA_ARITY(1)},
    {"unique-atom", PETTA_ARITY(1)},
    {"alpha-unique-atom", PETTA_ARITY(1)},
    {"repr", PETTA_ARITY(1)},
    {"repra", PETTA_ARITY(1)},
    {"parse", PETTA_ARITY(1)},
    {"println!", PETTA_ARITY(1)},
    {"readln!", PETTA_ARITY(0)},
    {"test", PETTA_ARITY(2)},
    {"assert", PETTA_ARITY(0) | PETTA_ARITY(1)},
    {"mm2-exec", PETTA_ARITY(2)},
    {"atom_concat", PETTA_ARITY(2)},
    {"atom_chars", PETTA_ARITY(1)},
    {"copy_term", PETTA_ARITY(1) | PETTA_ARITY(2) | PETTA_ARITY(3)},
    {"term_hash", PETTA_ARITY(1) | PETTA_ARITY(3)},
    {"foldl", PETTA_ARITY(3) | PETTA_ARITY(4) | PETTA_ARITY(5) | PETTA_ARITY(6)},
    {"first", PETTA_ARITY(1)},
    {"last", PETTA_ARITY(1)},
    {"append", PETTA_ARITY(0) | PETTA_ARITY(1) | PETTA_ARITY(2)},
    {"length", PETTA_ARITY(1)},
    {"size-atom", PETTA_ARITY(1)},
    {"sort", PETTA_ARITY(1) | PETTA_ARITY(3)},
    {"msort", PETTA_ARITY(1)},
    {"member", PETTA_ARITY(1) | PETTA_ARITY(2)},
    {"is-member", PETTA_ARITY(2)},
    {"is-alpha-member", PETTA_ARITY(2)},
    {"exclude-item", PETTA_ARITY(2)},
    {"list_to_set", PETTA_ARITY(1)},
    {"maplist", PETTA_ARITY(1) | PETTA_ARITY(2) | PETTA_ARITY(3) | PETTA_ARITY(4)},
    {"eval", PETTA_ARITY(1) | PETTA_ARITY(2)},
    {"reduce", PETTA_ARITY(1)},
    {"import!", PETTA_ARITY(2)},
    {"import-as!", PETTA_ARITY(3)},
    {"add-atom", PETTA_ARITY(2)},
    {"remove-atom", PETTA_ARITY(2) | PETTA_ARITY(3)},
    {"get-atoms", PETTA_ARITY(1)},
    {"match", PETTA_ARITY(3)},
    {"is-var", PETTA_ARITY(1)},
    {"is-ground", PETTA_ARITY(1)},
    {"is-expr", PETTA_ARITY(1)},
    {"is-space", PETTA_ARITY(1)},
    {"get-mettatype", 0u},
    {"decons", PETTA_ARITY(1)},
    {"decons-atom", PETTA_ARITY(1)},
    {"py-call", PETTA_ARITY(1) | PETTA_ARITY(2)},
    {"get-type", PETTA_ARITY(1)},
    {"get-metatype", PETTA_ARITY(1)},
    {"=alpha", PETTA_ARITY(2)},
    {"concat", 0u},
    {"sread", PETTA_ARITY(1)},
    {"cons", PETTA_ARITY(2)},
    {"reverse", PETTA_ARITY(1)},
    {"#+", PETTA_ARITY(2)},
    {"#-", PETTA_ARITY(2)},
    {"#*", PETTA_ARITY(2)},
    {"#div", PETTA_ARITY(2)},
    {"#//", PETTA_ARITY(2)},
    {"#mod", PETTA_ARITY(2)},
    {"#min", PETTA_ARITY(2)},
    {"#max", PETTA_ARITY(2)},
    {"#<", PETTA_ARITY(2)},
    {"#>", PETTA_ARITY(2)},
    {"#=", PETTA_ARITY(2)},
    {"#\\=", PETTA_ARITY(2)},
    {"set_hook", 0u},
    {"union-atom", PETTA_ARITY(2)},
    {"cons-atom", PETTA_ARITY(2)},
    {"intersection-atom", PETTA_ARITY(2)},
    {"subtraction-atom", PETTA_ARITY(2)},
    {"index-atom", PETTA_ARITY(2)},
    {"id", PETTA_ARITY(1)},
    {"pow-math", PETTA_ARITY(2)},
    {"sqrt-math", PETTA_ARITY(1)},
    {"sort-atom", PETTA_ARITY(1)},
    {"abs-math", PETTA_ARITY(1)},
    {"log-math", PETTA_ARITY(2)},
    {"trunc-math", PETTA_ARITY(1)},
    {"ceil-math", PETTA_ARITY(1)},
    {"floor-math", PETTA_ARITY(1)},
    {"round-math", PETTA_ARITY(1)},
    {"sin-math", PETTA_ARITY(1)},
    {"cos-math", PETTA_ARITY(1)},
    {"tan-math", PETTA_ARITY(1)},
    {"asin-math", PETTA_ARITY(1)},
    {"random-int", PETTA_ARITY(2) | PETTA_ARITY(3)},
    {"random-float", PETTA_ARITY(2) | PETTA_ARITY(3)},
    {"acos-math", PETTA_ARITY(1)},
    {"atan-math", PETTA_ARITY(1)},
    {"isnan-math", PETTA_ARITY(1)},
    {"isinf-math", PETTA_ARITY(1)},
    {"min-atom", PETTA_ARITY(1)},
    {"max-atom", PETTA_ARITY(1)},
    {"foldl-atom", PETTA_ARITY(3)},
    {"map-atom", PETTA_ARITY(2)},
    {"filter-atom", PETTA_ARITY(2)},
    {"current-time", PETTA_ARITY(0)},
    {"format-time", PETTA_ARITY(1)},
    {"library", PETTA_ARITY(1) | PETTA_ARITY(2)},
    {"exists_file", PETTA_ARITY(0)},
    {"import_prolog_function", PETTA_ARITY(1)},
    {"Predicate", PETTA_ARITY(1)},
    {"callPredicate", PETTA_ARITY(1)},
    {"assertaPredicate", PETTA_ARITY(1)},
    {"assertzPredicate", PETTA_ARITY(1)},
    {"retractPredicate", PETTA_ARITY(1)},
    {"add-translator-rule!", PETTA_ARITY(1)},
    {"remove-translator-rule!", PETTA_ARITY(1)},
    {"argv", PETTA_ARITY(1)},
};
#undef PETTA_ARITY

enum {
    PETTA_REGISTERED_BUILTIN_COUNT =
        sizeof(petta_registered_builtins) /
        sizeof(petta_registered_builtins[0]),
};

enum { PETTA_REGISTERED_BUILTIN_HASH_CAP = 1024u };

static uint16_t g_petta_registered_name_slots[PETTA_REGISTERED_BUILTIN_HASH_CAP];
static pthread_once_t g_petta_registered_name_once = PTHREAD_ONCE_INIT;

static inline uint32_t petta_registered_name_hash_span(const char *s, size_t len) {
    uint32_t h = 2166136261u;
    for (size_t i = 0u; i < len; i++) {
        h ^= (uint32_t)(unsigned char)s[i];
        h *= 16777619u;
    }
    return h;
}

static void petta_registered_name_table_init(void) {
    uint32_t mask = PETTA_REGISTERED_BUILTIN_HASH_CAP - 1u;
    for (size_t i = 0u; i < PETTA_REGISTERED_BUILTIN_COUNT; i++) {
        const char *name = petta_registered_builtins[i].name;
        uint32_t slot = petta_registered_name_hash_span(name, strlen(name)) & mask;
        while (g_petta_registered_name_slots[slot] != 0u) {
            uint16_t existing = (uint16_t)(g_petta_registered_name_slots[slot] - 1u);
            if (strcmp(petta_registered_builtins[existing].name, name) == 0) {
                g_petta_registered_name_slots[slot] = (uint16_t)(i + 1u);
                goto next_builtin;
            }
            slot = (slot + 1u) & mask;
        }
        g_petta_registered_name_slots[slot] = (uint16_t)(i + 1u);
next_builtin:;
    }
}

typedef struct {
    const SymbolTable *table;
    uint64_t table_instance_id;
    /* Per-SymbolId lazy cache: 0 = uncached, 1 = not a registered builtin,
     * arities + 2 = registered builtin. Every repeated dispatch hits in one load
     * without interning unused builtin names into g_symbols. */
    uint32_t *by_id;
    SymbolId by_id_cap;
    bool registered_cleanup;
} PeTTaRegisteredBuiltins;

static _Thread_local PeTTaRegisteredBuiltins g_petta_registered_builtins;
static pthread_key_t g_petta_registered_builtins_key;
static pthread_once_t g_petta_registered_builtins_once = PTHREAD_ONCE_INIT;
static int g_petta_registered_builtins_key_error;

static void petta_registered_builtins_thread_exit(void *context) {
    PeTTaRegisteredBuiltins *set = context;
    free(set->by_id);
    memset(set, 0, sizeof(*set));
}

static void petta_registered_builtins_key_init(void) {
    g_petta_registered_builtins_key_error = pthread_key_create(
        &g_petta_registered_builtins_key, petta_registered_builtins_thread_exit);
}

static bool petta_registered_builtins_register(void) {
    return pthread_once(&g_petta_registered_builtins_once,
                         petta_registered_builtins_key_init) == 0 &&
        !g_petta_registered_builtins_key_error &&
        pthread_setspecific(g_petta_registered_builtins_key,
                             &g_petta_registered_builtins) == 0;
}

static bool petta_registered_name_lookup(const char *name, size_t len,
                                         uint16_t *arities) {
    pthread_once(&g_petta_registered_name_once, petta_registered_name_table_init);
    uint32_t mask = PETTA_REGISTERED_BUILTIN_HASH_CAP - 1u;
    uint32_t slot = petta_registered_name_hash_span(name, len) & mask;
    for (;;) {
        uint16_t entry = g_petta_registered_name_slots[slot];
        if (entry == 0u)
            return false;
        const char *candidate = petta_registered_builtins[entry - 1u].name;
        if (strlen(candidate) == len && memcmp(candidate, name, len) == 0) {
            if (arities)
                *arities = petta_registered_builtins[entry - 1u].arities;
            return true;
        }
        slot = (slot + 1u) & mask;
    }
}

bool petta_semantics_registered_builtin_arities(SymbolId symbol,
                                                uint16_t *arities) {
    if (!g_symbols || symbol == SYMBOL_ID_NONE)
        return false;
    PeTTaRegisteredBuiltins *set = &g_petta_registered_builtins;
    uint64_t table_instance_id = symbol_table_instance_id(g_symbols);
    if (__builtin_expect(set->table != g_symbols ||
                         set->table_instance_id != table_instance_id, 0)) {
        if (set->by_id && set->by_id_cap != 0u)
            memset(set->by_id, 0, (size_t)set->by_id_cap * sizeof(*set->by_id));
        set->table = g_symbols;
        set->table_instance_id = table_instance_id;
    }
    if (symbol < set->by_id_cap) {
        uint32_t cached = set->by_id[symbol];
        if (cached != 0u) {
            if (cached == 1u)
                return false;
            if (arities)
                *arities = (uint16_t)(cached - 2u);
            return true;
        }
    }
    const char *name = symbol_bytes(g_symbols, symbol);
    if (!name)
        return false;
    uint16_t found_arities = 0u;
    bool found = petta_registered_name_lookup(
        name, (size_t)symbol_len(g_symbols, symbol), &found_arities);
    if (symbol < (SymbolId)(1u << 20)) {
        if (symbol >= set->by_id_cap) {
            SymbolId next_cap = set->by_id_cap ? set->by_id_cap : 256u;
            while (next_cap <= symbol)
                next_cap *= 2u;
            uint32_t *grown = realloc(set->by_id, (size_t)next_cap * sizeof(*grown));
            if (grown) {
                memset(grown + set->by_id_cap, 0,
                       (size_t)(next_cap - set->by_id_cap) * sizeof(*grown));
                set->by_id = grown;
                set->by_id_cap = next_cap;
                if (!set->registered_cleanup) {
                    if (petta_registered_builtins_register()) {
                        set->registered_cleanup = true;
                    } else {
                        free(set->by_id);
                        set->by_id = NULL;
                        set->by_id_cap = 0u;
                    }
                }
            }
        }
        if (symbol < set->by_id_cap)
            set->by_id[symbol] = found ? ((uint32_t)found_arities + 2u) : 1u;
    }
    if (found && arities)
        *arities = found_arities;
    return found;
}

/* A registered name's answer about `supplied` arguments, read from the bits
 * of its recorded arities (RegisteredArity.answer_mask). */
PeTTaNamedArity petta_semantics_registered_named_arity(
    uint16_t arities, CettaExprLen supplied) {
    enum { WIDTH = 16u };
    PeTTaNamedArity info = {.known = true};
    if (supplied >= WIDTH) {
        info.smaller = arities != 0u;
        return info;
    }
    unsigned count = (unsigned)supplied;
    info.exact = ((arities >> count) & 1u) != 0u;
    info.larger = (arities >> (count + 1u)) != 0u;
    info.smaller = (arities & ((1u << count) - 1u)) != 0u;
    return info;
}

bool petta_semantics_registered_builtin(SymbolId symbol) {
    return petta_semantics_registered_builtin_arities(symbol, NULL);
}

size_t petta_semantics_registered_builtin_count(void) {
    return PETTA_REGISTERED_BUILTIN_COUNT;
}

const char *petta_semantics_registered_builtin_name(size_t index) {
    return index < PETTA_REGISTERED_BUILTIN_COUNT
        ? petta_registered_builtins[index].name : NULL;
}

__thread PeTTaFunctionTable *g_petta_function_table;

void petta_semantics_select_function_table(PeTTaFunctionTable *table) {
    g_petta_function_table = table;
}

/* The heads SWI-PeTTa's translator reads as its own syntax before it asks
 * fun/1 whether a head is a function (translate_expr). */
bool petta_semantics_translator_syntax_head(SymbolId head) {
    static const char *const names[] = {
        "superpose", "collapse", "cut", "hyperpose", "if", "case", "once",
        "prog1", "progn", "test", "transaction", "with_mutex", "and-then",
        "or-else", "let", "let*", "chain", "forall", "foldall",
        "foldl-atom", "map-atom", "filter-atom", "|->", "add-atom",
        "remove-atom", "match", "eval", "reduce", "call", "catch", "quote",
        "sealed", "translatePredicate",
    };
    const char *name = symbol_bytes(g_symbols, head);
    for (size_t index = 0u; name && index < sizeof(names) / sizeof(names[0]);
         index++)
        if (strcmp(names[index], name) == 0)
            return true;
    return false;
}

bool petta_semantics_withdrawn_function_search(
        const PeTTaWithdrawnFunctions *withdrawn, SymbolId head) {
    size_t low = 0u, high = withdrawn->count;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (withdrawn->heads[middle] < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low < withdrawn->count && withdrawn->heads[low] == head;
}

bool petta_semantics_withdraws_read_head_slow(
        const PeTTaWithdrawnFunctions *withdrawn, const SymbolId *heads,
        uint32_t count, bool complete) {
    if (!complete)
        return true;
    for (uint32_t index = 0u; index < count; index++)
        if (petta_semantics_withdrawn_function_search(withdrawn, heads[index]) &&
            !petta_semantics_translator_syntax_head(heads[index]))
            return true;
    return false;
}

bool petta_semantics_static_builtin_definition(
    SymbolId symbol, CettaExprLen input_arity) {
    /* get-type/2 is declared dynamic; the other registered prelude
     * predicates are static. Arity belongs to the predicate, not its name. */
    if (symbol == g_builtin_syms.get_type)
        return false;
    /* chain/3 is translator syntax. The one-input spelling instead
     * collides with the imported CLPFD chain/2 predicate. */
    if (symbol == g_builtin_syms.chain)
        return input_arity == 1u;
    uint16_t arities = 0u;
    return input_arity < 16u &&
        petta_semantics_registered_builtin_arities(symbol, &arities) &&
        (arities & (uint16_t)(1u << input_arity)) != 0u;
}

Atom *petta_semantics_builtin_definition_error(
    Arena *arena, SymbolId symbol, CettaExprLen input_arity) {
    if (!arena ||
        !petta_semantics_static_builtin_definition(symbol, input_arity))
        return NULL;
    return petta_static_procedure_error_with_context(
        arena, symbol == g_builtin_syms.chain ? "clpfd" : NULL,
        symbol, (int64_t)input_arity + 1, "assertz", 2);
}

/* SWI-PeTTa's get-metatype/2: a truth value is Grounded, and so is an atom
 * that names a registered function (fun/1); any other atom is a Symbol. */
Atom *petta_semantics_symbol_metatype(Arena *arena, SymbolId symbol,
                                      bool registered) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    bool grounded = symbol == ids->true_text || symbol == ids->false_text ||
        symbol == g_builtin_syms.true_text ||
        symbol == g_builtin_syms.false_text ||
        ((registered || petta_semantics_registered_builtin(symbol)) &&
         !petta_semantics_function_withdrawn(symbol));
    return grounded ? atom_grounded_type(arena) : atom_symbol_type(arena);
}

bool petta_semantics_truth_value(const Atom *atom, bool *value) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!atom || !value)
        return false;
    if (atom->kind == ATOM_SYMBOL && atom_symbol_current_id(atom) == ids->true_text) {
        *value = true;
        return true;
    }
    if (atom->kind == ATOM_SYMBOL && atom_symbol_current_id(atom) == ids->false_text) {
        *value = false;
        return true;
    }
    if (atom->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(atom) == g_builtin_syms.true_text) {
        *value = true;
        return true;
    }
    if (atom->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(atom) == g_builtin_syms.false_text) {
        *value = false;
        return true;
    }
    if (atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_BOOL) {
        *value = atom->ground.bval;
        return true;
    }
    return false;
}

Atom *petta_semantics_success_value(Arena *arena) {
    return petta_semantics_boolean_value(arena, true);
}

Atom *petta_semantics_boolean_value(Arena *arena, bool value) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return arena && ids->table
        ? atom_symbol_id(
              arena, value ? ids->true_text : ids->false_text)
        : NULL;
}

static const char *petta_semantics_path_component(
    const Atom *atom) {
    if (!atom)
        return NULL;
    if (atom->kind == ATOM_SYMBOL)
        return atom_symbol_bytes(atom);
    if (atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_STRING) {
        return atom->ground.sval;
    }
    return NULL;
}

bool petta_semantics_library_reference(
    const Atom *atom, PeTTaLibraryReference *reference) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (reference) {
        reference->kind = PETTA_LIBRARY_REFERENCE_NONE;
        reference->root = NULL;
        reference->member = NULL;
    }
    if (!atom || !reference || !ids->table ||
        atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        !atom_is_symbol_id(atom->expr.elems[0], ids->library)) {
        return false;
    }
    if (atom->expr.len == 2u) {
        reference->member = petta_semantics_path_component(
            atom->expr.elems[1]);
        if (!reference->member)
            return false;
        reference->kind = PETTA_LIBRARY_REFERENCE_STANDARD;
        return true;
    }
    if (atom->expr.len == 3u) {
        reference->root = petta_semantics_path_component(
            atom->expr.elems[1]);
        reference->member = petta_semantics_path_component(
            atom->expr.elems[2]);
        if (!reference->root || !reference->member)
            return false;
        reference->kind = PETTA_LIBRARY_REFERENCE_ROOTED;
        return true;
    }
    return false;
}

bool petta_semantics_import_batch(const Atom *atom,
    Atom *const **members, CettaExprLen *count) {
    PeTTaLibraryReference reference;
    if (!atom || atom->kind != ATOM_EXPR ||
        petta_semantics_library_reference(atom, &reference))
        return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        const Atom *member = atom->expr.elems[i];
        if (!petta_semantics_path_component(member) &&
            !petta_semantics_library_reference(member, &reference))
            return false;
    }
    *members = atom->expr.elems;
    *count = atom->expr.len;
    return true;
}

bool petta_semantics_library_path_effect(
    const Atom *atom, PeTTaLibraryPathEffect *effect) {
    if (effect) {
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_NONE;
        effect->path = NULL;
    }
    if (!atom || !effect || atom->kind != ATOM_EXPR ||
        atom->expr.len != 2u || !atom->expr.elems[0] ||
        atom->expr.elems[0]->kind != ATOM_SYMBOL) {
        return false;
    }

    switch (petta_semantics_form(atom_symbol_current_id(atom->expr.elems[0]))) {
    case PETTA_FORM_ASSERTA_PREDICATE:
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_PREPEND;
        break;
    case PETTA_FORM_ASSERTZ_PREDICATE:
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_APPEND;
        break;
    case PETTA_FORM_RETRACT_PREDICATE:
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_RETRACT_FIRST;
        break;
    default:
        return false;
    }

    /* The argument is a value, the compound library_path(Path) its
     * Predicate named. */
    Atom *body = NULL;
    if (!atom_petta_prolog_compound_body(atom->expr.elems[1], &body) ||
        !body || body->kind != ATOM_EXPR || body->expr.len != 2u ||
        !body->expr.elems[0] || body->expr.elems[0]->kind != ATOM_SYMBOL ||
        !symbol_eq_cstr(
            g_symbols, atom_symbol_current_id(body->expr.elems[0]), "library_path")) {
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_NONE;
        return false;
    }
    effect->path = petta_semantics_path_component(body->expr.elems[1]);
    if (!effect->path) {
        effect->kind = PETTA_LIBRARY_PATH_EFFECT_NONE;
        return false;
    }
    return true;
}

PeTTaCountConsumer petta_semantics_count_consumer(SymbolId head) {
    if (head == SYMBOL_ID_NONE)
        return PETTA_COUNT_CONSUMER_NONE;
    if (petta_semantics_form(head) == PETTA_FORM_LENGTH)
        return PETTA_COUNT_CONSUMER_FORM;
    if (head == g_builtin_syms.size_atom || head == g_builtin_syms.size)
        return PETTA_COUNT_CONSUMER_BUILTIN;
    return PETTA_COUNT_CONSUMER_NONE;
}

/* Nothing HEAD is or gives can be applied: what it heads is a tuple. */
static bool petta_semantics_heads_tuple(const Atom *head) {
    if (head->kind == ATOM_GROUNDED)
        return atom_is_number(head) || head->ground.gkind == GV_STRING;
    return head->kind == ATOM_EXPR &&
        (head->expr.len == 0u ||
         (head->expr.len == 2u &&
          petta_semantics_count_consumer(atom_head_symbol_id(head)) !=
              PETTA_COUNT_CONSUMER_NONE));
}

/* What the control forms PeTTa and HE share do with an argument; false of any
 * other head.  A pattern is held in both. */
static bool petta_semantics_control_argument_use(
    SymbolId head, CettaExprLen arity, CettaExprIndex argument,
    CettaArgumentUse *use) {
    if (head == g_builtin_syms.quote || head == g_builtin_syms.return_text)
        *use = CETTA_ARGUMENT_HELD;
    else if (head == g_builtin_syms.let && arity == 3u)
        *use = argument == 1u ? CETTA_ARGUMENT_HELD : CETTA_ARGUMENT_RUNS;
    else if (head == g_builtin_syms.let_star && arity == 2u)
        *use = argument == 1u ? CETTA_ARGUMENT_PAIRS : CETTA_ARGUMENT_RUNS;
    else if (head == g_builtin_syms.case_text && arity == 2u)
        *use = argument == 2u ? CETTA_ARGUMENT_PAIRS : CETTA_ARGUMENT_RUNS;
    else if ((head == g_builtin_syms.if_text && (arity == 2u || arity == 3u)) ||
             ((head == g_builtin_syms.collapse || head == g_builtin_syms.once) &&
              arity == 1u))
        *use = CETTA_ARGUMENT_RUNS;
    else
        return false;
    return true;
}

CettaArgumentUse petta_semantics_argument_use(
    Space *space, const Atom *call, CettaExprIndex argument) {
    Atom *head = call->expr.elems[0];
    CettaExprLen arity = call->expr.len - 1u;
    if (atom_is_list_form(call))
        return CETTA_ARGUMENT_HELD;     /* a value, whatever stands in it */
    if (argument == 0u)
        return CETTA_ARGUMENT_RUNS;
    if (head->kind != ATOM_SYMBOL)
        return petta_semantics_heads_tuple(head)
            ? CETTA_ARGUMENT_RUNS : CETTA_ARGUMENT_HELD;
    SymbolId id = atom_symbol_current_id(head);
    CettaArgumentUse use;
    if (petta_semantics_control_argument_use(id, arity, argument, &use))
        return use;
    /* The atom a space is given or loses, and the pattern it is asked. */
    if (id == g_builtin_syms.add_atom || id == g_builtin_syms.remove_atom ||
        id == g_builtin_syms.match)
        return argument == 2u ? CETTA_ARGUMENT_HELD : CETTA_ARGUMENT_RUNS;
    if (petta_semantics_grounded_type_pure(id))
        return CETTA_ARGUMENT_RUNS;
    bool library = false;
    PeTTaForm form = petta_semantics_form_and_native_library(id, &library);
    if (library || form == PETTA_FORM_LAMBDA || form == PETTA_FORM_PREDICATE)
        return CETTA_ARGUMENT_HELD;
    if (!space_head_has_arrow_signature(space, id, arity))
        return CETTA_ARGUMENT_RUNS;
    Arena scratch;
    arena_init_detached(&scratch);
    use = petta_semantics_parameter_declared_atom(
              space, &scratch, head, arity, argument - 1u)
        ? CETTA_ARGUMENT_HELD : CETTA_ARGUMENT_RUNS;
    arena_free(&scratch);
    return use;
}

CettaArgumentUse petta_semantics_typed_argument_use(
    Space *space, const Atom *call, CettaExprIndex argument) {
    Atom *head = call->expr.elems[0];
    CettaExprLen arity = call->expr.len - 1u;
    if (head->kind != ATOM_SYMBOL)
        return petta_semantics_heads_tuple(head)
            ? CETTA_ARGUMENT_RUNS : CETTA_ARGUMENT_HELD;
    if (argument == 0u)
        return CETTA_ARGUMENT_HELD;
    CettaArgumentUse use;
    if (petta_semantics_control_argument_use(
            atom_symbol_current_id(head), arity, argument, &use))
        return use;
    Arena scratch;
    arena_init_detached(&scratch);
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, &scratch, head, &types);
    use = CETTA_ARGUMENT_RUNS;
    for (uint32_t t = 0u; t < count && use == CETTA_ARGUMENT_RUNS; t++) {
        const Atom *type = types[t];
        if (type->kind != ATOM_EXPR || type->expr.len < 2u ||
            !atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow))
            continue;
        Atom *domain = type->expr.len == arity + 2u
            ? type->expr.elems[argument] : NULL;
        if (domain && domain->kind == ATOM_EXPR && domain->expr.len == 3u &&
            atom_is_symbol_id(domain->expr.elems[0], g_builtin_syms.colon))
            domain = domain->expr.elems[2];
        if (!domain || atom_is_meta_type(domain))
            use = CETTA_ARGUMENT_HELD;
    }
    free(types);
    arena_free(&scratch);
    return use;
}

bool petta_semantics_match_existence_observer_shape(
    const Atom *expression, SymbolId primary_reify) {
    if (!expression || expression->kind != ATOM_EXPR ||
        expression->expr.len != 3u ||
        !atom_is_symbol_id(expression->expr.elems[0],
                           g_builtin_syms.op_eq)) {
        return false;
    }
    const Atom *observed = NULL;
    if (expression->expr.elems[1] &&
        expression->expr.elems[1]->kind == ATOM_EXPR &&
        expression->expr.elems[1]->expr.len == 0u) {
        observed = expression->expr.elems[2];
    } else if (expression->expr.elems[2] &&
               expression->expr.elems[2]->kind == ATOM_EXPR &&
               expression->expr.elems[2]->expr.len == 0u) {
        observed = expression->expr.elems[1];
    }
    const Atom *reify = observed && observed->kind == ATOM_EXPR &&
            observed->expr.len == 2u
        ? observed->expr.elems[0] : NULL;
    if (!reify || reify->kind != ATOM_SYMBOL ||
        (atom_symbol_current_id(reify) != primary_reify &&
         atom_symbol_current_id(reify) != g_builtin_syms.collapse)) {
        return false;
    }
    const Atom *once = observed->expr.elems[1];
    const Atom *match = once && once->kind == ATOM_EXPR &&
            once->expr.len == 2u &&
            atom_is_symbol_id(once->expr.elems[0], g_builtin_syms.once)
        ? once->expr.elems[1] : NULL;
    return match && match->kind == ATOM_EXPR &&
        match->expr.len == 4u &&
        atom_is_symbol_id(match->expr.elems[0], g_builtin_syms.match);
}

/* Whether ATOM is what an existence observer compares with: (), or the
 * integer 0 a count meets (*COUNTED). */
static bool petta_semantics_existence_against(const Atom *atom,
                                              bool *counted) {
    *counted = atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT &&
        atom->ground.ival == 0;
    return *counted || (atom->kind == ATOM_EXPR && atom->expr.len == 0u);
}

bool petta_semantics_existence_view(const Atom *expression,
                                    SymbolId primary_reify,
                                    PeTTaExistenceView *view) {
    if (!expression || expression->kind != ATOM_EXPR ||
        expression->expr.len != 3u ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    bool counted = false;
    if (!petta_semantics_existence_against(expression->expr.elems[1],
                                           &counted) &&
        !petta_semantics_existence_against(expression->expr.elems[2],
                                           &counted))
        return false;
    SymbolId head = atom_symbol_current_id(expression->expr.elems[0]);
    bool negated = head != g_builtin_syms.op_eq;
    if (negated && head != petta_symbol_ids()->not_equal)
        return false;
    for (CettaExprIndex side = 1u; side <= 2u; side++) {
        const Atom *observed = expression->expr.elems[side];
        if (!petta_semantics_existence_against(
                expression->expr.elems[3u - side], &counted))
            continue;
        const Atom *reified = observed;
        if (counted) {
            if (observed->kind != ATOM_EXPR || observed->expr.len != 2u ||
                !atom_is_symbol_id(observed->expr.elems[0],
                                   g_builtin_syms.size_atom))
                continue;
            reified = observed->expr.elems[1];
        }
        if (reified->kind != ATOM_EXPR || reified->expr.len != 2u ||
            reified->expr.elems[0]->kind != ATOM_SYMBOL ||
            (atom_symbol_current_id(reified->expr.elems[0]) != primary_reify &&
             atom_symbol_current_id(reified->expr.elems[0]) !=
                 g_builtin_syms.collapse))
            continue;
        const Atom *match = reified->expr.elems[1];
        bool once = match->kind == ATOM_EXPR && match->expr.len == 2u &&
            atom_is_symbol_id(match->expr.elems[0], g_builtin_syms.once);
        if (once)
            match = match->expr.elems[1];
        if (match->kind != ATOM_EXPR || match->expr.len != 4u ||
            !atom_is_symbol_id(match->expr.elems[0], g_builtin_syms.match))
            continue;
        if (view)
            *view = (PeTTaExistenceView){
                .observed = side, .counted = counted, .once = once,
                .negated = negated, .match = match,
            };
        return true;
    }
    return false;
}

bool petta_semantics_is_value_let(SymbolId head) {
    return petta_semantics_form(head) == PETTA_FORM_VALUE_LET;
}

bool petta_semantics_is_value_chain(SymbolId head) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return ids->table && head == ids->value_chain;
}

static Atom *petta_semantics_lower_shared_atom_rec(
    Arena *arena, Atom *atom) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!arena || !atom || !ids->table ||
        atom->kind != ATOM_EXPR || atom->expr.len == 0u) {
        return atom;
    }
    if (atom_is_symbol_id(
            atom->expr.elems[0], g_builtin_syms.quote)) {
        return atom;
    }

    Atom **rewritten = NULL;
    for (CettaExprIndex index = 0u;
         index < atom->expr.len; index++) {
        Atom *original = atom->expr.elems[index];
        Atom *next = original;
        if (index == 0u && original->kind == ATOM_SYMBOL) {
            if (atom_symbol_current_id(original) == g_builtin_syms.let) {
                next = atom_symbol_id(arena, ids->value_let);
            } else if (atom_symbol_current_id(original) == g_builtin_syms.chain) {
                next = atom_symbol_id(arena, ids->value_chain);
            }
        } else {
            next = petta_semantics_lower_shared_atom_rec(
                arena, original);
        }
        if (!rewritten && next != original) {
            rewritten = arena_alloc(
                arena, sizeof(*rewritten) * atom->expr.len);
            for (CettaExprIndex prefix = 0u;
                 prefix < index; prefix++) {
                rewritten[prefix] = atom->expr.elems[prefix];
            }
        }
        if (rewritten)
            rewritten[index] = next;
    }
    return rewritten
        ? atom_expr(arena, rewritten, atom->expr.len)
        : atom;
}

Atom *petta_semantics_lower_shared_atom(
    Arena *arena, Atom *atom) {
    return petta_semantics_lower_shared_atom_rec(arena, atom);
}

Atom *petta_semantics_value_let_symbol(Arena *arena) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return atom_symbol_id(arena, ids->value_let);
}

static Atom *petta_sequence_lower(
    Arena *arena, Atom *form, CettaControlOperationPlan plan) {
    CettaExprLen nargs = form->expr.len - 1u;
    if (nargs == 0u)
        return atom_petta_no_result(arena);
    if (nargs == 1u)
        return form->expr.elems[1];
    bool return_first = plan.operation == CETTA_CONTROL_SEQUENCE_FIRST;
    Atom *saved = return_first
        ? atom_var_with_id(arena, "__petta_prog1_result", fresh_var_id()) : NULL;
    Atom *body = return_first
        ? atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.quote), saved)
        : form->expr.elems[nargs];
    for (CettaExprIndex child = return_first ? nargs : nargs - 1u; child > 0u; child--) {
        Atom *destination = return_first && child == 1u
            ? saved : atom_var_with_id(arena, "__petta_sequence", fresh_var_id());
        Atom *fields[] = {petta_semantics_value_let_symbol(arena), destination,
            form->expr.elems[child], body};
        body = atom_expr(arena, fields, 4u);
    }
    return body;
}

static Atom *petta_foldall_lower(Arena *arena, Atom *form) {
    if (form->expr.len != 4u)
        return NULL;
    Atom *acc = atom_var_with_id(
        arena, "__petta_fold_acc", fresh_var_id());
    Atom *item = atom_var_with_id(
        arena, "__petta_fold_item", fresh_var_id());
    Atom *raw_item = atom_var_with_id(
        arena, "__petta_fold_raw_item", fresh_var_id());
    /* PeTTa's aggregate goal calls reduce/2 for every yielded occurrence.
     * SWI foldall/4 calls the closure as call(Op, State0, State) after the
     * closure has already captured the yielded value, so the step is
     * (function item accumulator).  The chain normalizes that value before
     * the fold algebra observes it. */
    Atom *demanded_item = atom_expr2(
        arena,
        atom_symbol_id(arena, g_builtin_syms.eval),
        raw_item);
    Atom *stream_elems[4] = {
        atom_symbol_id(arena, g_builtin_syms.chain),
        form->expr.elems[2],
        raw_item,
        demanded_item,
    };
    Atom *stream = atom_expr(arena, stream_elems, 4u);
    Atom *step = atom_expr3(
        arena, form->expr.elems[1], item, acc);
    Atom *elems[6] = {
        atom_symbol_id(arena, g_builtin_syms.fold),
        stream,
        form->expr.elems[3],
        acc,
        item,
        step,
    };
    return atom_expr(arena, elems, 6u);
}

static Atom *petta_maplist_lower(Arena *arena, Atom *form) {
    if (form->expr.len != 3u)
        return NULL;
    Atom *item = atom_var_with_id(
        arena, "__petta_map_item", fresh_var_id());
    Atom *body = atom_expr2(
        arena, form->expr.elems[1], item);
    Atom *elements[4] = {
        atom_symbol_id(arena, g_builtin_syms.map_atom),
        form->expr.elems[2],
        item,
        body,
    };
    return atom_expr(arena, elements, 4u);
}

static Atom *petta_map_atom_lower(Arena *arena, Atom *form) {
    if (form->expr.len != 3u)
        return NULL;
    Atom *item = atom_var_with_id(
        arena, "__petta_map_item", fresh_var_id());
    Atom *body = atom_expr2(
        arena, form->expr.elems[2], item);
    Atom *elements[4] = {
        atom_symbol_id(arena, g_builtin_syms.map_atom),
        form->expr.elems[1],
        item,
        body,
    };
    return atom_expr(arena, elements, 4u);
}

static Atom *petta_eager_binary_lower(
    Arena *arena, Atom *form, SymbolId target) {
    if (form->expr.len != 3u)
        return NULL;
    Atom *left = atom_var_with_id(
        arena, "__petta_binary_left", fresh_var_id());
    Atom *right = atom_var_with_id(
        arena, "__petta_binary_right", fresh_var_id());
    Atom *call = atom_expr3(
        arena, atom_symbol_id(arena, target), left, right);
    Atom *right_let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        right,
        form->expr.elems[2],
        call,
    };
    Atom *right_let = atom_expr(arena, right_let_elems, 4u);
    Atom *left_let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        left,
        form->expr.elems[1],
        right_let,
    };
    return atom_expr(arena, left_let_elems, 4u);
}

static Atom *petta_eager_unary_lower(
    Arena *arena, Atom *form, SymbolId target) {
    if (form->expr.len != 2u)
        return NULL;
    Atom *value = atom_var_with_id(
        arena, "__petta_unary_value", fresh_var_id());
    Atom *call = atom_expr2(
        arena, atom_symbol_id(arena, target), value);
    Atom *let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        value,
        form->expr.elems[1],
        call,
    };
    return atom_expr(arena, let_elems, 4u);
}

static Atom *petta_stream_emit_value(
    Arena *arena, Atom *computation) {
    Atom *items = atom_var_with_id(
        arena, "__petta_stream_items", fresh_var_id());
    Atom *emit = atom_expr2(
        arena, atom_symbol_id(arena, g_builtin_syms.superpose), items);
    Atom *let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        items,
        computation,
        emit,
    };
    return atom_expr(arena, let_elems, 4u);
}

/* `(unique X)` and `(alpha-unique X)` answer the collected answers of X
 * with repeats removed, the first occurrence kept: by equality or by alpha
 * equivalence. */
static Atom *petta_stream_unary_lower(
    Arena *arena, Atom *form, SymbolId aggregate, SymbolId reify_head) {
    if (form->expr.len != 2u)
        return NULL;
    Atom *reified = atom_expr2(
        arena, atom_symbol_id(arena, reify_head),
        form->expr.elems[1]);
    Atom *unique = atom_expr2(
        arena, atom_symbol_id(arena, aggregate), reified);
    return petta_stream_emit_value(arena, unique);
}

static bool petta_is_superpose_form(const Atom *atom) {
    return atom && atom->kind == ATOM_EXPR &&
           atom->expr.len > 0u &&
           atom_is_symbol_id(
               atom->expr.elems[0], g_builtin_syms.superpose);
}

static Atom *petta_stream_binary_lower(
    Arena *arena, Atom *form, SymbolId aggregate,
    SymbolId reify_head) {
    if (form->expr.len != 3u ||
        !petta_is_superpose_form(form->expr.elems[1]) ||
        !petta_is_superpose_form(form->expr.elems[2])) {
        return NULL;
    }
    Atom *left_computation = atom_expr2(
        arena, atom_symbol_id(arena, reify_head),
        form->expr.elems[1]);
    Atom *right_computation = atom_expr2(
        arena, atom_symbol_id(arena, reify_head),
        form->expr.elems[2]);
    Atom *left = atom_var_with_id(
        arena, "__petta_stream_left", fresh_var_id());
    Atom *right = atom_var_with_id(
        arena, "__petta_stream_right", fresh_var_id());
    Atom *combined = atom_expr3(
        arena, atom_symbol_id(arena, aggregate), left, right);
    Atom *emit = petta_stream_emit_value(arena, combined);
    Atom *right_let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        right,
        right_computation,
        emit,
    };
    Atom *right_let = atom_expr(
        arena, right_let_elems, 4u);
    Atom *left_let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        left,
        left_computation,
        right_let,
    };
    return atom_expr(arena, left_let_elems, 4u);
}

static Atom *petta_second_from_pair_lower(
    Arena *arena, Atom *form) {
    if (form->expr.len != 2u)
        return NULL;
    Atom *pair = atom_var_with_id(
        arena, "__petta_pair", fresh_var_id());
    Atom *index = atom_expr3(
        arena, atom_symbol_id(arena, g_builtin_syms.index_atom),
        pair, atom_int(arena, 1));
    Atom *let_elems[4] = {
        petta_semantics_value_let_symbol(arena),
        pair,
        form->expr.elems[1],
        index,
    };
    return atom_expr(arena, let_elems, 4u);
}

/* (forall G T) as SWI-PeTTa's translator states it.  T is evaluated once,
 * to the function F.  Then no answer V of the generator may fail the test,
 * where V passes when some answer of F applied to V is true (an application
 * with no answer, or with none that is true, fails).  The generator is G as
 * written, a G that is no application being the application of G to
 * nothing.  The search stops at the first V that fails, and binds nothing:
 *   (let F T
 *     (== () (collapse (once
 *       (let V G
 *         (let W (collapse (once (let R (reduce (F V)) (if R yes (empty)))))
 *           (if (== W ()) fails (empty)))))))) */
static Atom *petta_forall_lower(Arena *arena, Atom *form) {
    if (form->expr.len != 3u)
        return NULL;
    Atom *generator = form->expr.elems[1];
    if (generator->kind != ATOM_EXPR || generator->expr.len == 0u)
        generator = atom_expr(arena, &generator, 1u);
    Atom *function = atom_var_with_id(arena, "forall-test", fresh_var_id());
    Atom *value = atom_var_with_id(arena, "forall-value", fresh_var_id());
    Atom *truth = atom_var_with_id(arena, "forall-truth", fresh_var_id());
    Atom *passes = atom_var_with_id(arena, "forall-passes", fresh_var_id());
    Atom *equal = atom_symbol_id(arena, g_builtin_syms.op_eq);
    Atom *let = atom_symbol_id(arena, g_builtin_syms.let);
    Atom *when = atom_symbol_id(arena, g_builtin_syms.if_text);
    Atom *once = atom_symbol_id(arena, g_builtin_syms.once);
    Atom *collapse = atom_symbol_id(arena, g_builtin_syms.collapse);
    Atom *no_answer = atom_symbol_id(arena, g_builtin_syms.empty_form);
    Atom *nothing = no_answer ? atom_expr(arena, &no_answer, 1u) : NULL;
    Atom *unit = atom_unit(arena);
    if (!generator || !function || !value || !truth || !passes || !equal ||
        !let || !when || !once || !collapse || !nothing || !unit)
        return NULL;
    Atom *applied = atom_expr2(arena, function, value);
    Atom *test = applied
        ? atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.reduce),
                     applied)
        : NULL;
    Atom *witness[4] = {when, truth, atom_symbol(arena, "yes"), nothing};
    Atom *some_true[4] = {let, truth, test, atom_expr(arena, witness, 4u)};
    Atom *first_true = atom_expr2(arena, once, atom_expr(arena, some_true, 4u));
    Atom *witnessed = first_true ? atom_expr2(arena, collapse, first_true) : NULL;
    if (!test || !witnessed)
        return NULL;
    Atom *fails[4] = {
        when, atom_expr3(arena, equal, passes, unit),
        atom_symbol(arena, "forall-fails"), nothing,
    };
    Atom *judged[4] = {let, passes, witnessed, atom_expr(arena, fails, 4u)};
    Atom *each[4] = {let, value, generator, atom_expr(arena, judged, 4u)};
    Atom *first_failure = atom_expr2(arena, once, atom_expr(arena, each, 4u));
    Atom *failures = first_failure
        ? atom_expr2(arena, collapse, first_failure) : NULL;
    Atom *none = failures ? atom_expr3(arena, equal, unit, failures) : NULL;
    if (!none)
        return NULL;
    Atom *whole[4] = {let, function, form->expr.elems[2], none};
    return atom_expr(arena, whole, 4u);
}

Atom *petta_semantics_lower(
    Arena *arena, Atom *form, PeTTaForm kind, SymbolId reify_head) {
    if (!arena || !form || form->kind != ATOM_EXPR ||
        form->expr.len == 0u) {
        return NULL;
    }
    switch (kind) {
    case PETTA_FORM_TRACE: {
        if (form->expr.len != 3u)
            return NULL;
        /* The translator sequences printing before the body. Reuse the
         * same lowering as progn so failure, choices and caller bindings
         * remain owned by the existing continuation. */
        Atom *print = atom_expr2(
            arena, atom_symbol_id(arena, g_builtin_syms.println_bang),
            form->expr.elems[1]);
        Atom *sequence = atom_expr3(
            arena, atom_symbol_id(arena, petta_symbol_ids()->progn),
            print, form->expr.elems[2]);
        return petta_sequence_lower(arena, sequence,
            petta_semantics_elaborate_control(SYMBOL_ID_NONE, PETTA_FORM_PROGN, 2u));
    }
    case PETTA_FORM_AND_THEN:
    case PETTA_FORM_OR_ELSE: {
        /* (and-then A B) is (if A B false) and (or-else A B) is
         * (if A true B): A's answer decides, its bindings reach B, and B
         * runs only when A does not already decide the result. */
        if (form->expr.len != 3u)
            return NULL;
        bool and_then = kind == PETTA_FORM_AND_THEN;
        Atom *decided = petta_semantics_boolean_value(arena, !and_then);
        if (!decided)
            return NULL;
        Atom *if_elems[4] = {
            atom_symbol_id(arena, g_builtin_syms.if_text),
            form->expr.elems[1],
            and_then ? form->expr.elems[2] : decided,
            and_then ? decided : form->expr.elems[2],
        };
        return atom_expr(arena, if_elems, 4u);
    }
    case PETTA_FORM_PROGN:
    case PETTA_FORM_PROG1:
        return petta_sequence_lower(arena, form, petta_semantics_elaborate_control(
            SYMBOL_ID_NONE, kind, form->expr.len - 1u));
    case PETTA_FORM_FOLDALL:
        return petta_foldall_lower(arena, form);
    case PETTA_FORM_MAPLIST:
        return petta_maplist_lower(arena, form);
    case PETTA_FORM_MAP_ATOM:
        return petta_map_atom_lower(arena, form);
    case PETTA_FORM_FOLDL:
        return NULL;
    case PETTA_FORM_ID:
        return form->expr.len == 2u ? form->expr.elems[1] : NULL;
    case PETTA_FORM_APPEND:
        return petta_eager_binary_lower(
            arena, form, g_builtin_syms.union_atom);
    case PETTA_FORM_CONS:
        return petta_eager_binary_lower(
            arena, form, g_builtin_syms.cons_atom);
    case PETTA_FORM_STREAM_UNIQUE:
        return petta_stream_unary_lower(
            arena, form, g_builtin_syms.unique_atom, reify_head);
    case PETTA_FORM_STREAM_ALPHA_UNIQUE:
        return petta_stream_unary_lower(
            arena, form, petta_symbol_ids()->alpha_unique_atom, reify_head);
    case PETTA_FORM_STREAM_UNION:
        return petta_stream_binary_lower(
            arena, form, g_builtin_syms.union_atom, reify_head);
    case PETTA_FORM_STREAM_INTERSECTION:
        return petta_stream_binary_lower(
            arena, form, g_builtin_syms.intersection_atom, reify_head);
    case PETTA_FORM_STREAM_SUBTRACTION:
        return petta_stream_binary_lower(
            arena, form, g_builtin_syms.subtraction_atom, reify_head);
    case PETTA_FORM_LENGTH:
        return petta_eager_unary_lower(
            arena, form, g_builtin_syms.size_atom);
    case PETTA_FORM_FIRST_FROM_PAIR:
        return NULL;
    case PETTA_FORM_SECOND_FROM_PAIR:
        return petta_second_from_pair_lower(arena, form);
    case PETTA_FORM_CALL:
    case PETTA_FORM_EVAL:
    case PETTA_FORM_REDUCE:
    case PETTA_FORM_CATCH:
        return form->expr.len == 2u ? form->expr.elems[1] : NULL;
    case PETTA_FORM_FORALL:
        return petta_forall_lower(arena, form);
    case PETTA_FORM_NONE:
    case PETTA_FORM_TEST:
    case PETTA_FORM_IF:
    case PETTA_FORM_PREDICATE:
    case PETTA_FORM_TRANSLATE_PREDICATE:
    case PETTA_FORM_IMPORT_PROLOG_FUNCTION:
    case PETTA_FORM_PROCESS_METTA_STRING:
    case PETTA_FORM_CALL_PREDICATE:
    case PETTA_FORM_ASSERTA_PREDICATE:
    case PETTA_FORM_ASSERTZ_PREDICATE:
    case PETTA_FORM_RETRACT_PREDICATE:
    case PETTA_FORM_TABLED:
    case PETTA_FORM_TABLED_LATTICE:
    case PETTA_FORM_ADD_TRANSLATOR_RULE:
    case PETTA_FORM_REMOVE_TRANSLATOR_RULE:
    case PETTA_FORM_CUT:
    case PETTA_FORM_LAMBDA:
    case PETTA_FORM_LET:
    case PETTA_FORM_CHAIN:
    case PETTA_FORM_VALUE_LET:
    case PETTA_FORM_IS_VAR:
    case PETTA_FORM_IS_GROUND:
    case PETTA_FORM_IS_EXPR:
    case PETTA_FORM_IS_SPACE:
    case PETTA_FORM_IS_MEMBER:
    case PETTA_FORM_INTEGER_CONSTRAINT:
    case PETTA_FORM_IS_ALPHA_MEMBER:
    case PETTA_FORM_ALPHA_UNIQUE:
    case PETTA_FORM_LIST_TO_SET:
    case PETTA_FORM_EXCLUDE_ITEM:
    case PETTA_FORM_REPRA:
    case PETTA_FORM_SREAD:
    case PETTA_FORM_BIND_STATE:
    case PETTA_FORM_GET_STATE:
    case PETTA_FORM_CHANGE_STATE:
    case PETTA_FORM_NEW_STATE:
    case PETTA_FORM_MSORT:
        return NULL;
    }
    return NULL;
}

typedef enum {
    PETTA_TERM_VARIABLE = 0,
    PETTA_TERM_NUMBER = 1,
    PETTA_TERM_STRING = 2,
    PETTA_TERM_NIL = 3,
    PETTA_TERM_ATOM = 4,
    PETTA_TERM_COMPOUND = 5,
} PeTTaTermClass;

/* An empty list value, (LIST): the empty list of the list kind. */
static bool petta_order_empty_list_value(const Atom *atom) {
    return atom->kind == ATOM_EXPR && atom->expr.len == 1u &&
           atom_is_list(atom);
}

static PeTTaTermClass petta_term_class(const Atom *atom) {
    if (atom->kind == ATOM_VAR)
        return PETTA_TERM_VARIABLE;
    if (atom_is_number(atom))
        return PETTA_TERM_NUMBER;
    if (atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_STRING) {
        return PETTA_TERM_STRING;
    }
    if (atom->kind == ATOM_EXPR)
        return atom->expr.len && !petta_order_empty_list_value(atom)
            ? PETTA_TERM_COMPOUND : PETTA_TERM_NIL;
    return PETTA_TERM_ATOM;
}

static int petta_compare_u64(uint64_t left, uint64_t right) {
    return left < right ? -1 : left > right ? 1 : 0;
}

static int petta_compare_text(const char *left, size_t left_len,
                              const char *right, size_t right_len) {
    size_t shared = left_len < right_len ? left_len : right_len;
    int raw = memcmp(left, right, shared);
    if (!raw)
        raw = left_len < right_len ? -1 : left_len > right_len ? 1 : 0;
    return raw < 0 ? -1 : raw > 0 ? 1 : 0;
}

static const char *petta_known_atom_text(const Atom *atom, size_t *length) {
    if (atom->kind == ATOM_SYMBOL) {
        *length = atom_symbol_length(atom);
        return atom_symbol_bytes(atom);
    }
    if (atom->kind == ATOM_EXPR && atom->expr.len == 0u) {
        *length = 2u;
        return "[]";
    }
    if (atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_BOOL) {
        *length = atom->ground.bval ? 4u : 5u;
        return atom->ground.bval ? "true" : "false";
    }
    return NULL;
}

#if CETTA_BUILD_WITH_GMP
static bool petta_integer_to_mpz(const Atom *atom, mpz_t value) {
    if (atom->ground.gkind == GV_BIGINT)
        return atom_bigint_get_mpz(atom, value);
    if (atom->ground.gkind != GV_INT)
        return false;
    uint64_t magnitude = atom->ground.ival < 0
        ? (uint64_t)(-(atom->ground.ival + 1)) + 1u
        : (uint64_t)atom->ground.ival;
    mpz_import(value, 1u, -1, sizeof(magnitude), 0, 0, &magnitude);
    if (atom->ground.ival < 0)
        mpz_neg(value, value);
    return true;
}

static bool petta_exact_number_to_mpq(const Atom *atom, mpq_t value) {
    if (atom->ground.gkind == GV_RATIONAL)
        return atom_rational_get_mpq(atom, value);
    mpz_t integer;
    mpz_init(integer);
    bool converted = petta_integer_to_mpz(atom, integer);
    if (converted)
        mpq_set_z(value, integer);
    mpz_clear(integer);
    return converted;
}
#endif

static long double petta_number_to_long_double(const Atom *atom) {
    if (atom->ground.gkind == GV_INT)
        return (long double)atom->ground.ival;
    if (atom->ground.gkind == GV_FLOAT)
        return (long double)atom->ground.fval;
    if (atom->ground.gkind == GV_BIGINT)
        return strtold(atom_bigint_cstr(atom), NULL);
    const char *text = atom_rational_cstr(atom);
    const char *slash = text ? strchr(text, '/') : NULL;
    if (!slash)
        return 0.0L;
    long double numerator = strtold(text, NULL);
    long double denominator = strtold(slash + 1u, NULL);
    return numerator / denominator;
}

static int petta_compare_float_values(double left, double right) {
    bool left_nan = isnan(left);
    bool right_nan = isnan(right);
    if (left_nan || right_nan) {
        if (left_nan != right_nan)
            return left_nan ? -1 : 1;
        /* SWI orders two NaNs by their payloads: the value the bits have
         * with the exponent replaced by the bias (NaN_value in pl-write.c),
         * so only a NaN of the same bits is equal. */
        uint64_t a = 0u, b = 0u;
        memcpy(&a, &left, sizeof a);
        memcpy(&b, &right, sizeof b);
        if (a == b)
            return 0;
        a = (a & UINT64_C(0x800fffffffffffff)) | (UINT64_C(0x3ff) << 52);
        b = (b & UINT64_C(0x800fffffffffffff)) | (UINT64_C(0x3ff) << 52);
        double x = 0.0, y = 0.0;
        memcpy(&x, &a, sizeof x);
        memcpy(&y, &b, sizeof y);
        return x < y ? -1 : x > y ? 1 : 0;
    }
    if (left < right)
        return -1;
    if (left > right)
        return 1;
    if (signbit(left) != signbit(right))
        return signbit(left) ? -1 : 1;
    return 0;
}

static bool petta_compare_numbers(
    const Atom *left, const Atom *right, int *ordering) {
    bool left_float = left->ground.gkind == GV_FLOAT;
    bool right_float = right->ground.gkind == GV_FLOAT;
    if (left_float && right_float) {
        *ordering = petta_compare_float_values(
            left->ground.fval, right->ground.fval);
        return true;
    }
    /* Two machine integers, and a machine integer against a finite float,
     * compare without GMP; a float before an exact number of equal value,
     * as SWI orders them. */
    if (left->ground.gkind == GV_INT && right->ground.gkind == GV_INT) {
        *ordering = left->ground.ival < right->ground.ival ? -1
            : left->ground.ival > right->ground.ival ? 1 : 0;
        return true;
    }
    if ((left_float && right->ground.gkind == GV_INT) ||
        (right_float && left->ground.gkind == GV_INT)) {
        double floating =
            left_float ? left->ground.fval : right->ground.fval;
        if (!isnan(floating) && !isinf(floating)) {
            int64_t exact =
                left_float ? right->ground.ival : left->ground.ival;
            int exact_against_float =
                cetta_numeric_compare_int_with_double(exact, floating);
            *ordering = exact_against_float == 0
                ? (left_float ? -1 : 1)
                : (left_float ? -exact_against_float
                              : exact_against_float);
            return true;
        }
    }

#if CETTA_BUILD_WITH_GMP
    if (!left_float && !right_float) {
        mpq_t left_value;
        mpq_t right_value;
        mpq_inits(left_value, right_value, NULL);
        bool converted =
            petta_exact_number_to_mpq(left, left_value) &&
            petta_exact_number_to_mpq(right, right_value);
        if (converted)
            *ordering = mpq_cmp(left_value, right_value);
        mpq_clears(left_value, right_value, NULL);
        if (converted) {
            *ordering = *ordering < 0 ? -1 : *ordering > 0 ? 1 : 0;
            return true;
        }
    } else {
        const Atom *exact = left_float ? right : left;
        double floating =
            left_float ? left->ground.fval : right->ground.fval;
        if (isnan(floating)) {
            *ordering = left_float ? -1 : 1;
            return true;
        }
        if (isinf(floating)) {
            int exact_against_float = signbit(floating) ? 1 : -1;
            *ordering = left_float
                ? -exact_against_float
                : exact_against_float;
            return true;
        }
        mpq_t exact_value;
        mpq_t floating_value;
        mpq_inits(exact_value, floating_value, NULL);
        bool converted =
            petta_exact_number_to_mpq(exact, exact_value);
        if (converted)
            mpq_set_d(floating_value, floating);
        int exact_against_float = converted
            ? mpq_cmp(exact_value, floating_value)
            : 0;
        mpq_clears(exact_value, floating_value, NULL);
        if (converted) {
            exact_against_float =
                exact_against_float < 0
                    ? -1
                    : exact_against_float > 0 ? 1 : 0;
            if (exact_against_float == 0) {
                /* SWI orders a float before an exact number of equal value. */
                *ordering = left_float ? -1 : 1;
            } else {
                *ordering = left_float
                    ? -exact_against_float
                    : exact_against_float;
            }
            return true;
        }
    }
#endif

    long double left_value = petta_number_to_long_double(left);
    long double right_value = petta_number_to_long_double(right);
    if (left_value < right_value)
        *ordering = -1;
    else if (left_value > right_value)
        *ordering = 1;
    else if (left_float != right_float)
        *ordering = left_float ? -1 : 1;
    else
        *ordering = 0;
    return true;
}

static int petta_compare_grounded_atoms(
    const Atom *left, const Atom *right) {
    size_t left_len = 0u, right_len = 0u;
    const char *left_text = petta_known_atom_text(left, &left_len);
    const char *right_text = petta_known_atom_text(right, &right_len);
    if (left_text && right_text)
        return petta_compare_text(left_text, left_len, right_text, right_len);
    if (left_text != NULL)
        return -1;
    if (right_text != NULL)
        return 1;
    if (left->ground.gkind != right->ground.gkind) {
        return left->ground.gkind < right->ground.gkind ? -1 : 1;
    }
    switch (left->ground.gkind) {
    case GV_SPACE: {
        /* A space new-space made orders by its generated name, which reads
         * the program's structure and the seed (name_supply.h); every other
         * space comes first, by the serial it is given when made.  Neither
         * reads an address or the order threads ran in. */
        CettaGeneratedName left_name = {0}, right_name = {0};
        bool left_named = left->ground.ptr && space_generated_name &&
            space_generated_name(left->ground.ptr, &left_name);
        bool right_named = right->ground.ptr && space_generated_name &&
            space_generated_name(right->ground.ptr, &right_name);
        if (left_named != right_named)
            return left_named ? 1 : -1;
        if (left_named)
            return cetta_generated_name_compare(left_name, right_name);
        return petta_compare_u64(
            left->ground.ptr
                ? space_instance_id((const Space *)left->ground.ptr) : 0u,
            right->ground.ptr
                ? space_instance_id((const Space *)right->ground.ptr) : 0u);
    }
    case GV_STATE:
    case GV_CAPTURE:
    case GV_BINDINGS:
    case GV_FOREIGN:
    case GV_TERM_GRAPH:
        return petta_compare_u64(
            (uint64_t)(uintptr_t)left->ground.ptr,
            (uint64_t)(uintptr_t)right->ground.ptr);
    case GV_TENSOR:
        return cetta_dense_tensor_v1_compare(left->ground.ptr, right->ground.ptr);
    case GV_STRUCTURAL:
        return atom_structural_compare(left, right);
    case GV_SEAL:
        /* Seal objects order by their private identity key: the order is
         * consistent with identity equality and exposes no address. */
        return petta_compare_u64(atom_seal_identity(left),
                                 atom_seal_identity(right));
    case GV_PRIME_NEED_CAPABILITY:
        return petta_compare_u64(
            (uint64_t)(uintptr_t)left->ground.prime_need_capability,
            (uint64_t)(uintptr_t)right->ground.prime_need_capability);
    case GV_PRIME_CONTEXT:
        return petta_compare_u64(
            (uint64_t)(uintptr_t)left->ground.prime_context,
            (uint64_t)(uintptr_t)right->ground.prime_context);
    case GV_INTERNAL_TAG:
        return petta_compare_u64((uint64_t)left->ground.ival,
                                 (uint64_t)right->ground.ival);
    case GV_BOOL:
        return left->ground.bval == right->ground.bval
            ? 0
            : left->ground.bval ? 1 : -1;
    case GV_INT:
    case GV_FLOAT:
    case GV_BIGINT:
    case GV_RATIONAL:
    case GV_STRING:
        return 0;
    }
    return 0;
}

bool petta_semantics_term_compare_expression_boundary(
        bool nonempty, const Atom *leaf, int *ordering) {
    if (!leaf || !ordering || leaf->kind == ATOM_EXPR ||
        (leaf->kind != ATOM_VAR && leaf->kind != ATOM_SYMBOL &&
         leaf->kind != ATOM_GROUNDED))
        return false;
    PeTTaTermClass expression_class = nonempty
        ? PETTA_TERM_COMPOUND : PETTA_TERM_NIL;
    PeTTaTermClass leaf_class = petta_term_class(leaf);
    if (expression_class != leaf_class) {
        *ordering = expression_class < leaf_class ? -1 : 1;
        return true;
    }
    size_t length = 0u;
    const char *text = petta_known_atom_text(leaf, &length);
    *ordering = text ? petta_compare_text("[]", 2u, text, length) : -1;
    return true;
}

static bool petta_term_compare_leaf(
    const Atom *left, const Atom *right, int *ordering, bool structural) {
    if (structural) {
        if (left->kind != right->kind) {
            *ordering = left->kind < right->kind ? -1 : 1;
            return true;
        }
        if (left->kind == ATOM_EXPR) {
            if (left->expr.len && right->expr.len)
                return false;
            *ordering = petta_compare_u64(left->expr.len, right->expr.len);
            return true;
        }
        if (left->kind == ATOM_GROUNDED) {
            const GroundedKind kind = left->ground.gkind;
            if (kind != right->ground.gkind) {
                *ordering = kind < right->ground.gkind ? -1 : 1;
                return true;
            }
            if (kind == GV_BIGINT || kind == GV_RATIONAL) {
                const char *a = kind == GV_BIGINT ? atom_bigint_cstr(left) : atom_rational_cstr(left);
                const char *b = kind == GV_BIGINT ? atom_bigint_cstr(right) : atom_rational_cstr(right);
                if (!a || !b)
                    return false;
                *ordering = strcmp(a, b);
                return true;
            }
            if (kind == GV_FLOAT && isnan(left->ground.fval) && isnan(right->ground.fval)) {
                uint64_t a, b;
                memcpy(&a, &left->ground.fval, sizeof a);
                memcpy(&b, &right->ground.fval, sizeof b);
                *ordering = petta_compare_u64(a, b);
                return true;
            }
        }
    }
    PeTTaTermClass left_class = petta_term_class(left);
    PeTTaTermClass right_class = petta_term_class(right);
    if (left_class != right_class) {
        *ordering = left_class < right_class ? -1 : 1;
        return true;
    }

    switch (left_class) {
    case PETTA_TERM_VARIABLE:
        *ordering = var_id_cmp(left->var_id, right->var_id);
        return true;
    case PETTA_TERM_NUMBER:
        return petta_compare_numbers(left, right, ordering);
    case PETTA_TERM_STRING:
        *ordering = atom_string_compare(left, right);
        return true;
    case PETTA_TERM_NIL: {
        /* The empty expression, then the empty list value: two values
         * that never unify, ordered as their lists' ends are. */
        bool left_list = petta_order_empty_list_value(left);
        bool right_list = petta_order_empty_list_value(right);
        *ordering = left_list == right_list ? 0 : left_list ? 1 : -1;
        return true;
    }
    case PETTA_TERM_ATOM: {
        size_t left_len = 0u, right_len = 0u;
        const char *left_text = petta_known_atom_text(left, &left_len);
        const char *right_text = petta_known_atom_text(right, &right_len);
        if (left_text && right_text) {
            *ordering = petta_compare_text(left_text, left_len, right_text, right_len);
            return true;
        }
        if (left->kind == ATOM_GROUNDED &&
            right->kind == ATOM_GROUNDED) {
            *ordering = petta_compare_grounded_atoms(left, right);
            return true;
        }
        *ordering = left_text ? -1 : right_text ? 1 :
            left->kind < right->kind ? -1 :
            left->kind > right->kind ? 1 : 0;
        return true;
    }
    case PETTA_TERM_COMPOUND:
        return false;
    }
    return false;
}

typedef struct {
    const Atom *left;
    const Atom *right;
    /* A pending pair cannot justify skipping its descendants. */
    bool complete;
} PeTTaOrderPair;

/* One side of a pair of expressions as the order reads it.  A list in any
 * stored form (a list value, a list pattern, cons cells) is read through the
 * logical-list cursor, as the list it spells; any other expression as its
 * elements from the first, which is also what the cursor gives for one.  A
 * term so has one reading whatever it is compared with, and two stored forms
 * of one list read alike.
 *
 * SWI orders a list as nested pairs '[|]'(H, T).  Where one of two lists
 * that agree so far ends, its end meets the other's next pair: a variable,
 * [] and every atom stand before a pair, so the list that ends stands first,
 * whatever its end.  Where both end, the ends are compared as terms: a
 * variable before [], [] (the empty expression, then the empty list value)
 * by its class before the atoms after it, and two other ends as the terms
 * they are.  Positive: [0|T] < (0) < (0 1) < (0 x).  Negative: [0|T] does
 * not stand after (0 2), as it would if the cell's tag were read as the
 * list's first element.  An end that is a compound stands before a pair
 * here; SWI compares it by arity and name. */
/* A list value, a list pattern and a cell are each an expression headed by
 * an internal tag: any other expression is read as written, at one test of
 * its first element. */
static inline bool petta_order_reads_as_list(const Atom *atom) {
    return atom_is_carrier(atom) &&
           (atom_is_list_form(atom) ||
            (atom->expr.len == 3u &&
             atom_is_internal_tag(atom->expr.elems[0],
                                  CETTA_INTERNAL_TAG_PETTA_OPEN_CONS)));
}

bool petta_semantics_order_list_form(const Atom *atom) {
    return petta_order_reads_as_list(atom);
}

void petta_semantics_order_side_init(PeTTaOrderSide *side, const Atom *atom) {
    *side = (PeTTaOrderSide){
        .atom = atom,
        .logical = petta_semantics_order_list_form(atom),
    };
    if (side->logical)
        petta_semantics_logical_list_cursor_init(&side->cursor, (Atom *)atom);
}

PeTTaOrderStep petta_semantics_order_side_next(PeTTaOrderSide *side,
                                              const Atom **item) {
    *item = NULL;
    if (!side->logical) {
        if (side->next < side->atom->expr.len) {
            *item = side->atom->expr.elems[side->next++];
            return PETTA_ORDER_ITEM;
        }
        return PETTA_ORDER_END;
    }
    Atom *got = NULL;
    switch (petta_semantics_logical_list_cursor_next(&side->cursor, &got)) {
    case PETTA_LOGICAL_LIST_ITEM:
        *item = got;
        return got ? PETTA_ORDER_ITEM : PETTA_ORDER_UNREAD;
    case PETTA_LOGICAL_LIST_END:
        return side->cursor.end_list_kind ? PETTA_ORDER_END_LIST
                                          : PETTA_ORDER_END;
    case PETTA_LOGICAL_LIST_INVALID:
        /* An open or improper list ends in the term the walk stopped at. */
        *item = side->cursor.rest;
        return side->cursor.rest ? PETTA_ORDER_END_TERM : PETTA_ORDER_UNREAD;
    }
    return PETTA_ORDER_UNREAD;
}

/* Two ends, neither a further element and not both terms. */
int petta_semantics_order_ends(PeTTaOrderStep left, const Atom *left_end,
                               PeTTaOrderStep right,
                               const Atom *right_end) {
    if (left != PETTA_ORDER_END_TERM && right != PETTA_ORDER_END_TERM) {
        bool left_list = left == PETTA_ORDER_END_LIST;
        bool right_list = right == PETTA_ORDER_END_LIST;
        return left_list == right_list ? 0 : left_list ? 1 : -1;
    }
    /* [] against a term an open or improper list ends in, which is never
     * an empty list itself: their classes decide. */
    if (left == PETTA_ORDER_END_TERM)
        return petta_term_class(left_end) < PETTA_TERM_NIL ? -1 : 1;
    return petta_term_class(right_end) < PETTA_TERM_NIL ? 1 : -1;
}

typedef struct {
    const Atom *left;
    const Atom *right;
    CettaExprIndex next;
    /* A pair of which one side is a list form is read side by side
     * (PeTTaOrderSide); `ended` once its two end terms are compared. */
    bool logical;
    bool ended;
    PeTTaOrderSide sides[2];
} PeTTaOrderFrame;

typedef struct {
    PeTTaOrderPair local[64];
    PeTTaOrderPair *slots;
    size_t capacity;
    size_t used;
} PeTTaOrderMemo;

static size_t petta_order_pair_hash(const Atom *left, const Atom *right) {
    uint64_t a = (uint64_t)(uintptr_t)left;
    uint64_t b = (uint64_t)(uintptr_t)right;
    a ^= a >> 30u;
    a *= UINT64_C(0xbf58476d1ce4e5b9);
    b ^= b >> 27u;
    b *= UINT64_C(0x94d049bb133111eb);
    return (size_t)(a ^ (b + (a << 6u) + (a >> 2u)));
}

static PeTTaOrderPair *petta_order_pair_find(
        PeTTaOrderMemo *memo, const Atom *left, const Atom *right) {
    size_t at = petta_order_pair_hash(left, right) & (memo->capacity - 1u);
    while (memo->slots[at].left &&
           (memo->slots[at].left != left || memo->slots[at].right != right))
        at = (at + 1u) & (memo->capacity - 1u);
    return &memo->slots[at];
}

static bool petta_order_memo_grow(PeTTaOrderMemo *memo) {
    if (memo->capacity > SIZE_MAX / (2u * sizeof(*memo->slots)))
        return false;
    size_t capacity = memo->capacity * 2u;
    PeTTaOrderPair *slots = cetta_malloc(capacity * sizeof(*slots));
    if (!slots)
        return false;
    memset(slots, 0, capacity * sizeof(*slots));
    PeTTaOrderPair *previous = memo->slots;
    size_t previous_capacity = memo->capacity;
    memo->slots = slots;
    memo->capacity = capacity;
    for (size_t i = 0u; i < previous_capacity; i++) {
        PeTTaOrderPair pair = previous[i];
        if (pair.left)
            *petta_order_pair_find(memo, pair.left, pair.right) = pair;
    }
    if (previous != memo->local)
        free(previous);
    return true;
}

/* Lexicographic depth-first traversal over pairs of immutable expression
 * nodes. Complete equal pairs can be reused; a pair on the active path is
 * reported as unsupported instead of assuming equality of cyclic terms.
 * The memo belongs to this comparison only: bindings and mutable resources
 * cannot change under it, and no address escapes as semantic authority. */
static bool petta_term_compare_graph(
        const Atom *left, const Atom *right, int *ordering, bool structural) {
    PeTTaOrderFrame local_frames[32];
    PeTTaOrderFrame *frames = local_frames;
    size_t capacity = 32u, depth = 0u;
    PeTTaOrderMemo memo = {.capacity = 64u};
    memo.slots = memo.local;
    bool success = false;
    for (;;) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_ORDER_PAIR_VISIT);
        if (left == right) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_ORDER_EQUAL_REUSE);
        } else if (petta_term_compare_leaf(left, right, ordering, structural)) {
            if (*ordering != 0) {
                success = true;
                break;
            }
        } else {
            if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR)
                break;
            PeTTaOrderPair *pair = petta_order_pair_find(&memo, left, right);
            if (pair->left) {
                if (!pair->complete)
                    break;
                cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_ORDER_EQUAL_REUSE);
            } else {
                if (memo.used >= memo.capacity / 2u) {
                    if (!petta_order_memo_grow(&memo))
                        break;
                    pair = petta_order_pair_find(&memo, left, right);
                }
                if (depth == capacity) {
                    if (capacity > SIZE_MAX / (2u * sizeof(*frames)))
                        break;
                    size_t next_capacity = capacity * 2u;
                    PeTTaOrderFrame *next = cetta_malloc(next_capacity * sizeof(*next));
                    if (!next)
                        break;
                    memcpy(next, frames, depth * sizeof(*next));
                    if (frames != local_frames)
                        free(frames);
                    frames = next;
                    capacity = next_capacity;
                }
                *pair = (PeTTaOrderPair){left, right, false};
                memo.used++;
                PeTTaOrderFrame *pushed = &frames[depth++];
                *pushed = (PeTTaOrderFrame){.left = left, .right = right,
                                            .next = 1u};
                cetta_runtime_stats_update_max(
                    CETTA_RUNTIME_COUNTER_TERM_ORDER_FRONTIER_PEAK, depth);
                if (structural || (!petta_order_reads_as_list(left) &&
                    !petta_order_reads_as_list(right))) {
                    left = left->expr.elems[0];
                    right = right->expr.elems[0];
                    continue;
                }
                /* A list form: the sides are read as the lists they
                 * spell, from their first elements, below. */
                pushed->logical = true;
                petta_semantics_order_side_init(&pushed->sides[0], left);
                petta_semantics_order_side_init(&pushed->sides[1], right);
            }
        }
        for (;;) {
            if (!depth) {
                *ordering = 0;
                success = true;
                goto done;
            }
            PeTTaOrderFrame *frame = &frames[depth - 1u];
            if (frame->logical) {
                if (frame->ended) {
                    /* Their ends compared equal, so did the lists. */
                    petta_order_pair_find(&memo, frame->left, frame->right)
                        ->complete = true;
                    depth--;
                    continue;
                }
                const Atom *a = NULL, *b = NULL;
                PeTTaOrderStep sa = petta_semantics_order_side_next(&frame->sides[0], &a);
                PeTTaOrderStep sb = petta_semantics_order_side_next(&frame->sides[1], &b);
                if (sa == PETTA_ORDER_UNREAD || sb == PETTA_ORDER_UNREAD)
                    goto done;
                if (sa == PETTA_ORDER_ITEM && sb == PETTA_ORDER_ITEM) {
                    left = a;
                    right = b;
                    break;
                }
                if (sa == PETTA_ORDER_ITEM || sb == PETTA_ORDER_ITEM) {
                    /* The list that ends stands before the one that goes
                     * on, whatever it ends in. */
                    *ordering = sa == PETTA_ORDER_ITEM ? 1 : -1;
                    success = true;
                    goto done;
                }
                if (sa == PETTA_ORDER_END_TERM && sb == PETTA_ORDER_END_TERM) {
                    frame->ended = true;
                    left = a;
                    right = b;
                    break;
                }
                *ordering = petta_semantics_order_ends(sa, a, sb, b);
                if (*ordering != 0) {
                    success = true;
                    goto done;
                }
                petta_order_pair_find(&memo, frame->left, frame->right)
                    ->complete = true;
                depth--;
                continue;
            }
            CettaExprLen shared = frame->left->expr.len < frame->right->expr.len
                ? frame->left->expr.len : frame->right->expr.len;
            if (frame->next < shared) {
                left = frame->left->expr.elems[frame->next];
                right = frame->right->expr.elems[frame->next++];
                break;
            }
            *ordering = frame->left->expr.len < frame->right->expr.len ? -1 :
                frame->left->expr.len > frame->right->expr.len ? 1 : 0;
            if (*ordering != 0) {
                success = true;
                goto done;
            }
            petta_order_pair_find(&memo, frame->left, frame->right)->complete = true;
            depth--;
        }
    }
done:
    if (frames != local_frames)
        free(frames);
    if (memo.slots != memo.local)
        free(memo.slots);
    return success;
}

static bool petta_term_compare_flat(
    const Atom *left, const Atom *right, int *ordering, bool structural) {
    /* Flat values need neither a memo nor a heap worklist. Nested terms
     * enter the same graph traversal used by all deeper comparisons. */
    CettaExprLen shared = left->expr.len < right->expr.len
        ? left->expr.len
        : right->expr.len;
    for (CettaExprIndex index = 0u; index < shared; index++) {
        const Atom *a = left->expr.elems[index];
        const Atom *b = right->expr.elems[index];
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_ORDER_PAIR_VISIT);
        if (a == b)
            continue;
        int element_order = 0;
        if (!petta_term_compare_leaf(a, b, &element_order, structural))
            return petta_term_compare_graph(left, right, ordering, structural);
        if (element_order != 0) {
            *ordering = element_order;
            return true;
        }
    }
    *ordering = left->expr.len < right->expr.len
        ? -1
        : left->expr.len > right->expr.len ? 1 : 0;
    return true;
}

/* Whether an atom is known to hold no internal tag, at any depth, and so
 * neither is nor holds a list form: its structural facts show it. */
static inline bool petta_order_holds_no_tag(const Atom *atom) {
    return (atom->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID |
                                      ATOM_STRUCTURAL_HAS_INTERNAL_TAG)) ==
           ATOM_STRUCTURAL_FACTS_VALID;
}

/* The standard order of two terms.  WRITTEN: both are known to hold no
 * internal tag, so each is read as written. */
static inline bool petta_term_compare_in(
    const Atom *left, const Atom *right, int *ordering, bool written, bool structural) {
    if (!left || !right || !ordering)
        return false;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_ORDER_PAIR_VISIT);
    if (left == right) {
        *ordering = 0;
        return true;
    }
    if (left->kind == right->kind) {
        if (left->kind == ATOM_SYMBOL) {
            *ordering = petta_compare_text(
                atom_symbol_bytes(left), atom_symbol_length(left),
                atom_symbol_bytes(right), atom_symbol_length(right));
            return true;
        }
        if (left->kind == ATOM_VAR) {
            *ordering = var_id_cmp(left->var_id, right->var_id);
            return true;
        }
        if (left->kind == ATOM_GROUNDED &&
            left->ground.gkind == GV_INT && right->ground.gkind == GV_INT) {
            *ordering = left->ground.ival < right->ground.ival ? -1 :
                        left->ground.ival > right->ground.ival ? 1 : 0;
            return true;
        }
        if (left->kind == ATOM_EXPR && left->expr.len && right->expr.len) {
            if (structural || written ||
                (petta_order_holds_no_tag(left) && petta_order_holds_no_tag(right)) ||
                (!petta_order_reads_as_list(left) && !petta_order_reads_as_list(right)))
                return petta_term_compare_flat(left, right, ordering, structural);
            /* A list form is read as the list it spells (an empty list
             * value is the empty list of its kind). */
            if (petta_term_compare_leaf(left, right, ordering, structural))
                return true;
            return petta_term_compare_graph(left, right, ordering, structural);
        }
    }
    return petta_term_compare_leaf(left, right, ordering, structural);
}

bool petta_semantics_term_compare(
    const Atom *left, const Atom *right, int *ordering) {
    return petta_term_compare_in(left, right, ordering, false, false);
}

static Atom *sort_terms(Arena *arena, Atom *list, bool structural) {
    if (!arena || !list || list->kind != ATOM_EXPR || atom_is_list_rest(list))
        return NULL;
    /* A list's elements sort into a list. */
    if (atom_is_list(list)) {
        Atom *elements = atom_sequence_like(
            arena, NULL, atom_list_elems(list), atom_list_len(list));
        Atom *sorted = elements ? sort_terms(arena, elements, structural) : NULL;
        return sorted ? atom_list(arena, sorted->expr.elems, sorted->expr.len)
                      : NULL;
    }
    if (list->expr.len == 0u)
        return atom_expr(arena, NULL, 0u);
    if ((uint64_t)list->expr.len >
        (uint64_t)(SIZE_MAX / sizeof(Atom *))) {
        return NULL;
    }

    size_t length = (size_t)list->expr.len;
    /* The sequence's facts are its elements': when they show no internal
     * tag, every element is read as written, known once for every
     * comparison. */
    bool written = petta_order_holds_no_tag(list);
    if (length > 1u) {
        bool already_sorted = true;
        for (size_t i = 1u; i < length; i++) {
            int ordering = 0;
            if (!petta_term_compare_in(
                    list->expr.elems[i - 1u], list->expr.elems[i],
                    &ordering, written, structural)) {
                return NULL;
            }
            if (ordering > 0) {
                already_sorted = false;
                break;
            }
        }
        if (already_sorted)
            return atom_expr(arena, list->expr.elems, list->expr.len);
    } else {
        return atom_expr(arena, list->expr.elems, list->expr.len);
    }

    Atom **items = arena_alloc(arena, sizeof(*items) * length);
    Atom **scratch = arena_alloc(arena, sizeof(*scratch) * length);
    if (!items || !scratch)
        return NULL;
    memcpy(items, list->expr.elems, sizeof(*items) * length);

    Atom **source = items;
    Atom **target = scratch;
    for (size_t width = 1u; width < length;) {
        size_t start = 0u;
        while (start < length) {
            size_t middle =
                length - start < width ? length : start + width;
            size_t remaining = length - middle;
            size_t right_width = remaining < width ? remaining : width;
            size_t end = middle + right_width;
            if (middle < end) {
                int boundary = 0;
                if (!petta_term_compare_in(
                        source[middle - 1u], source[middle],
                        &boundary, written, structural)) {
                    return NULL;
                }
                if (boundary <= 0) {
                    memcpy(target + start, source + start,
                           sizeof(*source) * (end - start));
                    start = end;
                    continue;
                }
            } else {
                memcpy(target + start, source + start,
                       sizeof(*source) * (end - start));
                start = end;
                continue;
            }
            size_t left_index = start;
            size_t right_index = middle;
            size_t output = start;
            while (left_index < middle && right_index < end) {
                int ordering = 0;
                if (!petta_term_compare_in(
                        source[left_index], source[right_index],
                        &ordering, written, structural)) {
                    return NULL;
                }
                target[output++] = ordering <= 0
                    ? source[left_index++]
                    : source[right_index++];
            }
            while (left_index < middle)
                target[output++] = source[left_index++];
            while (right_index < end)
                target[output++] = source[right_index++];
            start = end;
        }
        Atom **swap = source;
        source = target;
        target = swap;
        if (width > length / 2u)
            width = length;
        else
            width *= 2u;
    }
    if (source != items)
        memcpy(items, source, sizeof(*items) * length);
    return atom_expr(arena, items, list->expr.len);
}

Atom *petta_semantics_msort(Arena *arena, Atom *list) {
    return sort_terms(arena, list, false);
}

bool cetta_term_compare_structural(const Atom *left, const Atom *right,
                                  int *ordering) {
    return petta_term_compare_in(left, right, ordering, false, true);
}

Atom *cetta_term_msort_structural(Arena *arena, Atom *list) {
    return sort_terms(arena, list, true);
}

Atom *petta_semantics_apply(
    Arena *arena, Atom *callable, Atom *argument) {
    if (!arena || !callable || !argument)
        return NULL;
    return atom_expr2(arena, callable, argument);
}

Atom *petta_semantics_callable_identity(
    Arena *arena, CettaGeneratedName name, bool *taken) {
    if (taken)
        *taken = false;
    if (!arena || !petta_symbol_ids()->table)
        return NULL;
    char spelling[CETTA_GENERATED_NAME_SPELLING_MAX];
    size_t length = cetta_generated_name_spell(
        CETTA_NAME_KIND_CALLABLE, name, spelling, sizeof(spelling));
    if (length == 0u)
        return NULL;
    /* Avoid taking an authored name when the callable later crosses
     * the foreign atom boundary. Do not intern unused labels: repeated
     * translation must not retain one symbol per transient callable. */
    if (symbol_lookup_cstr(g_symbols, spelling) != SYMBOL_ID_NONE) {
        if (taken)
            *taken = true;
        return NULL;
    }
    int64_t number = 0;
    if (cetta_generated_name_small(name, &number))
        return atom_int(arena, number);
    return atom_string_n(arena, spelling + 7u, length - 7u);
}

Atom *petta_semantics_lambda_value(
    Arena *arena, Atom *identity, Atom *canonical_body) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!arena || !identity || !canonical_body || !ids->table)
        return NULL;
    return atom_expr3(
        arena,
        atom_symbol_id(arena, ids->canonical_lam),
        atom_expr2(arena, atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY),
                   identity),
        canonical_body);
}

bool petta_semantics_is_canonical_lambda_head(const Atom *head) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return head && ids->table && head->kind == ATOM_SYMBOL &&
           atom_symbol_current_id(head) == ids->canonical_lam;
}

bool petta_semantics_lambda_body(
    const Atom *atom, Atom **canonical_body) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (canonical_body)
        *canonical_body = NULL;
    if (!atom || !ids->table || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u ||
        !atom_is_symbol_id(atom->expr.elems[0], ids->canonical_lam) ||
        atom->expr.elems[1]->kind != ATOM_EXPR ||
        atom->expr.elems[1]->expr.len != 2u ||
        !atom_is_internal_tag(atom->expr.elems[1]->expr.elems[0],
                           CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY)) {
        return false;
    }
    if (canonical_body)
        *canonical_body = atom->expr.elems[2];
    return true;
}

bool petta_semantics_lambda_arity(
        const Atom *atom, CettaExprLen *arity) {
    if (arity)
        *arity = 0u;
    PettaCallableIdentity identity;
    if (!atom_petta_callable_identity(atom, &identity))
        return false;
    CettaExprLen count = 0u;
    const Atom *body = atom;
    for (;;) {
        PettaCallableIdentity nested_identity;
        Atom *next = NULL;
        if (!atom_petta_callable_identity(body, &nested_identity) ||
            !petta_callable_identity_eq(nested_identity, identity) ||
            !petta_semantics_lambda_body(body, &next))
            break;
        if (count == UINT64_MAX)
            return false;
        count++;
        body = next;
    }
    if (count == 0u)
        return false;
    if (arity)
        *arity = count;
    return true;
}

bool petta_semantics_is_mm2_exec(SymbolId head) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return ids->table && head != SYMBOL_ID_NONE && head == ids->mm2_exec;
}

bool petta_semantics_is_mork_space_name(const Atom *atom) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    return ids->table && atom && atom->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(atom) == ids->mork_space;
}

bool petta_semantics_is_canonical_closure(const Atom *atom) {
    Atom *base = NULL;
    if (petta_semantics_partial_view(atom, &base, NULL))
        atom = base;
    return petta_semantics_lambda_body(atom, NULL) ||
           petta_semantics_nullary_lambda_body(atom, NULL);
}

bool petta_semantics_closure_remaining(const Atom *atom,
                                       CettaExprLen *remaining) {
    Atom *base = NULL;
    Atom *bound = NULL;
    if (!petta_semantics_partial_view(atom, &base, &bound))
        return petta_semantics_lambda_arity(atom, remaining);
    CettaExprLen parameters = 0u;
    if (!petta_semantics_lambda_arity(base, &parameters))
        return false;
    if (parameters < bound->expr.len)
        return false;
    if (remaining)
        *remaining = parameters - bound->expr.len;
    return true;
}

CettaExprIndex petta_semantics_output_child(const Atom *body) {
    if (!body || body->kind != ATOM_EXPR || body->expr.len < 2u ||
        body->expr.elems[0]->kind != ATOM_SYMBOL)
        return 0u;
    SymbolId head = atom_symbol_current_id(body->expr.elems[0]);
    PeTTaForm form = petta_semantics_form(head);
    CettaExprLen len = body->expr.len;
    if ((form == PETTA_FORM_LET || form == PETTA_FORM_CHAIN) && len == 4u)
        return 3u;
    if (head == g_builtin_syms.let_star && len == 3u)
        return 2u;
    if (form == PETTA_FORM_PROGN || form == PETTA_FORM_PROG1)
        return cetta_control_operation_series_result(
            petta_semantics_elaborate_control(head, form, len - 1u), len - 1u);
    if (form == PETTA_FORM_TRACE && len == 3u)
        return 2u;
    return 0u;
}

CettaExprIndex petta_semantics_head_result_child(const Atom *head) {
    CettaExprIndex output = petta_semantics_output_child(head);
    if (output != 0u)
        return output;
    if (!head || head->kind != ATOM_EXPR || head->expr.len < 2u ||
        head->expr.elems[0]->kind != ATOM_SYMBOL)
        return 0u;
    SymbolId name = atom_symbol_current_id(head->expr.elems[0]);
    CettaExprLen len = head->expr.len;
    if ((name == g_builtin_syms.once ||
         name == g_builtin_syms.petta_transaction) && len == 2u)
        return 1u;
    if (name == g_builtin_syms.petta_with_mutex && len == 3u)
        return 2u;
    if (name == g_builtin_syms.match && len == 4u)
        return 3u;
    return 0u;
}

bool petta_semantics_runtime_callable_value(const Atom *atom) {
    return petta_semantics_lambda_body(atom, NULL) ||
           petta_semantics_nullary_lambda_body(atom, NULL) ||
           petta_semantics_partial_view(atom, NULL, NULL);
}

Atom *petta_semantics_nullary_lambda_value(
    Arena *arena, Atom *identity, Atom *body) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!arena || !identity || !body || !ids->table)
        return NULL;
    return atom_expr3(
        arena, atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE),
        identity, body);
}

bool petta_semantics_nullary_lambda_body(
    const Atom *atom, Atom **body) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (body)
        *body = NULL;
    if (!atom || !ids->table || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u ||
        !atom_is_internal_tag(atom->expr.elems[0],
                              CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE)) {
        return false;
    }
    if (body)
        *body = atom->expr.elems[2];
    return true;
}

static Atom *petta_semantics_partial_value_tagged(
    Arena *arena, Atom *tag, Atom *base, Atom *const *arguments,
    CettaExprLen nargs) {
    const PeTTaSymbolIds *ids = petta_symbol_ids();
    if (!arena || !tag || !base || !ids->table ||
        (nargs > 0u && !arguments) ||
        (uint64_t)nargs > (uint64_t)(SIZE_MAX / sizeof(Atom *))) {
        return NULL;
    }
    Atom **items = nargs
        ? arena_alloc(arena, sizeof(*items) * (size_t)nargs)
        : NULL;
    if (nargs && !items)
        return NULL;
    for (CettaExprIndex index = 0u; index < nargs; index++)
        items[index] = arguments[index];
    Atom *bound = atom_expr(arena, items, nargs);
    return bound ? atom_expr3(arena, tag, base, bound) : NULL;
}

Atom *petta_semantics_partial_value(
    Arena *arena, Atom *base, Atom *const *arguments,
    CettaExprLen nargs) {
    return petta_semantics_partial_value_tagged(
        arena, arena ? atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_PARTIAL)
                     : NULL,
        base, arguments, nargs);
}

Atom *petta_semantics_partial_value_with_evidence(
    Arena *arena, Atom *base, Atom *const *arguments, CettaExprLen nargs,
    Atom *evidence) {
    if (!evidence)
        return petta_semantics_partial_value(arena, base, arguments, nargs);
    return petta_semantics_partial_value_tagged(
        arena, arena ? atom_petta_partial_tag_with_evidence(arena, evidence)
                     : NULL,
        base, arguments, nargs);
}

Atom *petta_semantics_partial_evidence(const Atom *partial) {
    return atom_petta_partial_evidence(partial);
}

Atom *petta_semantics_result_arrows(const Atom *value) {
    Atom *types = atom_petta_partial_evidence(value);
    if (!types || types->kind != ATOM_EXPR || !types->expr.len)
        return NULL;
    Atom *first = types->expr.elems[0];
    return first->kind == ATOM_EXPR && first->expr.len >= 2u &&
           atom_is_symbol_id(first->expr.elems[0], g_builtin_syms.arrow)
        ? types : NULL;
}

static bool petta_semantics_carries_partial_evidence_at(
    const Atom *value, uint32_t depth) {
    Atom *arguments = NULL;
    if (!petta_semantics_partial_view(value, NULL, &arguments))
        return false;
    /* Deeper than any authored closure: read as carrying evidence. */
    if (depth >= 64u || atom_petta_partial_evidence(value))
        return true;
    for (CettaExprIndex index = 0u; index < arguments->expr.len; index++) {
        if (petta_semantics_carries_partial_evidence_at(
                arguments->expr.elems[index], depth + 1u))
            return true;
    }
    return false;
}

bool petta_semantics_value_carries_partial_evidence(const Atom *value) {
    return petta_semantics_carries_partial_evidence_at(value, 0u);
}

bool petta_semantics_partial_head(const Atom *head) {
    return atom_is_internal_tag(head, CETTA_INTERNAL_TAG_PETTA_PARTIAL);
}

bool petta_semantics_partial_view(
    const Atom *atom, Atom **base, Atom **arguments) {
    if (base)
        *base = NULL;
    if (arguments)
        *arguments = NULL;
    if (!atom || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u ||
        !petta_semantics_partial_head(atom->expr.elems[0]) ||
        !atom->expr.elems[2] ||
        atom->expr.elems[2]->kind != ATOM_EXPR) {
        return false;
    }
    if (base)
        *base = atom->expr.elems[1];
    if (arguments)
        *arguments = atom->expr.elems[2];
    return true;
}

PeTTaValueRepresentation petta_semantics_value_representation(const Atom *value) {
    return atom_petta_value_representation(value);
}

bool petta_semantics_is_nonlist_carrier(const Atom *value) {
    return petta_semantics_value_representation(value) != PETTA_VALUE_ORDINARY;
}

bool petta_semantics_sequence_view(
    const Atom *value, Atom *const **elements, CettaExprLen *length) {
    return !petta_semantics_is_nonlist_carrier(value) &&
           atom_sequence_view(value, elements, length);
}

bool petta_semantics_sequence_value_read(
        PettaSequenceValueReader reader, BindingValue source, PettaSequenceValueView *out) {
    if (!out)
        return false;
    *out = (PettaSequenceValueView){0};
    if (!reader.root)
        return false;
    BindingValue root;
    if (!reader.root(reader.context, source, &root))
        return false;
    Atom *atom = root.skeleton;
    if (atom->kind == ATOM_VAR || atom_is_rational_node(atom) ||
        (atom->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) == 0u)
        return false;
    PettaSequenceValueView view = {.value = root};
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u) {
        view.sequence = atom->kind == ATOM_EXPR;
        view.elements = view.sequence ? atom->expr.elems : NULL;
        *out = view;
        return true;
    }
    if (!atom_has_vars(atom)) {
        if (petta_semantics_is_open_cons_value(atom) || atom_is_rational_value(atom) ||
            atom_is_list_rest(atom) || atom_is_internal_tag(
                atom->expr.elems[0], CETTA_INTERNAL_TAG_COUNTED_COLLECTION))
            return false;
        view.sequence = petta_semantics_sequence_view(atom, &view.elements, &view.length);
        view.list = view.sequence && atom_is_list(atom);
        *out = view;
        return true;
    }
    BindingValue head;
    if (!reader.root(reader.context,
            binding_value_with_skeleton(root, atom->expr.elems[0]), &head))
        return false;
    if (atom_is_internal_tag(head.skeleton, CETTA_INTERNAL_TAG_PETTA_OPEN_CONS) ||
        atom_is_internal_tag(head.skeleton, CETTA_INTERNAL_TAG_COUNTED_COLLECTION) ||
        atom_is_internal_tag(head.skeleton, CETTA_INTERNAL_TAG_RATIONAL) ||
        atom_is_internal_tag(head.skeleton, CETTA_INTERNAL_TAG_LIST_REST))
        return false;
    CettaExprLen domain_length = 0u;
    Atom *domain_head = NULL;
    if (atom->expr.len == 3u) {
        BindingValue domain;
        if (!reader.root(reader.context,
                binding_value_with_skeleton(root, atom->expr.elems[1]), &domain))
            return false;
        if (domain.skeleton->kind == ATOM_EXPR && domain.skeleton->expr.len == 2u) {
            BindingValue tag;
            if (!reader.root(reader.context,
                    binding_value_with_skeleton(domain, domain.skeleton->expr.elems[0]),
                    &tag))
                return false;
            domain_length = 2u;
            domain_head = tag.skeleton;
        }
    }
    if (atom_petta_expression_representation(atom->expr.len, head.skeleton,
            domain_length, domain_head) == PETTA_VALUE_ORDINARY) {
        view.list = atom_is_internal_tag(head.skeleton, CETTA_INTERNAL_TAG_LIST);
        view.sequence = true;
        view.elements = atom->expr.elems + (view.list ? 1u : 0u);
        view.length = atom->expr.len - (view.list ? 1u : 0u);
    }
    *out = view;
    return true;
}

static bool petta_sequence_bindings_root(
        const void *bindings, BindingValue source, BindingValue *out) {
    return bindings_observe_value_root(bindings, source, out);
}

bool petta_semantics_sequence_value_view(
        const Bindings *bindings, BindingValue source, PettaSequenceValueView *out) {
    return petta_semantics_sequence_value_read(
        (PettaSequenceValueReader){petta_sequence_bindings_root, bindings}, source, out);
}
