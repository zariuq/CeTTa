/* Incremental strict and reflective reduction.
 *
 * The synchronous executor compares entire terms. A pending observation
 * instead retains the exact position in each structural operation, down
 * to the next byte of an alpha-normalized key. Its evaluation, payload
 * promotion and reclamation can all stop at a caller's finite grant.
 * Every suspended owner keeps its own storage and validation state.
 */
#include "rhocalc_core.h"
#include <inttypes.h>
#include <assert.h>
#include <limits.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "abt.h"
#include "eval.h"
#include "fallible_alloc.h"
#include "match.h"
#include "parallel_executor.h"
#include "stats.h"
#include "term_canon.h"
#include "segmented_array.h"

extern const RhocalcPayloadProvider *eval_payload_synchronous_provider(void)
    __attribute__((weak));
extern Atom *eval_open_payload_code(Arena *, Atom *) __attribute__((weak));
extern bool eval_payload_frame_source_state(CettaEvalPayloadFrame *,Arena *,
    StateCell *,Atom **,Atom **) __attribute__((weak));
#include "state_cell.h"

#pragma weak state_cell_identity_pin
#pragma weak state_cell_identity_unpin
#pragma weak state_cell_is_managed
#pragma weak state_cell_snapshot_acquire
#pragma weak state_cell_snapshot_release
#pragma weak state_cell_snapshot_retain_into

typedef struct {
    StateCellSnapshot snapshot;
    void *identity_pin;
} RhoStateObservation;

#ifdef CETTA_TEST_HOOKS
static void (*rho_state_text_observed_test)(StateCell *);
#endif

static bool rho_state_observation_acquire(StateCell *cell,
                                           RhoStateObservation *observation) {
    *observation = (RhoStateObservation){0};
    if (!cell)
        return true;
    if (!state_cell_identity_pin || !state_cell_identity_unpin ||
        !state_cell_snapshot_acquire || !state_cell_snapshot_release)
        return !state_cell_is_managed || !state_cell_is_managed(cell);
    observation->identity_pin = state_cell_identity_pin(cell);
    if (!observation->identity_pin)
        return true;
    if (!state_cell_snapshot_acquire(cell, &observation->snapshot)) {
        state_cell_identity_unpin(observation->identity_pin);
        *observation = (RhoStateObservation){0};
        return false;
    }
    return true;
}

static void rho_state_observation_release(RhoStateObservation *observation) {
    if (observation->identity_pin) {
        state_cell_snapshot_release(&observation->snapshot);
        state_cell_identity_unpin(observation->identity_pin);
        *observation = (RhoStateObservation){0};
    }
}

static StateCellSnapshot rho_state_observation_view(
        StateCell *cell, const RhoStateObservation *observation) {
    return observation->identity_pin ? observation->snapshot :
        (StateCellSnapshot){.value = cell ? cell->value : NULL,
            .content_type = cell ? cell->content_type : NULL};
}


typedef enum {
    RHO_BAD = 0,
    RHO_NIL,
    RHO_PAR,
    RHO_SEND,
    RHO_RECV,
    RHO_RECV_PERSISTENT,
    RHO_QUOTE,
    RHO_DROP,
    RHO_VAL,
    RHO_EVAL_PAYLOAD
} RhoKind;

typedef struct {
    RhoKind kind;
    Atom **args;
    uint32_t nargs;
} RhoView;

typedef struct {
    VarId *items;
    uint32_t len;
    uint32_t cap;
} RhoScope;

typedef struct {
    Atom **items;
    uint32_t len;
    uint32_t cap;
    bool borrowed;
} RhoAtomVec;

typedef struct {
    Atom *atom;
    char *key;
    uint32_t ordinal;
    uint32_t binders;
} RhoKeyedAtom;

/* Indexed rows share the retained merge algorithm. Atomic callers may use
 * contiguous backing; retained callers prepare and retire fixed blocks. */
typedef struct {
    void *linear;
    uint32_t capacity;
    bool paged;
    CettaSegmentedArray pages;
} RhoSortBuffer;

static void *rho_sort_buffer_at(const RhoSortBuffer *buffer,
                               uint32_t index, size_t size) {
    return buffer->paged ? cetta_segmented_array_at(&buffer->pages, index)
        : (char *)buffer->linear + (size_t)index * size;
}

static RhoKeyedAtom *rho_keyed_row(const RhoSortBuffer *buffer, uint32_t index) {
    return rho_sort_buffer_at(buffer, index, sizeof(RhoKeyedAtom));
}

static CettaSegmentedStep rho_sort_buffer_prepare(RhoSortBuffer *buffer,
                                                 uint32_t index, size_t size) {
    if (!buffer->paged)
        return index < buffer->capacity ? CETTA_SEGMENTED_READY : CETTA_SEGMENTED_REFUSED;
    if (!buffer->pages.element_size && !cetta_segmented_array_init(&buffer->pages, size))
        return CETTA_SEGMENTED_REFUSED;
    return cetta_segmented_array_prepare(&buffer->pages, index);
}

static bool rho_sort_buffer_has_storage(const RhoSortBuffer *buffer) {
    return buffer->paged ? buffer->pages.blocks != NULL : buffer->linear != NULL;
}

static bool rho_sort_buffer_release_one(RhoSortBuffer *buffer) {
    if (buffer->paged) return cetta_segmented_array_release_one(&buffer->pages);
    free(buffer->linear);
    buffer->linear = NULL; buffer->capacity = 0u;
    return true;
}

static void rho_sort_buffer_free(RhoSortBuffer *buffer) {
    while (!rho_sort_buffer_release_one(buffer)) {}
}

/* A completed standalone key also records its contribution to the enclosing
 * monotone alpha counter. Quoted binders contribute only inside the quote. */
typedef struct {
    char *text;
    uint32_t binders;
} RhoKeyProduct;

typedef struct {
    Atom **items;
    char **keys;
    uint32_t len;
    uint32_t cap;
} RhoSuccessorSetAcc;

typedef struct {
    Atom **items;
    uint32_t len;
} RhoSuccessorSet;

static bool rho_collect_successors(Arena *arena, Atom *proc,
                                   const RhocalcEvalContext *eval_context,
                                   RhoSuccessorSetAcc *out);
static bool rhocalc_collect_successor_set(Arena *arena, Atom *proc,
                                          const RhocalcEvalContext *eval_context,
                                          RhoSuccessorSet *out);

static void rhocalc_successor_set_free(RhoSuccessorSet *set);

typedef struct {
    uint32_t component_index;
    RhoView view;
    char *key;
    Atom *direct_value_channel;
    bool key_owned;
} RhoEndpoint;

typedef struct {
    RhoSortBuffer storage;
    uint32_t len;
} RhoEndpointVec;

static RhoEndpoint *rho_endpoint_at(const RhoEndpointVec *vec, uint32_t index) {
    return rho_sort_buffer_at(&vec->storage,index,sizeof(RhoEndpoint));
}

typedef struct {
    CettaNodeMemo memo;
    uint32_t owner_arena_id;
    uint32_t persistent_arena_id;
} RhoProcessKeyCache;

typedef struct {
    Arena *arena;
    Arena *result_arena;
    Arena process_arenas[2];
    uint32_t active_process_arena;
    uint32_t reductions_since_compaction;
    bool process_arenas_initialized;
    bool compaction_safe;
    RhoProcessKeyCache process_key_cache;
    RhoRuntimeProfile profile;
    const RhocalcEvalContext *eval_context;
    Atom *current;
    uint64_t rotating_turn;
    /* Internal abstract-machine view: this COMM index is rebuilt from the
       residual process each round, not persisted as separate channel state. */
    RhoAtomVec components;
    RhoEndpointVec sends;
    RhoEndpointVec recvs;
    bool comm_index_loaded;
    bool current_canonical_order;
} RhoMachine;

typedef struct {
    VarId var_id;
    uint32_t index;
} RhoAlphaEntry;

typedef struct {
    RhoAlphaEntry *items;
    uint32_t len;
    uint32_t cap;
    uint32_t next_index;
} RhoAlphaEnv;

typedef struct {
    char *data;
    size_t len;
    size_t cap;
    bool failed;
} RhoStr;

typedef struct {
    bool ready;
    SymbolId nil;
    SymbolId par;
    SymbolId send;
    SymbolId recv;
    SymbolId recv_persistent;
    SymbolId quote;
    SymbolId drop;
    SymbolId val;
    SymbolId eval_payload;
    SymbolId cost_nil;
    SymbolId cost_par;
    SymbolId cost_signed;
    SymbolId cost_purse;
    SymbolId cost_stack_empty;
    SymbolId cost_stack_cons;
    SymbolId cost_sig_mul;
} RhoSymbolIds;

static _Thread_local RhoSymbolIds g_rho_syms;
static _Thread_local uint64_t g_rho_symbols_instance;
static __thread char g_rhocalc_validation_error[256];

/* ── Symbol interning and head dispatch ─────────────────────────────────── */

static void rho_symbols_ensure(void) {
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (g_rho_syms.ready && g_rho_symbols_instance == instance) return;
    g_rho_symbols_instance = instance;
    g_rho_syms.nil = symbol_intern_cstr(g_symbols, "rho:nil");
    g_rho_syms.par = symbol_intern_cstr(g_symbols, "rho:par");
    g_rho_syms.send = symbol_intern_cstr(g_symbols, "rho:send");
    g_rho_syms.recv = symbol_intern_cstr(g_symbols, "rho:recv");
    g_rho_syms.recv_persistent =
        symbol_intern_cstr(g_symbols, "rho:recv-persistent");
    g_rho_syms.quote = symbol_intern_cstr(g_symbols, "rho:quote");
    g_rho_syms.drop = symbol_intern_cstr(g_symbols, "rho:drop");
    g_rho_syms.val = symbol_intern_cstr(g_symbols, "rho:val");
    g_rho_syms.eval_payload = symbol_intern_cstr(g_symbols, "rho:eval-payload");
    g_rho_syms.cost_nil = symbol_intern_cstr(g_symbols, "rho:cost:nil");
    g_rho_syms.cost_par = symbol_intern_cstr(g_symbols, "rho:cost:par");
    g_rho_syms.cost_signed = symbol_intern_cstr(g_symbols, "rho:cost:signed");
    g_rho_syms.cost_purse = symbol_intern_cstr(g_symbols, "rho:cost:purse");
    g_rho_syms.cost_stack_empty =
        symbol_intern_cstr(g_symbols, "rho:cost:stack-empty");
    g_rho_syms.cost_stack_cons =
        symbol_intern_cstr(g_symbols, "rho:cost:stack-cons");
    g_rho_syms.cost_sig_mul =
        symbol_intern_cstr(g_symbols, "rho:cost:sig-mul");
    g_rho_syms.ready = true;
}

static SymbolId rho_head_symbol_id(const char *head) {
    rho_symbols_ensure();
    if (strcmp(head, "rho:nil") == 0) return g_rho_syms.nil;
    if (strcmp(head, "rho:par") == 0) return g_rho_syms.par;
    if (strcmp(head, "rho:send") == 0) return g_rho_syms.send;
    if (strcmp(head, "rho:recv") == 0) return g_rho_syms.recv;
    if (strcmp(head, "rho:recv-persistent") == 0) {
        return g_rho_syms.recv_persistent;
    }
    if (strcmp(head, "rho:quote") == 0) return g_rho_syms.quote;
    if (strcmp(head, "rho:drop") == 0) return g_rho_syms.drop;
    if (strcmp(head, "rho:val") == 0) return g_rho_syms.val;
    if (strcmp(head, "rho:eval-payload") == 0) return g_rho_syms.eval_payload;
    if (strcmp(head, "rho:cost:nil") == 0) return g_rho_syms.cost_nil;
    if (strcmp(head, "rho:cost:par") == 0) return g_rho_syms.cost_par;
    if (strcmp(head, "rho:cost:signed") == 0) return g_rho_syms.cost_signed;
    if (strcmp(head, "rho:cost:purse") == 0) return g_rho_syms.cost_purse;
    if (strcmp(head, "rho:cost:stack-empty") == 0) {
        return g_rho_syms.cost_stack_empty;
    }
    if (strcmp(head, "rho:cost:stack-cons") == 0) {
        return g_rho_syms.cost_stack_cons;
    }
    if (strcmp(head, "rho:cost:sig-mul") == 0) return g_rho_syms.cost_sig_mul;
    return symbol_intern_cstr(g_symbols, head);
}

static char *rho_heap_strdup(const char *text) {
    size_t len = strlen(text) + 1u;
    char *out = cetta_malloc(len);
    memcpy(out, text, len);
    return out;
}

static void rho_validation_clear(void) {
    g_rhocalc_validation_error[0] = '\0';
}

static void rho_validation_set(const char *fmt, ...) {
    va_list ap;
    if (g_rhocalc_validation_error[0]) return;
    va_start(ap, fmt);
    vsnprintf(g_rhocalc_validation_error, sizeof(g_rhocalc_validation_error),
              fmt, ap);
    va_end(ap);
}

static bool rho_run_charge(uint64_t *field, uint64_t amount) {
    if (amount > UINT64_MAX - *field) {
        rho_validation_set("rho retained preparation account exhausted");
        return false;
    }
    *field += amount;
    return true;
}

static const char *rho_run_validation_error(void) {
    return g_rhocalc_validation_error[0] ? g_rhocalc_validation_error : NULL;
}

static bool rho_runtime_profile_supported(const RhoRuntimeProfile *profile);

static bool rho_symbol_named(Atom *atom, const char *name) {
    return atom && atom->kind == ATOM_SYMBOL &&
           strcmp(atom_name_cstr(atom), name) == 0;
}

static RhoView rho_view(Atom *atom) {
    RhoView view = {RHO_BAD, NULL, 0};
    if (rho_symbol_named(atom, "rho:nil")) {
        view.kind = RHO_NIL;
        return view;
    }
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0 ||
        atom->expr.elems[0]->kind != ATOM_SYMBOL) {
        return view;
    }

    const char *head = atom_name_cstr(atom->expr.elems[0]);
    view.args = atom->expr.elems + 1;
    view.nargs = atom->expr.len - 1;
    if (strcmp(head, "rho:par") == 0) view.kind = RHO_PAR;
    else if (strcmp(head, "rho:send") == 0) view.kind = RHO_SEND;
    else if (strcmp(head, "rho:recv") == 0) view.kind = RHO_RECV;
    else if (strcmp(head, "rho:recv-persistent") == 0) {
        view.kind = RHO_RECV_PERSISTENT;
    }
    else if (strcmp(head, "rho:quote") == 0) view.kind = RHO_QUOTE;
    else if (strcmp(head, "rho:drop") == 0) view.kind = RHO_DROP;
    else if (strcmp(head, "rho:val") == 0) view.kind = RHO_VAL;
    else if (strcmp(head, "rho:eval-payload") == 0) {
        view.kind = RHO_EVAL_PAYLOAD;
    }
    return view;
}

static Atom *rho_call(Arena *arena, const char *head,
                      Atom *const *args, uint32_t nargs) {
    for (uint32_t i=0u;i<nargs;i++) if (!args[i]) return NULL;
    Atom **elems = arena_alloc(arena, sizeof(Atom *) * (size_t)(nargs + 1));
    elems[0] = atom_symbol_id(arena, rho_head_symbol_id(head));
    for (uint32_t i = 0; i < nargs; i++) {
        elems[i + 1] = args[i];
    }
    return atom_expr(arena, elems, nargs + 1);
}

static Atom *rho_nil(Arena *arena) {
    rho_symbols_ensure();
    return atom_symbol_id(arena, g_rho_syms.nil);
}

static Atom *rho_unary(Arena *arena, const char *head, Atom *arg) {
    Atom *args[1] = {arg};
    return rho_call(arena, head, args, 1);
}

static Atom *rho_binary(Arena *arena, const char *head, Atom *a, Atom *b) {
    Atom *args[2] = {a, b};
    return rho_call(arena, head, args, 2);
}

static Atom *rho_ternary(Arena *arena, const char *head,
                         Atom *a, Atom *b, Atom *c) {
    Atom *args[3] = {a, b, c};
    return rho_call(arena, head, args, 3);
}

static Atom *rho_value_proc(Arena *arena, Atom *value) {
    return rho_unary(arena, "rho:val", value);
}

static bool rho_is_builtin_quote(Atom *atom) {
    return atom_is_quotation(atom);
}

static Atom *rho_unquote_payload_atom(Atom *atom) {
    return rho_is_builtin_quote(atom) ? atom->expr.elems[1] : atom;
}

static void rho_scope_init(RhoScope *scope) {
    scope->items = NULL;
    scope->len = 0;
    scope->cap = 0;
}

static void rho_scope_free(RhoScope *scope) {
    free(scope->items);
    scope->items = NULL;
    scope->len = 0;
    scope->cap = 0;
}

static uint32_t rho_scope_mark(const RhoScope *scope) {
    return scope->len;
}

static void rho_scope_pop(RhoScope *scope, uint32_t mark) {
    if (mark <= scope->len) scope->len = mark;
}

static bool rho_scope_push(RhoScope *scope, VarId var_id) {
    if (scope->len == scope->cap) {
        uint32_t next_cap = scope->cap ? scope->cap * 2u : 8u;
        VarId *next = cetta_realloc(scope->items, sizeof(VarId) * next_cap);
        if (!next) return false;
        scope->items = next;
        scope->cap = next_cap;
    }
    scope->items[scope->len++] = var_id;
    return true;
}

static void rho_vec_init(RhoAtomVec *vec) {
    *vec=(RhoAtomVec){0};
}

static void rho_vec_free(RhoAtomVec *vec) {
    if (!vec->borrowed) free(vec->items);
    *vec=(RhoAtomVec){0};
}

static bool rho_vec_push(RhoAtomVec *vec, Atom *atom) {
    if (vec->borrowed || vec->len==UINT32_MAX) return false;
    if (vec->len == vec->cap) {
        uint32_t next_cap = vec->cap ? vec->cap * 2u : 8u;
        Atom **next = cetta_realloc(vec->items, sizeof(Atom *) * next_cap);
        if (!next) return false;
        vec->items = next;
        vec->cap = next_cap;
    }
    vec->items[vec->len++] = atom;
    return true;
}

static void rho_successor_set_acc_init(RhoSuccessorSetAcc *acc) {
    acc->items = NULL;
    acc->keys = NULL;
    acc->len = 0;
    acc->cap = 0;
}

static void rho_successor_set_acc_free(RhoSuccessorSetAcc *acc) {
    if (acc->keys) {
        for (uint32_t i = 0; i < acc->len; i++) {
            free(acc->keys[i]);
        }
    }
    free(acc->items);
    free(acc->keys);
    acc->items = NULL;
    acc->keys = NULL;
    acc->len = 0;
    acc->cap = 0;
}

static bool rho_successor_set_acc_grow(RhoSuccessorSetAcc *acc) {
    uint32_t next_cap = acc->cap ? acc->cap * 2u : 8u;
    Atom **next_items = cetta_realloc(acc->items,
                                      sizeof(Atom *) * next_cap);
    if (!next_items) return false;
    acc->items = next_items;
    char **next_keys = cetta_realloc(acc->keys,
                                     sizeof(char *) * next_cap);
    if (!next_keys) return false;
    acc->keys = next_keys;
    acc->cap = next_cap;
    return true;
}

static void rho_endpoint_vec_init(RhoEndpointVec *vec) {
    *vec=(RhoEndpointVec){0};
}

static void rho_endpoint_vec_free(RhoEndpointVec *vec) {
    for (uint32_t i=0u;i<vec->len;i++) {
        RhoEndpoint *row=rho_endpoint_at(vec,i);
        if (row->key_owned) free(row->key);
    }
    rho_sort_buffer_free(&vec->storage);
    *vec=(RhoEndpointVec){0};
}

static bool rho_endpoint_vec_release_one(RhoEndpointVec *vec) {
    if (vec->len) {
        RhoEndpoint *row=rho_endpoint_at(vec,--vec->len);
        char *key=row->key_owned ? row->key : NULL;
        row->key=NULL;row->key_owned=false;
        free(key);
        return true;
    }
    if (rho_sort_buffer_has_storage(&vec->storage)) {
        rho_sort_buffer_release_one(&vec->storage);
        return true;
    }
    return false;
}

static bool rho_endpoint_vec_push(RhoEndpointVec *vec,
                                  uint32_t component_index,
                                  RhoView view,
                                  char *key, bool key_owned) {
    if (vec->len==UINT32_MAX) return false;
    if (vec->storage.paged) {
        if (rho_sort_buffer_prepare(&vec->storage,vec->len,sizeof(RhoEndpoint))!=CETTA_SEGMENTED_READY)
            return false;
    } else if (vec->len==vec->storage.capacity) {
        uint32_t capacity=vec->storage.capacity;
        if (capacity>UINT32_MAX/2u) return false;
        uint32_t next_cap=capacity ? capacity*2u : 8u;
        if ((uint64_t)next_cap>SIZE_MAX/sizeof(RhoEndpoint)) return false;
        RhoEndpoint *next=cetta_realloc(vec->storage.linear,sizeof(RhoEndpoint)*next_cap);
        if (!next) return false;
        vec->storage.linear=next;
        vec->storage.capacity=next_cap;
    }
    *rho_endpoint_at(vec,vec->len++)=(RhoEndpoint){.component_index=component_index,
        .view=view,.key=key,.key_owned=key_owned};
    return true;
}

/* ── Strict-core grammar validation ─────────────────────────────────────────
 *
 * Mutual recursion mirrors the calculus: names and processes check each
 * other, a recv binder opens a scope over its body, and a quotation seals
 * the surrounding scope (a quoted process starts a fresh scope).  Non-core
 * forms are rejected with a stored diagnostic, never left inert. */

static bool rho_check_proc(Atom *proc, RhoScope *scope,
                           bool allow_eval_payloads);

static bool rho_check_name_shape(Atom *name, RhoView view) {
    if (!name) { rho_validation_set("missing rho name"); return false; }
    if (name->kind == ATOM_VAR || (view.kind == RHO_QUOTE && view.nargs == 1u)) return true;
    rho_validation_set("rho name must be a quoted process or bound variable");
    return false;
}

static bool rho_check_name(Atom *name, RhoScope *scope,
                           bool allow_eval_payloads) {
    (void)scope;
    RhoView view = rho_view(name);
    if (!rho_check_name_shape(name, view)) return false;
    if (name->kind == ATOM_VAR) return true;
    RhoScope quote_scope;
    rho_scope_init(&quote_scope);
    bool okay = rho_check_proc(view.args[0], &quote_scope, allow_eval_payloads);
    rho_scope_free(&quote_scope);
    return okay;
}

static bool rho_check_proc_shape(Atom *proc, RhoView view, bool allow_eval_payloads) {
    switch (view.kind) {
    case RHO_NIL:
        return true;
    case RHO_PAR:
        return true;
    case RHO_SEND:
        if (view.nargs != 2) {
            rho_validation_set("rho:send expects channel and process payload");
            return false;
        }
        return true;
    case RHO_RECV:
    case RHO_RECV_PERSISTENT: {
        if (view.kind == RHO_RECV_PERSISTENT && !allow_eval_payloads) {
            rho_validation_set(
                "unsupported rho core form 'rho:recv-persistent'");
            return false;
        }
        if (view.nargs != 3) {
            rho_validation_set(
                "%s expects channel, binder, and body",
                view.kind == RHO_RECV_PERSISTENT
                    ? "rho:recv-persistent" : "rho:recv");
            return false;
        }
        if (view.args[1]->kind != ATOM_VAR) {
            rho_validation_set(
                "%s binder must be a variable",
                view.kind == RHO_RECV_PERSISTENT
                    ? "rho:recv-persistent" : "rho:recv");
            return false;
        }
        return true;
    }
    case RHO_DROP:
        if (view.nargs != 1) {
            rho_validation_set("rho:drop expects one name");
            return false;
        }
        return true;
    case RHO_VAL:
        if (!allow_eval_payloads) {
            rho_validation_set("unsupported rho core form 'rho:val'");
            return false;
        }
        if (view.nargs != 1) {
            rho_validation_set("rho:val expects one wrapped value");
            return false;
        }
        return true;
    case RHO_EVAL_PAYLOAD:
        if (!allow_eval_payloads) {
            rho_validation_set(
                "unsupported rho core form 'rho:eval-payload'");
            return false;
        }
        if (view.nargs != 1) {
            rho_validation_set(
                "rho:eval-payload expects one MeTTa payload term");
            return false;
        }
        if (!rho_is_builtin_quote(view.args[0])) {
            rho_validation_set(
                "rho:eval-payload expects one quoted MeTTa payload term");
            return false;
        }
        return true;
    case RHO_QUOTE:
        rho_validation_set("rho:quote is a name, not a process");
        return false;
    case RHO_BAD:
        break;
    }
    if (proc && proc->kind == ATOM_EXPR && proc->expr.len > 0 &&
        proc->expr.elems[0]->kind == ATOM_SYMBOL) {
        rho_validation_set("unsupported rho core form '%s'",
                           atom_name_cstr(proc->expr.elems[0]));
    } else {
        rho_validation_set("unsupported rho process atom");
    }
    return false;
}

static bool rho_check_proc(Atom *proc, RhoScope *scope,
                           bool allow_eval_payloads) {
    RhoView view = rho_view(proc);
    if (!rho_check_proc_shape(proc, view, allow_eval_payloads)) return false;
    switch (view.kind) {
    case RHO_PAR:
        for (uint32_t i = 0u; i < view.nargs; i++)
            if (!rho_check_proc(view.args[i], scope, allow_eval_payloads)) return false;
        return true;
    case RHO_SEND:
        return rho_check_name(view.args[0], scope, allow_eval_payloads) &&
               rho_check_proc(view.args[1], scope, allow_eval_payloads);
    case RHO_RECV:
    case RHO_RECV_PERSISTENT: {
        if (!rho_check_name(view.args[0], scope, allow_eval_payloads)) return false;
        uint32_t mark = rho_scope_mark(scope);
        if (!rho_scope_push(scope, view.args[1]->var_id)) return false;
        bool okay = rho_check_proc(view.args[2], scope, allow_eval_payloads);
        rho_scope_pop(scope, mark);
        return okay;
    }
    case RHO_DROP:
        return rho_check_name(view.args[0], scope, allow_eval_payloads);
    default:
        return true;
    }
}

static bool rho_run_has_strict_syntax(Atom *proc) {
    RhoScope scope;
    bool ok;
    rho_validation_clear();
    rho_scope_init(&scope);
    ok = rho_check_proc(proc, &scope, false);
    rho_scope_free(&scope);
    return ok;
}

static bool rho_run_has_payload_syntax(Atom *proc) {
    RhoScope scope;
    bool ok;
    rho_validation_clear();
    rho_scope_init(&scope);
    ok = rho_check_proc(proc, &scope, true);
    rho_scope_free(&scope);
    return ok;
}

/* ── Alpha-invariant canonical keys ─────────────────────────────────────────
 *
 * Every term gets a text key in which bound variables are numbered by
 * binding order ($#0, $#1, ...) and free variables keep their identity, so
 * alpha-equivalent terms share one key.  Keys make structural congruence a
 * string comparison: rho:par components sort by key, successor sets dedup
 * by key, and endpoint matching compares channel keys.  The name
 * equivalence @(*x) = x is collapsed while keying, so aliases of a channel
 * compare equal. */

static void rho_alpha_init(RhoAlphaEnv *env) {
    env->items = NULL;
    env->len = 0;
    env->cap = 0;
    env->next_index = 0;
}

static void rho_alpha_free(RhoAlphaEnv *env) {
    free(env->items);
    env->items = NULL;
    env->len = 0;
    env->cap = 0;
    env->next_index = 0;
}

static uint32_t rho_alpha_mark(const RhoAlphaEnv *env) {
    return env->len;
}

static void rho_alpha_pop(RhoAlphaEnv *env, uint32_t mark) {
    if (mark <= env->len) env->len = mark;
}

static bool rho_alpha_push(RhoAlphaEnv *env, VarId var_id) {
    if (env->next_index==UINT32_MAX) return false;
    if (env->len == env->cap) {
        uint32_t next_cap=env->cap>UINT32_MAX/2u ? UINT32_MAX : env->cap ? env->cap*2u : 8u;
        size_t count=next_cap;
        if (next_cap<=env->cap || count>SIZE_MAX/sizeof(RhoAlphaEntry)) return false;
        RhoAlphaEntry *next =
            cetta_realloc(env->items, sizeof(RhoAlphaEntry) * next_cap);
        if (!next) return false;
        env->items = next;
        env->cap = next_cap;
    }
    env->items[env->len].var_id = var_id;
    env->items[env->len].index = env->next_index++;
    env->len++;
    return true;
}

static bool rho_alpha_lookup(const RhoAlphaEnv *env, VarId var_id,
                             uint32_t *out_index) {
    for (uint32_t i = env->len; i > 0; i--) {
        if (var_id_eq(env->items[i - 1].var_id, var_id)) {
            if (out_index) *out_index = env->items[i - 1].index;
            return true;
        }
    }
    return false;
}

static bool rho_str_fail(RhoStr *str) {
    str->failed=true;
    rho_validation_set("rho canonical text construction failed");
    return false;
}

static bool rho_str_reserve(RhoStr *str, size_t extra) {
    if (str->failed) return false;
    if (str->len==SIZE_MAX || extra>SIZE_MAX-str->len-1u) return rho_str_fail(str);
    size_t needed = str->len + extra + 1u;
    if (needed <= str->cap) return true;
    size_t next_cap = str->cap ? str->cap : 128u;
    while (next_cap < needed) {
        if (next_cap>SIZE_MAX/2u) {next_cap=needed;break;}
        next_cap*=2u;
    }
    char *next = realloc(str->data, next_cap);
    if (!next) return rho_str_fail(str);
    str->data = next;
    str->cap = next_cap;
    return true;
}

static bool rho_str_append_n(RhoStr *str, const char *text, size_t len) {
    if ((!text && len) || !rho_str_reserve(str, len)) return rho_str_fail(str);
    if (len) memcpy(str->data + str->len, text, len);
    str->len += len;
    str->data[str->len] = '\0';
    return true;
}

static bool rho_str_append(RhoStr *str, const char *text) {
    return text ? rho_str_append_n(str, text, strlen(text)) : rho_str_fail(str);
}

static bool rho_str_appendf(RhoStr *str, const char *fmt, ...) {
    va_list ap;
    va_list ap2;
    int needed;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    needed = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (needed < 0) {
        va_end(ap2);
        return rho_str_fail(str);
    }
    if (!rho_str_reserve(str, (size_t)needed)) {
        va_end(ap2);
        return false;
    }
    int written=vsnprintf(str->data + str->len, str->cap - str->len, fmt, ap2);
    va_end(ap2);
    if (written!=needed) return rho_str_fail(str);
    str->len += (size_t)needed;
    return true;
}

/* A failed append cannot license the already allocated prefix as a key. */
static char *rho_str_take(RhoStr *str,const char *empty) {
    if (str->failed) {
        free(str->data);*str=(RhoStr){0};
        return NULL;
    }
    char *text=str->data ? str->data : rho_heap_strdup(empty);
    *str=(RhoStr){0};
    return text;
}

typedef enum {
    RHO_ATOM_TEXT_ATOM = 0,
    RHO_ATOM_TEXT_CHAR,
} RhoAtomTextActionKind;

typedef struct {
    RhoAtomTextActionKind kind;
    Atom *atom;
    char character;
} RhoAtomTextAction;

typedef struct {
    RhoAtomTextAction *items;
    size_t len;
    size_t cap;
} RhoAtomTextStack;

static bool rho_atom_text_stack_grow(RhoAtomTextStack *stack) {
    size_t next_cap;
    RhoAtomTextAction *next;

    if (!stack || stack->cap > SIZE_MAX / 2u) return false;
    next_cap = stack->cap ? stack->cap * 2u : 64u;
    if (next_cap > SIZE_MAX / sizeof(*next)) return false;
    next = cetta_realloc(stack->items, next_cap * sizeof(*next));
    if (!next) return false;
    stack->items = next;
    stack->cap = next_cap;
    return true;
}

static bool rho_atom_text_stack_push_atom(RhoAtomTextStack *stack,
                                          Atom *atom) {
    if (!stack || !atom) return false;
    if (stack->len == stack->cap && !rho_atom_text_stack_grow(stack)) {
        return false;
    }
    stack->items[stack->len++] = (RhoAtomTextAction){
        .kind = RHO_ATOM_TEXT_ATOM,
        .atom = atom,
        .character = '\0',
    };
    return true;
}

static bool rho_atom_text_stack_push_char(RhoAtomTextStack *stack,
                                          char character) {
    if (!stack) return false;
    if (stack->len == stack->cap && !rho_atom_text_stack_grow(stack)) {
        return false;
    }
    stack->items[stack->len++] = (RhoAtomTextAction){
        .kind = RHO_ATOM_TEXT_CHAR,
        .atom = NULL,
        .character = character,
    };
    return true;
}

static char *rho_atom_text_key_slow(Atom *atom) {
    Arena scratch;
    char *rendered;
    char *out;

    arena_init(&scratch);
    rendered = atom_to_string(&scratch, atom);
    out = rendered ? rho_heap_strdup(rendered) : NULL;
    arena_free(&scratch);
    return out;
}

typedef struct {
    RhoStr *text;
} RhoAtomTextSink;

static void rho_atom_text_sink_init(RhoAtomTextSink *sink, RhoStr *text) {
    sink->text = text;
}

static bool rho_atom_text_sink_append_n(
    RhoAtomTextSink *sink, const char *text, size_t len) {
    if (!sink || (!text && len > 0u)) return false;
    return !sink->text || rho_str_append_n(sink->text, text, len);
}

static bool rho_atom_text_sink_append(
    RhoAtomTextSink *sink, const char *text) {
    return text && rho_atom_text_sink_append_n(sink, text, strlen(text));
}

static bool rho_atom_text_sink_appendf(
    RhoAtomTextSink *sink, const char *fmt, ...) {
    char local[128];
    char *rendered = local;
    va_list ap;
    va_list ap2;
    int needed;
    bool ok;

    va_start(ap, fmt);
    va_copy(ap2, ap);
    needed = vsnprintf(local, sizeof(local), fmt, ap);
    va_end(ap);
    if (needed < 0) {
        va_end(ap2);
        return false;
    }
    if ((size_t)needed >= sizeof(local)) {
        rendered = cetta_malloc((size_t)needed + 1u);
        if (!rendered) {
            va_end(ap2);
            return false;
        }
        if (vsnprintf(rendered, (size_t)needed + 1u, fmt, ap2) != needed) {
            free(rendered);
            va_end(ap2);
            return false;
        }
    }
    va_end(ap2);
    ok = rho_atom_text_sink_append_n(sink, rendered, (size_t)needed);
    if (rendered != local) free(rendered);
    return ok;
}

/* Append byte-for-byte atom_to_string rendering without FILE/open_memstream
 * or a scratch arena.  Canonical rho keys use ordinary (not PeTTa) atom
 * syntax.  Appending directly avoids materializing and then copying a second
 * payload-sized string into the enclosing process key. */
static bool rho_atom_text_key_direct_emit(
    Atom *root, RhoAtomTextSink *sink) {
    RhoAtomTextStack stack = {0};
    Arena observations;
    bool observations_ready = false;
    bool ok = root != NULL && sink != NULL;

    if (ok && root->kind == ATOM_GROUNDED &&
        root->ground.gkind == GV_STRING) {
        ok = rho_atom_text_sink_append(sink, root->ground.sval);
        goto done;
    }
    if (ok) ok = rho_atom_text_stack_push_atom(&stack, root);
    while (ok && stack.len > 0u) {
        RhoAtomTextAction action = stack.items[--stack.len];
        Atom *atom;
        if (action.kind == RHO_ATOM_TEXT_CHAR) {
            ok = rho_atom_text_sink_append_n(
                sink, &action.character, 1u);
            continue;
        }

        atom = action.atom;
        switch (atom->kind) {
        case ATOM_SYMBOL:
            ok = rho_atom_text_sink_append(sink, atom_name_cstr(atom));
            break;
        case ATOM_VAR: {
            CettaFrameIdentity epoch = var_epoch_suffix(atom->var_id);
            if (atom->name_key &&
                atom->name_key->kind == ATOM_GROUNDED &&
                atom->name_key->ground.gkind == GV_INTERNAL_TAG &&
                atom->name_key->ground.ival ==
                    (int64_t)CETTA_INTERNAL_TAG_PRIME_LEXICAL_SLOT) {
                ok = rho_atom_text_sink_appendf(
                    sink, "$%s", atom_symbol_current_id(atom) == SYMBOL_ID_NONE
                        ? "__prime_let" : atom_symbol_bytes(atom));
            } else if (atom->name_key) {
                ok = rho_atom_text_sink_append(sink, "$@") &&
                     (cetta_frame_identity_is_none(epoch) ||
                      rho_atom_text_sink_appendf(
                          sink, "#%" PRIu64, epoch.word)) &&
                     rho_atom_text_stack_push_atom(&stack, atom->name_key);
                break;
            } else {
                ok = rho_atom_text_sink_appendf(
                    sink, "$%s", atom_name_cstr(atom));
            }
            if (ok && !cetta_frame_identity_is_none(epoch)) {
                ok = rho_atom_text_sink_appendf(sink, "#%" PRIu64, epoch.word);
            }
            break;
        }
        case ATOM_GROUNDED:
            switch (atom->ground.gkind) {
            case GV_INT:
                ok = rho_atom_text_sink_appendf(
                    sink, "%ld", (long)atom->ground.ival);
                break;
            case GV_FLOAT: {
                char buffer[64];
                int written = cetta_format_float(
                    buffer, sizeof(buffer), atom->ground.fval);
                ok = written > 0 && (size_t)written < sizeof(buffer) &&
                     rho_atom_text_sink_append_n(
                         sink, buffer, (size_t)written);
                break;
            }
            case GV_BOOL:
                ok = rho_atom_text_sink_append(
                    sink, atom->ground.bval ? "True" : "False");
                break;
            case GV_STRING:
                ok = rho_atom_text_sink_append_n(sink, "\"", 1u);
                for (const char *p = atom->ground.sval; ok && *p; p++) {
                    if (*p == '\n') {
                        ok = rho_atom_text_sink_append(sink, "\\n");
                    } else if (*p == '"') {
                        ok = rho_atom_text_sink_append(sink, "\\\"");
                    } else if (*p == '\\') {
                        ok = rho_atom_text_sink_append(sink, "\\\\");
                    } else {
                        ok = rho_atom_text_sink_append_n(sink, p, 1u);
                    }
                }
                if (ok) {
                    ok = rho_atom_text_sink_append_n(sink, "\"", 1u);
                }
                break;
            case GV_BIGINT:
                ok = rho_atom_text_sink_append(
                    sink, atom_bigint_cstr(atom));
                break;
            case GV_SPACE:
                ok = rho_atom_text_sink_appendf(
                    sink, "<space %p>", atom->ground.ptr);
                break;
            case GV_STATE: {
                StateCell *cell = (StateCell *)atom->ground.ptr;
                RhoStateObservation observation;
                if (!rho_state_observation_acquire(cell, &observation)) {
                    ok = false;
                    break;
                }
                StateCellSnapshot view = rho_state_observation_view(cell, &observation);
                if (observation.identity_pin) {
                    if (!observations_ready) {
                        arena_init_detached(&observations);
                        observations_ready = true;
                    }
                    ok = state_cell_snapshot_retain_into &&
                        state_cell_snapshot_retain_into(&observations, &observation.snapshot);
                }
                ok = ok && cell && view.value &&
                     rho_atom_text_sink_append(sink, "(State ") &&
                     rho_atom_text_stack_push_char(&stack, ')') &&
                     rho_atom_text_stack_push_atom(&stack, view.value);
                rho_state_observation_release(&observation);
#ifdef CETTA_TEST_HOOKS
                if (ok && rho_state_text_observed_test)
                    rho_state_text_observed_test(cell);
#endif
                break;
            }
            case GV_CAPTURE:
                ok = rho_atom_text_sink_append(sink, "capture");
                break;
            case GV_BINDINGS:
                ok = rho_atom_text_sink_appendf(
                    sink, "<bindings %p>", atom->ground.ptr);
                break;
            case GV_TENSOR: {
                /* Preserve the existing text-key oracle. Tensor debug text
                 * describes layout, so tensors are not content-bearing channel names. */
                Arena scratch;
                arena_init_detached(&scratch);
                ok = rho_atom_text_sink_append(sink, atom_to_string(&scratch, atom));
                arena_free(&scratch);
                break;
            }
            case GV_FOREIGN:
                ok = rho_atom_text_sink_appendf(
                    sink, "<foreign %p>", atom->ground.ptr);
                break;
            case GV_STRUCTURAL: {
                char text[256];
                size_t length = atom_structural_display(atom, text, sizeof(text));
                if (length < sizeof(text)) ok = rho_atom_text_sink_append(sink, text);
                else {
                    char *long_text = cetta_malloc(length + 1u);
                    atom_structural_display(atom, long_text, length + 1u);
                    ok = rho_atom_text_sink_append(sink, long_text);
                    free(long_text);
                }
                break;
            }
            case GV_SEAL: {
                char text[256];
                size_t length = atom_seal_display_text(atom, text,
                                                       sizeof(text));
                ok = length < sizeof(text) &&
                     rho_atom_text_sink_append(sink, text);
                break;
            }
            case GV_TERM_GRAPH:
                ok = rho_atom_text_sink_appendf(
                    sink, "<term-graph %p>", atom->ground.ptr);
                break;
            case GV_RATIONAL:
                ok = rho_atom_text_sink_append(
                    sink, atom_rational_cstr(atom));
                break;
            case GV_PRIME_NEED_CAPABILITY:
                ok = rho_atom_text_sink_append(
                    sink, "<prime-need-capability>");
                break;
            case GV_PRIME_CONTEXT:
                ok = rho_atom_text_sink_appendf(
                    sink, "<context %u>",
                    atom_prime_context_depth(atom->ground.prime_context));
                break;
            case GV_INTERNAL_TAG:
                ok = rho_atom_text_sink_appendf(
                    sink, "<internal-tag %ld>",
                    (long)atom->ground.ival);
                break;
            }
            break;
        case ATOM_EXPR:
            ok = rho_atom_text_sink_append_n(sink, "(", 1u) &&
                 rho_atom_text_stack_push_char(&stack, ')');
            for (CettaExprIndex i = atom->expr.len; ok && i > 0u; i--) {
                ok = rho_atom_text_stack_push_atom(
                    &stack, atom->expr.elems[i - 1u]);
                if (ok && i > 1u) {
                    ok = rho_atom_text_stack_push_char(&stack, ' ');
                }
            }
            break;
        }
    }

done:
    free(stack.items);
    if (observations_ready)
        arena_free(&observations);
    return ok;
}

static bool rho_atom_text_key_direct_into(Atom *root, RhoStr *out) {
    RhoAtomTextSink sink;
    rho_atom_text_sink_init(&sink, out);
    return rho_atom_text_key_direct_emit(root, &sink);
}

static char *rho_atom_text_key_direct(Atom *atom) {
    RhoStr out = {0};
    if (!rho_atom_text_key_direct_into(atom, &out)) {
        free(out.data);
        return NULL;
    }
    return rho_str_take(&out,"");
}

static bool rho_atom_text_unambiguous_symbol(const Atom *atom) {
    const unsigned char *text;

    if (!atom || atom->kind != ATOM_SYMBOL) return false;
    text = (const unsigned char *)atom_name_cstr((Atom *)atom);
    if (!text || !(('A' <= text[0] && text[0] <= 'Z') ||
                   ('a' <= text[0] && text[0] <= 'z') ||
                   text[0] == '_')) {
        return false;
    }
    if (strcmp((const char *)text, "True") == 0 ||
        strcmp((const char *)text, "False") == 0 ||
        strcmp((const char *)text, "capture") == 0) {
        return false;
    }
    for (size_t i = 1u; text[i] != '\0'; i++) {
        unsigned char ch = text[i];
        if (!(('A' <= ch && ch <= 'Z') ||
              ('a' <= ch && ch <= 'z') ||
              ('0' <= ch && ch <= '9') ||
              ch == '_' || ch == ':' || ch == '-' || ch == '.' ||
              ch == '+')) {
            return false;
        }
    }
    return true;
}

/* On this deliberately small constructor-term subset, ordinary atom syntax
 * is injective with respect to atom structure.  Its cached structural hash is
 * therefore a sound negative discriminator for the existing textual channel
 * equality.  Unsupported atoms and hash collisions retain exact text-key
 * comparison. */
static bool rho_atom_text_structural_hash_admitted(
    const Atom *atom, bool root) {
    if (!atom) return false;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return rho_atom_text_unambiguous_symbol(atom);
    case ATOM_VAR:
        return false;
    case ATOM_GROUNDED:
        switch (atom->ground.gkind) {
        case GV_INT:
        case GV_BOOL:
            return true;
        case GV_STRING:
            return !root;
        case GV_FLOAT:
        case GV_BIGINT:
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_RATIONAL:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
        case GV_INTERNAL_TAG:
            return false;
        }
        return false;
    case ATOM_EXPR:
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            if (!rho_atom_text_structural_hash_admitted(
                    atom->expr.elems[i], false)) {
                return false;
            }
        }
        return true;
    }
    return false;
}

typedef enum {
    RHO_ATOM_TEXT_RELATION_UNKNOWN = 0,
    RHO_ATOM_TEXT_RELATION_EQUAL,
    RHO_ATOM_TEXT_RELATION_DIFFERENT,
} RhoAtomTextRelation;

/* Decide ordinary atom-text equality directly from constructor structure
 * whenever that decision is representation-independent.  UNKNOWN is a
 * deliberate result: ambiguous symbol/constructor spellings and contextual
 * grounded values retain the exact textual comparison as their oracle.
 *
 * Recursing only through a common unambiguous constructor prefix matters.
 * It prevents an unsafe child spelling from shifting a later textual
 * boundary while still rejecting the overwhelmingly common case where two
 * generated channels first differ at a rigid constructor or literal. */
static RhoAtomTextRelation rho_atom_text_structural_relation(
    const Atom *left, const Atom *right, bool root) {
    bool left_admitted;
    bool right_admitted;

    if (!left || !right) return RHO_ATOM_TEXT_RELATION_UNKNOWN;
    if (left == right) return RHO_ATOM_TEXT_RELATION_EQUAL;

    left_admitted =
        rho_atom_text_structural_hash_admitted(left, root);
    right_admitted =
        rho_atom_text_structural_hash_admitted(right, root);
    if (left_admitted && right_admitted) {
        if (atom_hash((Atom *)left) != atom_hash((Atom *)right)) {
            return RHO_ATOM_TEXT_RELATION_DIFFERENT;
        }
        return atom_eq((Atom *)left, (Atom *)right)
            ? RHO_ATOM_TEXT_RELATION_EQUAL
            : RHO_ATOM_TEXT_RELATION_DIFFERENT;
    }

    if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR ||
        left->expr.len == 0u || right->expr.len == 0u ||
        !rho_atom_text_unambiguous_symbol(left->expr.elems[0]) ||
        !rho_atom_text_unambiguous_symbol(right->expr.elems[0])) {
        return RHO_ATOM_TEXT_RELATION_UNKNOWN;
    }
    if (!atom_symbols_equal(left->expr.elems[0], right->expr.elems[0])) {
        return RHO_ATOM_TEXT_RELATION_DIFFERENT;
    }

    {
        CettaExprIndex common = left->expr.len < right->expr.len
            ? left->expr.len : right->expr.len;
        for (CettaExprIndex i = 1u; i < common; i++) {
            RhoAtomTextRelation child =
                rho_atom_text_structural_relation(
                    left->expr.elems[i], right->expr.elems[i], false);
            if (child != RHO_ATOM_TEXT_RELATION_EQUAL) return child;
        }
    }
    return left->expr.len == right->expr.len
        ? RHO_ATOM_TEXT_RELATION_EQUAL
        : RHO_ATOM_TEXT_RELATION_DIFFERENT;
}

static bool rho_atom_text_key_into(Atom *atom, RhoStr *out) {
    static atomic_int oracle_mode = ATOMIC_VAR_INIT(-1);
    int mode = atomic_load_explicit(&oracle_mode, memory_order_relaxed);
    char *slow;
    size_t mark;
    bool ok;

    if (!out) return false;
    if (mode < 0) {
        int selected = getenv("CETTA_RHO_TEXT_KEY_SLOW_ORACLE") ? 1 : 0;
        int expected = -1;
        if (!atomic_compare_exchange_strong_explicit(
                &oracle_mode, &expected, selected,
                memory_order_relaxed, memory_order_relaxed)) {
            selected = expected;
        }
        mode = selected;
    }
    mark = out->len;
    if (mode == 0) {
        if (rho_atom_text_key_direct_into(atom, out)) return true;
        if (out->failed) return false;
        out->len = mark;
        if (out->data) out->data[mark] = '\0';
    }
    slow = rho_atom_text_key_slow(atom);
    if (!slow) return rho_str_fail(out);
    ok = rho_str_append(out, slow);
    free(slow);
    return ok;
}

static void rho_key_proc_into(Atom *proc, RhoAlphaEnv *env, RhoStr *out);
static void rho_key_name_into(Atom *name, RhoAlphaEnv *env, RhoStr *out);

static void rho_key_var_into(Atom *var, RhoAlphaEnv *env, RhoStr *out) {
    uint32_t index = 0;
    if (rho_alpha_lookup(env, var->var_id, &index)) {
        (void)rho_str_appendf(out, "$#%u", index);
    } else {
        (void)rho_str_appendf(out, "$%s:%" PRIu64 ":%" PRIu64,
                              atom_name_cstr(var), var->var_id.base,
                              var->var_id.epoch.word);
    }
}

static char *rho_key_proc_quoted(Atom *proc) {
    RhoAlphaEnv env;
    RhoStr out = {0};
    rho_alpha_init(&env);
    rho_key_proc_into(proc, &env, &out);
    rho_alpha_free(&env);
    return rho_str_take(&out,"");
}

static void rho_key_name_into(Atom *name, RhoAlphaEnv *env, RhoStr *out) {
    if (!name) {rho_str_fail(out);return;}
    if (name->kind == ATOM_VAR) {
        rho_key_var_into(name, env, out);
        return;
    }
    RhoView view = rho_view(name);
    if (view.kind == RHO_QUOTE && view.nargs == 1) {
        RhoView inner = rho_view(view.args[0]);
        if (inner.kind == RHO_DROP && inner.nargs == 1) {
            rho_key_name_into(inner.args[0], env, out);
            return;
        }
        (void)rho_str_append(out, "@(");
        {
            char *quoted_key = rho_key_proc_quoted(view.args[0]);
            (void)rho_str_append(out, quoted_key);
            free(quoted_key);
        }
        (void)rho_str_append(out, ")");
        return;
    }
    (void)rho_str_append(out, "?bad-name");
}

static void rho_key_proc_into(Atom *proc, RhoAlphaEnv *env, RhoStr *out) {
    if (!proc) {rho_str_fail(out);return;}
    RhoView view = rho_view(proc);
    switch (view.kind) {
    case RHO_NIL:
        (void)rho_str_append(out, "0");
        return;
    case RHO_PAR:
        (void)rho_str_append(out, "par(");
        for (uint32_t i = 0; i < view.nargs; i++) {
            if (i > 0) (void)rho_str_append(out, "|");
            rho_key_proc_into(view.args[i], env, out);
        }
        (void)rho_str_append(out, ")");
        return;
    case RHO_SEND:
        (void)rho_str_append(out, "send(");
        rho_key_name_into(view.args[0], env, out);
        (void)rho_str_append(out, ",");
        rho_key_proc_into(view.args[1], env, out);
        (void)rho_str_append(out, ")");
        return;
    case RHO_RECV:
    case RHO_RECV_PERSISTENT: {
        uint32_t mark = rho_alpha_mark(env);
        (void)rho_str_append(
            out, view.kind == RHO_RECV_PERSISTENT
                ? "recv-persistent(" : "recv(");
        rho_key_name_into(view.args[0], env, out);
        (void)rho_str_append(out, ",");
        if (!rho_alpha_push(env,view.args[1]->var_id)) {rho_str_fail(out);return;}
        rho_key_proc_into(view.args[2], env, out);
        rho_alpha_pop(env, mark);
        (void)rho_str_append(out, ")");
        return;
    }
    case RHO_DROP:
        (void)rho_str_append(out, "drop(");
        rho_key_name_into(view.args[0], env, out);
        (void)rho_str_append(out, ")");
        return;
    case RHO_VAL: {
        (void)rho_str_append(out, "val(");
        (void)rho_atom_text_key_into(view.args[0], out);
        (void)rho_str_append(out, ")");
        return;
    }
    case RHO_EVAL_PAYLOAD: {
        (void)rho_str_append(out, "defer(");
        (void)rho_atom_text_key_into(view.args[0], out);
        (void)rho_str_append(out, ")");
        return;
    }
    case RHO_QUOTE:
    case RHO_BAD:
        break;
    }
    (void)rho_str_append(out, "?bad-proc");
}

static char *rho_key_proc(Atom *proc) {
    RhoAlphaEnv env;
    RhoStr out = {0};
    rho_alpha_init(&env);
    rho_key_proc_into(proc, &env, &out);
    rho_alpha_free(&env);
    return rho_str_take(&out,"");
}

static char *rho_key_name(Atom *name) {
    RhoAlphaEnv env;
    RhoStr out = {0};
    rho_alpha_init(&env);
    rho_key_name_into(name, &env, &out);
    rho_alpha_free(&env);
    return rho_str_take(&out,"");
}

/* A retained rendering of the existing process/name key grammar. Literal
 * bytes and alpha-environment probes are individual actions. A quotation
 * starts a fresh numbering environment without overwriting its parent's
 * bindings. Payload atom rendering remains an explicitly atomic provider. */
typedef struct {
    Atom *atom;
    RhoView view;
    uint32_t stage, position, mark, saved_base, saved_next;
    bool name;
} RhoKeyFrame;

typedef struct {
    CettaRecordStack frames;
    RhoKeyFrame pending_frame;
    RhoAlphaEnv env;
    uint32_t base;
    RhoStr text;
    const char *pending;
    char scalar[128];
    bool done;
} RhoKeyCursor;

static RhoKeyFrame *rho_key_frame_at(RhoKeyCursor *cursor, uint32_t index) {
    return cetta_record_stack_at(&cursor->frames,index,&cursor->pending_frame);
}

static bool rho_key_cursor_push(RhoKeyCursor *cursor, Atom *atom, bool name) {
    if (!atom) return rho_str_fail(&cursor->text);
    if (!cetta_record_stack_request(&cursor->frames,sizeof(RhoKeyFrame))) return false;
    cursor->pending_frame=(RhoKeyFrame){.atom = atom, .name = name};
    return true;
}

static RhoKeyCursor *rho_key_cursor_new_at(Atom *atom, bool name, uint32_t next_index) {
    RhoKeyCursor *cursor = calloc(1u, sizeof(*cursor));
    if (!cursor) return NULL;
    cursor->env.next_index = next_index;
    if (!rho_key_cursor_push(cursor, atom, name)) {
        while (cursor->frames.length) (void)cetta_record_stack_pop(&cursor->frames);
        (void)cetta_record_stack_free_storage(&cursor->frames);
        free(cursor);return NULL;
    }
    return cursor;
}

static RhoKeyCursor *rho_key_cursor_new(Atom *atom, bool name) {
    return rho_key_cursor_new_at(atom, name, 0u);
}

static bool rho_key_cursor_release_frames_one(RhoKeyCursor *cursor) {
    if (!cursor) return false;
    if (cursor->frames.length) {
        (void)cetta_record_stack_pop(&cursor->frames);
        return true;
    }
    if (cursor->frames.slots.blocks) {
        cetta_record_stack_release_storage_one(&cursor->frames);
        return true;
    }
    return false;
}

static bool rho_key_cursor_release_one(RhoKeyCursor **owner) {
    if (!owner || !*owner) return false;
    RhoKeyCursor *cursor=*owner;
    if (rho_key_cursor_release_frames_one(cursor)) return true;
    if (cursor->text.data) {
        free(cursor->text.data);cursor->text.data=NULL;
    } else if (cursor->env.items) {
        rho_alpha_free(&cursor->env);
    } else {
        free(cursor);*owner=NULL;
    }
    return true;
}

static void rho_key_cursor_free(RhoKeyCursor *cursor) {
    if (!cursor) return;
    free(cursor->text.data);
    while (cursor->frames.length) (void)cetta_record_stack_pop(&cursor->frames);
    (void)cetta_record_stack_free_storage(&cursor->frames);
    rho_alpha_free(&cursor->env);
    free(cursor);
}

static bool rho_key_cursor_advance(RhoKeyCursor *cursor) {
    if (!cursor || cursor->text.failed) return false;
    if (cursor->done) return true;
    if (cursor->pending) {
        if (*cursor->pending) {
            if (!rho_str_append_n(&cursor->text, cursor->pending, 1u)) return false;
            cursor->pending++;
        } else cursor->pending = NULL;
        return true;
    }
    if (cursor->frames.pending)
        return cetta_record_stack_prepare(&cursor->frames,&cursor->pending_frame)!=CETTA_SEGMENTED_REFUSED;
    if (!cursor->frames.length) {
        if (cursor->frames.slots.blocks) {
            cetta_record_stack_release_storage_one(&cursor->frames);
            return true;
        }
        cursor->done=true;return true;
    }
    RhoKeyFrame *frame = rho_key_frame_at(cursor,cursor->frames.length - 1u);
    if (frame->stage == UINT32_MAX) { if (!cetta_record_stack_pop(&cursor->frames)) return false; return true; }
    if (frame->name) {
        if (frame->atom->kind == ATOM_VAR) {
            switch (frame->stage) {
            case 0u:
                frame->position = cursor->env.len;
                frame->stage = 10u;
                return true;
            case 10u:
                if (frame->position > cursor->base) {
                    const RhoAlphaEntry *entry = &cursor->env.items[--frame->position];
                    if (var_id_eq(entry->var_id, frame->atom->var_id)) {
                        snprintf(cursor->scalar, sizeof(cursor->scalar), "$#%u", entry->index);
                        cursor->pending = cursor->scalar;
                        frame->stage = UINT32_MAX;
                    }
                } else {
                    cursor->pending = "$";
                    frame->stage = 11u;
                }
                return true;
            case 11u:
                cursor->pending = atom_name_cstr(frame->atom);
                frame->stage = 12u;
                return cursor->pending != NULL;
            case 12u:
                snprintf(cursor->scalar, sizeof(cursor->scalar), ":%" PRIu64 ":%" PRIu64,
                    frame->atom->var_id.base, frame->atom->var_id.epoch.word);
                cursor->pending = cursor->scalar;
                frame->stage = UINT32_MAX;
                return true;
            default:
                return false;
            }
        }
        switch (frame->stage) {
        case 0u: {
            frame->view = rho_view(frame->atom);
            if (frame->view.kind != RHO_QUOTE || frame->view.nargs != 1u) {
                cursor->pending = "?bad-name"; frame->stage = UINT32_MAX; return true;
            }
            RhoView inner = rho_view(frame->view.args[0]);
            if (inner.kind == RHO_DROP && inner.nargs == 1u) {
                frame->atom = inner.args[0]; return true;
            }
            frame->mark = cursor->env.len;
            frame->saved_next = cursor->env.next_index;
            frame->saved_base = cursor->base;
            cursor->base = cursor->env.len;
            cursor->env.next_index = 0u;
            cursor->pending = "@(";
            frame->stage = 1u;
            return true;
        }
        case 1u:
            frame->stage = 2u;
            return rho_key_cursor_push(cursor, frame->view.args[0], false);
        case 2u:
            rho_alpha_pop(&cursor->env, frame->mark);
            cursor->env.next_index = frame->saved_next;
            cursor->base = frame->saved_base;
            cursor->pending = ")";
            frame->stage = UINT32_MAX;
            return true;
        default:
            return false;
        }
    }
    if (!frame->stage) {
        frame->view = rho_view(frame->atom);
        frame->mark = cursor->env.len;
        frame->stage = 1u;
        switch (frame->view.kind) {
        case RHO_NIL: cursor->pending = "0"; frame->stage = UINT32_MAX; break;
        case RHO_PAR: cursor->pending = "par("; break;
        case RHO_SEND: cursor->pending = "send("; break;
        case RHO_RECV: cursor->pending = "recv("; break;
        case RHO_RECV_PERSISTENT: cursor->pending = "recv-persistent("; break;
        case RHO_DROP: cursor->pending = "drop("; break;
        case RHO_VAL: cursor->pending = "val("; break;
        case RHO_EVAL_PAYLOAD: cursor->pending = "defer("; break;
        default: cursor->pending = "?bad-proc"; frame->stage = UINT32_MAX; break;
        }
        return true;
    }
    switch (frame->view.kind) {
    case RHO_PAR:
        if (frame->position == frame->view.nargs) break;
        if (frame->stage == 1u) {
            if (frame->position) cursor->pending = "|";
            frame->stage = 2u;
            return true;
        }
        frame->stage = 1u;
        return rho_key_cursor_push(cursor, frame->view.args[frame->position++], false);
    case RHO_SEND:
    case RHO_RECV:
    case RHO_RECV_PERSISTENT:
        switch (frame->stage++) {
        case 1u: return rho_key_cursor_push(cursor, frame->view.args[0], true);
        case 2u: cursor->pending = ","; return true;
        case 3u:
            if (frame->view.kind == RHO_SEND)
                return rho_key_cursor_push(cursor, frame->view.args[1], false);
            if (!rho_alpha_push(&cursor->env, frame->view.args[1]->var_id))
                return rho_str_fail(&cursor->text);
            return true;
        case 4u:
            if (frame->view.kind != RHO_SEND)
                return rho_key_cursor_push(cursor, frame->view.args[2], false);
            break;
        default: break;
        }
        rho_alpha_pop(&cursor->env, frame->mark);
        break;
    case RHO_DROP:
        if (frame->stage++ == 1u)
            return rho_key_cursor_push(cursor, frame->view.args[0], true);
        break;
    case RHO_VAL:
    case RHO_EVAL_PAYLOAD:
        if (frame->stage++ == 1u)
            return rho_atom_text_key_into(frame->view.args[0], &cursor->text);
        break;
    default:
        return false;
    }
    cursor->pending = ")";
    frame->stage = UINT32_MAX;
    return true;
}

static void rho_key_product_free(RhoKeyProduct *product) {
    if (!product) return;
    free(product->text); free(product);
}

static void rho_process_key_cache_init(
    RhoProcessKeyCache *cache, const Arena *owner,
    const Arena *persistent) {
    *cache = (RhoProcessKeyCache){
        .owner_arena_id = owner ? owner->identity : 0u,
        .persistent_arena_id = persistent ? persistent->identity : 0u,
    };
}

static void rho_process_key_cache_release_keys(RhoProcessKeyCache *cache) {
    if (!cache) return;
    /* Each stored product was allocated once by its successful key job.
     * Repeated source/role lookups borrow that product without another put. */
    for (size_t i=0u;i<cache->memo.inline_len;i++)
        rho_key_product_free((RhoKeyProduct *)cache->memo.inline_slots[i].value);
    for (size_t i=0u;i<cache->memo.cap;i++) {
        const CettaNodeMemoSlot *entry=cetta_node_memo_entry(&cache->memo,i);
        if (entry && entry->node) rho_key_product_free((RhoKeyProduct *)entry->value);
    }
    cetta_node_memo_free(&cache->memo);
}

static void rho_process_key_cache_clear(
    RhoProcessKeyCache *cache, const Arena *owner) {
    if (!cache) return;
    rho_process_key_cache_release_keys(cache);
    cache->owner_arena_id = owner ? owner->identity : 0u;
}

static void rho_process_key_cache_free(RhoProcessKeyCache *cache) {
    if (!cache) return;
    rho_process_key_cache_release_keys(cache);
    *cache = (RhoProcessKeyCache){0};
}

static bool rho_process_key_cache_admits(
    const RhoProcessKeyCache *cache, const Atom *atom) {
    return cache && atom &&
           (atom->flags & ATOM_FLAG_TERM_STABLE) != 0u &&
           (atom->arena_id == 0u ||
            atom->arena_id == cache->owner_arena_id ||
            atom->arena_id == cache->persistent_arena_id);
}

/* Completed reset-context key products only. Mutable/foreign input stays
 * uncached; a pending key or memo replacement is never published. Shifted
 * keys use rho_key_cursor_new_at with their explicit alpha context instead. */
typedef struct {
    RhoProcessKeyCache *cache;
    Atom *atom;
    RhoKeyCursor *key;
    CettaNodeMemoCursor memo;
    RhoKeyProduct *result;
    unsigned stage;
    bool name, admitted, owned, done;
} RhoProcessKeyCursor;

static bool rho_process_key_cursor_begin(RhoProcessKeyCursor *cursor,
    RhoProcessKeyCache *cache, Atom *atom, bool name) {
    if (!atom) return false;
    *cursor=(RhoProcessKeyCursor){.cache=cache,.atom=atom,.name=name,
        .admitted=rho_process_key_cache_admits(cache,atom)};
    if (cursor->admitted)
        cetta_node_memo_find_begin(&cursor->memo,&cache->memo,atom,name);
    else cursor->stage=1u;
    return true;
}

static void rho_process_key_cursor_free(RhoProcessKeyCursor *cursor) {
    cetta_node_memo_cancel(&cursor->memo);
    rho_key_cursor_free(cursor->key);
    if (cursor->owned) rho_key_product_free(cursor->result);
    *cursor=(RhoProcessKeyCursor){0};
}

static bool rho_process_key_cursor_advance(RhoProcessKeyCursor *cursor,
                                            uint64_t *memo_work) {
    if (cursor->done) return true;
    if ((cursor->stage==0u || cursor->stage==3u) && memo_work &&
            !rho_run_charge(memo_work,1u)) return false;
    switch (cursor->stage) {
    case 0u: {
        CettaNodeMemoStatus status=cetta_node_memo_advance(&cursor->memo);
        if (status==CETTA_NODE_MEMO_PENDING) return true;
        if (status==CETTA_NODE_MEMO_FOUND) {
            cursor->result=(RhoKeyProduct *)cursor->memo.value;
            cursor->done=true;
        } else if (status==CETTA_NODE_MEMO_ABSENT) cursor->stage=1u;
        else return false;
        cetta_node_memo_cancel(&cursor->memo);
        return true;
    }
    case 1u:
        cursor->key=rho_key_cursor_new(cursor->atom,cursor->name);
        cursor->stage=2u;
        return cursor->key!=NULL;
    case 2u:
        if (!rho_key_cursor_advance(cursor->key)) return false;
        if (!cursor->key->done) return true;
        cursor->result=malloc(sizeof(*cursor->result));
        if (!cursor->result) return false;
        cursor->owned=true;
        *cursor->result=(RhoKeyProduct){.text=rho_str_take(&cursor->key->text,""),
            .binders=cursor->key->env.next_index};
        rho_key_cursor_free(cursor->key); cursor->key=NULL;
        if (!cursor->result->text) return false;
        if (cursor->admitted) {
            cetta_node_memo_store_begin(&cursor->memo,&cursor->cache->memo,
                cursor->atom,cursor->name,(uintptr_t)cursor->result,SIZE_MAX);
            cursor->stage=3u;
        } else cursor->done=true;
        return true;
    case 3u: {
        CettaNodeMemoStatus status=cetta_node_memo_advance(&cursor->memo);
        if (status==CETTA_NODE_MEMO_PENDING) return true;
        if (status!=CETTA_NODE_MEMO_STORED) return false;
        cursor->owned=false; cursor->done=true;
        cetta_node_memo_cancel(&cursor->memo);
        return true;
    }
    default:
        return false;
    }
}

static RhoKeyProduct *rho_process_key_cursor_take(RhoProcessKeyCursor *cursor,
                                                  bool *owned) {
    if (!cursor->done || !cursor->result || !owned) return NULL;
    RhoKeyProduct *result=cursor->result;
    *owned=cursor->owned;
    cursor->result=NULL; cursor->owned=false;
    return result;
}

static int rho_keyed_atom_cmp(const void *lhs, const void *rhs) {
    const RhoKeyedAtom *a = lhs;
    const RhoKeyedAtom *b = rhs;
    int by_key = strcmp(a->key, b->key);
    if (by_key != 0) return by_key;
    if (a->ordinal < b->ordinal) return -1;
    if (a->ordinal > b->ordinal) return 1;
    return 0;
}

static int rho_endpoint_key_compare(
    const RhoEndpoint *left, const RhoEndpoint *right) {
    return strcmp(left->key, right->key);
}

static int rho_endpoint_cmp_key(const void *lhs, const void *rhs) {
    const RhoEndpoint *a = lhs;
    const RhoEndpoint *b = rhs;
    int by_key = rho_endpoint_key_compare(a, b);
    if (by_key != 0) return by_key;
    if (a->component_index < b->component_index) return -1;
    if (a->component_index > b->component_index) return 1;
    return 0;
}

/* ── Canonical form ─────────────────────────────────────────────────────────
 *
 * Normalization flattens nested rho:par, drops rho:nil components, sorts
 * the survivors under their canonical keys, and orients the name
 * cancellation @(*x) -> x as a directed simplification.  Two structurally
 * congruent processes normalize to the same term. */

static Atom *rho_normalize_proc(Arena *arena, Atom *proc);
static Atom *rho_normalize_name(Arena *arena, Atom *name);

static bool rho_collect_par(Arena *arena, Atom *proc, RhoAtomVec *out) {
    Atom *norm=rho_normalize_proc(arena,proc);
    if (!norm) return false;
    RhoView view=rho_view(norm);
    if (view.kind==RHO_NIL) return true;
    if (view.kind==RHO_PAR) {
        for (uint32_t i=0u;i<view.nargs;i++)
            if (!rho_collect_par(arena,view.args[i],out)) return false;
        return true;
    }
    return rho_vec_push(out,norm);
}

static RhoKeyedAtom *rho_keyed_atoms_new(const RhoAtomVec *vec,char *(*key)(Atom *)) {
    RhoKeyedAtom *items=cetta_malloc(sizeof(*items)*(size_t)vec->len);
    for (uint32_t i=0u;i<vec->len;i++) {
        items[i]=(RhoKeyedAtom){.atom=vec->items[i],.key=key(vec->items[i]),.ordinal=i};
        if (!items[i].key) {
            for (uint32_t j=0u;j<i;j++) free(items[j].key);
            free(items);return NULL;
        }
    }
    return items;
}

static Atom *rho_par_from_vec(Arena *arena, RhoAtomVec *vec) {
    if (vec->len == 0) return rho_nil(arena);
    if (vec->len == 1) return vec->items[0];

    RhoKeyedAtom *items=rho_keyed_atoms_new(vec,rho_key_proc);
    if (!items) return NULL;
    qsort(items, vec->len, sizeof(RhoKeyedAtom), rho_keyed_atom_cmp);

    Atom **args = arena_alloc(arena, sizeof(Atom *) * vec->len);
    for (uint32_t i = 0; i < vec->len; i++) {
        args[i] = items[i].atom;
        free(items[i].key);
    }
    free(items);

    return rho_call(arena, "rho:par", args, vec->len);
}

/* A uniquely enabled COMM has no scheduler choice to encode.  Keep its flat
 * components in their current order and defer canonical sorting until an
 * observation boundary or until contention requires the general scheduler.
 * This is structural-congruence preservation, not an alternative reduction:
 * rho:par ordering is unobservable, and the exact path remains the oracle. */
static Atom *rho_par_from_vec_in_order(Arena *arena, RhoAtomVec *vec) {
    Atom **args;

    if (vec->len == 0) return rho_nil(arena);
    if (vec->len == 1) return vec->items[0];
    args = arena_alloc(arena, sizeof(Atom *) * vec->len);
    for (uint32_t i = 0; i < vec->len; i++) {
        args[i] = vec->items[i];
    }
    return rho_call(arena, "rho:par", args, vec->len);
}

static Atom *rho_copy_var(Arena *arena, Atom *var) {
    if (!var || var->kind != ATOM_VAR) return var;
    return atom_var_like(arena, var, var->var_id);
}

static Atom *rho_normalize_name(Arena *arena, Atom *name) {
    if (!name) return NULL;
    if (name->kind == ATOM_VAR) return rho_copy_var(arena, name);
    RhoView view = rho_view(name);
    if (view.kind == RHO_QUOTE && view.nargs == 1) {
        Atom *inner = rho_normalize_proc(arena, view.args[0]);
        RhoView inner_view = rho_view(inner);
        if (inner_view.kind == RHO_DROP && inner_view.nargs == 1) {
            return rho_normalize_name(arena, inner_view.args[0]);
        }
        return rho_unary(arena, "rho:quote", inner);
    }
    return name;
}

static Atom *rho_normalize_proc(Arena *arena, Atom *proc) {
    RhoView view = rho_view(proc);
    switch (view.kind) {
    case RHO_NIL:
        return rho_nil(arena);
    case RHO_PAR: {
        RhoAtomVec flat;
        rho_vec_init(&flat);
        for (uint32_t i = 0; i < view.nargs; i++) {
            if (!rho_collect_par(arena,view.args[i],&flat)) {rho_vec_free(&flat);return NULL;}
        }
        Atom *out = rho_par_from_vec(arena, &flat);
        rho_vec_free(&flat);
        return out;
    }
    case RHO_SEND:
        return rho_binary(arena, "rho:send",
                          rho_normalize_name(arena, view.args[0]),
                          rho_normalize_proc(arena, view.args[1]));
    case RHO_RECV:
    case RHO_RECV_PERSISTENT:
        return rho_ternary(
                           arena,
                           view.kind == RHO_RECV_PERSISTENT
                               ? "rho:recv-persistent" : "rho:recv",
                           rho_normalize_name(arena, view.args[0]),
                           rho_copy_var(arena, view.args[1]),
                           rho_normalize_proc(arena, view.args[2]));
    case RHO_DROP:
        return rho_unary(arena, "rho:drop",
                         rho_normalize_name(arena, view.args[0]));
    case RHO_VAL:
        return rho_value_proc(arena, view.args[0]);
    case RHO_EVAL_PAYLOAD:
        return rho_unary(arena, "rho:eval-payload", view.args[0]);
    case RHO_QUOTE:
    case RHO_BAD:
        break;
    }
    return proc;
}

/* ── Free variables, renaming, capture-avoiding substitution ────────────────
 *
 * COMM substitutes the sent name for the receive binder.  When the
 * replacement's free variables would be captured by an inner binder, that
 * binder is freshened first.  Substituting a quotation into a drop position
 * unquotes it (*@P -> P): this is the calculus's only dequotation, and it
 * happens exclusively here, under a matched COMM. */

/* The synchronous entry drains the same retained semantic task provider used
 * by canonical COMM. Its definition follows the shared normalization cursor. */
static Atom *rho_subst_proc(Arena *arena, Atom *proc,
                            VarId var_id, Atom *replacement_name);
static Atom *rho_subst_payload_proc(Arena *arena, Atom *proc,
                                    VarId var_id, Atom *payload);

static Atom *rho_fresh_var_like(Arena *arena, Atom *var) {
    return atom_var_like(arena, var, fresh_var_id());
}

bool rhocalc_atom_text_key_correspondence_selftest(Arena *arena) {
    StateCell state = {0};
    Atom *cases[12];
    Atom *different_left;
    Atom *different_right;
    size_t count = 0u;

    if (!arena || !g_symbols) return false;
    cases[count++] = atom_symbol(arena, "alpha");
    cases[count++] = atom_var_with_id(arena, "x", var_id_from_base(17u));
    cases[count++] = atom_var_with_id(
        arena, "epoch", (VarId){19u, {3u}});
    cases[count++] = atom_int(arena, -42);
    cases[count++] = atom_float(arena, 1.25);
    cases[count++] = atom_bool(arena, false);
    cases[count++] = atom_string(arena, "line\n\"quoted\"\\tail");
    cases[count++] = atom_bigint(arena, "123456789012345678901234567890");
#if CETTA_BUILD_WITH_GMP
    cases[count++] = atom_rational(arena, "-22/7");
#else
    /* Rational construction is unavailable without GMP; NULL is not an
     * atom and must not be passed to the rendering correspondence check. */
    if (atom_rational(arena, "-22/7") != NULL) return false;
#endif
    cases[count++] = atom_expr3(
        arena, atom_symbol(arena, "f"),
        atom_string(arena, "nested\nstring"),
        atom_var_with_id(arena, "z", var_id_from_base(23u)));
    state.value = atom_expr2(
        arena, atom_symbol(arena, "held"), atom_int(arena, 9));
    state.content_type = atom_symbol(arena, "Atom");
    cases[count++] = atom_state(arena, &state);
    cases[count++] = rho_value_proc(
        arena, atom_expr2(arena, atom_symbol(arena, "payload"),
                          atom_bool(arena, true)));

    for (size_t i = 0u; i < count; i++) {
        if (!cases[i]) return false;
        char *direct = rho_atom_text_key_direct(cases[i]);
        char *slow = rho_atom_text_key_slow(cases[i]);
        bool equal = direct && slow && strcmp(direct, slow) == 0;
        free(direct);
        free(slow);
        if (!equal) return false;
    }

    {
        Atom *safe_left = atom_expr3(
            arena, atom_symbol(arena, "gslt-rho:rule-channel-v1"),
            atom_symbol(arena, "sha256-safe"), atom_int(arena, 17));
        Atom *safe_right = atom_expr3(
            arena, atom_symbol(arena, "gslt-rho:rule-channel-v1"),
            atom_symbol(arena, "sha256-safe"), atom_int(arena, 17));
        Atom *safe_different = atom_expr3(
            arena, atom_symbol(arena, "gslt-rho:rule-channel-v1"),
            atom_symbol(arena, "sha256-safe"), atom_int(arena, 18));
        Atom *ambiguous_symbol = atom_symbol(arena, "(alpha)");
        Atom *alpha_items[] = {atom_symbol(arena, "alpha")};
        Atom *ambiguous_expr = atom_expr(arena, alpha_items, 1u);
        Atom *nested_unknown_left = atom_expr2(
            arena, atom_symbol(arena, "channel"), ambiguous_symbol);
        Atom *nested_unknown_right = atom_expr2(
            arena, atom_symbol(arena, "channel"), ambiguous_expr);
        Atom *root_string = atom_string(arena, "alpha");
        char *symbol_key = rho_atom_text_key_direct(ambiguous_symbol);
        char *expr_key = rho_atom_text_key_direct(ambiguous_expr);
        bool admitted =
            rho_atom_text_structural_hash_admitted(safe_left, true) &&
            rho_atom_text_structural_hash_admitted(safe_right, true) &&
            atom_hash(safe_left) == atom_hash(safe_right);
        bool rejected =
            !rho_atom_text_structural_hash_admitted(
                ambiguous_symbol, true) &&
            rho_atom_text_structural_hash_admitted(
                ambiguous_expr, true) &&
            !rho_atom_text_structural_hash_admitted(root_string, true) &&
            !rho_atom_text_structural_hash_admitted(cases[1], true) &&
            !rho_atom_text_structural_hash_admitted(cases[4], true);
        bool ambiguity_witness = symbol_key && expr_key &&
            strcmp(symbol_key, expr_key) == 0;
        bool structural_examples =
            rho_atom_text_structural_relation(
                safe_left, safe_right, true) ==
                RHO_ATOM_TEXT_RELATION_EQUAL &&
            rho_atom_text_structural_relation(
                safe_left, safe_different, true) ==
                RHO_ATOM_TEXT_RELATION_DIFFERENT &&
            rho_atom_text_structural_relation(
                nested_unknown_left, nested_unknown_right, true) ==
                RHO_ATOM_TEXT_RELATION_UNKNOWN;
        free(symbol_key);
        free(expr_key);
        if (!admitted || !rejected || !ambiguity_witness ||
            !structural_examples) {
            return false;
        }
    }

    different_left = atom_expr2(
        arena, atom_symbol(arena, "different"), atom_symbol(arena, "left"));
    different_right = atom_expr2(
        arena, atom_symbol(arena, "different"), atom_symbol(arena, "right"));
    {
        char *left = rho_atom_text_key_direct(different_left);
        char *right = rho_atom_text_key_direct(different_right);
        bool distinct = left && right && strcmp(left, right) != 0;
        free(left);
        free(right);
        return distinct;
    }
}

static bool rho_successor_set_acc_push_keyed(RhoSuccessorSetAcc *acc, Atom *norm, char *key) {
    if (acc->len == acc->cap && !rho_successor_set_acc_grow(acc)) {
        free(key);
        return false;
    }
    acc->items[acc->len] = norm;
    acc->keys[acc->len] = key;
    acc->len++;
    return true;
}

static void rho_successor_set_acc_finish(RhoSuccessorSetAcc *acc, RhoSuccessorSet *out) {
    if (acc->len > 1) {
        RhoKeyedAtom *items = cetta_malloc(sizeof(RhoKeyedAtom) * acc->len);
        for (uint32_t i = 0; i < acc->len; i++) {
            items[i].atom = acc->items[i];
            items[i].key = acc->keys[i];
            items[i].ordinal = i;
        }
        qsort(items, acc->len, sizeof(RhoKeyedAtom), rho_keyed_atom_cmp);
        uint32_t write = 0;
        char *last_key = NULL;
        for (uint32_t i = 0; i < acc->len; i++) {
            if (last_key && strcmp(items[i].key, last_key) == 0) {
                free(items[i].key);
                continue;
            }
            if (last_key) free(last_key);
            acc->items[write++] = items[i].atom;
            last_key = items[i].key;
        }
        if (last_key) free(last_key);
        acc->len = write;
        free(items);
    } else if (acc->len == 1) {
        free(acc->keys[0]);
    }
    free(acc->keys);
    out->items = acc->items;
    out->len = acc->len;
    acc->items = NULL;
    acc->keys = NULL;
    acc->len = 0;
    acc->cap = 0;
}

static Atom *rho_rebuild_reaction_with_order(
    Arena *arena, RhoAtomVec *components,
    uint32_t send_index, uint32_t recv_index,
    Atom *body, bool canonical_order) {
    RhoAtomVec out;
    bool retain_recv;

    if (!arena || !components || send_index >= components->len ||
        recv_index >= components->len || send_index == recv_index) {
        return NULL;
    }
    retain_recv =
        rho_view(components->items[recv_index]).kind == RHO_RECV_PERSISTENT;
    rho_vec_init(&out);
    for (uint32_t i = 0; i < components->len; i++) {
        if (i == send_index || (i == recv_index && !retain_recv)) continue;
        if (!rho_vec_push(&out, components->items[i])) {
            rho_vec_free(&out);
            return NULL;
        }
    }
    RhoView body_view = rho_view(body);
    if (body_view.kind == RHO_PAR) {
        for (uint32_t i = 0; i < body_view.nargs; i++) {
            if (!rho_vec_push(&out, body_view.args[i])) {
                rho_vec_free(&out);
                return NULL;
            }
        }
    } else if (body_view.kind != RHO_NIL) {
        if (!rho_vec_push(&out, body)) {
            rho_vec_free(&out);
            return NULL;
        }
    }
    Atom *proc = canonical_order
        ? rho_par_from_vec(arena, &out)
        : rho_par_from_vec_in_order(arena, &out);
    rho_vec_free(&out);
    return proc;
}

static Atom *rho_rebuild_reaction(Arena *arena, RhoAtomVec *components,
                                  uint32_t send_index, uint32_t recv_index,
                                  Atom *body) {
    return rho_rebuild_reaction_with_order(
        arena, components, send_index, recv_index, body, true);
}

static Atom *rho_rebuild_unique_reaction(
    Arena *arena, RhoAtomVec *components,
    uint32_t send_index, uint32_t recv_index, Atom *body) {
    return rho_rebuild_reaction_with_order(
        arena, components, send_index, recv_index, body, false);
}

static Atom *rho_endpoint_direct_value_channel(RhoView endpoint) {
    RhoView channel;
    RhoView quoted;

    if (endpoint.nargs == 0u) return NULL;
    channel = rho_view(endpoint.args[0]);
    if (channel.kind != RHO_QUOTE || channel.nargs != 1u) return NULL;
    quoted = rho_view(channel.args[0]);
    if (quoted.kind != RHO_VAL || quoted.nargs != 1u) return NULL;
    return quoted.args[0];
}

static bool rho_collect_endpoint(RhoAtomVec *components,uint32_t index,
        RhoEndpointVec *sends,RhoEndpointVec *recvs) {
    RhoView view=rho_view(components->items[index]);
    RhoEndpointVec *target=NULL;
    if (view.kind==RHO_SEND && view.nargs==2u) target=sends;
    else if ((view.kind==RHO_RECV || view.kind==RHO_RECV_PERSISTENT) && view.nargs==3u)
        target=recvs;
    if (!target) return true;
    char *key=rho_key_name(view.args[0]);
    if (!key) return false;
    if (rho_endpoint_vec_push(target,index,view,key,true)) return true;
    free(key);
    return false;
}

static bool rho_collect_endpoints(RhoAtomVec *components,
                                  RhoEndpointVec *sends,
                                  RhoEndpointVec *recvs) {
    for (uint32_t i=0u;i<components->len;i++)
        if (!rho_collect_endpoint(components,i,sends,recvs)) return false;
    if (sends->len > 1) {
        qsort(sends->storage.linear, sends->len, sizeof(RhoEndpoint),
              rho_endpoint_cmp_key);
    }
    if (recvs->len > 1) {
        qsort(recvs->storage.linear, recvs->len, sizeof(RhoEndpoint),
              rho_endpoint_cmp_key);
    }
    return true;
}

/* The determinate fast path only needs to know whether there is exactly one
 * enabled COMM; it does not need a lexical ordering of every channel.  Keep
 * direct @(val(payload)) channels in their constructor representation so
 * equality can be decided lazily.  Other channel forms retain the ordinary
 * textual key. */
static bool rho_endpoint_prepare_single_comm_key(RhoEndpoint *endpoint) {
    Atom *payload;

    if (!endpoint || endpoint->view.nargs == 0u) return false;
    payload = rho_endpoint_direct_value_channel(endpoint->view);
    if (payload) {
        endpoint->direct_value_channel = payload;
        return true;
    }
    endpoint->key = rho_key_name(endpoint->view.args[0]);
    return endpoint->key != NULL;
}

static bool rho_collect_endpoints_for_single_comm(
    RhoAtomVec *components, RhoEndpointVec *sends,
    RhoEndpointVec *recvs) {
    for (uint32_t i = 0u; i < components->len; i++) {
        RhoView view = rho_view(components->items[i]);
        RhoEndpointVec *target = NULL;
        if (view.kind == RHO_SEND && view.nargs == 2u) {
            target = sends;
        } else if ((view.kind == RHO_RECV ||
                    view.kind == RHO_RECV_PERSISTENT) &&
                   view.nargs == 3u) {
            target = recvs;
        }
        if (!target) continue;
        if (!rho_endpoint_vec_push(target, i, view, NULL,true)) return false;
        if (!rho_endpoint_prepare_single_comm_key(
                rho_endpoint_at(target,target->len-1u))) {
            return false;
        }
    }
    return true;
}

static bool rho_single_comm_channels_equal(
    const RhoEndpoint *left, const RhoEndpoint *right, bool *out_equal) {
    static atomic_int oracle_mode = ATOMIC_VAR_INIT(-1);
    int mode = atomic_load_explicit(&oracle_mode, memory_order_relaxed);
    char *left_key;
    char *right_key;

    if (!left || !right || !out_equal) return false;
    if (mode < 0) {
        int selected = getenv("CETTA_RHO_STRUCTURAL_KEY_ORACLE") ? 1 : 0;
        int expected = -1;
        if (!atomic_compare_exchange_strong_explicit(
                &oracle_mode, &expected, selected,
                memory_order_relaxed, memory_order_relaxed)) {
            selected = expected;
        }
        mode = selected;
    }
    *out_equal = false;
    if (left->direct_value_channel && right->direct_value_channel) {
        RhoAtomTextRelation relation =
            rho_atom_text_structural_relation(
                left->direct_value_channel,
                right->direct_value_channel, true);
        if (relation != RHO_ATOM_TEXT_RELATION_UNKNOWN) {
            bool structural_equal =
                relation == RHO_ATOM_TEXT_RELATION_EQUAL;
            if (mode != 0) {
                bool text_equal;
                left_key = rho_key_name(left->view.args[0]);
                right_key = rho_key_name(right->view.args[0]);
                if (!left_key || !right_key) {
                    free(left_key);
                    free(right_key);
                    return false;
                }
                text_equal = strcmp(left_key, right_key) == 0;
                free(left_key);
                free(right_key);
                if (structural_equal != text_equal) {
                    rho_validation_set(
                        "rho structural channel equality disagrees with text oracle");
                    return false;
                }
            }
            *out_equal = structural_equal;
            return true;
        }
    } else if (!left->direct_value_channel &&
               !right->direct_value_channel) {
        if (!left->key || !right->key) return false;
        *out_equal = strcmp(left->key, right->key) == 0;
        return true;
    }

    /* Structural UNKNOWN and mixed channel forms defer to the existing exact
     * textual channel-key oracle. */
    left_key = rho_key_name(left->view.args[0]);
    right_key = rho_key_name(right->view.args[0]);
    if (!left_key || !right_key) {
        free(left_key);
        free(right_key);
        return false;
    }
    *out_equal = strcmp(left_key, right_key) == 0;
    free(left_key);
    free(right_key);
    return true;
}

/* ── rhometta payload isolation ─────────────────────────────────────────────
 *
 * Read-only-snapshot support: a per-payload map from each original space to its
 * copy-on-write overlay.  Every space a payload could reach gets one, so writes
 * land in per-payload scratch and never escape to a sibling payload. */
typedef struct {
    Space **orig;
    Space **overlay;
    int len, cap;
    Space *inline_orig[16];
    Space *inline_overlay[16];
} RhoOverlayMap;

typedef struct {
    StateCell **orig;
    StateCell **clone;
    int len, cap;
    RhoStateObservation *observations;
    int observation_cap;
    StateCell *inline_orig[16];
    StateCell *inline_clone[16];
    CettaEvalPayloadFrame *source_frame;
    Arena *source_arena;
} RhoStateCloneMap;

static bool rho_state_clone_observations_ensure(RhoStateCloneMap *map,
                                                int capacity) {
    if (map->observation_cap >= capacity)
        return true;
    if (capacity <= 0 || (size_t)capacity > SIZE_MAX / sizeof(*map->observations))
        return false;
    RhoStateObservation *next = cetta_fallible_calloc((size_t)capacity, sizeof(*next));
    if (!next)
        return false;
    if (map->observations)
        memcpy(next, map->observations, (size_t)map->len * sizeof(*next));
    free(map->observations);
    map->observations = next;
    map->observation_cap = capacity;
    return true;
}

static bool rho_state_clone_observe(RhoStateCloneMap *map, int index,
                                     StateCell *cell) {
    RhoStateObservation observation;
    if (!rho_state_observation_acquire(cell, &observation))
        return false;
    if (!observation.identity_pin)
        return true;
    if (!rho_state_clone_observations_ensure(map, map->cap)) {
        rho_state_observation_release(&observation);
        return false;
    }
    map->observations[index] = observation;
    return true;
}

static StateCellSnapshot rho_state_clone_view(const RhoStateCloneMap *map,
                                              int index) {
    if (map->observations && index < map->observation_cap &&
        map->observations[index].identity_pin)
        return map->observations[index].snapshot;
    return (StateCellSnapshot){.value = map->orig[index]->value,
        .content_type = map->orig[index]->content_type};
}

static bool rho_map_next_capacity(int current_cap, int min_needed,
                                  size_t elem_size, int *out_next) {
    int next = current_cap > 0 ? current_cap : 16;
    if (!out_next || min_needed <= 0 || elem_size == 0)
        return false;
    while (next < min_needed) {
        if (next > INT_MAX / 2)
            return false;
        next *= 2;
    }
    if ((size_t)next > SIZE_MAX / elem_size)
        return false;
    *out_next = next;
    return true;
}

static bool rho_overlay_map_ensure(RhoOverlayMap *map, int min_needed) {
    int next_cap;
    if (!map)
        return false;
    if (!map->orig) {
        map->orig = map->inline_orig;
        map->overlay = map->inline_overlay;
        map->cap = (int)(sizeof(map->inline_orig) / sizeof(map->inline_orig[0]));
    }
    if (map->cap >= min_needed)
        return true;
    if (!rho_map_next_capacity(map->cap, min_needed, sizeof(Space *),
                               &next_cap))
        return false;
    if (map->orig == map->inline_orig) {
        Space **orig = cetta_malloc(sizeof(Space *) * (size_t)next_cap);
        Space **overlay = cetta_malloc(sizeof(Space *) * (size_t)next_cap);
        if (map->len > 0) {
            memcpy(orig, map->orig, sizeof(Space *) * (size_t)map->len);
            memcpy(overlay, map->overlay, sizeof(Space *) * (size_t)map->len);
        }
        map->orig = orig;
        map->overlay = overlay;
    } else {
        map->orig =
            cetta_realloc(map->orig, sizeof(Space *) * (size_t)next_cap);
        map->overlay =
            cetta_realloc(map->overlay, sizeof(Space *) * (size_t)next_cap);
    }
    map->cap = next_cap;
    return true;
}

static void rho_overlay_map_free(RhoOverlayMap *map) {
    if (!map)
        return;
    if (map->orig && map->orig != map->inline_orig)
        free(map->orig);
    if (map->overlay && map->overlay != map->inline_overlay)
        free(map->overlay);
    map->orig = map->inline_orig;
    map->overlay = map->inline_overlay;
    map->len = 0;
    map->cap = (int)(sizeof(map->inline_orig) / sizeof(map->inline_orig[0]));
}

static bool rho_state_clone_map_ensure(RhoStateCloneMap *map, int min_needed) {
    int next_cap;
    if (!map)
        return false;
    if (!map->orig) {
        map->orig = map->inline_orig;
        map->clone = map->inline_clone;
        map->cap = (int)(sizeof(map->inline_orig) / sizeof(map->inline_orig[0]));
    }
    if (map->cap >= min_needed)
        return true;
    if (!rho_map_next_capacity(map->cap, min_needed, sizeof(StateCell *),
                               &next_cap))
        return false;
    if (map->observations && !rho_state_clone_observations_ensure(map, next_cap))
        return false;
    if (map->orig == map->inline_orig) {
        StateCell **orig =
            cetta_malloc(sizeof(StateCell *) * (size_t)next_cap);
        StateCell **clone =
            cetta_malloc(sizeof(StateCell *) * (size_t)next_cap);
        if (map->len > 0) {
            memcpy(orig, map->orig, sizeof(StateCell *) * (size_t)map->len);
            memcpy(clone, map->clone, sizeof(StateCell *) * (size_t)map->len);
        }
        map->orig = orig;
        map->clone = clone;
    } else {
        map->orig =
            cetta_realloc(map->orig, sizeof(StateCell *) * (size_t)next_cap);
        map->clone =
            cetta_realloc(map->clone, sizeof(StateCell *) * (size_t)next_cap);
    }
    map->cap = next_cap;
    return true;
}

static void rho_state_clone_map_free(RhoStateCloneMap *map) {
    if (!map)
        return;
    if (map->observations) {
        for (int i = 0; i < map->len; i++)
            rho_state_observation_release(&map->observations[i]);
        free(map->observations);
        map->observations = NULL;
        map->observation_cap = 0;
    }
    if (map->orig && map->orig != map->inline_orig)
        free(map->orig);
    if (map->clone && map->clone != map->inline_clone)
        free(map->clone);
    map->orig = map->inline_orig;
    map->clone = map->inline_clone;
    map->len = 0;
    map->cap = (int)(sizeof(map->inline_orig) / sizeof(map->inline_orig[0]));
}

static Space *rho_overlay_for(const RhoOverlayMap *map, Space *orig) {
    for (int i = 0; i < map->len; i++)
        if (map->orig[i] == orig) return map->overlay[i];
    return NULL;
}

static StateCell *rho_state_clone_for(const RhoStateCloneMap *map,
                                      StateCell *orig) {
    for (int i = 0; i < map->len; i++)
        if (map->orig[i] == orig) return map->clone[i];
    return NULL;
}

static StateCell *rho_state_visible(StateCell *cell) {
    return eval_resolve_state_read ? eval_resolve_state_read(cell) : cell;
}

static bool rho_state_source_descriptor(const RhoStateCloneMap *map,StateCell *cell,
    Atom **value,Atom **content_type) {
    if (!cell || !value || !content_type) return false;
    if (map->source_frame && eval_payload_frame_source_state)
        return eval_payload_frame_source_state(map->source_frame,map->source_arena,
            cell,value,content_type);
    /* A managed cell is read through the snapshot taken when it was noted. */
    for (int i=0;i<map->len;i++)
        if (map->orig[i]==cell) {
            StateCellSnapshot view=rho_state_clone_view(map,i);
            *value=view.value;*content_type=view.content_type;
            return true;
        }
    *value=cell->value;*content_type=cell->content_type;
    return true;
}

/* Add `orig` to the map (deduped), creating its copy-on-write overlay. */
static bool rho_overlay_map_bind_pair(RhoOverlayMap *map,Space *orig,Space *overlay);

static bool rho_overlay_map_add(RhoOverlayMap *map, Space *orig) {
    Space *ov;
    if (!orig || rho_overlay_for(map, orig))
        return true;
    Space *visible=eval_resolve_space_read ? eval_resolve_space_read(orig) : orig;
    if (!visible) return false;
    ov=rho_overlay_for(map,visible);
    if (ov) return rho_overlay_map_bind_pair(map,orig,ov);
    int needed=visible==orig ? 1 : 2;
    if (map->len>INT_MAX-needed || !rho_overlay_map_ensure(map,map->len+needed))
        return false;
    ov = cetta_malloc(sizeof(Space));
    if (!ov)
        return false;
    if (!space_init_overlay_local(ov, visible)) {
        free(ov);
        return false;
    }
    if (!eval_payload_track_scratch_space(ov)) {
        space_free(ov);
        free(ov);
        return false;
    }
    /* Raw references and the parent's already visible reference name one
     * child view, including when both occur in the same payload graph. */
    return rho_overlay_map_bind_pair(map,orig,ov) &&
        (visible==orig || rho_overlay_map_bind_pair(map,visible,ov));
}

static bool rho_overlay_map_bind_pair(RhoOverlayMap *map, Space *orig,
                                      Space *overlay) {
    if (!orig || !overlay)
        return false;
    for (int i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            map->overlay[i] = overlay;
            return true;
        }
    }
    if (map->len==INT_MAX || !rho_overlay_map_ensure(map, map->len + 1))
        return false;
    map->orig[map->len] = orig;
    map->overlay[map->len] = overlay;
    map->len++;
    return true;
}

static bool rho_state_clone_map_note(RhoStateCloneMap *map, StateCell *orig,
                                     bool *inserted) {
    if (inserted)
        *inserted = false;
    if (!map) return false;
    if (!orig)
        return true;
    /* Discovery precedes materialization. A recorded source with a pending
     * NULL image is already known, including on a resource backedge:
     * testing the clone would revisit State cycles forever. The visible
     * cell's contents are observed once, when it is first noted. */
    for (int i=0;i<map->len;i++)
        if (map->orig[i]==orig) return true;
    StateCell *visible=rho_state_visible(orig);
    if (!visible) return false;
    bool known=false;
    for (int i=0;i<map->len;i++) known=known || map->orig[i]==visible;
    int needed=(known ? 0 : 1)+(orig!=visible ? 1 : 0);
    if (map->len>INT_MAX-needed || !rho_state_clone_map_ensure(map,map->len+needed)) return false;
    if (!known) {
        if (!rho_state_clone_observe(map, map->len, visible)) return false;
        map->orig[map->len]=visible;map->clone[map->len++]=NULL;
    }
    if (orig!=visible) {
        if (!rho_state_clone_observe(map, map->len, orig)) return false;
        map->orig[map->len]=orig;map->clone[map->len++]=NULL;
    }
    if (inserted) *inserted=!known;
    return true;
}

static bool rho_state_clone_map_bind_pair(RhoStateCloneMap *map, StateCell *orig,
                                          StateCell *clone) {
    if (!orig || !clone)
        return false;
    for (int i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            map->clone[i] = clone;
            return true;
        }
    }
    if (!rho_state_clone_map_ensure(map, map->len + 1))
        return false;
    if (!rho_state_clone_observe(map, map->len, orig))
        return false;
    map->orig[map->len] = orig;
    map->clone[map->len] = clone;
    map->len++;
    return true;
}

static Atom *rho_atom_rebind_resources(Arena *arena, Atom *atom,
                                       const RhoOverlayMap *space_map,
                                       const RhoStateCloneMap *state_map);

/* Collect every GV_SPACE literal baked into the payload term into the map. */
static bool rho_collect_space_ptrs_into_map(RhoOverlayMap *map, Atom *atom) {
    if (!atom)
        return true;
    if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_SPACE)
            return rho_overlay_map_add(map, (Space *)atom->ground.ptr);
        return true;
    }
    if (atom->kind != ATOM_EXPR)
        return true;
    for (CettaExprIndex i = 0; i < atom->expr.len; i++)
        if (!rho_collect_space_ptrs_into_map(map, atom->expr.elems[i]))
            return false;
    return true;
}

static bool rho_collect_state_ptrs_into_map(RhoStateCloneMap *map, Atom *atom) {
    if (!atom)
        return true;
    if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_STATE) {
            StateCell *cell = (StateCell *)atom->ground.ptr;
            bool inserted = false;
            if (!rho_state_clone_map_note(map, cell, &inserted))
                return false;
            cell=rho_state_visible(cell);
            if (inserted && cell) {
                Atom *value=NULL,*content_type=NULL;
                if (!rho_state_source_descriptor(map,cell,&value,&content_type) ||
                    !rho_collect_state_ptrs_into_map(map,value) ||
                    !rho_collect_state_ptrs_into_map(map,content_type)) return false;
            }
        }
        return true;
    }
    if (atom->kind != ATOM_EXPR)
        return true;
    for (CettaExprIndex i = 0; i < atom->expr.len; i++)
        if (!rho_collect_state_ptrs_into_map(map, atom->expr.elems[i]))
            return false;
    return true;
}

static bool rho_state_clone_map_materialize(RhoStateCloneMap *map,
                                            Arena *owner,
                                            const RhoOverlayMap *space_map,
                                            uint64_t owner_epoch) {
    if (!map || !owner)
        return false;
    for (int i = 0; i < map->len; i++) {
        if (map->clone[i])
            continue;
        StateCell *visible=rho_state_visible(map->orig[i]);
        for (int j=0;j<i;j++)
            if (rho_state_visible(map->orig[j])==visible) {
                map->clone[i]=map->clone[j];break;
            }
        if (map->clone[i]) continue;
        map->clone[i] = cetta_malloc(sizeof(StateCell));
        if (!map->clone[i])
            return false;
        map->clone[i]->value = NULL;
        map->clone[i]->content_type = NULL;
        map->clone[i]->payload_owner_epoch = owner_epoch;
        map->clone[i]->payload_export_owner_epoch = 0;
        if (!eval_payload_track_scratch_state(map->clone[i])) {
            free(map->clone[i]);
            map->clone[i] = NULL;
            return false;
        }
    }
    for (int i = 0; i < map->len; i++) {
        StateCell *orig = rho_state_visible(map->orig[i]);
        StateCell *clone = map->clone[i];
        if (!orig || !clone)
            continue;
        bool filled=false;
        for (int j=0;j<i;j++) filled=filled || map->clone[j]==clone;
        if (filled) continue;
        Atom *value=NULL,*content_type=NULL;
        if (!rho_state_source_descriptor(map,orig,&value,&content_type)) return false;
        if (value) {
            clone->value =
                rho_atom_rebind_resources(owner,value,space_map,map);
            if (!clone->value)
                return false;
        }
        if (content_type) {
            clone->content_type = rho_atom_rebind_resources(
                owner,content_type,space_map,map);
            if (!clone->content_type)
                return false;
        }
    }
    return true;
}

static bool rho_eval_registry_init(Registry *dst, Registry *src,
                                   const RhoOverlayMap *space_map,
                                   const RhoStateCloneMap *state_map,
                                   Space *self_overlay,
                                   Arena *arena) {
    registry_init(dst);
    if (!dst) return true;
    if (src) {
        for (uint32_t i = 0; i < src->len; i++) {
            Atom *value;
            if (!src->entries[i].value) {
                continue;
            }
            value = rho_atom_rebind_resources(
                arena, src->entries[i].value, space_map, state_map);
            if (!value)
                return false;
            if (!registry_copy_entry(dst, src, i, value)) return false;
        }
    }
    if (g_builtin_syms.self != SYMBOL_ID_NONE && self_overlay &&
        !registry_lookup_id(dst,g_builtin_syms.self)) {
        registry_bind_id(dst, g_builtin_syms.self, atom_space(arena, self_overlay));
    }
    return true;
}

static Atom *rho_atom_rebind_resources(Arena *arena, Atom *atom,
                                       const RhoOverlayMap *space_map,
                                       const RhoStateCloneMap *state_map) {
    Atom **elems;
    if (!arena || !atom)
        return NULL;
    if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_SPACE) {
            Space *ov = rho_overlay_for(space_map, (Space *)atom->ground.ptr);
            if (ov)
                return atom_space(arena, ov);
        } else if (atom->ground.gkind == GV_STATE) {
            StateCell *clone =
                rho_state_clone_for(state_map, (StateCell *)atom->ground.ptr);
            if (clone)
                return atom_state(arena, clone);
        }
        return atom_deep_copy(arena, atom);
    }
    if (atom->kind == ATOM_SYMBOL)
        return atom_symbol_copy(arena, atom);
    if (atom->kind == ATOM_VAR)
        return atom_var_like(arena, atom, atom->var_id);
    if (atom->kind != ATOM_EXPR)
        return atom_deep_copy(arena, atom);
    elems = arena_alloc(arena, sizeof(Atom *) * atom->expr.len);
    if (!elems)
        return NULL;
    for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
        elems[i] = rho_atom_rebind_resources(arena, atom->expr.elems[i],
                                             space_map, state_map);
        if (!elems[i])
            return NULL;
    }
    return atom_expr_rebuild(arena, atom, elems, atom->expr.len);
}

typedef struct {
    Space **orig;
    Space **stable;
    uint64_t *export_owner_epoch;
    CettaCount len, cap;
} RhoPromotedSpaceMap;

typedef struct {
    StateCell **orig;
    StateCell **stable;
    void **identity_pins;
    CettaCount pin_cap;
    uint64_t *export_owner_epoch;
    CettaCount len, cap;
    const RhocalcPayloadProvider *provider;
    void *provider_job;
    CettaCount result_index;
} RhoPromotedStateMap;

static Space *rho_promoted_space_for(const RhoPromotedSpaceMap *map,
                                     Space *orig,
                                     uint64_t export_owner_epoch,
                                     bool *alias_fault) {
    if (!map || !orig)
        return NULL;
    for (CettaCount i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            if (map->export_owner_epoch &&
                map->export_owner_epoch[i] != export_owner_epoch) {
                if (alias_fault)
                    *alias_fault = true;
                return NULL;
            }
            return map->stable[i];
        }
    }
    return NULL;
}

static StateCell *rho_promoted_state_for(const RhoPromotedStateMap *map,
                                         StateCell *orig,
                                         uint64_t export_owner_epoch,
                                         bool *alias_fault) {
    if (!map || !orig)
        return NULL;
    for (CettaCount i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            if (map->export_owner_epoch &&
                map->export_owner_epoch[i] != export_owner_epoch) {
                if (alias_fault)
                    *alias_fault = true;
                return NULL;
            }
            return map->stable[i];
        }
    }
    return NULL;
}

static bool rho_promoted_space_bind(RhoPromotedSpaceMap *map,
                                    Space *orig,
                                    Space *stable,
                                    uint64_t export_owner_epoch,
                                    bool *alias_fault) {
    CettaCount next_cap;
    if (!map || !orig || !stable)
        return false;
    for (CettaCount i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            if (map->export_owner_epoch &&
                map->export_owner_epoch[i] != export_owner_epoch) {
                if (alias_fault)
                    *alias_fault = true;
                return false;
            }
            map->stable[i] = stable;
            return true;
        }
    }
    if (map->len >= map->cap) {
        next_cap = map->cap ? map->cap * 2u : 8u;
        map->orig = cetta_realloc(map->orig, sizeof(Space *) * (size_t)next_cap);
        map->stable =
            cetta_realloc(map->stable, sizeof(Space *) * (size_t)next_cap);
        map->export_owner_epoch =
            cetta_realloc(map->export_owner_epoch,
                          sizeof(uint64_t) * (size_t)next_cap);
        map->cap = next_cap;
    }
    map->orig[map->len] = orig;
    map->stable[map->len] = stable;
    map->export_owner_epoch[map->len] = export_owner_epoch;
    map->len++;
    return true;
}

static bool rho_promoted_state_bind(RhoPromotedStateMap *map,
                                    StateCell *orig,
                                    StateCell *stable,
                                    uint64_t export_owner_epoch,
                                    bool *alias_fault) {
    CettaCount next_cap;
    if (!map || !orig || !stable)
        return false;
    for (CettaCount i = 0; i < map->len; i++) {
        if (map->orig[i] == orig) {
            if (map->export_owner_epoch &&
                map->export_owner_epoch[i] != export_owner_epoch) {
                if (alias_fault)
                    *alias_fault = true;
                return false;
            }
            map->stable[i] = stable;
            return true;
        }
    }
    if (map->len >= map->cap) {
        next_cap = map->cap ? map->cap * 2u : 8u;
        map->orig =
            cetta_realloc(map->orig, sizeof(StateCell *) * (size_t)next_cap);
        map->stable =
            cetta_realloc(map->stable, sizeof(StateCell *) * (size_t)next_cap);
        map->export_owner_epoch =
            cetta_realloc(map->export_owner_epoch,
                          sizeof(uint64_t) * (size_t)next_cap);
        map->cap = next_cap;
    }
    if ((!state_cell_identity_pin || !state_cell_identity_unpin) &&
        state_cell_is_managed && state_cell_is_managed(orig))
        return false;
    void *pin = state_cell_identity_pin && state_cell_identity_unpin
        ? state_cell_identity_pin(orig) : NULL;
    if ((pin || map->identity_pins) && map->pin_cap < map->cap) {
        void **pins = cetta_fallible_calloc((size_t)map->cap, sizeof(*pins));
        if (!pins) {
            if (pin)
                state_cell_identity_unpin(pin);
            return false;
        }
        if (map->identity_pins)
            memcpy(pins, map->identity_pins, (size_t)map->len * sizeof(*pins));
        free(map->identity_pins);
        map->identity_pins = pins;
        map->pin_cap = map->cap;
    }
    if (map->identity_pins)
        map->identity_pins[map->len] = pin;
    map->orig[map->len] = orig;
    map->stable[map->len] = stable;
    map->export_owner_epoch[map->len] = export_owner_epoch;
    map->len++;
    return true;
}

static void rho_promoted_space_map_free(RhoPromotedSpaceMap *map) {
    if (!map)
        return;
    free(map->orig);
    free(map->stable);
    free(map->export_owner_epoch);
    map->orig = NULL;
    map->stable = NULL;
    map->export_owner_epoch = NULL;
    map->len = 0;
    map->cap = 0;
}

static void rho_promoted_state_map_free(RhoPromotedStateMap *map) {
    if (!map)
        return;
    if (map->identity_pins) {
        for (CettaCount i = 0u; i < map->len; i++)
            if (map->identity_pins[i])
                state_cell_identity_unpin(map->identity_pins[i]);
        free(map->identity_pins);
        map->identity_pins = NULL;
        map->pin_cap = 0u;
    }
    free(map->orig);
    free(map->stable);
    free(map->export_owner_epoch);
    map->orig = NULL;
    map->stable = NULL;
    map->export_owner_epoch = NULL;
    map->len = 0;
    map->cap = 0;
}

static Atom *rho_promote_payload_atom(Arena *arena,
                                      Arena *persistent,
                                      Atom *atom,
                                      const RhoOverlayMap *space_map,
                                      const RhoStateCloneMap *state_map,
                                      RhoPromotedSpaceMap *promoted_spaces,
                                      RhoPromotedStateMap *promoted_states,
                                      uint64_t owner_epoch,
                                      uint64_t export_owner_epoch,
                                      bool *alias_fault);

static Space *rho_promote_payload_space(Arena *persistent,
                                        Space *space,
                                        const RhoOverlayMap *space_map,
                                        const RhoStateCloneMap *state_map,
                                        RhoPromotedSpaceMap *promoted_spaces,
                                        RhoPromotedStateMap *promoted_states,
                                        uint64_t owner_epoch,
                                        uint64_t export_owner_epoch,
                                        bool *alias_fault) {
    Space *visible = space;
    Space *stable;
    CettaCount logical_len;

    if (!persistent || !space)
        return NULL;
    if (space_map) {
        Space *overlay = rho_overlay_for(space_map, space);
        if (overlay)
            visible = overlay;
    }
    stable = rho_promoted_space_for(promoted_spaces, visible,
                                    export_owner_epoch, alias_fault);
    if (stable)
        return stable;

    stable = arena_alloc(persistent, sizeof(Space));
    if (!stable)
        return NULL;
    space_init_with_universe(stable,
                             visible ? visible->native.universe : NULL);
    stable->kind = visible->kind;
    space_set_strict(stable, visible->strict);
    stable->payload_owner_epoch = 0;
    stable->payload_export_owner_epoch = export_owner_epoch;
    /* Cleanup ownership precedes recursive exposure. A later refusal can
     * leave backedges from other private shells to this initialized space. */
    if (!eval_track_new_space(stable)) {
        space_free(stable);
        return NULL;
    }
    if (!rho_promoted_space_bind(promoted_spaces, visible, stable,
                                 export_owner_epoch, alias_fault))
        return NULL;
    if (!space_match_backend_try_set(stable, visible->match_backend.kind))
        return NULL;

    logical_len = space_length64(visible);
    for (CettaIndex i = 0; i < logical_len; i++) {
        Atom *source_atom = space_get_at64(visible, i);
        Atom *promoted_atom =
            rho_promote_payload_atom(persistent, persistent, source_atom,
                                     space_map, state_map,
                                     promoted_spaces, promoted_states,
                                     owner_epoch, export_owner_epoch,
                                     alias_fault);
        if (!promoted_atom)
            return NULL;
        if (!space_admit_atom(stable, persistent, promoted_atom)) {
            Atom *stored = space_store_atom(stable, persistent, promoted_atom);
            if (!stored)
                return NULL;
            space_add(stable, stored);
        }
    }
    return stable;
}

static StateCell *rho_promote_payload_state(Arena *persistent,
                                            StateCell *cell,
                                            const RhoOverlayMap *space_map,
                                            const RhoStateCloneMap *state_map,
                                            RhoPromotedSpaceMap *promoted_spaces,
                                            RhoPromotedStateMap *promoted_states,
                                            uint64_t owner_epoch,
                                            uint64_t export_owner_epoch,
                                            bool *alias_fault) {
    StateCell *visible = cell;
    StateCell *stable;

    if (!persistent || !cell)
        return NULL;
    if (state_map) {
        StateCell *clone = rho_state_clone_for(state_map, cell);
        if (clone)
            visible = clone;
    }
    stable = rho_promoted_state_for(promoted_states, visible,
                                    export_owner_epoch, alias_fault);
    if (stable)
        return stable;

    RhoStateObservation observation;
    if (!rho_state_observation_acquire(visible, &observation))
        return NULL;
    StateCellSnapshot view = rho_state_observation_view(visible, &observation);

    stable = arena_alloc(persistent, sizeof(StateCell));
    if (!stable)
        goto fail;
    stable->value = NULL;
    stable->content_type = NULL;
    stable->payload_owner_epoch = 0;
    stable->payload_export_owner_epoch = export_owner_epoch;
    if (!rho_promoted_state_bind(promoted_states, visible, stable,
                                 export_owner_epoch, alias_fault))
        goto fail;
    Atom *value=view.value, *content_type=view.content_type;
    if (promoted_states->provider && promoted_states->provider->result_state &&
        !promoted_states->provider->result_state(promoted_states->provider_job,
            promoted_states->result_index,visible,&value,&content_type))
        goto fail;
    if (value) {
        stable->value =
            rho_promote_payload_atom(persistent, persistent, value,
                                     space_map, state_map,
                                     promoted_spaces, promoted_states,
                                     owner_epoch, export_owner_epoch,
                                     alias_fault);
        if (!stable->value)
            goto fail;
    }
    if (content_type) {
        stable->content_type =
            rho_promote_payload_atom(persistent, persistent,
                                     content_type,
                                     space_map, state_map,
                                     promoted_spaces, promoted_states,
                                     owner_epoch, export_owner_epoch,
                                     alias_fault);
        if (!stable->content_type)
            goto fail;
    }
    rho_state_observation_release(&observation);
    return stable;

fail:
    rho_state_observation_release(&observation);
    return NULL;
}

static Atom *rho_promote_payload_atom(Arena *arena,
                                      Arena *persistent,
                                      Atom *atom,
                                      const RhoOverlayMap *space_map,
                                      const RhoStateCloneMap *state_map,
                                      RhoPromotedSpaceMap *promoted_spaces,
                                      RhoPromotedStateMap *promoted_states,
                                      uint64_t owner_epoch,
                                      uint64_t export_owner_epoch,
                                      bool *alias_fault) {
    Atom **elems;
    if (!arena || !persistent || !atom)
        return NULL;
    if (atom->kind == ATOM_GROUNDED) {
        /* A stored row can reveal a resource absent from the initial root
         * inventory. Its publication still uses the same canonical image
         * and affine owner check before descending into its actual slots. */
        if (atom->ground.gkind == GV_SPACE) {
            Space *orig = (Space *)atom->ground.ptr;
            Space *visible = orig;
            Space *overlay = space_map ? rho_overlay_for(space_map, orig) : NULL;
            if (overlay)
                visible = overlay;
            if (!overlay && eval_resolve_space_read) visible=eval_resolve_space_read(visible);
            Space *stable = rho_promote_payload_space(persistent,visible,
                space_map,state_map,promoted_spaces,promoted_states,
                owner_epoch,export_owner_epoch,alias_fault);
            return stable?atom_space(arena,stable):NULL;
        } else if (atom->ground.gkind == GV_STATE) {
            StateCell *orig = (StateCell *)atom->ground.ptr;
            StateCell *visible = orig;
            StateCell *clone =
                state_map ? rho_state_clone_for(state_map, orig) : NULL;
            if (clone)
                visible = clone;
            if (!clone) visible=rho_state_visible(visible);
            StateCell *stable = rho_promote_payload_state(persistent,visible,
                space_map,state_map,promoted_spaces,promoted_states,
                owner_epoch,export_owner_epoch,alias_fault);
            return stable?atom_state(arena,stable):NULL;
        }
        return atom_deep_copy(arena, atom);
    }
    if (atom->kind == ATOM_SYMBOL)
        return atom_symbol_copy(arena, atom);
    if (atom->kind == ATOM_VAR)
        return atom_var_like(arena, atom, atom->var_id);
    if (atom->kind != ATOM_EXPR)
        return atom_deep_copy(arena, atom);
    elems = arena_alloc(arena, sizeof(Atom *) * atom->expr.len);
    if (!elems)
        return NULL;
    for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
        elems[i] = rho_promote_payload_atom(arena, persistent,
                                            atom->expr.elems[i],
                                            space_map, state_map,
                                            promoted_spaces, promoted_states,
                                            owner_epoch,
                                            export_owner_epoch,
                                            alias_fault);
        if (!elems[i])
            return NULL;
    }
    return atom_expr_rebuild(arena, atom, elems, atom->expr.len);
}

/* Evaluate a deferred payload against a sibling-isolated snapshot of the
 * mutable environment. Shared spaces are rebound to per-payload overlays, and
 * explicitly reachable state cells are rebound to payload-owned clones. Reads
 * see the frozen shared bases plus local scratch; writes stay local to the
 * payload and never escape to a sibling. Escaping local spaces are materialized
 * as owned results; shared bases are never implicitly committed. */
typedef enum {
    RHO_PAYLOAD_PREPARE, RHO_PAYLOAD_EVALUATE, RHO_PAYLOAD_PROMOTE,
    RHO_PAYLOAD_COMPLETE, RHO_PAYLOAD_REFUSED
} RhoPayloadPhase;
typedef struct {
    Arena *arena, *persistent;
    RhocalcEvalContext context;
    CettaEvalPayloadFrame *frame;
    RhoOverlayMap map;
    RhoStateCloneMap state_map;
    RhoPromotedSpaceMap promoted_spaces;
    RhoPromotedStateMap promoted_states;
    Registry local_registry;
    ResultSet results;
    Atom *payload;
    Space *self_overlay;
    uint64_t owner_epoch;
    void *provider_job;
    RhoPayloadPhase phase;
    bool alias_fault, running;
} RhoPayloadJob;

static RhoPayloadJob *rho_payload_open(Arena *arena,
    const RhocalcEvalContext *context,Atom *expression) {
    if (!arena || !context || !context->space || !expression) return NULL;
    const RhocalcPayloadProvider *provider=context->payload_provider;
    if (!provider && eval_payload_synchronous_provider)
        provider=eval_payload_synchronous_provider();
    if (provider && (!provider->open || !provider->step || !provider->close)) return NULL;
    RhoPayloadJob *job=calloc(1u,sizeof(*job));
    if (!job) return NULL;
    job->arena=arena;job->context=*context;
    job->context.payload_provider=provider;
    job->persistent=context->persistent_arena?context->persistent_arena:
        eval_current_persistent_arena();
    if (!job->persistent) job->persistent=arena;
    job->payload=expression;
    job->owner_epoch=eval_next_payload_owner_epoch();
    result_set_init(&job->results);
    job->frame=eval_payload_frame_open(job->persistent);
    if (!job->frame) {free(job);return NULL;}
    return job;
}
static bool rho_payload_prepare(RhoPayloadJob *job) {
    job->payload=eval_open_payload_code?eval_open_payload_code(job->arena,job->payload):
        rho_unquote_payload_atom(job->payload);
    if (!job->payload) return false;
    job->state_map.source_frame=job->frame;
    job->state_map.source_arena=job->persistent;
    /* Overlay the self space, every registry-bound space, and every baked space
     * literal in the payload term. State cells are rebound separately below. */
    if (!rho_overlay_map_add(&job->map, job->context.space))
        return false;
    if (job->context.registry) {
        for (uint32_t i = 0; i < job->context.registry->len; i++) {
            Atom *v = job->context.registry->entries[i].value;
            if (v && v->kind == ATOM_GROUNDED && v->ground.gkind == GV_SPACE) {
                if (!rho_overlay_map_add(&job->map, (Space *)v->ground.ptr))
                    return false;
            }
            if (v && !rho_collect_state_ptrs_into_map(&job->state_map, v))
                return false;
        }
    }
    if (!rho_collect_space_ptrs_into_map(&job->map, job->payload))
        return false;
    if (!rho_collect_state_ptrs_into_map(&job->state_map, job->payload))
        return false;
    for (int i = 0; i < job->state_map.len; i++) {
        StateCell *cell = rho_state_visible(job->state_map.orig[i]);
        if (cell) {
            Atom *value=NULL,*content_type=NULL;
            if (!rho_state_source_descriptor(&job->state_map,cell,&value,&content_type) ||
                !rho_collect_space_ptrs_into_map(&job->map,value) ||
                !rho_collect_space_ptrs_into_map(&job->map,content_type)) return false;
        }
    }

    job->self_overlay = rho_overlay_for(&job->map, job->context.space);

    if (!rho_state_clone_map_materialize(&job->state_map, job->persistent, &job->map,
                                         job->owner_epoch))
        return false;
    for (int i = 0; i < job->map.len; i++) {
        if (!rho_overlay_map_bind_pair(&job->map, job->map.orig[i], job->map.overlay[i]) ||
            !eval_payload_note_space_redirect(job->map.orig[i], job->map.overlay[i]))
            return false;
    }
    for (int i = 0; i < job->state_map.len; i++) {
        if (!rho_state_clone_map_bind_pair(&job->state_map, job->state_map.orig[i],
                                           job->state_map.clone[i]) ||
            !eval_payload_note_state_redirect(job->state_map.orig[i],
                                              job->state_map.clone[i]))
            return false;
    }
    if (!rho_eval_registry_init(&job->local_registry, job->context.registry, &job->map,
                                &job->state_map, job->self_overlay, job->arena))
        return false;

    job->payload = rho_atom_rebind_resources(job->arena, job->payload, &job->map, &job->state_map);
    if (!job->payload)
        return false;

    if (job->context.payload_provider) {
        job->provider_job=job->context.payload_provider->open(job->self_overlay,
            job->arena,job->persistent,&job->local_registry,job->payload);
        if (!job->provider_job) return false;
    }
    return true;
}
static bool rho_payload_promote(RhoPayloadJob *job) {
    ResultSet *out=&job->results;
    for (CettaCount i = 0; i < eval_payload_space_redirect_count(); i++) {
        Space *orig = NULL;
        Space *redirect = NULL;
        if (!eval_payload_space_redirect_at(i, &orig, &redirect) ||
            !rho_overlay_map_bind_pair(&job->map, orig, redirect))
            return false;
    }
    for (CettaCount i = 0; i < eval_payload_state_redirect_count(); i++) {
        StateCell *orig = NULL;
        StateCell *redirect = NULL;
        if (!eval_payload_state_redirect_at(i, &orig, &redirect) ||
            !rho_state_clone_map_bind_pair(&job->state_map, orig, redirect))
            return false;
    }
    for (CettaCount r = 0; r < out->len; r++) {
        out->items[r] = rho_atom_rebind_resources(job->arena, out->items[r], &job->map,
                                                  &job->state_map);
        if (!out->items[r])
            return false;
    }

    job->promoted_states.provider=job->context.payload_provider;
    job->promoted_states.provider_job=job->provider_job;
    for (CettaCount r = 0; r < out->len; r++) {
        job->promoted_states.result_index=r;
        out->items[r] =
            rho_promote_payload_atom(job->arena, job->persistent, out->items[r],
                                     &job->map, &job->state_map,
                                     &job->promoted_spaces, &job->promoted_states,
                                     job->owner_epoch,
                                     (uint64_t)r + 1u,
                                     &job->alias_fault);
        if (!out->items[r]) {
            if (job->alias_fault) {
                if (job->context.payload_failure)
                    *job->context.payload_failure =
                        RHOCALC_PAYLOAD_FAILURE_OWNED_EXPORT_ALIASED;
                rho_validation_set("PayloadOwnedExportAliased");
            }
            return false;
        }
    }

    return true;
}
/* One transaction phase or one provider grant. The selected frame is always
 * left before returning, including refusal. Setup and promotion retain their
 * own atomic service cost rather than pretending to be one primitive step. */
static RhocalcPayloadStatus rho_payload_step(RhoPayloadJob *job,uint64_t allowance) {
    if (!job || job->running || job->phase==RHO_PAYLOAD_REFUSED)
        return RHOCALC_PAYLOAD_FAILED;
    if (job->phase==RHO_PAYLOAD_COMPLETE) return RHOCALC_PAYLOAD_DONE;
    if (!allowance) return RHOCALC_PAYLOAD_PENDING;
    CettaEvalPayloadScope scope={0};
    if (!eval_payload_frame_enter(job->frame,&scope)) return RHOCALC_PAYLOAD_FAILED;
    CettaLibraryContext *library=eval_swap_library_context(job->context.library_context);
    bool transactional=eval_set_payload_transactional(true);
    uint64_t epoch=eval_set_payload_owner_epoch(job->owner_epoch);
    job->running=true;
    bool okay=true;
    if (job->phase==RHO_PAYLOAD_PREPARE) {
        okay=rho_payload_prepare(job);
        if (okay) job->phase=RHO_PAYLOAD_EVALUATE;
    } else if (job->phase==RHO_PAYLOAD_EVALUATE) {
        RhocalcPayloadStatus status;
        if (job->context.payload_provider)
            status=job->context.payload_provider->step(job->provider_job,allowance,&job->results);
        else {
            CettaEvalCompletion completion=eval_top_with_registry_completion(job->self_overlay,
                job->arena,job->persistent,&job->local_registry,job->payload,&job->results);
            status=completion==CETTA_EVAL_COMPLETE?RHOCALC_PAYLOAD_DONE:RHOCALC_PAYLOAD_FAILED;
        }
        okay=status!=RHOCALC_PAYLOAD_FAILED;
        if (status==RHOCALC_PAYLOAD_DONE) job->phase=RHO_PAYLOAD_PROMOTE;
    } else if (job->phase==RHO_PAYLOAD_PROMOTE) {
        okay=rho_payload_promote(job);
        if (okay) job->phase=RHO_PAYLOAD_COMPLETE;
    }
    if (!okay) job->phase=RHO_PAYLOAD_REFUSED;
    job->running=false;
    eval_set_payload_owner_epoch(epoch);eval_set_payload_transactional(transactional);
    eval_swap_library_context(library);eval_payload_frame_leave(&scope);
    return job->phase==RHO_PAYLOAD_COMPLETE?RHOCALC_PAYLOAD_DONE:
        job->phase==RHO_PAYLOAD_REFUSED?RHOCALC_PAYLOAD_FAILED:RHOCALC_PAYLOAD_PENDING;
}
static void rho_payload_close(RhoPayloadJob *job) {
    if (!job) return;
    assert(!job->running);
    if (job->provider_job) {
        CettaEvalPayloadScope scope={0};
        bool entered=eval_payload_frame_enter(job->frame,&scope);
        assert(entered);(void)entered;
        CettaLibraryContext *library=eval_swap_library_context(job->context.library_context);
        bool transactional=eval_set_payload_transactional(true);
        uint64_t epoch=eval_set_payload_owner_epoch(job->owner_epoch);
        job->context.payload_provider->close(job->provider_job);
        eval_set_payload_owner_epoch(epoch);eval_set_payload_transactional(transactional);
        eval_swap_library_context(library);eval_payload_frame_leave(&scope);
    }
    rho_promoted_space_map_free(&job->promoted_spaces);
    rho_promoted_state_map_free(&job->promoted_states);
    rho_overlay_map_free(&job->map);rho_state_clone_map_free(&job->state_map);
    registry_free(&job->local_registry);result_set_free(&job->results);
    eval_payload_frame_close(job->frame);free(job);
}
static bool rho_eval_payload_results(Arena *arena,
    const RhocalcEvalContext *context,Atom *expression,ResultSet *out) {
    if (!out) return false;
    RhoPayloadJob *job=rho_payload_open(arena,context,expression);
    if (!job) return false;
    RhocalcPayloadStatus status;
    do {status=rho_payload_step(job,UINT64_MAX);} while(status==RHOCALC_PAYLOAD_PENDING);
    bool okay=status==RHOCALC_PAYLOAD_DONE;
    if (okay) for (CettaCount i=0u;i<job->results.len;i++)
        result_set_add(out,job->results.items[i]);
    rho_payload_close(job);return okay;
}

/* ── COMM continuations and successor emission ──────────────────────────────
 *
 * A matched send/receive pair yields the receiver body with the sent name
 * substituted in.  An ordinary payload yields exactly one continuation; a
 * deferred rhometta payload is evaluated here, at the COMM, and yields one
 * continuation per MeTTa result — nondeterministic evaluation becomes a
 * branching reaction. */

static bool rho_compute_comm_continuations(Arena *arena,
                                           const RhoEndpoint *send_endpoint,
                                           const RhoEndpoint *recv_endpoint,
                                           const RhocalcEvalContext *eval_context,
                                           RhoAtomVec *out_bodies) {
    RhoView send = send_endpoint->view;
    RhoView recv = recv_endpoint->view;

    if (!arena || !send_endpoint || !recv_endpoint || !out_bodies ||
        send.kind != RHO_SEND || send.nargs != 2 ||
        (recv.kind != RHO_RECV &&
         recv.kind != RHO_RECV_PERSISTENT) || recv.nargs != 3 ||
        recv.args[1]->kind != ATOM_VAR) {
        return false;
    }
    if (send.args[1] && rho_view(send.args[1]).kind == RHO_EVAL_PAYLOAD) {
        ResultSet payload_results;
        result_set_init(&payload_results);
        if (!eval_context) {
            result_set_free(&payload_results);
            return true;
        }
        if (!rho_eval_payload_results(arena, eval_context,
                                      rho_view(send.args[1]).args[0],
                                      &payload_results)) {
            result_set_free(&payload_results);
            return false;
        }
        for (CettaCount i = 0; i < payload_results.len; i++) {
            Atom *body = rho_subst_payload_proc(arena, recv.args[2],
                recv.args[1]->var_id, payload_results.items[i]);
            if (!body || !rho_vec_push(out_bodies, body)) {
                result_set_free(&payload_results);
                return false;
            }
        }
        result_set_free(&payload_results);
        return true;
    }

    Atom *replacement =
        rho_unary(arena, "rho:quote", rho_normalize_proc(arena, send.args[1]));
    if (!replacement) return false;
    Atom *body = rho_subst_proc(arena, recv.args[2], recv.args[1]->var_id,
                                replacement);
    return body && rho_vec_push(out_bodies, body);
}

static bool rho_emit_comm_results(Arena *arena, RhoAtomVec *components,
                                  const RhoEndpoint *send_endpoint,
                                  const RhoEndpoint *recv_endpoint,
                                  const RhocalcEvalContext *eval_context,
                                  RhoSuccessorSetAcc *out) {
    RhoAtomVec bodies;
    bool ok = true;

    if (!arena || !components || !send_endpoint || !recv_endpoint || !out) {
        return false;
    }

    rho_vec_init(&bodies);
    if (!rho_compute_comm_continuations(arena, send_endpoint, recv_endpoint,
                                        eval_context, &bodies)) {
        rho_vec_free(&bodies);
        return false;
    }
    for (uint32_t i = 0; i < bodies.len && ok; i++) {
        Atom *result = rho_rebuild_reaction(arena, components,
                                            send_endpoint->component_index,
                                            recv_endpoint->component_index,
                                            bodies.items[i]);
        char *key;
        if (!result) {
            ok = false;
            break;
        }
        key = rho_key_proc(result);
        if (!key || !rho_successor_set_acc_push_keyed(out, result, key)) {
            free(key);
            ok = false;
            break;
        }
    }
    rho_vec_free(&bodies);
    return ok;
}

/* ── Sequential machine and canonical successor selection ───────────────────
 *
 * The sequential machine rebuilds its COMM index (components, sends,
 * receives) from the residual each round.  The canonical scheduler always
 * fires the key-least successor; it streams candidate keys against the best
 * key so far instead of materializing and sorting the whole frontier.  The
 * rotating scheduler cycles through the frontier for fairness probes. */

static bool rho_runtime_profile_supported(const RhoRuntimeProfile *profile) {
    if (!profile || profile->reduction_limit == 0u) return false;
    if (profile->threaded && profile->thread_count == 0u) {
        rho_validation_set("rho threaded execution requires at least one worker");
        return false;
    }
    if (profile->thread_count > 1024u) {
        rho_validation_set("rho thread count is out of range");
        return false;
    }
    if (profile->scheduler_policy != RUN_SCHEDULE_CANONICAL &&
        profile->scheduler_policy != RUN_SCHEDULE_ROTATING) {
        rho_validation_set("rho scheduler policy is not implemented");
        return false;
    }
    return true;
}

/* A process arena opened for its next generation of the current process. */
static void rho_process_arena_open(Arena *arena) {
    arena_init(arena);
    arena_set_runtime_kind(arena, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
}

static void rho_machine_init(RhoMachine *machine, Arena *arena,
                             const RhoRuntimeProfile *profile,
                             const RhocalcEvalContext *eval_context) {
    rho_process_arena_open(&machine->process_arenas[0]);
    rho_process_arena_open(&machine->process_arenas[1]);
    machine->active_process_arena = 0u;
    machine->arena = &machine->process_arenas[0];
    machine->result_arena = arena;
    machine->reductions_since_compaction = 0u;
    machine->process_arenas_initialized = true;
    machine->compaction_safe =
        !eval_context || eval_context->persistent_arena != NULL;
    rho_process_key_cache_init(
        &machine->process_key_cache, machine->arena, arena);
    machine->profile = *profile;
    machine->eval_context = eval_context;
    machine->current = NULL;
    machine->rotating_turn = 0u;
    rho_vec_init(&machine->components);
    rho_endpoint_vec_init(&machine->sends);
    rho_endpoint_vec_init(&machine->recvs);
    machine->comm_index_loaded = false;
    machine->current_canonical_order = false;
}

static void rho_machine_clear_comm_index(RhoMachine *machine) {
    rho_endpoint_vec_free(&machine->sends);
    rho_endpoint_vec_free(&machine->recvs);
    rho_vec_free(&machine->components);
    rho_vec_init(&machine->components);
    rho_endpoint_vec_init(&machine->sends);
    rho_endpoint_vec_init(&machine->recvs);
    machine->comm_index_loaded = false;
}

static void rho_machine_free(RhoMachine *machine) {
    rho_machine_clear_comm_index(machine);
    rho_process_key_cache_free(&machine->process_key_cache);
    if (machine->process_arenas_initialized) {
        arena_free(&machine->process_arenas[0]);
        arena_free(&machine->process_arenas[1]);
        machine->process_arenas_initialized = false;
    }
    machine->arena = NULL;
    machine->result_arena = NULL;
    machine->eval_context = NULL;
    machine->current = NULL;
}

static bool rho_machine_load_process(RhoMachine *machine, Atom *proc) {
    bool ok = machine && machine->eval_context
        ? rho_run_has_payload_syntax(proc)
        : rho_run_has_strict_syntax(proc);
    if (!ok) return false;
    machine->current = rho_normalize_proc(machine->arena, proc);
    machine->current_canonical_order = machine->current != NULL;
    return machine->current!=NULL;
}

#define RHO_MACHINE_COMPACTION_INTERVAL 64u

static bool rho_machine_compaction_enabled(const RhoMachine *machine) {
    return machine && machine->compaction_safe &&
           !getenv("CETTA_RHO_NO_GENERATION_COMPACTION");
}

static bool rho_machine_commit_compaction(RhoMachine *machine, Atom *copy) {
    uint32_t next_index;
    Arena *next_arena;
    Arena *old_arena;
    if (!machine || !machine->current || !copy ||
        !machine->process_arenas_initialized) {
        return false;
    }
    next_index = 1u - machine->active_process_arena;
    next_arena = &machine->process_arenas[next_index];
    old_arena = &machine->process_arenas[machine->active_process_arena];
    rho_process_key_cache_clear(
        &machine->process_key_cache, next_arena);
    machine->current = copy;
    machine->active_process_arena = next_index;
    machine->arena = next_arena;
    machine->reductions_since_compaction = 0u;
    /* The old generation ends here; its struct is opened again at once as
     * the next compaction's destination, with the same allocation profile. */
    HashConsTable *hashcons=old_arena->hashcons;
    arena_free(old_arena);
    rho_process_arena_open(old_arena);
    arena_set_hashcons(old_arena,hashcons);
    return true;
}

static bool rho_machine_compact_current(RhoMachine *machine) {
    if (!machine || !machine->current || !machine->process_arenas_initialized) return false;
    Atom *copy=atom_deep_copy(&machine->process_arenas[1u-machine->active_process_arena],
        machine->current);
    return copy && rho_machine_commit_compaction(machine,copy);
}

static Atom *rho_machine_export_current(RhoMachine *machine) {
    Atom *copy;

    if (!machine || !machine->result_arena || !machine->current) return NULL;
    copy = atom_deep_copy(machine->result_arena, machine->current);
    return copy ? rho_normalize_proc(machine->result_arena, copy) : NULL;
}

typedef struct {
    const char *bound;
    size_t bound_len;
    size_t checked;
    int order;
} RhoKeyBound;

static void rho_key_bound_note(RhoKeyBound *cmp, const RhoStr *candidate) {
    if (!cmp || !candidate || !cmp->bound || cmp->order != 0) return;
    while (cmp->checked < candidate->len && cmp->checked < cmp->bound_len) {
        unsigned char lhs = (unsigned char)candidate->data[cmp->checked];
        unsigned char rhs = (unsigned char)cmp->bound[cmp->checked];
        if (lhs < rhs) {
            cmp->order = -1;
            return;
        }
        if (lhs > rhs) {
            cmp->order = 1;
            return;
        }
        cmp->checked++;
    }
    if (cmp->checked == cmp->bound_len &&
        cmp->checked < candidate->len) {
        cmp->order = 1;
    }
}

/* Build the exact key rho_rebuild_reaction followed by rho_key_proc would
 * produce, but without first materializing and sorting an entire residual.
 * The base components are already in rho_par_from_vec order.  Body components
 * are sorted with the same key/ordinal comparator and merged into that base.
 * Once a candidate is known to exceed bound, construction stops early. */
typedef struct {
    RhoKeyProduct *product;
    bool owned;
} RhoComponentKey;

static RhoComponentKey *rho_component_key_row(const RhoSortBuffer *keys, uint32_t index) {
    return rho_sort_buffer_at(keys,index,sizeof(RhoComponentKey));
}

static RhoKeyProduct *rho_component_key_at(const RhoSortBuffer *keys, uint32_t index) {
    return rho_component_key_row(keys,index)->product;
}

static bool rho_reaction_key_against_bound(
    RhoAtomVec *components, RhoSortBuffer *component_keys,
    uint32_t send_index, uint32_t recv_index, Atom *body,
    const char *bound, char **out_key, int *out_order) {
    RhoKeyedAtom *body_items = NULL;
    uint32_t body_len = 0u;
    uint32_t base_pos = 0u;
    uint32_t body_pos = 0u;
    uint32_t emitted = 0u;
    uint32_t total;
    RhoAlphaEnv env;
    RhoStr key = {0};
    RhoKeyBound cmp = {
        .bound = bound,
        .bound_len = bound ? strlen(bound) : 0u,
        .checked = 0u,
        .order = bound ? 0 : -1,
    };
    RhoView body_view;
    bool retain_recv;
    bool ok = true;

    if (!components || !component_keys || !body || !out_key || !out_order ||
        send_index >= components->len || recv_index >= components->len ||
        send_index == recv_index) {
        return false;
    }
    *out_key = NULL;
    *out_order = 0;
    retain_recv =
        rho_view(components->items[recv_index]).kind == RHO_RECV_PERSISTENT;

    body_view = rho_view(body);
    if (body_view.kind == RHO_PAR) {
        body_len = body_view.nargs;
    } else if (body_view.kind != RHO_NIL) {
        body_len = 1u;
    }
    if (body_len > 0u) {
        body_items = cetta_malloc(sizeof(RhoKeyedAtom) * body_len);
        if (!body_items) return false;
        for (uint32_t i = 0u; i < body_len; i++) {
            Atom *item = body_view.kind == RHO_PAR ? body_view.args[i] : body;
            body_items[i].atom = item;
            body_items[i].key = rho_key_proc(item);
            body_items[i].ordinal = i;
            if (!body_items[i].key) {
                body_len = i;
                ok = false;
                goto done;
            }
        }
        if (body_len > 1u) {
            qsort(body_items, body_len, sizeof(RhoKeyedAtom),
                  rho_keyed_atom_cmp);
        }
    }

    total = components->len - (retain_recv ? 1u : 2u) + body_len;
    rho_alpha_init(&env);
    if (total == 0u) {
        ok = rho_str_append(&key, "0");
        rho_key_bound_note(&cmp, &key);
    } else {
        if (total > 1u) {
            ok = rho_str_append(&key, "par(");
            rho_key_bound_note(&cmp, &key);
        }
        while (emitted < total && ok && cmp.order <= 0) {
            while (base_pos < components->len &&
                   (base_pos == send_index ||
                    (base_pos == recv_index && !retain_recv))) {
                base_pos++;
            }
            Atom *next;
            if (base_pos >= components->len) {
                next = body_items[body_pos++].atom;
            } else if (body_pos >= body_len ||
                       strcmp(rho_component_key_at(component_keys,base_pos)->text,
                              body_items[body_pos].key) <= 0) {
                next = components->items[base_pos++];
            } else {
                next = body_items[body_pos++].atom;
            }
            if (total > 1u && emitted > 0u) {
                ok = rho_str_append(&key, "|");
            }
            if (ok) {
                rho_key_proc_into(next, &env, &key);
                ok = key.data != NULL && !key.failed;
            }
            if (ok) rho_key_bound_note(&cmp, &key);
            emitted++;
        }
        if (ok && cmp.order <= 0 && total > 1u) {
            ok = rho_str_append(&key, ")");
            rho_key_bound_note(&cmp, &key);
        }
        if (ok && cmp.order == 0 && key.len < cmp.bound_len) {
            cmp.order = -1;
        }
        rho_alpha_free(&env);
    }

done:
    for (uint32_t i = 0u; i < body_len; i++) free(body_items[i].key);
    free(body_items);
    if (!ok || key.failed) {
        free(key.data);
        return false;
    }
    *out_key = key.data;
    *out_order = cmp.order;
    return true;
}

typedef struct {
    const char *left,*right;
    size_t offset;
    int order;
    bool done;
} RhoKeyProbe;

static bool rho_key_probe_init(RhoKeyProbe *probe,const char *left,const char *right) {
    if (!left || !right) return false;
    *probe=(RhoKeyProbe){.left=left,.right=right,.done=left==right};
    return true;
}

static void rho_key_probe_advance(RhoKeyProbe *probe) {
    if (probe->done) return;
    unsigned char left=(unsigned char)probe->left[probe->offset];
    unsigned char right=(unsigned char)probe->right[probe->offset];
    if (left==right && left) probe->offset++;
    else {
        probe->order=left<right ? -1 : left>right ? 1 : 0;
        probe->done=true;
    }
}

typedef struct {
    RhoAtomVec *components;
    RhoSortBuffer *component_keys;
    uint32_t send_index;
    uint32_t recv_index;
    Atom *body;
    RhoSortBuffer body_items;
    uint32_t body_len;
    uint32_t total;
    bool retain_recv;
} RhoReactionKeyView;

/* Pending is not an absent component or an end byte. Both producers below
 * retain their own progress; a client may keep one side's value while the
 * other side is still computing. */
typedef enum {
    RHO_KEY_PENDING, RHO_KEY_VALUE, RHO_KEY_END, RHO_KEY_REFUSED
} RhoKeyStep;

/* A borrowed observation of one actual source occurrence. Body ordinals
 * address the original unsorted body, even when its prepared rows are sorted.
 * Neither equal keys nor shared atom pointers identify two occurrences. */
typedef struct {
    Atom *atom;
    const char *key;
    uint32_t binders, ordinal;
    bool from_body;
} RhoReactionRow;

typedef struct {
    const RhoReactionKeyView *view;
    uint32_t base_pos, body_pos, emitted;
    RhoKeyProbe merge;
    bool merge_live;
} RhoReactionComponentCursor;

typedef struct {
    RhoReactionComponentCursor components;
    Atom *current;
    const char *current_local_key;
    RhoKeyCursor *shifted;
    size_t current_key_pos;
    uint32_t next_alpha_index, current_binder_count;
    bool whole_key, done;
    uint8_t prefix_pos;
} RhoReactionTextCursor;

static void rho_reaction_key_view_free(RhoReactionKeyView *view) {
    if (!view) return;
    for (uint32_t i = 0u; i < view->body_len; i++) {
        free(rho_keyed_row(&view->body_items, i)->key);
    }
    rho_sort_buffer_free(&view->body_items);
    *view = (RhoReactionKeyView){0};
}

static bool rho_reaction_key_view_init(
    RhoReactionKeyView *view, RhoAtomVec *components,
    RhoSortBuffer *component_keys, uint32_t send_index,
    uint32_t recv_index, Atom *body) {
    if (!view || !components || !component_keys || !body ||
        send_index>=components->len || recv_index>=components->len || send_index==recv_index)
        return false;
    *view=(RhoReactionKeyView){.components=components,.component_keys=component_keys,
        .send_index=send_index,.recv_index=recv_index,.body=body,.body_items={.paged=true},
        .retain_recv=rho_view(components->items[recv_index]).kind==RHO_RECV_PERSISTENT};
    RhoView body_view=rho_view(body);
    uint32_t length=body_view.kind==RHO_PAR ? body_view.nargs : body_view.kind==RHO_NIL ? 0u : 1u;
    uint32_t retained=components->len-(view->retain_recv ? 1u : 2u);
    if (length>UINT32_MAX-retained) {
        rho_validation_set("rho reaction component count exhausted");
        return false;
    }
    view->total=retained+length;
    return true;
}

static void rho_reaction_component_cursor_init(
    RhoReactionComponentCursor *cursor,
    const RhoReactionKeyView *view) {
    *cursor = (RhoReactionComponentCursor){.view = view};
}

static RhoKeyStep rho_reaction_component_cursor_next(
    RhoReactionComponentCursor *cursor, RhoReactionRow *out) {
    if (!cursor || !cursor->view || !out)
        return RHO_KEY_REFUSED;
    const RhoReactionKeyView *view=cursor->view;
    if (cursor->emitted>=view->total) return RHO_KEY_END;
    /* Only the two consumed endpoint positions can be skipped here. */
    while (cursor->base_pos<view->components->len &&
           (cursor->base_pos==view->send_index ||
            (cursor->base_pos==view->recv_index && !view->retain_recv)))
        cursor->base_pos++;
    bool base=cursor->base_pos<view->components->len;
    bool body=cursor->body_pos<view->body_len;
    if (!base && !body) return RHO_KEY_REFUSED;
    if (base && body) {
        if (!cursor->merge_live) {
            if (!rho_key_probe_init(&cursor->merge,
                    rho_component_key_at(view->component_keys,cursor->base_pos)->text,
                    rho_keyed_row(&view->body_items, cursor->body_pos)->key)) return RHO_KEY_REFUSED;
            cursor->merge_live=true;
        }
        rho_key_probe_advance(&cursor->merge);
        if (!cursor->merge.done) return RHO_KEY_PENDING;
        base=cursor->merge.order<=0;
        cursor->merge_live=false;
    }
    if (base) {
        uint32_t index=cursor->base_pos++;
        RhoKeyProduct *product=rho_component_key_at(view->component_keys,index);
        *out=(RhoReactionRow){.atom=view->components->items[index],
            .key=product->text,.binders=product->binders,.ordinal=index};
    } else {
        const RhoKeyedAtom *item=rho_keyed_row(&view->body_items,cursor->body_pos++);
        *out=(RhoReactionRow){.atom=item->atom,.key=item->key,.binders=item->binders,
            .ordinal=item->ordinal,.from_body=true};
    }
    cursor->emitted++;
    return RHO_KEY_VALUE;
}

static void rho_reaction_text_cursor_free(RhoReactionTextCursor *cursor) {
    if (!cursor) return;
    rho_key_cursor_free(cursor->shifted);
    *cursor=(RhoReactionTextCursor){0};
}

static bool rho_reaction_text_cursor_prepare_current(RhoReactionTextCursor *cursor) {
    if (!cursor->current || !cursor->current_local_key ||
            cursor->current_binder_count>UINT32_MAX-cursor->next_alpha_index) return false;
    if (cursor->next_alpha_index) {
        cursor->shifted=rho_key_cursor_new_at(cursor->current,false,cursor->next_alpha_index);
        if (!cursor->shifted) return false;
    }
    cursor->current_key_pos=0u;
    return true;
}

static bool rho_reaction_text_cursor_init_at_current(
    RhoReactionTextCursor *cursor,
    const RhoReactionComponentCursor *components_after_current,
    Atom *current, const char *current_local_key, uint32_t binders,
    uint32_t next_alpha_index) {
    if (!cursor || !components_after_current || !current || !current_local_key) return false;
    *cursor=(RhoReactionTextCursor){.components=*components_after_current,
        .current=current,.current_local_key=current_local_key,
        .current_binder_count=binders,.next_alpha_index=next_alpha_index};
    return rho_reaction_text_cursor_prepare_current(cursor);
}

static RhoKeyStep rho_reaction_text_cursor_next_byte(
    RhoReactionTextCursor *cursor, unsigned char *out_byte) {
    if (!cursor || !out_byte || !cursor->components.view) return RHO_KEY_REFUSED;
    if (cursor->done) return RHO_KEY_END;
    uint32_t total=cursor->components.view->total;
    if (cursor->whole_key && !total) {
        *out_byte=(unsigned char)'0'; cursor->done=true;
        return RHO_KEY_VALUE;
    }
    if (cursor->whole_key && total>1u && cursor->prefix_pos<4u) {
        *out_byte=(unsigned char)"par("[cursor->prefix_pos++];
        return RHO_KEY_VALUE;
    }
    if (!cursor->current) {
        RhoReactionRow row={0};
        RhoKeyStep status=rho_reaction_component_cursor_next(&cursor->components,&row);
        if (status!=RHO_KEY_VALUE) return status==RHO_KEY_END ? RHO_KEY_REFUSED : status;
        cursor->current=row.atom; cursor->current_local_key=row.key;
        cursor->current_binder_count=row.binders;
        if (!rho_reaction_text_cursor_prepare_current(cursor)) return RHO_KEY_REFUSED;
        return RHO_KEY_PENDING;
    }
    if (cursor->shifted) {
        if (cursor->current_key_pos<cursor->shifted->text.len) {
            *out_byte=(unsigned char)cursor->shifted->text.data[cursor->current_key_pos++];
            return RHO_KEY_VALUE;
        }
        if (!cursor->shifted->done) {
            if (!rho_key_cursor_advance(cursor->shifted)) return RHO_KEY_REFUSED;
            return RHO_KEY_PENDING;
        }
        if (cursor->shifted->env.next_index!=cursor->next_alpha_index+cursor->current_binder_count)
            return RHO_KEY_REFUSED;
    } else if (cursor->current_local_key[cursor->current_key_pos]) {
        *out_byte=(unsigned char)cursor->current_local_key[cursor->current_key_pos++];
        return RHO_KEY_VALUE;
    }
    cursor->next_alpha_index+=cursor->current_binder_count;
    rho_key_cursor_free(cursor->shifted); cursor->shifted=NULL;
    cursor->current=NULL;
    if (cursor->components.emitted<total) {
        *out_byte=(unsigned char)'|';
        return RHO_KEY_VALUE;
    }
    cursor->done=true;
    if (!cursor->whole_key || total>1u) {
        *out_byte=(unsigned char)')';
        return RHO_KEY_VALUE;
    }
    return RHO_KEY_END;
}

static bool rho_reaction_text_cursor_init_whole(
    RhoReactionTextCursor *cursor,const RhoReactionKeyView *view) {
    if (!cursor || !view) return false;
    *cursor=(RhoReactionTextCursor){.whole_key=true};
    rho_reaction_component_cursor_init(&cursor->components,view);
    return true;
}

static bool rho_reaction_key_view_text_compare(
    const RhoReactionKeyView *left,
    const RhoReactionKeyView *right, int *out_order) {
    char *left_key = NULL;
    char *right_key = NULL;
    int ignored_order = 0;
    bool ok;

    if (!left || !right || !out_order) return false;
    ok = rho_reaction_key_against_bound(
        left->components, left->component_keys,
        left->send_index, left->recv_index, left->body,
        NULL, &left_key, &ignored_order) &&
         rho_reaction_key_against_bound(
        right->components, right->component_keys,
        right->send_index, right->recv_index, right->body,
        NULL, &right_key, &ignored_order);
    if (ok) {
        int order = strcmp(left_key, right_key);
        *out_order = order < 0 ? -1 : order > 0 ? 1 : 0;
    }
    free(left_key);
    free(right_key);
    return ok;
}

typedef enum {
    RHO_COMPARE_COMPONENT,
    RHO_COMPARE_TEXT,
    RHO_COMPARE_FINISH,
    RHO_COMPARE_DONE
} RhoReactionComparePhase;

/* A probe advances each unfinished provider at most once and retains the
 * other provider's completed observation. Component merging compares one
 * byte; shifted keys use the existing retained emitter. Atomic allocation,
 * scalar/payload rendering and cleanup still need separate native prices. */
typedef struct {
    const RhoReactionKeyView *left,*right;
    RhoReactionComponentCursor left_components,right_components;
    RhoReactionTextCursor left_text,right_text;
    uint32_t left_alpha_index,right_alpha_index;
    RhoReactionRow left_row,right_row;
    unsigned char left_byte,right_byte;
    RhoKeyStep left_status,right_status;
    RhoReactionComparePhase phase;
    uint64_t component_probes,text_probes;
    int order;
    bool text_live;
} RhoReactionCompare;

static void rho_reaction_compare_free(RhoReactionCompare *comparison) {
    if (comparison->text_live) {
        rho_reaction_text_cursor_free(&comparison->left_text);
        rho_reaction_text_cursor_free(&comparison->right_text);
    }
    *comparison=(RhoReactionCompare){0};
}

static bool rho_reaction_compare_init(RhoReactionCompare *comparison,
        const RhoReactionKeyView *left,const RhoReactionKeyView *right) {
    *comparison=(RhoReactionCompare){.left=left,.right=right};
    rho_reaction_component_cursor_init(&comparison->left_components,left);
    rho_reaction_component_cursor_init(&comparison->right_components,right);
    if (left->total>1u && right->total>1u) return true;
    comparison->phase=RHO_COMPARE_TEXT;
    comparison->text_live=true;
    return rho_reaction_text_cursor_init_whole(&comparison->left_text,left) &&
        rho_reaction_text_cursor_init_whole(&comparison->right_text,right);
}

static bool rho_reaction_key_view_oracle_enabled(void) {
    static atomic_int oracle_mode=ATOMIC_VAR_INIT(-1);
    int mode=atomic_load_explicit(&oracle_mode,memory_order_relaxed);
    if (mode<0) {
        int selected=getenv("CETTA_RHO_STRUCTURAL_KEY_ORACLE") ? 1 : 0;
        int expected=-1;
        if (!atomic_compare_exchange_strong_explicit(&oracle_mode,&expected,selected,
                memory_order_relaxed,memory_order_relaxed)) selected=expected;
        mode=selected;
    }
    return mode!=0;
}

static bool rho_reaction_compare_advance(RhoReactionCompare *comparison) {
    switch (comparison->phase) {
    case RHO_COMPARE_COMPONENT: {
        comparison->component_probes++;
        if (comparison->left_status==RHO_KEY_PENDING)
            comparison->left_status=rho_reaction_component_cursor_next(&comparison->left_components,
                &comparison->left_row);
        if (comparison->right_status==RHO_KEY_PENDING)
            comparison->right_status=rho_reaction_component_cursor_next(&comparison->right_components,
                &comparison->right_row);
        RhoKeyStep left=comparison->left_status,right=comparison->right_status;
        if (left==RHO_KEY_REFUSED || right==RHO_KEY_REFUSED) return false;
        if (left==RHO_KEY_PENDING || right==RHO_KEY_PENDING) return true;
        if (left==RHO_KEY_END || right==RHO_KEY_END) {
            comparison->order=left==right ? 0 : left==RHO_KEY_END ? -1 : 1;
            comparison->phase=RHO_COMPARE_FINISH;
            return true;
        }
        if (comparison->left_row.atom==comparison->right_row.atom &&
                comparison->left_alpha_index==comparison->right_alpha_index) {
            uint32_t binders=comparison->left_row.binders;
            if (binders!=comparison->right_row.binders ||
                    binders>UINT32_MAX-comparison->left_alpha_index) return false;
            comparison->left_alpha_index+=binders;
            comparison->right_alpha_index+=binders;
            comparison->left_status=comparison->right_status=RHO_KEY_PENDING;
            bool left_end=comparison->left_components.emitted==comparison->left->total;
            bool right_end=comparison->right_components.emitted==comparison->right->total;
            if (left_end || right_end) {
                comparison->order=left_end ? right_end ? 0 : -1 : 1;
                comparison->phase=RHO_COMPARE_FINISH;
            }
            return true;
        }
        comparison->text_live=true;
        if (!rho_reaction_text_cursor_init_at_current(&comparison->left_text,
                &comparison->left_components,comparison->left_row.atom,comparison->left_row.key,
                comparison->left_row.binders,comparison->left_alpha_index) ||
            !rho_reaction_text_cursor_init_at_current(&comparison->right_text,
                &comparison->right_components,comparison->right_row.atom,comparison->right_row.key,
                comparison->right_row.binders,comparison->right_alpha_index)) return false;
        comparison->left_status=comparison->right_status=RHO_KEY_PENDING;
        comparison->phase=RHO_COMPARE_TEXT;
        return true;
    }
    case RHO_COMPARE_TEXT: {
        comparison->text_probes++;
        if (comparison->left_status==RHO_KEY_PENDING)
            comparison->left_status=rho_reaction_text_cursor_next_byte(&comparison->left_text,
                &comparison->left_byte);
        if (comparison->right_status==RHO_KEY_PENDING)
            comparison->right_status=rho_reaction_text_cursor_next_byte(&comparison->right_text,
                &comparison->right_byte);
        RhoKeyStep left=comparison->left_status,right=comparison->right_status;
        if (left==RHO_KEY_REFUSED || right==RHO_KEY_REFUSED) return false;
        if (left==RHO_KEY_PENDING || right==RHO_KEY_PENDING) return true;
        if (left==RHO_KEY_END || right==RHO_KEY_END || comparison->left_byte!=comparison->right_byte) {
            comparison->order=left==RHO_KEY_END || right==RHO_KEY_END
                ? left==right ? 0 : left==RHO_KEY_END ? -1 : 1
                : comparison->left_byte<comparison->right_byte ? -1 : 1;
            comparison->phase=RHO_COMPARE_FINISH;
        } else comparison->left_status=comparison->right_status=RHO_KEY_PENDING;
        return true;
    }
    case RHO_COMPARE_FINISH:
        if (rho_reaction_key_view_oracle_enabled()) {
            int text_order=0;
            if (!rho_reaction_key_view_text_compare(comparison->left,comparison->right,&text_order))
                return false;
            if (comparison->order!=text_order) {
                rho_validation_set("rho structural reaction order disagrees with text oracle");
                return false;
            }
        }
        comparison->phase=RHO_COMPARE_DONE;
        return true;
    case RHO_COMPARE_DONE:
        return true;
    }
    return false;
}

/* Canonical execution needs the least successor, whereas the public frontier
 * API must retain every successor.  Compare candidates in a resettable arena
 * and materialize only the selected successor persistently.  This remains
 * exact for deferred payloads: each candidate is evaluated against its
 * isolated snapshot, and the selected continuation is retained without
 * re-evaluation before it is committed.
 * Equal keys retain the original recv/send/body enumeration order, matching
 * rho_successor_set_acc_finish exactly. */
static bool rho_machine_collect_normalized_components(
    RhoMachine *machine, RhoAtomVec *out, bool *out_normalized);

/* Stable bottom-up endpoint sorting. The primary vector always owns a
 * complete permutation; the unpublished scratch pass borrows its keys. A
 * pause/cancel may discard that pass without freeing or duplicating a key.
 * One advance performs one setup, byte comparison/copy, or pass swap. */
typedef struct {
    RhoSortBuffer items, scratch;
    uint32_t length;
    uint32_t width, output, left, left_end, right, right_end;
    RhoKeyProbe key_probe;
    bool endpoints, probe_initialized, range_ready, done;
} RhoStableSort;

static size_t rho_stable_sort_item_size(const RhoStableSort *sort) {
    return sort->endpoints ? sizeof(RhoEndpoint) : sizeof(RhoKeyedAtom);
}

static const char *rho_stable_sort_key(const RhoStableSort *sort, uint32_t index) {
    return sort->endpoints ? ((RhoEndpoint *)rho_sort_buffer_at(&sort->items,
        index,sizeof(RhoEndpoint)))->key : rho_keyed_row(&sort->items,index)->key;
}

static uint32_t rho_stable_sort_ordinal(const RhoStableSort *sort, uint32_t index) {
    return sort->endpoints ? ((RhoEndpoint *)rho_sort_buffer_at(&sort->items,
        index,sizeof(RhoEndpoint)))->component_index : rho_keyed_row(&sort->items,index)->ordinal;
}

static void rho_stable_sort_free(RhoStableSort *sort) {
    rho_sort_buffer_free(&sort->scratch);
    *sort = (RhoStableSort){0};
}

static bool rho_stable_sort_init(RhoStableSort *sort, RhoSortBuffer items,
                                 uint32_t length, bool endpoints) {
    *sort = (RhoStableSort){.items = items, .length = length,
        .width = 1u, .endpoints = endpoints, .done = length < 2u};
    sort->scratch.paged = items.paged;
    if (sort->done || items.paged) return true;
    size_t size = rho_stable_sort_item_size(sort);
    if (length > SIZE_MAX / size) return false;
    sort->scratch.linear = malloc((size_t)length * size);
    sort->scratch.capacity = length;
    return sort->scratch.linear != NULL;
}

static bool rho_stable_sort_advance(RhoStableSort *sort) {
    if (sort->done) return true;
    if (!sort->range_ready) {
        if (sort->output == sort->length) {
            RhoSortBuffer old = sort->items;
            sort->items = sort->scratch;
            sort->scratch = old;
            if (sort->width >= sort->length - sort->width) sort->done = true;
            else { sort->width *= 2u; sort->output = 0u; }
            return true;
        }
        sort->left = sort->output;
        uint32_t left_count = sort->length - sort->left;
        if (left_count > sort->width) left_count = sort->width;
        sort->left_end = sort->left + left_count;
        sort->right = sort->left_end;
        uint32_t right_count = sort->length - sort->right;
        if (right_count > sort->width) right_count = sort->width;
        sort->right_end = sort->right + right_count;
        sort->range_ready = true; sort->probe_initialized = false;
        return true;
    }
    if (sort->left == sort->left_end && sort->right == sort->right_end) {
        sort->range_ready = false; return true;
    }
    CettaSegmentedStep prepared = rho_sort_buffer_prepare(&sort->scratch,
        sort->output,rho_stable_sort_item_size(sort));
    if (prepared != CETTA_SEGMENTED_READY) return prepared == CETTA_SEGMENTED_PENDING;
    bool take_left = sort->right == sort->right_end;
    if (!take_left && sort->left < sort->left_end) {
        if (!sort->probe_initialized) {
            if (!rho_key_probe_init(&sort->key_probe,
                    rho_stable_sort_key(sort, sort->left),
                    rho_stable_sort_key(sort, sort->right))) return false;
            sort->probe_initialized = true;
        }
        rho_key_probe_advance(&sort->key_probe);
        if (!sort->key_probe.done) return true;
        int order = sort->key_probe.order;
        take_left = order < 0 || (order == 0 &&
            rho_stable_sort_ordinal(sort, sort->left) <=
            rho_stable_sort_ordinal(sort, sort->right));
    }
    size_t size = rho_stable_sort_item_size(sort);
    uint32_t from = take_left ? sort->left++ : sort->right++;
    memcpy(rho_sort_buffer_at(&sort->scratch,sort->output++,size),
           rho_sort_buffer_at(&sort->items,from,size),size);
    sort->probe_initialized = false;
    return true;
}

typedef struct {
    RhoEndpointVec *vector;
    RhoStableSort sort;
    bool done;
} RhoEndpointSort;

static void rho_endpoint_sort_free(RhoEndpointSort *sort) {
    rho_stable_sort_free(&sort->sort);
    *sort = (RhoEndpointSort){0};
}

static bool rho_endpoint_sort_init(RhoEndpointSort *sort, RhoEndpointVec *vector) {
    *sort = (RhoEndpointSort){.vector = vector};
    RhoSortBuffer items=vector->storage;
    bool okay = rho_stable_sort_init(&sort->sort, items, vector->len, true);
    return okay;
}

static bool rho_endpoint_sort_advance(RhoEndpointSort *sort) {
    if (sort->sort.done) {
        if (rho_sort_buffer_has_storage(&sort->sort.scratch))
            rho_sort_buffer_release_one(&sort->sort.scratch);
        else sort->done=true;
        return true;
    }
    bool okay=rho_stable_sort_advance(&sort->sort);
    sort->vector->storage=sort->sort.items;
    return okay;
}

/* Shape admission is shared with the recursive checker. Its scope stack
 * does not restrict free variables; quotation/binder scoping becomes relevant
 * when keys and substitutions are computed, not during grammar admission. */
typedef struct {
    Atom *atom;
    RhoView view;
    uint32_t position;
    bool name, entered;
    unsigned memo_stage;
} RhoCheckFrame;

typedef enum {
    RHO_CHECK_PENDING, RHO_CHECK_COMPLETE, RHO_CHECK_INCOMPATIBLE, RHO_CHECK_REFUSED
} RhoCheckStatus;

typedef struct {
    CettaRecordStack frames;
    RhoCheckFrame pending_frame;
    bool allow_payloads, quiet_shape;
    RhoCheckStatus status;
    CettaNodeMemo memo;
    CettaNodeMemoCursor memo_cursor;
    char diagnostic[sizeof(g_rhocalc_validation_error)];
} RhoCheckCursor;

static RhoCheckFrame *rho_check_frame_at(RhoCheckCursor *cursor, uint32_t index) {
    return cetta_record_stack_at(&cursor->frames,index,&cursor->pending_frame);
}

/* After rejection or caller cancellation, no source interpretation remains.
 * Pure checker records and memo backing retire one actual owner at a time. */
static bool rho_check_cursor_retire_one(RhoCheckCursor *cursor) {
    if (cursor->frames.length) {
        (void)cetta_record_stack_pop(&cursor->frames);
    } else if (cursor->frames.slots.blocks) {
        cetta_record_stack_release_storage_one(&cursor->frames);
    } else if (cursor->memo_cursor.grown.blocks) {
        cetta_segmented_array_release_one(&cursor->memo_cursor.grown);
    } else if (cursor->memo.slots.blocks) {
        cetta_node_memo_release_one(&cursor->memo);
    } else return false;
    return true;
}

static void rho_check_cursor_free(RhoCheckCursor *cursor) {
    cetta_node_memo_cancel(&cursor->memo_cursor);
    cetta_node_memo_free(&cursor->memo);
    while (cursor->frames.length) (void)cetta_record_stack_pop(&cursor->frames);
    (void)cetta_record_stack_free_storage(&cursor->frames);
    *cursor=(RhoCheckCursor){0};
}

static bool rho_check_cursor_push(RhoCheckCursor *cursor, Atom *atom, bool name) {
    if (!cetta_record_stack_request(&cursor->frames,sizeof(RhoCheckFrame))) return false;
    cursor->pending_frame=(RhoCheckFrame){.atom = atom, .name = name};
    return true;
}

static bool rho_check_cursor_step(RhoCheckCursor *cursor, RhocalcRunAccount *account) {
    if (cursor->frames.pending)
        return cetta_record_stack_prepare(&cursor->frames,&cursor->pending_frame)!=CETTA_SEGMENTED_REFUSED;
    if (!cursor->frames.length) return true;
    RhoCheckFrame *frame = rho_check_frame_at(cursor,cursor->frames.length - 1u);
    if (!frame->memo_stage || frame->memo_stage==2u) {
        if (!rho_run_charge(&account->validation_memo_steps,1u)) return false;
        if (!cursor->memo_cursor.memo) {
            if (!frame->memo_stage)
                cetta_node_memo_find_begin(&cursor->memo_cursor,&cursor->memo,
                    frame->atom,frame->name);
            else cetta_node_memo_store_begin(&cursor->memo_cursor,&cursor->memo,
                    frame->atom,frame->name,1u,SIZE_MAX);
        }
        CettaNodeMemoStatus status=cetta_node_memo_advance(&cursor->memo_cursor);
        if (status==CETTA_NODE_MEMO_PENDING) return true;
        if (status==CETTA_NODE_MEMO_REFUSED) {
            rho_validation_set("rho grammar memo refused");
            return false;
        }
        cetta_node_memo_cancel(&cursor->memo_cursor);
        if (status==CETTA_NODE_MEMO_FOUND || status==CETTA_NODE_MEMO_STORED) {
            if (!cetta_record_stack_pop(&cursor->frames)) return false;
        } else frame->memo_stage=1u;
        return true;
    }
    if (!frame->entered) {
        frame->entered = true;
        frame->view = rho_view(frame->atom);
        char diagnostic[sizeof(g_rhocalc_validation_error)];
        if (cursor->quiet_shape)
            memcpy(diagnostic,g_rhocalc_validation_error,sizeof(diagnostic));
        bool accepted = frame->name ? rho_check_name_shape(frame->atom,frame->view)
            : rho_check_proc_shape(frame->atom,frame->view,cursor->allow_payloads);
        if (!accepted) {
            cursor->status=RHO_CHECK_INCOMPATIBLE;
            if (cursor->quiet_shape)
                memcpy(g_rhocalc_validation_error,diagnostic,sizeof(diagnostic));
            else memcpy(cursor->diagnostic,g_rhocalc_validation_error,sizeof(cursor->diagnostic));
        }
        return accepted;
    }
    if (frame->name) {
        if (frame->atom->kind != ATOM_VAR && !frame->position++)
            return rho_check_cursor_push(cursor, frame->view.args[0], false);
    } else {
        RhoView view = frame->view;
        switch (view.kind) {
        case RHO_PAR:
            if (frame->position < view.nargs)
                return rho_check_cursor_push(cursor, view.args[frame->position++], false);
            break;
        case RHO_SEND:
        case RHO_RECV:
        case RHO_RECV_PERSISTENT:
            if (!frame->position++) return rho_check_cursor_push(cursor, view.args[0], true);
            if (frame->position == 2u) return rho_check_cursor_push(cursor,
                view.args[view.kind == RHO_SEND ? 1u : 2u], false);
            break;
        case RHO_DROP:
            if (!frame->position++) return rho_check_cursor_push(cursor, view.args[0], true);
            break;
        default:
            break;
        }
    }
    frame->memo_stage=2u;
    return true;
}

/* Shape rejection is evidence that an atom is data here. Failed preparation
 * or memo growth supplies no such evidence and remains an explicit refusal. */
static RhoCheckStatus rho_check_cursor_advance(
        RhoCheckCursor *cursor, RhocalcRunAccount *account) {
    if (cursor->status==RHO_CHECK_INCOMPATIBLE) {
        if (!cursor->frames.length && !cursor->frames.slots.blocks &&
            (cursor->memo_cursor.grown.blocks || cursor->memo.slots.blocks) &&
            !rho_run_charge(&account->validation_memo_steps,1u)) return RHO_CHECK_REFUSED;
        if (rho_check_cursor_retire_one(cursor)) return RHO_CHECK_PENDING;
        if (!cursor->quiet_shape)
            memcpy(g_rhocalc_validation_error,cursor->diagnostic,sizeof(cursor->diagnostic));
        return RHO_CHECK_INCOMPATIBLE;
    }
    if (cursor->status!=RHO_CHECK_PENDING) return cursor->status;
    if (!cursor->frames.length && cursor->frames.slots.blocks) {
        cetta_record_stack_release_storage_one(&cursor->frames);
        return cursor->status;
    }
    if (!cursor->frames.length && cursor->memo.slots.blocks) {
        if (!rho_run_charge(&account->validation_memo_steps,1u)) cursor->status=RHO_CHECK_REFUSED;
        else cetta_node_memo_release_one(&cursor->memo);
        return cursor->status;
    }
    if (!rho_check_cursor_step(cursor,account)) {
        if (cursor->status==RHO_CHECK_PENDING) cursor->status=RHO_CHECK_REFUSED;
    } else if (!cursor->frames.length && !cursor->frames.slots.blocks && !cursor->memo.slots.blocks) cursor->status=RHO_CHECK_COMPLETE;
    return cursor->status==RHO_CHECK_INCOMPATIBLE ? RHO_CHECK_PENDING : cursor->status;
}

typedef struct {
    Atom *atom, *left, *result;
    RhoView view, flattened;
    RhoSortBuffer items;
    uint32_t length, position, flatten_position, stage;
    RhoKeyCursor *key;
    RhoStableSort sort;
    AtomExprAssembly *assembly;
    bool name;
    unsigned memo_stage;
} RhoNormalizeFrame;

typedef struct {
    CettaRecordStack frames;
    RhoNormalizeFrame pending_frame;
    Arena *arena;
    Atom *returned;
    bool done;
    CettaNodeMemo memo;
    CettaNodeMemoCursor memo_cursor;
} RhoNormalizeCursor;

static RhoNormalizeFrame *rho_normalize_frame_at(RhoNormalizeCursor *cursor, uint32_t index) {
    return cetta_record_stack_at(&cursor->frames,index,&cursor->pending_frame);
}

static void rho_normalize_frame_free(RhoNormalizeFrame *frame) {
    rho_key_cursor_free(frame->key);
    rho_stable_sort_free(&frame->sort);
    atom_expr_assembly_free(frame->assembly);
    for (uint32_t i = 0u; i < frame->length; i++) free(rho_keyed_row(&frame->items,i)->key);
    rho_sort_buffer_free(&frame->items);
    *frame = (RhoNormalizeFrame){0};
}

static bool rho_normalize_record_pop(RhoNormalizeCursor *cursor) {
    if (!cursor->frames.length) return false;
    RhoNormalizeFrame *frame=rho_normalize_frame_at(cursor,cursor->frames.length-1u);
    if (!frame || frame->length || frame->key || frame->assembly ||
        rho_sort_buffer_has_storage(&frame->items) ||
        rho_sort_buffer_has_storage(&frame->sort.scratch)) return false;
    return cetta_record_stack_pop(&cursor->frames);
}

/* Drain the actual primary key permutation, never its borrowed sort scratch.
 * Every yield leaves released entries outside the owned prefix. No source
 * syntax, allocator metadata or cleanup catalogue is traversed to begin. */
static void rho_normalize_cursor_release_one(RhoNormalizeCursor *cursor) {
    assert(cursor && cursor->frames.length);
    RhoNormalizeFrame *frame = rho_normalize_frame_at(cursor,cursor->frames.length - 1u);
    if (frame->length) {
        uint32_t last = --frame->length;
        RhoKeyedAtom *row = rho_keyed_row(&frame->items,last);
        char *key = row->key;
        row->key = NULL;
        free(key);
    } else if (rho_key_cursor_release_one(&frame->key)) {
        /* The nested key owner and its backing retire before this record. */
    } else if (frame->assembly) {
        atom_expr_assembly_free(frame->assembly);frame->assembly=NULL;
    } else if (rho_sort_buffer_has_storage(&frame->sort.scratch)) {
        rho_sort_buffer_release_one(&frame->sort.scratch);
    } else if (rho_sort_buffer_has_storage(&frame->items)) {
        rho_sort_buffer_release_one(&frame->items);
    } else {
        rho_normalize_frame_free(frame);
        (void)rho_normalize_record_pop(cursor);
    }
}

static void rho_normalize_cursor_free(RhoNormalizeCursor *cursor) {
    cetta_node_memo_cancel(&cursor->memo_cursor);
    cetta_node_memo_free(&cursor->memo);
    while (cursor->frames.length) rho_normalize_cursor_release_one(cursor);
    (void)cetta_record_stack_free_storage(&cursor->frames);
    *cursor = (RhoNormalizeCursor){0};
}

static bool rho_normalize_cursor_push(RhoNormalizeCursor *cursor, Atom *atom, bool name) {
    if (!atom) return false;
    if (!cetta_record_stack_request(&cursor->frames,sizeof(RhoNormalizeFrame))) return false;
    cursor->pending_frame=(RhoNormalizeFrame){.atom = atom, .name = name,.items={.paged=true}};
    return true;
}

static bool rho_normalize_cursor_return(RhoNormalizeCursor *cursor, Atom *atom) {
    if (!atom) return false;
    RhoNormalizeFrame *frame=rho_normalize_frame_at(cursor,cursor->frames.length-1u);
    frame->result=atom;
    frame->memo_stage=2u;
    return true;
}

static CettaSegmentedStep rho_normalize_append(RhoNormalizeFrame *frame, Atom *atom) {
    if (frame->length == UINT32_MAX) return CETTA_SEGMENTED_REFUSED;
    CettaSegmentedStep status = rho_sort_buffer_prepare(&frame->items,
        frame->length,sizeof(RhoKeyedAtom));
    if (status != CETTA_SEGMENTED_READY) return status;
    *rho_keyed_row(&frame->items,frame->length) =
        (RhoKeyedAtom){.atom=atom,.ordinal=frame->length};
    frame->length++;
    return CETTA_SEGMENTED_READY;
}

/* One action visits a constructor, advances one child/key/sort position,
 * writes one expression child, or retires one temporary key. Whole allocation,
 * scalar/name construction and payload atom rendering retain their explicit
 * provider costs. No provisional term becomes machine.current. */
static bool rho_normalize_cursor_advance(RhoNormalizeCursor *cursor, RhocalcRunAccount *account) {
    if (cursor->done) return true;
    if (cursor->frames.pending)
        return cetta_record_stack_prepare(&cursor->frames,&cursor->pending_frame)!=CETTA_SEGMENTED_REFUSED;
    if (!cursor->frames.length) {
        if (cursor->frames.slots.blocks) {
            cetta_record_stack_release_storage_one(&cursor->frames);
        } else if (cursor->memo.slots.blocks) {
            if (!rho_run_charge(&account->normalization_memo_steps,1u)) return false;
            cetta_node_memo_release_one(&cursor->memo);
        } else cursor->done=true;
        return true;
    }
    RhoNormalizeFrame *frame = rho_normalize_frame_at(cursor,cursor->frames.length - 1u);
    if (!frame->memo_stage || frame->memo_stage==2u) {
        if (!rho_run_charge(&account->normalization_memo_steps,1u)) return false;
        if (!cursor->memo_cursor.memo) {
            if (!frame->memo_stage)
                cetta_node_memo_find_begin(&cursor->memo_cursor,&cursor->memo,
                    frame->atom,frame->name);
            else cetta_node_memo_store_begin(&cursor->memo_cursor,&cursor->memo,
                    frame->atom,frame->name,(uintptr_t)frame->result,SIZE_MAX);
        }
        CettaNodeMemoStatus status=cetta_node_memo_advance(&cursor->memo_cursor);
        if (status==CETTA_NODE_MEMO_PENDING) return true;
        Atom *result=status==CETTA_NODE_MEMO_FOUND
            ? (Atom *)cursor->memo_cursor.value : frame->result;
        if (status==CETTA_NODE_MEMO_REFUSED) {
            rho_validation_set("rho normalization memo refused");
            return false;
        }
        cetta_node_memo_cancel(&cursor->memo_cursor);
        if (status==CETTA_NODE_MEMO_FOUND || status==CETTA_NODE_MEMO_STORED) {
            rho_normalize_frame_free(frame);
            cursor->returned=result;
            if (!rho_normalize_record_pop(cursor)) return false;
            cursor->done=!cursor->frames.length && !cursor->frames.slots.blocks && !cursor->memo.slots.blocks;
        } else frame->memo_stage=1u;
        return true;
    }
    if (frame->name) {
        switch (frame->stage) {
        case 0u:
            if (frame->atom->kind == ATOM_VAR)
                return rho_normalize_cursor_return(cursor, rho_copy_var(cursor->arena, frame->atom));
            frame->view = rho_view(frame->atom);
            frame->stage = 1u;
            return rho_normalize_cursor_push(cursor, frame->view.args[0], false);
        case 1u: {
            RhoView inner = rho_view(cursor->returned);
            if (inner.kind == RHO_DROP && inner.nargs == 1u) {
                /* The completed drop already holds its normalized name. */
                return rho_normalize_cursor_return(cursor, inner.args[0]);
            }
            return rho_normalize_cursor_return(cursor,
                rho_unary(cursor->arena, "rho:quote", cursor->returned));
        }
        default:
            return false;
        }
    }
    if (!frame->stage) {
        frame->view = rho_view(frame->atom);
        switch (frame->view.kind) {
        case RHO_NIL: return rho_normalize_cursor_return(cursor, rho_nil(cursor->arena));
        case RHO_VAL:
            return rho_normalize_cursor_return(cursor, rho_value_proc(cursor->arena, frame->view.args[0]));
        case RHO_EVAL_PAYLOAD:
            return rho_normalize_cursor_return(cursor,
                rho_unary(cursor->arena, "rho:eval-payload", frame->view.args[0]));
        case RHO_PAR: frame->stage = 1u; return true;
        case RHO_SEND:
        case RHO_RECV:
        case RHO_RECV_PERSISTENT:
        case RHO_DROP:
            frame->stage = 1u;
            return rho_normalize_cursor_push(cursor, frame->view.args[0], true);
        default:
            return false;
        }
    }
    if (frame->view.kind != RHO_PAR) {
        if (frame->view.kind == RHO_DROP)
            return rho_normalize_cursor_return(cursor,
                rho_unary(cursor->arena, "rho:drop", cursor->returned));
        if (frame->stage == 1u) {
            frame->left = cursor->returned; frame->stage = 2u;
            return rho_normalize_cursor_push(cursor,
                frame->view.args[frame->view.kind == RHO_SEND ? 1u : 2u], false);
        }
        Atom *out = frame->view.kind == RHO_SEND
            ? rho_binary(cursor->arena, "rho:send", frame->left, cursor->returned)
            : rho_ternary(cursor->arena,
                frame->view.kind == RHO_RECV ? "rho:recv" : "rho:recv-persistent",
                frame->left, rho_copy_var(cursor->arena, frame->view.args[1]), cursor->returned);
        return rho_normalize_cursor_return(cursor, out);
    }
    switch (frame->stage) {
    case 1u:
        if (frame->position < frame->view.nargs) {
            frame->stage = 2u;
            return rho_normalize_cursor_push(cursor, frame->view.args[frame->position++], false);
        }
        if (frame->length < 2u) {
            frame->result = frame->length ? rho_keyed_row(&frame->items,0u)->atom
                : rho_nil(cursor->arena);
            if (!frame->result) return false;
            frame->position=0u;frame->stage=9u;
            return true;
        }
        frame->position = 0u; frame->stage = 4u;
        return true;
    case 2u: {
        RhoView child = rho_view(cursor->returned);
        if (child.kind == RHO_PAR) {
            frame->flattened = child; frame->flatten_position = 0u; frame->stage = 3u;
        } else {
            if (child.kind != RHO_NIL) {
                CettaSegmentedStep status = rho_normalize_append(frame,cursor->returned);
                if (status != CETTA_SEGMENTED_READY) return status == CETTA_SEGMENTED_PENDING;
            }
            frame->stage = 1u;
        }
        return true;
    }
    case 3u:
        if (frame->flatten_position < frame->flattened.nargs) {
            CettaSegmentedStep status = rho_normalize_append(frame,
                frame->flattened.args[frame->flatten_position]);
            if (status == CETTA_SEGMENTED_READY) frame->flatten_position++;
            return status != CETTA_SEGMENTED_REFUSED;
        }
        frame->stage = 1u; return true;
    case 4u:
        if (frame->position == frame->length) {
            if (!rho_stable_sort_init(&frame->sort, frame->items, frame->length, false))
                return false;
            frame->stage = 5u; return true;
        }
        if (!frame->key) {
            frame->key = rho_key_cursor_new(rho_keyed_row(&frame->items,frame->position)->atom, false);
            return frame->key != NULL;
        }
        if (!rho_run_charge(&account->key_steps, 1u)) return false;
        size_t before = frame->key->text.len;
        if (!rho_key_cursor_advance(frame->key) ||
            !rho_run_charge(&account->key_bytes, frame->key->text.len - before)) return false;
        if (frame->key->done) {
            rho_keyed_row(&frame->items,frame->position++)->key = rho_str_take(&frame->key->text, "");
            rho_key_cursor_free(frame->key); frame->key = NULL;
            return rho_keyed_row(&frame->items,frame->position - 1u)->key != NULL;
        }
        return true;
    case 5u: {
        if (!frame->sort.done) {
            bool okay = rho_stable_sort_advance(&frame->sort);
            frame->items = frame->sort.items;
            return okay;
        }
        if (rho_sort_buffer_has_storage(&frame->sort.scratch)) {
            rho_sort_buffer_release_one(&frame->sort.scratch);
            return true;
        }
        rho_stable_sort_free(&frame->sort);
        frame->stage = 6u;
        return true;
    }
    case 6u:
        if (frame->length == UINT32_MAX ||
            !rho_run_charge(&account->construction_bytes,
                sizeof(Atom) + ((uint64_t)frame->length + 1u) * sizeof(Atom *))) return false;
        frame->assembly = atom_expr_assembly_new(cursor->arena, frame->length + 1u);
        if (!frame->assembly) return false;
        frame->position = 0u; frame->stage = 7u;
        return true;
    case 7u:
        if (frame->position > frame->length) { frame->stage = 8u; return true; }
        if (!rho_run_charge(&account->construction_children, 1u)) return false;
        if (!atom_expr_assembly_append(frame->assembly, frame->position
                ? rho_keyed_row(&frame->items,frame->position - 1u)->atom
                : atom_symbol_id(cursor->arena, rho_head_symbol_id("rho:par")))) return false;
        frame->position++;
        return true;
    case 8u:
        frame->result = atom_expr_assembly_finish(frame->assembly);
        if (!frame->result) return false;
        atom_expr_assembly_free(frame->assembly); frame->assembly = NULL;
        frame->position = 0u; frame->stage = 9u;
        return true;
    case 9u:
        if (frame->position < frame->length) {
            free(rho_keyed_row(&frame->items,frame->position)->key);
            rho_keyed_row(&frame->items,frame->position++)->key = NULL;
            return true;
        } else {
            frame->length=0u;frame->stage=10u;
            return true;
        }
    case 10u:
        if (rho_sort_buffer_has_storage(&frame->items)) {
            rho_sort_buffer_release_one(&frame->items);
            return true;
        }
        return rho_normalize_cursor_return(cursor,frame->result);
    default:
        return false;
    }
}

/* Semantic substitution retains the actual replies of normalization, capture
 * queries, alpha-renaming and payload application. A quotation is opaque to
 * substitution after name normalization; capture queries inspect its free
 * variables. Only a matched name reply may expose a quoted drop payload. */
typedef enum {
    RHO_SUBST_PROC, RHO_SUBST_NAME, RHO_SUBST_FREE_PROC,
    RHO_SUBST_FREE_NAME, RHO_SUBST_FREE_ATOM,
    RHO_SUBST_NORMAL_PROC, RHO_SUBST_NORMAL_NAME, RHO_SUBST_APPLY,
    RHO_SUBST_COMM, RHO_SUBST_ROLE_COUNT
} RhoSubstitutionRole;

typedef struct {
    Atom *source, *replacement, *channel, *binder, *body;
    VarId variable;
    RhoView view;
    AtomExprAssembly *assembly;
    Atom **interned_children;
    CettaExprIndex position;
    RhoSubstitutionRole role;
    unsigned stage;
    bool rename;
} RhoSubstitutionFrame;

typedef struct {
    CettaRecordStack frames;
    RhoSubstitutionFrame pending_frame;
    Arena *arena;
    uint32_t arena_identity;
    uint64_t arena_epoch;
    HashConsTable *hashcons;
    Atom *returned;
    bool query, matched, done, bindings_live;
    RhoNormalizeCursor normalization;
    RhoCheckCursor check;
    Bindings bindings;
    BindingsApplySession *application;
    RhocalcRunAccount account;
} RhoSubstitutionCursor;

static RhoSubstitutionFrame *rho_substitution_frame_at(RhoSubstitutionCursor *cursor, uint32_t index) {
    return cetta_record_stack_at(&cursor->frames,index,&cursor->pending_frame);
}

static void rho_substitution_frame_free(RhoSubstitutionFrame *frame) {
    atom_expr_assembly_free(frame->assembly);
    free(frame->interned_children);
    *frame = (RhoSubstitutionFrame){0};
}

static bool rho_substitution_record_pop(RhoSubstitutionCursor *cursor) {
    if (!cursor->frames.length) return false;
    RhoSubstitutionFrame *frame=rho_substitution_frame_at(cursor,cursor->frames.length-1u);
    if (!frame || frame->assembly || frame->interned_children) return false;
    return cetta_record_stack_pop(&cursor->frames);
}

/* Retire candidate-local storage before its source generation can reset.
 * Paid work survives that retirement in the enclosing selector's account. */
static void rho_substitution_cursor_clear(RhoSubstitutionCursor *cursor) {
    RhocalcRunAccount account = cursor->account;
    bindings_apply_session_free(cursor->application);
    if (cursor->bindings_live) bindings_free(&cursor->bindings);
    rho_normalize_cursor_free(&cursor->normalization);
    rho_check_cursor_free(&cursor->check);
    while (cursor->frames.length) {
        rho_substitution_frame_free(rho_substitution_frame_at(cursor,cursor->frames.length-1u));
        (void)rho_substitution_record_pop(cursor);
    }
    (void)cetta_record_stack_free_storage(&cursor->frames);
    *cursor = (RhoSubstitutionCursor){.account = account};
}

static bool rho_substitution_push(RhoSubstitutionCursor *cursor,
        RhoSubstitutionRole role, Atom *source, VarId variable,
        Atom *replacement, bool rename) {
    if (!source) return false;
    if (!cetta_record_stack_request(&cursor->frames,sizeof(RhoSubstitutionFrame))) return false;
    cursor->pending_frame=(RhoSubstitutionFrame){
        .role = role, .source = source, .variable = variable,
        .replacement = replacement, .rename = rename};
    return true;
}

static bool rho_substitution_begin(RhoSubstitutionCursor *cursor, Arena *arena,
        Atom *source, VarId variable, Atom *replacement) {
    if (!arena || !source || !replacement || cursor->frames.length || cursor->arena)
        return false;
    cursor->arena = arena;cursor->arena_identity = arena->identity;
    cursor->arena_epoch = arena->reset_epoch;cursor->hashcons = arena->hashcons;
    cursor->normalization.arena = arena;
    return rho_substitution_push(cursor, RHO_SUBST_PROC, source, variable, replacement, false);
}

static bool rho_substitution_begin_payload(RhoSubstitutionCursor *cursor, Arena *arena,
        Atom *body, VarId variable, Atom *payload) {
    if (!body || !rho_substitution_begin(cursor,arena,payload,variable,payload)) return false;
    rho_substitution_frame_at(cursor,0)->role=RHO_SUBST_COMM;
    rho_substitution_frame_at(cursor,0)->body=body;
    return true;
}

static bool rho_substitution_return(RhoSubstitutionCursor *cursor,
        Atom *result, bool query, bool matched) {
    rho_substitution_frame_free(rho_substitution_frame_at(cursor,cursor->frames.length-1u));
    if (!rho_substitution_record_pop(cursor)) return false;
    cursor->returned = result;cursor->query = query;cursor->matched = matched;
    cursor->done = !cursor->frames.length && !cursor->frames.slots.blocks;
    return true;
}

static bool rho_substitution_return_atom(RhoSubstitutionCursor *cursor, Atom *result) {
    return result && rho_substitution_return(cursor, result, false, false);
}

static bool rho_substitution_child(RhoSubstitutionCursor *cursor,
        RhoSubstitutionFrame *frame, RhoSubstitutionRole role, Atom *source) {
    return rho_substitution_push(cursor, role, source,
        frame->variable, frame->replacement, frame->rename);
}

static bool rho_substitution_advance(RhoSubstitutionCursor *cursor) {
    if (cursor->done) return true;
    if (!cursor->arena ||
            cursor->arena->identity != cursor->arena_identity ||
            cursor->arena->reset_epoch != cursor->arena_epoch ||
            cursor->arena->hashcons != cursor->hashcons ||
            !rho_run_charge(&cursor->account.substitution_steps, 1u)) return false;
    if (cursor->frames.pending)
        return cetta_record_stack_prepare(&cursor->frames,&cursor->pending_frame)!=CETTA_SEGMENTED_REFUSED;
    if (!cursor->frames.length) {
        if (cursor->frames.slots.blocks) cetta_record_stack_release_storage_one(&cursor->frames);
        else cursor->done=true;
        return true;
    }
    RhoSubstitutionFrame *frame = rho_substitution_frame_at(cursor,cursor->frames.length - 1u);
    Arena *arena = cursor->arena;

    if (frame->role == RHO_SUBST_COMM) {
        switch (frame->stage) {
        case 0u:
            cursor->check.allow_payloads=true;cursor->check.quiet_shape=true;
            frame->stage=1u;
            return rho_check_cursor_push(&cursor->check,frame->source,false);
        case 1u: {
            if (!rho_run_charge(&cursor->account.validation_steps,1u)) return false;
            uint64_t before=cursor->account.validation_memo_steps;
            RhoCheckStatus status=rho_check_cursor_advance(&cursor->check,&cursor->account);
            if (!rho_run_charge(&cursor->account.substitution_memo_steps,
                    cursor->account.validation_memo_steps-before)) return false;
            if (status==RHO_CHECK_REFUSED) return false;
            if (status==RHO_CHECK_PENDING) return true;
            rho_check_cursor_free(&cursor->check);
            frame->stage=2u;
            if (status==RHO_CHECK_COMPLETE)
                return rho_substitution_child(cursor,frame,RHO_SUBST_NORMAL_PROC,frame->source);
            cursor->returned=rho_value_proc(arena,frame->source);
            return cursor->returned!=NULL;
        }
        case 2u:
            frame->replacement=rho_unary(arena,"rho:quote",cursor->returned);
            if (!frame->replacement) return false;
            frame->stage=3u;
            return rho_substitution_child(cursor,frame,RHO_SUBST_PROC,frame->body);
        case 3u: return rho_substitution_return_atom(cursor,cursor->returned);
        default: return false;
        }
    }

    if (frame->role == RHO_SUBST_NORMAL_PROC || frame->role == RHO_SUBST_NORMAL_NAME) {
        bool name = frame->role == RHO_SUBST_NORMAL_NAME;
        /* Synchronous interning profiles retain their ordinary constructor
         * provider. Canonical retained invocations use private draft storage. */
        if (arena->hashcons)
            return rho_substitution_return_atom(cursor, name
                ? rho_normalize_name(arena, frame->source)
                : rho_normalize_proc(arena, frame->source));
        if (!frame->stage) {
            if (cursor->normalization.frames.length) return false;
            cursor->normalization.done = false;
            cursor->normalization.returned = NULL;frame->stage = 1u;
            return rho_normalize_cursor_push(&cursor->normalization, frame->source, name);
        }
        uint64_t before_memo = cursor->account.normalization_memo_steps;
        if (!rho_run_charge(&cursor->account.normalization_steps, 1u)) return false;
        bool okay = rho_normalize_cursor_advance(&cursor->normalization, &cursor->account);
        if (!rho_run_charge(&cursor->account.substitution_memo_steps,
                cursor->account.normalization_memo_steps - before_memo)) return false;
        if (!okay) return false;
        return !cursor->normalization.done ||
            rho_substitution_return_atom(cursor, cursor->normalization.returned);
    }

    if (frame->role == RHO_SUBST_APPLY) {
        if (!frame->stage) {
            if (!atom_has_vars(frame->source))
                return rho_substitution_return_atom(cursor, frame->source);
            bindings_init(&cursor->bindings);cursor->bindings_live = true;
            if (!bindings_add_id(&cursor->bindings, frame->variable,
                    atom_symbol_current_id(frame->replacement), frame->replacement))
                return false;
            cursor->application = bindings_apply_session_new(&cursor->bindings,
                arena, binding_value_from_atom(frame->source), false);
            if (!cursor->application) return false;
            frame->stage = 1u;return true;
        }
        Atom *result = NULL;uint64_t used = 0u;
        BindingsApplyStatus status = bindings_apply_session_advance(
            cursor->application, 1u, &result, &used);
        if (used > 1u || !rho_run_charge(&cursor->account.substitution_apply_steps, used) ||
                status == BINDINGS_APPLY_REFUSED) return false;
        if (status == BINDINGS_APPLY_PENDING) return true;
        bindings_apply_session_free(cursor->application);cursor->application = NULL;
        bindings_free(&cursor->bindings);cursor->bindings_live = false;
        return rho_substitution_return_atom(cursor, result);
    }

    if (frame->role == RHO_SUBST_FREE_ATOM) {
        if (!frame->stage) {
            if (!atom_has_vars(frame->source))
                return rho_substitution_return(cursor, NULL, false, false);
            if (frame->source->kind == ATOM_VAR)
                return rho_substitution_return(cursor, NULL,
                    var_id_eq(frame->source->var_id, frame->variable), false);
            if (frame->source->kind != ATOM_EXPR)
                return rho_substitution_return(cursor, NULL, false, false);
            frame->stage = 1u;
        } else if (cursor->query)
            return rho_substitution_return(cursor, NULL, true, false);
        if (frame->position == frame->source->expr.len)
            return rho_substitution_return(cursor, NULL, false, false);
        Atom *child = frame->source->expr.elems[frame->position++];
        return rho_substitution_child(cursor, frame, RHO_SUBST_FREE_ATOM, child);
    }

    if (frame->role == RHO_SUBST_FREE_NAME) {
        if (frame->stage)
            return rho_substitution_return(cursor, NULL, cursor->query, false);
        if (frame->source->kind == ATOM_VAR)
            return rho_substitution_return(cursor, NULL,
                var_id_eq(frame->source->var_id, frame->variable), false);
        frame->view = rho_view(frame->source);
        if (frame->view.kind != RHO_QUOTE || frame->view.nargs != 1u)
            return rho_substitution_return(cursor, NULL, false, false);
        frame->stage = 1u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_FREE_PROC, frame->view.args[0]);
    }

    if (frame->role == RHO_SUBST_FREE_PROC) {
        if (!frame->stage) {
            frame->view = rho_view(frame->source);frame->stage = 1u;
        } else if (cursor->query)
            return rho_substitution_return(cursor, NULL, true, false);
        RhoView *view = &frame->view;
        switch (view->kind) {
        case RHO_PAR:
            if (frame->position < view->nargs)
                return rho_substitution_child(cursor, frame, RHO_SUBST_FREE_PROC,
                    view->args[frame->position++]);
            break;
        case RHO_SEND:
        case RHO_RECV:
        case RHO_RECV_PERSISTENT:
            if (!frame->position++)
                return rho_substitution_child(cursor, frame, RHO_SUBST_FREE_NAME, view->args[0]);
            if (frame->position == 2u && (view->kind == RHO_SEND ||
                    view->args[1]->kind != ATOM_VAR ||
                    !var_id_eq(view->args[1]->var_id, frame->variable)))
                return rho_substitution_child(cursor, frame, RHO_SUBST_FREE_PROC,
                    view->args[view->kind == RHO_SEND ? 1u : 2u]);
            break;
        case RHO_DROP:
        case RHO_VAL:
        case RHO_EVAL_PAYLOAD:
            if (!frame->position++)
                return rho_substitution_child(cursor, frame,
                    view->kind == RHO_DROP ? RHO_SUBST_FREE_NAME : RHO_SUBST_FREE_ATOM,
                    view->args[0]);
            break;
        default: break;
        }
        return rho_substitution_return(cursor, NULL, false, false);
    }

    if (frame->role == RHO_SUBST_NAME) {
        if (!frame->stage) {
            frame->stage = 1u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_NAME, frame->source);
        }
        bool matched = cursor->returned && cursor->returned->kind == ATOM_VAR &&
            var_id_eq(cursor->returned->var_id, frame->variable);
        return rho_substitution_return(cursor, matched ? frame->replacement : cursor->returned,
            false, matched && !frame->rename);
    }

    if (!frame->stage) {
        frame->view = rho_view(frame->source);
        switch (frame->view.kind) {
        case RHO_NIL: return rho_substitution_return_atom(cursor, rho_nil(arena));
        case RHO_PAR:
            if (frame->view.nargs == UINT32_MAX) return false;
            if (!rho_run_charge(&cursor->account.construction_bytes,
                    sizeof(Atom) + ((uint64_t)frame->view.nargs + 1u) * sizeof(Atom *)))
                return false;
            if (arena->hashcons) {
                frame->interned_children = calloc(frame->view.nargs + 1u, sizeof(Atom *));
                if (!frame->interned_children) return false;
            } else {
                frame->assembly = atom_expr_assembly_new(arena, frame->view.nargs + 1u);
                if (!frame->assembly) return false;
            }
            frame->stage = 1u;return true;
        case RHO_RECV:
        case RHO_RECV_PERSISTENT:
            frame->binder = rho_copy_var(arena, frame->view.args[1]);
            frame->body = frame->view.args[2];
            if (!frame->binder) return false;
            if (var_id_eq(frame->binder->var_id, frame->variable)) {
                frame->stage = 12u;
                return rho_substitution_child(cursor, frame, RHO_SUBST_NAME, frame->view.args[0]);
            }
            if (!frame->rename) {
                frame->stage = 10u;
                return rho_substitution_push(cursor, RHO_SUBST_FREE_NAME,
                    frame->replacement, frame->binder->var_id, NULL, false);
            }
            frame->stage = 14u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_NAME, frame->view.args[0]);
        case RHO_SEND:
        case RHO_DROP:
            frame->stage = 20u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_NAME, frame->view.args[0]);
        case RHO_VAL:
        case RHO_EVAL_PAYLOAD:
            frame->stage = 30u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_APPLY, frame->view.args[0]);
        default: return rho_substitution_return_atom(cursor, frame->source);
        }
    }

    switch (frame->stage) {
    case 1u: {
        Atom *head = atom_symbol_id(arena, rho_head_symbol_id("rho:par"));
        if (!head || !rho_run_charge(&cursor->account.construction_children, 1u)) return false;
        if (frame->assembly) {
            if (!atom_expr_assembly_append(frame->assembly, head)) return false;
        } else frame->interned_children[0] = head;
        frame->stage = 2u;return true;
    }
    case 2u:
        if (frame->position < frame->view.nargs) {
            frame->stage = 3u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_PROC,
                frame->view.args[frame->position]);
        }
        frame->body = frame->assembly ? atom_expr_assembly_finish(frame->assembly)
            : atom_expr(arena, frame->interned_children, frame->view.nargs + 1u);
        if (!frame->body) return false;
        frame->stage = 40u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_PROC, frame->body);
    case 3u:
        if (!cursor->returned || !rho_run_charge(&cursor->account.construction_children, 1u))
            return false;
        if (frame->assembly) {
            if (!atom_expr_assembly_append(frame->assembly, cursor->returned)) return false;
        } else frame->interned_children[frame->position + 1u] = cursor->returned;
        frame->position++;frame->stage = 2u;return true;
    case 10u:
        if (cursor->query) {
            Atom *fresh = rho_fresh_var_like(arena, frame->binder);
            if (!fresh) return false;
            VarId old = frame->binder->var_id;
            frame->binder = fresh;frame->stage = 11u;
            return rho_substitution_push(cursor, RHO_SUBST_PROC, frame->body, old, fresh, true);
        }
        frame->stage = 14u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NAME, frame->view.args[0]);
    case 11u:
        frame->body = cursor->returned;frame->stage = 14u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NAME, frame->view.args[0]);
    case 12u:
        frame->channel = cursor->returned;frame->stage = 15u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_PROC, frame->body);
    case 14u:
        frame->channel = cursor->returned;frame->stage = 15u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_PROC, frame->body);
    case 15u:
        frame->body = rho_ternary(arena,
            frame->view.kind == RHO_RECV ? "rho:recv" : "rho:recv-persistent",
            frame->channel, frame->binder, cursor->returned);
        if (!frame->body) return false;
        frame->stage = 40u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_PROC, frame->body);
    case 20u:
        if (frame->view.kind == RHO_SEND) {
            frame->channel = cursor->returned;frame->stage = 21u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_PROC, frame->view.args[1]);
        }
        if (frame->rename)
            return rho_substitution_return_atom(cursor, rho_unary(arena, "rho:drop", cursor->returned));
        {
            RhoView name = rho_view(cursor->returned);
            if (cursor->matched && name.kind == RHO_QUOTE && name.nargs == 1u) {
                frame->stage = 40u;
                return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_PROC, name.args[0]);
            }
            frame->stage = 22u;
            return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_NAME, cursor->returned);
        }
    case 21u:
        frame->body = rho_binary(arena, "rho:send", frame->channel, cursor->returned);
        if (!frame->body) return false;
        frame->stage = 40u;
        return rho_substitution_child(cursor, frame, RHO_SUBST_NORMAL_PROC, frame->body);
    case 22u:
        return rho_substitution_return_atom(cursor, rho_unary(arena, "rho:drop", cursor->returned));
    case 30u:
        return rho_substitution_return_atom(cursor, frame->view.kind == RHO_VAL
            ? rho_value_proc(arena, cursor->returned)
            : rho_unary(arena, "rho:eval-payload", cursor->returned));
    case 40u: return rho_substitution_return_atom(cursor, cursor->returned);
    default: return false;
    }
}

static Atom *rho_subst_proc(Arena *arena, Atom *proc,
        VarId variable, Atom *replacement) {
    RhoSubstitutionCursor cursor = {0};
    bool okay = rho_substitution_begin(&cursor, arena, proc, variable, replacement);
    while (okay && !cursor.done) okay = rho_substitution_advance(&cursor);
    Atom *result = okay ? cursor.returned : NULL;
    rho_substitution_cursor_clear(&cursor);
    return result;
}

static Atom *rho_subst_payload_proc(Arena *arena, Atom *proc,
        VarId variable, Atom *payload) {
    RhoSubstitutionCursor cursor={0};
    bool okay=rho_substitution_begin_payload(&cursor,arena,proc,variable,payload);
    while (okay && !cursor.done) okay=rho_substitution_advance(&cursor);
    Atom *result=okay ? cursor.returned : NULL;
    rho_substitution_cursor_clear(&cursor);
    return result;
}

/* Body preparation holds only completed key products in the owned prefix.
 * Sorting borrows those keys until its complete primary permutation is ready. */
typedef struct {
    RhoReactionKeyView *view;
    RhoView body;
    RhoProcessKeyCursor key;
    RhoStableSort sort;
    uint32_t expected;
    unsigned stage;
    bool done;
} RhoReactionViewCursor;

static bool rho_reaction_view_cursor_begin(RhoReactionViewCursor *cursor,
    RhoReactionKeyView *view, RhoAtomVec *components, RhoSortBuffer *component_keys,
    uint32_t send, uint32_t recv, Atom *body) {
    *cursor=(RhoReactionViewCursor){.view=view,.body=rho_view(body)};
    if (!rho_reaction_key_view_init(view,components,component_keys,send,recv,body)) return false;
    cursor->expected=cursor->body.kind==RHO_PAR ? cursor->body.nargs
        : cursor->body.kind==RHO_NIL ? 0u : 1u;
    return true;
}

static void rho_reaction_view_cursor_free(RhoReactionViewCursor *cursor) {
    rho_process_key_cursor_free(&cursor->key);
    rho_stable_sort_free(&cursor->sort);
    if (cursor->view) rho_reaction_key_view_free(cursor->view);
    *cursor=(RhoReactionViewCursor){0};
}

static bool rho_reaction_view_cursor_advance(RhoReactionViewCursor *cursor) {
    if (cursor->done) return true;
    RhoReactionKeyView *view=cursor->view;
    switch (cursor->stage) {
    case 0u:
        cursor->stage=1u;
        return true;
    case 1u:
        if (view->body_len<cursor->expected) {
            uint32_t i=view->body_len;
            CettaSegmentedStep prepared = rho_sort_buffer_prepare(&view->body_items,
                i,sizeof(RhoKeyedAtom));
            if (prepared != CETTA_SEGMENTED_READY) return prepared == CETTA_SEGMENTED_PENDING;
            Atom *atom=cursor->body.kind==RHO_PAR ? cursor->body.args[i] : view->body;
            if (!cursor->key.atom && !rho_process_key_cursor_begin(&cursor->key,NULL,atom,false)) return false;
            if (!rho_process_key_cursor_advance(&cursor->key,NULL)) return false;
            if (!cursor->key.done) return true;
            bool owned=false;
            RhoKeyProduct *product=rho_process_key_cursor_take(&cursor->key,&owned);
            rho_process_key_cursor_free(&cursor->key);
            if (!product || !owned) return false;
            *rho_keyed_row(&view->body_items,view->body_len++)=(RhoKeyedAtom){.atom=atom,.key=product->text,
                .ordinal=i,.binders=product->binders};
            product->text=NULL;rho_key_product_free(product);
            return true;
        }
        if (!rho_stable_sort_init(&cursor->sort,view->body_items,view->body_len,false)) return false;
        cursor->stage=2u;
        return true;
    case 2u: {
        bool okay=rho_stable_sort_advance(&cursor->sort);
        view->body_items=cursor->sort.items;
        if (!okay) return false;
        if (cursor->sort.done) cursor->stage=3u;
        return true;
    }
    case 3u:
        if (rho_sort_buffer_has_storage(&cursor->sort.scratch)) {
            rho_sort_buffer_release_one(&cursor->sort.scratch);
            return true;
        }
        rho_stable_sort_free(&cursor->sort);
        cursor->done=true;
        return true;
    default:
        return false;
    }
}

static bool rho_reaction_view_cursor_take(RhoReactionViewCursor *cursor) {
    if (!cursor->done || !cursor->view) return false;
    cursor->view=NULL;
    return true;
}

typedef enum {
    RHO_BUILD_COPY_BEGIN,
    RHO_BUILD_COPY,
    RHO_BUILD_ALLOCATE,
    RHO_BUILD_HEAD,
    RHO_BUILD_ROWS,
    RHO_BUILD_FINISH
} RhoReactionBuildPhase;

/* The selected view and its key owners stay borrowed and unchanged. A body
 * copy belongs to the destination arena; a source body's original ordinal
 * selects its copied child only when that actual row is emitted. No second
 * row vector or mutation of the incumbent view is required. */
typedef struct {
    const RhoReactionKeyView *view;
    Arena *arena;
    AtomDeepCopySession *copy;
    AtomExprAssembly *assembly;
    RhoReactionComponentCursor merge;
    Atom *copied_body, *single, *result;
    uint32_t written;
    RhoReactionBuildPhase phase;
    uint64_t steps, copy_steps, merge_steps, children, bytes;
    bool done;
} RhoReactionBuildCursor;

static bool rho_reaction_build_cursor_begin(RhoReactionBuildCursor *cursor,
    Arena *arena, const RhoReactionKeyView *view) {
    if (!cursor || !arena || !view || !view->components || !view->component_keys ||
        !view->body || view->send_index>=view->components->len ||
        view->recv_index>=view->components->len || view->send_index==view->recv_index)
        return false;
    uint32_t retained=view->components->len-(view->retain_recv ? 1u : 2u);
    RhoView body=rho_view(view->body);
    uint32_t length=body.kind==RHO_PAR ? body.nargs : body.kind==RHO_NIL ? 0u : 1u;
    if (view->body_len!=length || (length && !rho_keyed_row(&view->body_items,length-1u)) ||
        length>UINT32_MAX-retained || view->total!=retained+length) return false;
    *cursor=(RhoReactionBuildCursor){.view=view,.arena=arena};
    rho_reaction_component_cursor_init(&cursor->merge,view);
    return true;
}

static void rho_reaction_build_cursor_free(RhoReactionBuildCursor *cursor) {
    atom_deep_copy_session_free(cursor->copy);
    atom_expr_assembly_free(cursor->assembly);
    *cursor=(RhoReactionBuildCursor){0};
}

static bool rho_reaction_build_cursor_advance(RhoReactionBuildCursor *cursor) {
    if (cursor->done) return true;
    if (!rho_run_charge(&cursor->steps,1u)) return false;
    switch (cursor->phase) {
    case RHO_BUILD_COPY_BEGIN:
        if (!cursor->view->body_len) cursor->phase=RHO_BUILD_ALLOCATE;
        else {
            cursor->copy=atom_deep_copy_session_new(cursor->arena);
            if (!cursor->copy) return false;
            cursor->phase=RHO_BUILD_COPY;
        }
        return true;
    case RHO_BUILD_COPY: {
        uint64_t used=0u;
        AtomDeepCopyStep status=atom_deep_copy_session_advance(cursor->copy,
            cursor->view->body,1u,&cursor->copied_body,&used);
        if (used>1u || !rho_run_charge(&cursor->copy_steps,used) || status==ATOM_DEEP_COPY_REFUSED)
            return false;
        if (status==ATOM_DEEP_COPY_COMPLETE) {
            atom_deep_copy_session_free(cursor->copy);cursor->copy=NULL;
            cursor->phase=RHO_BUILD_ALLOCATE;
        }
        return true;
    }
    case RHO_BUILD_ALLOCATE:
        if (cursor->view->total>1u) {
            if (cursor->view->total==UINT32_MAX ||
                !rho_run_charge(&cursor->bytes,sizeof(Atom)+
                    ((uint64_t)cursor->view->total+1u)*sizeof(Atom *))) return false;
            cursor->assembly=atom_expr_assembly_new(cursor->arena,cursor->view->total+1u);
            if (!cursor->assembly) return false;
            cursor->phase=RHO_BUILD_HEAD;
        } else cursor->phase=RHO_BUILD_ROWS;
        return true;
    case RHO_BUILD_HEAD:
        if (!atom_expr_assembly_append(cursor->assembly,
                atom_symbol_id(cursor->arena,rho_head_symbol_id("rho:par"))) ||
            !rho_run_charge(&cursor->children,1u)) return false;
        cursor->phase=RHO_BUILD_ROWS;
        return true;
    case RHO_BUILD_ROWS: {
        RhoReactionRow row={0};
        if (!rho_run_charge(&cursor->merge_steps,1u)) return false;
        RhoKeyStep status=rho_reaction_component_cursor_next(&cursor->merge,&row);
        if (status==RHO_KEY_PENDING) return true;
        if (status==RHO_KEY_REFUSED) return false;
        if (status==RHO_KEY_END) {
            if (cursor->written!=cursor->view->total) return false;
            cursor->phase=RHO_BUILD_FINISH;
            return true;
        }
        if (cursor->written>=cursor->view->total) return false;
        Atom *next=row.atom;
        if (row.from_body) {
            RhoView copied=rho_view(cursor->copied_body);
            if (copied.kind==RHO_PAR) {
                if (row.ordinal>=copied.nargs) return false;
                next=copied.args[row.ordinal];
            } else {
                if (row.ordinal || cursor->view->body_len!=1u) return false;
                next=cursor->copied_body;
            }
        }
        if (!next) return false;
        if (cursor->assembly) {
            if (!atom_expr_assembly_append(cursor->assembly,next) ||
                !rho_run_charge(&cursor->children,1u)) return false;
        } else cursor->single=next;
        cursor->written++;
        return true;
    }
    case RHO_BUILD_FINISH:
        cursor->result=cursor->assembly ? atom_expr_assembly_finish(cursor->assembly)
            : cursor->view->total ? cursor->single : rho_nil(cursor->arena);
        if (!cursor->result) return false;
        atom_expr_assembly_free(cursor->assembly);cursor->assembly=NULL;
        cursor->done=true;
        return true;
    }
    return false;
}

typedef enum {
    RHO_CANONICAL_PREPARE,
    RHO_CANONICAL_COLLECT,
    RHO_CANONICAL_ALLOCATE,
    RHO_CANONICAL_KEYS,
    RHO_CANONICAL_ENDPOINTS,
    RHO_CANONICAL_SORT_SENDS,
    RHO_CANONICAL_SORT_RECVS,
    RHO_CANONICAL_ALIGN,
    RHO_CANONICAL_RECV_RANGE,
    RHO_CANONICAL_SEND_RANGE,
    RHO_CANONICAL_PAIR,
    RHO_CANONICAL_PAYLOAD,
    RHO_CANONICAL_PAYLOAD_BODY,
    RHO_CANONICAL_SUBSTITUTION,
    RHO_CANONICAL_BODY,
    RHO_CANONICAL_BODY_PREPARE,
    RHO_CANONICAL_COMPARE,
    RHO_CANONICAL_CHOOSE_COPY,
    RHO_CANONICAL_CHOOSE_REMAP,
    RHO_CANONICAL_ENUMERATE_BUILD,
    RHO_CANONICAL_DISCARD,
    RHO_CANONICAL_FINISH,
    RHO_CANONICAL_BUILD
} RhoCanonicalPhase;

/* The selector owns its actual partially scanned candidate stream. Scratch
 * bodies survive a pause; only a newly selected body is copied persistently.
 * Each advance is one selector phase/probe, not a bound on key construction,
 * payload evaluation, allocation or rebuilding the selected successor. */
typedef struct {
    RhoMachine *machine;
    Arena scratch, selected[2];
    uint32_t selected_slot, remap_position;
    AtomDeepCopySession *best_copy;
    Atom *prepared_best_body;
    ArenaMark pair_mark;
    RhoAtomVec bodies;
    RhoPayloadJob *payload;
    RhoSubstitutionCursor substitution;
    CettaCount payload_position;
    RhoCanonicalPhase phase;
    uint32_t recv_pos, send_pos, recv_start, send_start, recv_end, send_end;
    uint32_t recv, send, body, best_recv, best_send, best_body_index;
    uint64_t next_ordinal, best_ordinal;
    uint64_t matching_pairs, body_candidates, completed_scans;
    Atom *best_body, *next;
    RhoReactionKeyView best_view,candidate_view;
    RhoReactionCompare comparison;
    RhoEndpointSort endpoint_sort;
    RhoReactionViewCursor view_job;
    RhoReactionBuildCursor build;
    RhoView process_view;
    uint32_t preparation_position;
    uint64_t candidate_ordinal,component_probes,text_probes,preparation_steps,channel_scan_probes;
    uint64_t memo_steps;
    RhoKeyProbe channel_probe;
    bool channel_probe_initialized;
    RhoKeyProbe preparation_order;
    bool preparation_order_initialized;
    RhoProcessKeyCursor key_job;
    RhoSortBuffer component_keys;
    uint32_t component_key_count;
    bool best_view_ready,candidate_ready,comparison_live,found,done,quiescent;
    bool retire_selected;
    bool enumerate, yielded;
    uint64_t enumerated_build_steps, enumerated_copy_steps, enumerated_merge_steps;
    uint64_t enumerated_children, enumerated_bytes;
} RhoCanonicalCursor;

static void rho_canonical_cursor_init(RhoCanonicalCursor *cursor, RhoMachine *machine) {
    *cursor = (RhoCanonicalCursor){.machine=machine,
        .phase=RHO_CANONICAL_PREPARE,.best_ordinal=UINT64_MAX};
    arena_init(&cursor->scratch);
    arena_set_hashcons(&cursor->scratch, NULL);
    arena_init_detached(&cursor->selected[0]);
    arena_init_detached(&cursor->selected[1]);
    rho_vec_init(&cursor->bodies);
    cursor->component_keys.paged=true;
    machine->sends.storage.paged=true;
    machine->recvs.storage.paged=true;
    assert(!machine->comm_index_loaded && !machine->components.len &&
        !machine->sends.len && !machine->recvs.len);
}

static void rho_canonical_cursor_free(RhoCanonicalCursor *cursor) {
    RhoMachine *machine=cursor->machine;
    rho_reaction_build_cursor_free(&cursor->build);
    rho_process_key_cursor_free(&cursor->key_job);
    rho_reaction_view_cursor_free(&cursor->view_job);
    atom_deep_copy_session_free(cursor->best_copy);
    rho_substitution_cursor_clear(&cursor->substitution);
    rho_payload_close(cursor->payload);
    rho_endpoint_sort_free(&cursor->endpoint_sort);
    if (cursor->comparison_live) rho_reaction_compare_free(&cursor->comparison);
    if (cursor->candidate_ready) rho_reaction_key_view_free(&cursor->candidate_view);
    if (cursor->best_view_ready) rho_reaction_key_view_free(&cursor->best_view);
    for (uint32_t i=0u;i<cursor->component_key_count;i++) {
        RhoComponentKey *row=rho_component_key_row(&cursor->component_keys,i);
        if (row->owned) rho_key_product_free(row->product);
    }
    rho_sort_buffer_free(&cursor->component_keys);
    rho_vec_free(&cursor->bodies);
    rho_machine_clear_comm_index(machine);
    arena_free(&cursor->selected[0]);
    arena_free(&cursor->selected[1]);
    arena_free(&cursor->scratch);
    *cursor=(RhoCanonicalCursor){0};
}

/* The producer has stopped before this entry: either a completed selection
 * has captured its address, or cancellation has revoked further advances.
 * Its remaining job destructors dispose their own owners without reading
 * these borrowed records. Source arenas and the key cache stay alive until
 * those jobs and this indexed storage have both been retired. */
static bool rho_canonical_storage_release_one(RhoCanonicalCursor *cursor) {
    if (rho_sort_buffer_has_storage(&cursor->endpoint_sort.sort.scratch)) {
        rho_sort_buffer_release_one(&cursor->endpoint_sort.sort.scratch);
        return true;
    }
    if (rho_endpoint_vec_release_one(&cursor->machine->sends) ||
        rho_endpoint_vec_release_one(&cursor->machine->recvs)) return true;
    if (cursor->component_key_count) {
        RhoComponentKey *row=rho_component_key_row(&cursor->component_keys,
            --cursor->component_key_count);
        RhoKeyProduct *product=row->owned ? row->product : NULL;
        *row=(RhoComponentKey){0};
        rho_key_product_free(product);
        return true;
    }
    if (rho_sort_buffer_has_storage(&cursor->component_keys)) {
        rho_sort_buffer_release_one(&cursor->component_keys);
        return true;
    }
    return false;
}

static bool rho_canonical_cursor_prepare(RhoCanonicalCursor *cursor) {
    RhoMachine *machine=cursor->machine;
    if (!machine->current_canonical_order) {
        machine->current=rho_normalize_proc(machine->arena,machine->current);
        if (!machine->current) return false;
        machine->current_canonical_order=true;
    }
    cursor->process_view=rho_view(machine->current);
    /* The normalized source generation stays alive through selection and all
     * borrowed-key consumers. Collection checks one source occurrence at a
     * time; it need not allocate another copy of this immutable flat list. */
    RhoView *view=&cursor->process_view;
    machine->components=(RhoAtomVec){.items=view->kind==RHO_PAR ? view->args : &machine->current,
        .cap=view->kind==RHO_PAR ? view->nargs : 1u,.borrowed=true};
    cursor->phase=RHO_CANONICAL_COLLECT;
    return true;
}

static bool rho_canonical_cursor_choose(RhoCanonicalCursor *cursor,int order) {
    if (!cursor->found || order<0 || (order==0 && cursor->candidate_ordinal<cursor->best_ordinal)) {
        cursor->phase=RHO_CANONICAL_CHOOSE_COPY;
        cursor->remap_position=0u;
    } else cursor->phase=RHO_CANONICAL_DISCARD;
    return true;
}

static bool rho_canonical_cursor_body(RhoCanonicalCursor *cursor) {
    RhoMachine *machine=cursor->machine;
    if (cursor->next_ordinal==UINT64_MAX) {
        rho_validation_set("rho canonical candidate ordinal exhausted");
        return false;
    }
    cursor->candidate_ordinal=cursor->next_ordinal++;
    cursor->body_candidates++;
    if (!rho_reaction_view_cursor_begin(&cursor->view_job,&cursor->candidate_view,&machine->components,
            &cursor->component_keys,rho_endpoint_at(&machine->sends,cursor->send)->component_index,
            rho_endpoint_at(&machine->recvs,cursor->recv)->component_index,cursor->bodies.items[cursor->body]))
        return false;
    cursor->phase=RHO_CANONICAL_BODY_PREPARE;
    return true;
}

static bool rho_canonical_cursor_channel_probe(RhoCanonicalCursor *cursor,
        const RhoEndpoint *left,const RhoEndpoint *right,bool *ready,int *order) {
    if (!cursor->channel_probe_initialized) {
        if (!rho_key_probe_init(&cursor->channel_probe,left->key,right->key)) return false;
        cursor->channel_probe_initialized=true;
    }
    if (!cursor->channel_probe.done) {
        cursor->channel_scan_probes++;
        rho_key_probe_advance(&cursor->channel_probe);
    }
    *ready=cursor->channel_probe.done;
    if (*ready) {
        *order=cursor->channel_probe.order;
        cursor->channel_probe_initialized=false;
    }
    return true;
}

static bool rho_canonical_cursor_advance(RhoCanonicalCursor *cursor) {
    RhoMachine *machine=cursor->machine;
    if (cursor->done) return true;
    if (cursor->phase<RHO_CANONICAL_ALIGN || cursor->phase==RHO_CANONICAL_BODY_PREPARE ||
        cursor->phase==RHO_CANONICAL_CHOOSE_COPY || cursor->phase==RHO_CANONICAL_CHOOSE_REMAP ||
        cursor->phase==RHO_CANONICAL_DISCARD || cursor->phase==RHO_CANONICAL_BUILD ||
        cursor->phase==RHO_CANONICAL_SUBSTITUTION)
        cursor->preparation_steps++;
    switch (cursor->phase) {
    case RHO_CANONICAL_PREPARE:
        return rho_canonical_cursor_prepare(cursor);
    case RHO_CANONICAL_COLLECT: {
        RhoView *view=&cursor->process_view;
        if (view->kind==RHO_NIL) cursor->phase=RHO_CANONICAL_ALLOCATE;
        else if (view->kind!=RHO_PAR) {
            machine->components.len=1u;
            cursor->phase=RHO_CANONICAL_ALLOCATE;
        } else if (cursor->preparation_position<view->nargs) {
            Atom *part=view->args[cursor->preparation_position];
            RhoKind kind=rho_view(part).kind;
            if (kind==RHO_NIL || kind==RHO_PAR) return false;
            machine->components.len++;
            cursor->preparation_position++;
        } else cursor->phase=RHO_CANONICAL_ALLOCATE;
        return true;
    }
    case RHO_CANONICAL_ALLOCATE:
        cursor->preparation_position=0u;
        cursor->phase=RHO_CANONICAL_KEYS;
        return true;
    case RHO_CANONICAL_KEYS:
        if (cursor->preparation_position<machine->components.len) {
            uint32_t i=cursor->preparation_position;
            CettaSegmentedStep prepared=rho_sort_buffer_prepare(&cursor->component_keys,
                i,sizeof(RhoComponentKey));
            if (prepared!=CETTA_SEGMENTED_READY) return prepared==CETTA_SEGMENTED_PENDING;
            RhoComponentKey *row=rho_component_key_row(&cursor->component_keys,i);
            if (i==cursor->component_key_count) {
                *row=(RhoComponentKey){0};
                cursor->component_key_count++;
            }
            if (!row->product) {
                if (!cursor->key_job.atom && !rho_process_key_cursor_begin(&cursor->key_job,
                        &machine->process_key_cache,machine->components.items[i],false)) return false;
                if (!rho_process_key_cursor_advance(&cursor->key_job,&cursor->memo_steps)) return false;
                if (cursor->key_job.done) {
                    row->product=rho_process_key_cursor_take(&cursor->key_job,&row->owned);
                    rho_process_key_cursor_free(&cursor->key_job);
                    if (!row->product) return false;
                }
                return true;
            }
            if (i) {
                if (!cursor->preparation_order_initialized) {
                    if (!rho_key_probe_init(&cursor->preparation_order,
                            rho_component_key_at(&cursor->component_keys,i-1u)->text,row->product->text)) return false;
                    cursor->preparation_order_initialized=true;
                }
                rho_key_probe_advance(&cursor->preparation_order);
                if (!cursor->preparation_order.done) return true;
                if (cursor->preparation_order.order>0) return false;
                cursor->preparation_order_initialized=false;
            }
            cursor->preparation_position++;
        } else {
            cursor->preparation_position=0u;
            cursor->phase=RHO_CANONICAL_ENDPOINTS;
        }
        return true;
    case RHO_CANONICAL_ENDPOINTS:
        if (cursor->preparation_position<machine->components.len) {
            uint32_t i=cursor->preparation_position;
            RhoView view=rho_view(machine->components.items[i]);
            RhoEndpointVec *target=NULL;
            if (view.kind==RHO_SEND && view.nargs==2u) target=&machine->sends;
            else if ((view.kind==RHO_RECV || view.kind==RHO_RECV_PERSISTENT) && view.nargs==3u)
                target=&machine->recvs;
            if (!target) {cursor->preparation_position++;return true;}
            /* Reserve before taking a completed key. A pending/failed block
             * install retains the exact key producer and source occurrence. */
            CettaSegmentedStep prepared=rho_sort_buffer_prepare(&target->storage,
                target->len,sizeof(RhoEndpoint));
            if (prepared!=CETTA_SEGMENTED_READY) return prepared==CETTA_SEGMENTED_PENDING;
            if (!cursor->key_job.atom && !rho_process_key_cursor_begin(&cursor->key_job,
                    &machine->process_key_cache,view.args[0],true)) return false;
            if (!rho_process_key_cursor_advance(&cursor->key_job,&cursor->memo_steps)) return false;
            if (!cursor->key_job.done) return true;
            bool owned=false;
            RhoKeyProduct *product=rho_process_key_cursor_take(&cursor->key_job,&owned);
            rho_process_key_cursor_free(&cursor->key_job);
            if (!product) return false;
            bool okay=rho_endpoint_vec_push(target,i,view,product->text,owned);
            if (owned) {
                if (okay) product->text=NULL;
                rho_key_product_free(product);
            }
            if (!okay) return false;
            cursor->preparation_position++;
            return true;
        }
        if (!rho_endpoint_sort_init(&cursor->endpoint_sort,&machine->sends)) return false;
        cursor->phase=RHO_CANONICAL_SORT_SENDS;
        return true;
    case RHO_CANONICAL_SORT_SENDS:
        if (!rho_endpoint_sort_advance(&cursor->endpoint_sort)) return false;
        if (cursor->endpoint_sort.done) {
            rho_endpoint_sort_free(&cursor->endpoint_sort);
            if (!rho_endpoint_sort_init(&cursor->endpoint_sort,&machine->recvs)) return false;
            cursor->phase=RHO_CANONICAL_SORT_RECVS;
        }
        return true;
    case RHO_CANONICAL_SORT_RECVS:
        if (!rho_endpoint_sort_advance(&cursor->endpoint_sort)) return false;
        if (cursor->endpoint_sort.done) {
            rho_endpoint_sort_free(&cursor->endpoint_sort);
            machine->comm_index_loaded=true;
            cursor->phase=RHO_CANONICAL_ALIGN;
        }
        return true;
    case RHO_CANONICAL_ALIGN: {
        if (cursor->recv_pos==machine->recvs.len || cursor->send_pos==machine->sends.len) {
            cursor->phase=RHO_CANONICAL_FINISH;
            return true;
        }
        bool ready=false;int order=0;
        if (!rho_canonical_cursor_channel_probe(cursor,rho_endpoint_at(&machine->recvs,cursor->recv_pos),
                rho_endpoint_at(&machine->sends,cursor->send_pos),&ready,&order)) return false;
        if (!ready) return true;
        if (order<0) cursor->recv_pos++;
        else if (order>0) cursor->send_pos++;
        else {
            cursor->recv_start=cursor->recv_end=cursor->recv_pos;
            cursor->send_start=cursor->send_end=cursor->send_pos;
            cursor->phase=RHO_CANONICAL_RECV_RANGE;
        }
        return true;
    }
    case RHO_CANONICAL_RECV_RANGE: {
        if (cursor->recv_end==machine->recvs.len) {
            cursor->phase=RHO_CANONICAL_SEND_RANGE;return true;
        }
        bool ready=false;int order=0;
        if (!rho_canonical_cursor_channel_probe(cursor,rho_endpoint_at(&machine->recvs,cursor->recv_end),
                rho_endpoint_at(&machine->recvs,cursor->recv_start),&ready,&order)) return false;
        if (!ready) return true;
        if (!order) cursor->recv_end++;
        else cursor->phase=RHO_CANONICAL_SEND_RANGE;
        return true;
    }
    case RHO_CANONICAL_SEND_RANGE: {
        if (cursor->send_end<machine->sends.len) {
            bool ready=false;int order=0;
            if (!rho_canonical_cursor_channel_probe(cursor,rho_endpoint_at(&machine->sends,cursor->send_end),
                    rho_endpoint_at(&machine->sends,cursor->send_start),&ready,&order)) return false;
            if (!ready) return true;
            if (!order) {cursor->send_end++;return true;}
        }
        cursor->recv=cursor->recv_start;
        cursor->send=cursor->send_start;
        cursor->phase=RHO_CANONICAL_PAIR;
        return true;
    }
    case RHO_CANONICAL_PAIR:
        if (cursor->matching_pairs==UINT64_MAX) {
            rho_validation_set("rho canonical pair count exhausted");
            return false;
        }
        cursor->pair_mark=arena_mark(&cursor->scratch);
        cursor->matching_pairs++;
        if (machine->eval_context &&
            rho_view(rho_endpoint_at(&machine->sends,cursor->send)->view.args[1]).kind==RHO_EVAL_PAYLOAD) {
            Atom *expression=rho_view(rho_endpoint_at(&machine->sends,cursor->send)->view.args[1]).args[0];
            cursor->payload=rho_payload_open(&cursor->scratch,machine->eval_context,expression);
            if (!cursor->payload) return false;
            cursor->payload_position=0u;
            cursor->phase=RHO_CANONICAL_PAYLOAD;
            return true;
        }
        /* This machine's receiver body is already normalized. With no
         * variable anywhere in it, literal substitution is the identity and
         * can retain its syntax sharing. A deferred producer still owns its
         * evaluation and occurrence count, even when the binder is unused. */
        if (rho_view(rho_endpoint_at(&machine->sends,cursor->send)->view.args[1]).kind!=RHO_EVAL_PAYLOAD &&
            !atom_has_vars(rho_endpoint_at(&machine->recvs,cursor->recv)->view.args[2])) {
            if (!rho_vec_push(&cursor->bodies,rho_endpoint_at(&machine->recvs,cursor->recv)->view.args[2]))
                return false;
        } else if (rho_view(rho_endpoint_at(&machine->sends,cursor->send)->view.args[1]).kind!=RHO_EVAL_PAYLOAD) {
            /* The source machine already normalized this literal payload.
             * Retain that actual source rather than re-running a whole walk. */
            Atom *replacement=rho_unary(&cursor->scratch,"rho:quote",
                rho_endpoint_at(&machine->sends,cursor->send)->view.args[1]);
            RhoView *receive=&rho_endpoint_at(&machine->recvs,cursor->recv)->view;
            if (!replacement || !rho_substitution_begin(&cursor->substitution,
                    &cursor->scratch,receive->args[2],receive->args[1]->var_id,replacement))
                return false;
            cursor->phase=RHO_CANONICAL_SUBSTITUTION;return true;
        }
        cursor->body=0u;
        cursor->phase=RHO_CANONICAL_BODY;
        return true;
    case RHO_CANONICAL_PAYLOAD: {
        RhocalcPayloadStatus status=rho_payload_step(cursor->payload,1u);
        if (status==RHOCALC_PAYLOAD_FAILED) return false;
        if (status==RHOCALC_PAYLOAD_DONE) cursor->phase=RHO_CANONICAL_PAYLOAD_BODY;
        return true;
    }
    case RHO_CANONICAL_PAYLOAD_BODY:
        if (cursor->payload_position<cursor->payload->results.len) {
            RhoView *receive=&rho_endpoint_at(&machine->recvs,cursor->recv)->view;
            if (!rho_substitution_begin_payload(&cursor->substitution,&cursor->scratch,
                    receive->args[2],receive->args[1]->var_id,
                    cursor->payload->results.items[cursor->payload_position]))
                return false;
            cursor->phase=RHO_CANONICAL_SUBSTITUTION;
        } else {
            rho_payload_close(cursor->payload);cursor->payload=NULL;
            cursor->body=0u;cursor->phase=RHO_CANONICAL_BODY;
        }
        return true;
    case RHO_CANONICAL_SUBSTITUTION:
        if (!rho_substitution_advance(&cursor->substitution)) return false;
        if (!cursor->substitution.done) return true;
        if (!cursor->substitution.returned ||
                !rho_vec_push(&cursor->bodies,cursor->substitution.returned)) return false;
        rho_substitution_cursor_clear(&cursor->substitution);
        if (cursor->payload) {
            cursor->payload_position++;
            cursor->phase=RHO_CANONICAL_PAYLOAD_BODY;
        } else {
            cursor->body=0u;cursor->phase=RHO_CANONICAL_BODY;
        }
        return true;
    case RHO_CANONICAL_BODY:
        if (cursor->body<cursor->bodies.len) return rho_canonical_cursor_body(cursor);
        rho_vec_free(&cursor->bodies);
        rho_vec_init(&cursor->bodies);
        arena_reset(&cursor->scratch,cursor->pair_mark);
        cursor->send++;
        if (cursor->send==cursor->send_end) {
            cursor->send=cursor->send_start;
            cursor->recv++;
        }
        if (cursor->recv==cursor->recv_end) {
            cursor->recv_pos=cursor->recv_end;
            cursor->send_pos=cursor->send_end;
            cursor->phase=RHO_CANONICAL_ALIGN;
        } else cursor->phase=RHO_CANONICAL_PAIR;
        return true;
    case RHO_CANONICAL_BODY_PREPARE:
        if (!rho_reaction_view_cursor_advance(&cursor->view_job)) return false;
        if (!cursor->view_job.done) return true;
        if (!rho_reaction_view_cursor_take(&cursor->view_job)) return false;
        rho_reaction_view_cursor_free(&cursor->view_job);
        cursor->candidate_ready=true;
        if (cursor->enumerate) {
            if (!rho_reaction_build_cursor_begin(&cursor->build,machine->arena,&cursor->candidate_view))
                return false;
            cursor->phase=RHO_CANONICAL_ENUMERATE_BUILD;
            return true;
        }
        if (!cursor->found) return rho_canonical_cursor_choose(cursor,0);
        cursor->comparison_live=true;
        if (!rho_reaction_compare_init(&cursor->comparison,&cursor->candidate_view,&cursor->best_view))
            return false;
        cursor->phase=RHO_CANONICAL_COMPARE;
        return true;
    case RHO_CANONICAL_COMPARE:
        if (!rho_reaction_compare_advance(&cursor->comparison)) return false;
        if (cursor->comparison.phase==RHO_COMPARE_DONE) {
            int order=cursor->comparison.order;
            cursor->component_probes+=cursor->comparison.component_probes;
            cursor->text_probes+=cursor->comparison.text_probes;
            rho_reaction_compare_free(&cursor->comparison);
            cursor->comparison_live=false;
            return rho_canonical_cursor_choose(cursor,order);
        }
        return true;
    case RHO_CANONICAL_CHOOSE_COPY: {
        if (!cursor->best_copy) {
            cursor->best_copy=atom_deep_copy_session_new(&cursor->selected[1u-cursor->selected_slot]);
            return cursor->best_copy!=NULL;
        }
        uint64_t used=0u;
        AtomDeepCopyStep status=atom_deep_copy_session_advance(cursor->best_copy,
            cursor->bodies.items[cursor->body],1u,&cursor->prepared_best_body,&used);
        if (used>1u) return false;
        if (status==ATOM_DEEP_COPY_REFUSED) return false;
        if (status==ATOM_DEEP_COPY_COMPLETE) {
            atom_deep_copy_session_free(cursor->best_copy);cursor->best_copy=NULL;
            cursor->phase=RHO_CANONICAL_CHOOSE_REMAP;
        }
        return true;
    }
    case RHO_CANONICAL_CHOOSE_REMAP:
        if (cursor->remap_position<cursor->candidate_view.body_len) {
            RhoKeyedAtom *item=rho_keyed_row(&cursor->candidate_view.body_items,cursor->remap_position++);
            RhoView copy=rho_view(cursor->prepared_best_body);
            if (copy.kind==RHO_PAR) {
                if (item->ordinal>=copy.nargs) return false;
                item->atom=copy.args[item->ordinal];
            } else item->atom=cursor->prepared_best_body;
            return true;
        } else {
            /* Text products belong to the same completed body interpretation;
             * copying changes storage, not keys, binders or source ordinals. */
            cursor->candidate_view.body=cursor->prepared_best_body;
            RhoReactionKeyView retired=cursor->best_view;
            cursor->best_view=cursor->candidate_view;
            cursor->candidate_view=retired;
            cursor->candidate_ready=cursor->best_view_ready;
            cursor->best_view_ready=true;
            cursor->best_body=cursor->prepared_best_body;cursor->prepared_best_body=NULL;
            cursor->best_recv=cursor->recv;cursor->best_send=cursor->send;
            cursor->best_body_index=cursor->body;cursor->best_ordinal=cursor->candidate_ordinal;
            cursor->selected_slot=1u-cursor->selected_slot;
            cursor->found=true;cursor->retire_selected=true;
            cursor->phase=RHO_CANONICAL_DISCARD;
            return true;
        }
    case RHO_CANONICAL_ENUMERATE_BUILD:
        if (!rho_reaction_build_cursor_advance(&cursor->build)) return false;
        if (!cursor->build.done) return true;
        cursor->next=cursor->build.result;
        if (!rho_run_charge(&cursor->enumerated_build_steps,cursor->build.steps) ||
            !rho_run_charge(&cursor->enumerated_copy_steps,cursor->build.copy_steps) ||
            !rho_run_charge(&cursor->enumerated_merge_steps,cursor->build.merge_steps) ||
            !rho_run_charge(&cursor->enumerated_children,cursor->build.children) ||
            !rho_run_charge(&cursor->enumerated_bytes,cursor->build.bytes)) return false;
        rho_reaction_build_cursor_free(&cursor->build);
        cursor->found=true;
        cursor->yielded=true;
        cursor->phase=RHO_CANONICAL_DISCARD;
        return true;
    case RHO_CANONICAL_DISCARD:
        if (cursor->candidate_ready) {
            if (cursor->candidate_view.body_len) {
                free(rho_keyed_row(&cursor->candidate_view.body_items,--cursor->candidate_view.body_len)->key);
                return true;
            }
            if (rho_sort_buffer_has_storage(&cursor->candidate_view.body_items)) {
                rho_sort_buffer_release_one(&cursor->candidate_view.body_items);
                return true;
            }
            rho_reaction_key_view_free(&cursor->candidate_view);
            cursor->candidate_ready=false;
            return true;
        }
        if (cursor->retire_selected) {
            Arena *retired=&cursor->selected[1u-cursor->selected_slot];
            arena_free(retired);arena_init_detached(retired);
            cursor->retire_selected=false;
            return true;
        }
        cursor->body++;
        cursor->phase=RHO_CANONICAL_BODY;
        return true;
    case RHO_CANONICAL_FINISH:
        cursor->quiescent=!cursor->found;
        if (cursor->enumerate) {
            cursor->next=NULL;
            cursor->completed_scans=1u;
            cursor->done=true;
            return true;
        }
        if (cursor->found) {
            /* Draft assembly requires a noninterning arena. Synchronous
             * interning profiles keep their admitted atomic constructor. */
            if (machine->arena->hashcons) {
                Atom *body=atom_deep_copy(machine->arena,cursor->best_body);
                if (!body) return false;
                cursor->next=rho_rebuild_reaction(machine->arena,&machine->components,
                    cursor->best_view.send_index,cursor->best_view.recv_index,body);
                if (!cursor->next) return false;
                machine->current_canonical_order=true;
                cursor->completed_scans=1u;cursor->done=true;
                return true;
            }
            if (!rho_reaction_build_cursor_begin(&cursor->build,machine->arena,&cursor->best_view))
                return false;
            cursor->phase=RHO_CANONICAL_BUILD;
            return true;
        }
        cursor->next=machine->current;
        cursor->completed_scans=1u;
        cursor->done=true;
        return true;
    case RHO_CANONICAL_BUILD:
        if (!rho_reaction_build_cursor_advance(&cursor->build)) return false;
        if (!cursor->build.done) return true;
        cursor->next=cursor->build.result;
        machine->current_canonical_order=true;
        cursor->completed_scans=1u;
        cursor->done=true;
        return true;
    }
    return false;
}

static void rho_canonical_cursor_account(const RhoCanonicalCursor *cursor,
        RhocalcRunAccount *account) {
    account->preparation_steps+=cursor->preparation_steps;
    account->selector_memo_steps+=cursor->memo_steps;
    account->substitution_steps+=cursor->substitution.account.substitution_steps;
    account->substitution_apply_steps+=cursor->substitution.account.substitution_apply_steps;
    account->substitution_memo_steps+=cursor->substitution.account.substitution_memo_steps;
    account->validation_steps+=cursor->substitution.account.validation_steps;
    account->validation_memo_steps+=cursor->substitution.account.validation_memo_steps;
    account->normalization_steps+=cursor->substitution.account.normalization_steps;
    account->normalization_memo_steps+=cursor->substitution.account.normalization_memo_steps;
    account->key_steps+=cursor->substitution.account.key_steps;
    account->key_bytes+=cursor->substitution.account.key_bytes;
    account->construction_children+=cursor->substitution.account.construction_children;
    account->construction_bytes+=cursor->substitution.account.construction_bytes;
    account->reaction_build_steps+=cursor->build.steps+cursor->enumerated_build_steps;
    account->reaction_copy_steps+=cursor->build.copy_steps+cursor->enumerated_copy_steps;
    account->reaction_merge_steps+=cursor->build.merge_steps+cursor->enumerated_merge_steps;
    account->reaction_children+=cursor->build.children+cursor->enumerated_children;
    account->reaction_bytes+=cursor->build.bytes+cursor->enumerated_bytes;
    account->channel_scan_probes+=cursor->channel_scan_probes;
    account->matching_pairs+=cursor->matching_pairs;
    account->body_candidates+=cursor->body_candidates;
    account->completed_scans+=cursor->completed_scans;
    account->comparison_component_probes+=cursor->component_probes;
    account->comparison_text_probes+=cursor->text_probes;
    if (cursor->comparison_live) {
        account->comparison_component_probes+=cursor->comparison.component_probes;
        account->comparison_text_probes+=cursor->comparison.text_probes;
    }
}

static bool rho_machine_select_streaming_canonical_successor(
    RhoMachine *machine, Atom **out_next, bool *out_quiescent) {
    if (!machine || !machine->arena || !machine->current || !out_next || !out_quiescent)
        return false;
    *out_next=NULL;
    *out_quiescent=true;
    RhoCanonicalCursor cursor;
    rho_canonical_cursor_init(&cursor,machine);
    bool okay=true;
    while (!cursor.done && okay) okay=rho_canonical_cursor_advance(&cursor);
    if (okay) {
        *out_next=cursor.next;
        *out_quiescent=cursor.quiescent;
    }
    rho_canonical_cursor_free(&cursor);
    return okay;
}

/* machine->current is normalized on entry and every committed successor is
 * rebuilt by rho_rebuild_reaction, so its top-level parallel components are
 * already flat.  Avoid recursively rebuilding the unchanged process merely to
 * rediscover that decomposition. */
static bool rho_machine_collect_normalized_components(
    RhoMachine *machine, RhoAtomVec *out, bool *out_normalized) {
    RhoView view;

    if (!machine || !machine->current || !out || !out_normalized) {
        return false;
    }
    *out_normalized = true;
    view = rho_view(machine->current);
    if (view.kind == RHO_NIL) {
        return true;
    }
    if (view.kind != RHO_PAR) {
        return rho_vec_push(out, machine->current);
    }
    for (uint32_t i = 0u; i < view.nargs; i++) {
        RhoView component = rho_view(view.args[i]);
        if (component.kind == RHO_NIL || component.kind == RHO_PAR) {
            *out_normalized = false;
            return true;
        }
        if (!rho_vec_push(out, view.args[i])) {
            return false;
        }
    }
    return true;
}

/* A determinate image commonly exposes exactly one enabled COMM pair.  In
 * that case canonical choice is trivial: evaluate that pair once and avoid
 * constructing, keying, sorting, and discarding a singleton frontier.  Zero
 * or multiple payload results retain the exact public-frontier semantics. */
static bool rho_machine_try_single_comm_successor(
    RhoMachine *machine, Atom **out_next, bool *out_quiescent,
    bool *out_handled) {
    Arena scratch;
    RhoAtomVec components;
    RhoEndpointVec sends;
    RhoEndpointVec recvs;
    const RhoEndpoint *selected_send = NULL;
    const RhoEndpoint *selected_recv = NULL;
    bool normalized = false;
    bool ok = true;

    if (!machine || !machine->arena || !machine->current ||
        !machine->eval_context || !out_next || !out_quiescent ||
        !out_handled) {
        return false;
    }
    *out_handled = false;
    arena_init(&scratch);
    arena_set_runtime_kind(&scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    rho_vec_init(&components);
    rho_endpoint_vec_init(&sends);
    rho_endpoint_vec_init(&recvs);
    if (!rho_machine_collect_normalized_components(
            machine, &components, &normalized)) {
        ok = false;
        goto done;
    }
    if (!normalized) goto done;
    if (!rho_collect_endpoints_for_single_comm(
            &components, &sends, &recvs)) {
        ok = false;
        goto done;
    }

    for (uint32_t r = 0u; r < recvs.len; r++) {
        for (uint32_t s = 0u; s < sends.len; s++) {
            bool equal = false;
            if (!rho_single_comm_channels_equal(
                    rho_endpoint_at(&recvs,r), rho_endpoint_at(&sends,s), &equal)) {
                ok = false;
                goto done;
            }
            if (!equal) continue;
            if (selected_send) goto done;
            selected_recv = rho_endpoint_at(&recvs,r);
            selected_send = rho_endpoint_at(&sends,s);
        }
    }

    *out_handled = true;
    if (!selected_send) {
        *out_next = machine->current;
        *out_quiescent = true;
        goto done;
    }

    {
        RhoAtomVec bodies;
        rho_vec_init(&bodies);
        if (!rho_compute_comm_continuations(
                &scratch, selected_send, selected_recv,
                machine->eval_context, &bodies)) {
            rho_vec_free(&bodies);
            ok = false;
            goto done;
        }
        if (bodies.len == 0u) {
            *out_next = machine->current;
            *out_quiescent = true;
        } else if (bodies.len == 1u) {
            Atom *body = atom_deep_copy(machine->arena, bodies.items[0]);
            if (!body) {
                ok = false;
            } else {
                *out_next = rho_rebuild_unique_reaction(
                    machine->arena, &components,
                    selected_send->component_index,
                    selected_recv->component_index, body);
                *out_quiescent = false;
                ok = *out_next != NULL;
                if (ok) machine->current_canonical_order = false;
            }
        } else {
            RhoSuccessorSetAcc acc;
            RhoSuccessorSet successors = {0};
            rho_successor_set_acc_init(&acc);
            for (uint32_t i = 0u; i < bodies.len && ok; i++) {
                Atom *body = atom_deep_copy(
                    machine->arena, bodies.items[i]);
                Atom *result = body
                    ? rho_rebuild_reaction(
                          machine->arena, &components,
                          selected_send->component_index,
                          selected_recv->component_index, body)
                    : NULL;
                char *key = result ? rho_key_proc(result) : NULL;
                if (!body || !result || !key ||
                    !rho_successor_set_acc_push_keyed(&acc, result, key)) {
                    free(key);
                    ok = false;
                }
            }
            if (ok) {
                rho_successor_set_acc_finish(&acc, &successors);
                *out_quiescent = successors.len == 0u;
                *out_next = successors.len == 0u
                    ? machine->current : successors.items[0];
                if (successors.len > 0u) {
                    machine->current_canonical_order = true;
                }
                rhocalc_successor_set_free(&successors);
            } else {
                rho_successor_set_acc_free(&acc);
            }
        }
        rho_vec_free(&bodies);
    }

done:
    rho_endpoint_vec_free(&sends);
    rho_endpoint_vec_free(&recvs);
    rho_vec_free(&components);
    arena_free(&scratch);
    return ok;
}

static bool rho_machine_select_canonical_successor(RhoMachine *machine,
                                                   Atom **out_next,
                                                   bool *out_quiescent) {
    RhoSuccessorSet successors = {0};

    if (!machine || !machine->arena || !machine->current ||
        !out_next || !out_quiescent) {
        return false;
    }
    *out_next = NULL;
    *out_quiescent = true;

    if (!getenv("CETTA_RHO_CANONICAL_EXHAUSTIVE_ORACLE")) {
        if (machine->eval_context) {
            bool handled = false;
            if (!rho_machine_try_single_comm_successor(
                    machine, out_next, out_quiescent, &handled)) {
                return false;
            }
            if (handled) {
                return true;
            }
        }
        return rho_machine_select_streaming_canonical_successor(
            machine, out_next, out_quiescent);
    }

    if (!rhocalc_collect_successor_set(machine->arena, machine->current,
                                       machine->eval_context, &successors)) {
        return false;
    }
    *out_quiescent = successors.len == 0;
    *out_next = successors.len == 0 ? machine->current : successors.items[0];
    if (successors.len > 0u) machine->current_canonical_order = true;
    rhocalc_successor_set_free(&successors);
    return true;
}

static void rhocalc_successor_set_free(RhoSuccessorSet *set) {
    if (!set) return;
    free(set->items);
    set->items = NULL;
    set->len = 0;
}

static bool rhocalc_collect_successor_set(Arena *arena, Atom *proc,
                                          const RhocalcEvalContext *eval_context,
                                          RhoSuccessorSet *out) {
    RhoSuccessorSetAcc acc;

    if (!arena || !proc || !out) return false;
    out->items = NULL;
    out->len = 0;

    rho_successor_set_acc_init(&acc);
    if (!rho_collect_successors(arena, proc, eval_context, &acc)) {
        rho_successor_set_acc_free(&acc);
        return false;
    }
    rho_successor_set_acc_finish(&acc, out);
    return true;
}

static bool rho_machine_select_rotating_successor(RhoMachine *machine,
                                                  Atom **out_next,
                                                  bool *out_quiescent) {
    RhoSuccessorSetAcc successor_acc;
    RhoSuccessorSet successors = {0};

    if (!machine || !machine->arena || !machine->current ||
        !out_next || !out_quiescent) {
        return false;
    }
    *out_next = NULL;
    *out_quiescent = true;

    rho_successor_set_acc_init(&successor_acc);
    if (!rho_collect_successors(machine->arena, machine->current,
                                machine->eval_context, &successor_acc)) {
        rho_successor_set_acc_free(&successor_acc);
        return false;
    }
    rho_successor_set_acc_finish(&successor_acc, &successors);
    if (successors.len == 0) {
        free(successors.items);
        *out_next = machine->current;
        return true;
    }

    *out_quiescent = false;
    *out_next = successors.items[machine->rotating_turn % successors.len];
    machine->current_canonical_order = true;
    machine->rotating_turn++;
    free(successors.items);
    return true;
}

static bool rho_machine_select_successor(RhoMachine *machine,
                                         Atom **out_next,
                                         bool *out_quiescent) {
    if (!machine) return false;
    switch (machine->profile.scheduler_policy) {
    case RUN_SCHEDULE_COUNT: break;
    case RUN_SCHEDULE_CANONICAL:
        return rho_machine_select_canonical_successor(machine,
                                                      out_next,
                                                      out_quiescent);
    case RUN_SCHEDULE_ROTATING:
        return rho_machine_select_rotating_successor(machine,
                                                     out_next,
                                                     out_quiescent);
    }
    rho_validation_set("rho scheduler policy is not implemented");
    return false;
}

static bool rho_collect_successors(Arena *arena, Atom *proc,
                                   const RhocalcEvalContext *eval_context,
                                   RhoSuccessorSetAcc *out) {
    RhoAtomVec components;
    RhoEndpointVec sends;
    RhoEndpointVec recvs;
    uint32_t send_pos = 0;
    uint32_t recv_pos = 0;
    rho_vec_init(&components);
    rho_endpoint_vec_init(&sends);
    rho_endpoint_vec_init(&recvs);
    if (!rho_collect_par(arena,proc,&components) ||
        !rho_collect_endpoints(&components,&sends,&recvs)) {
        rho_endpoint_vec_free(&sends);
        rho_endpoint_vec_free(&recvs);
        rho_vec_free(&components);
        return false;
    }

    while (recv_pos < recvs.len && send_pos < sends.len) {
        int cmp = rho_endpoint_key_compare(
            rho_endpoint_at(&recvs,recv_pos), rho_endpoint_at(&sends,send_pos));
        if (cmp < 0) {
            recv_pos++;
            continue;
        }
        if (cmp > 0) {
            send_pos++;
            continue;
        }

        uint32_t recv_start = recv_pos;
        uint32_t send_start = send_pos;
        while (recv_pos < recvs.len &&
               rho_endpoint_key_compare(
                   rho_endpoint_at(&recvs,recv_pos),
                   rho_endpoint_at(&recvs,recv_start)) == 0) {
            recv_pos++;
        }
        while (send_pos < sends.len &&
               rho_endpoint_key_compare(
                   rho_endpoint_at(&sends,send_pos),
                   rho_endpoint_at(&sends,send_start)) == 0) {
            send_pos++;
        }

        for (uint32_t r = recv_start; r < recv_pos; r++) {
            for (uint32_t s = send_start; s < send_pos; s++) {
                if (!rho_emit_comm_results(arena, &components,
                                           rho_endpoint_at(&sends,s),
                                           rho_endpoint_at(&recvs,r),
                                           eval_context, out)) {
                    rho_endpoint_vec_free(&sends);
                    rho_endpoint_vec_free(&recvs);
                    rho_vec_free(&components);
                    return false;
                }
            }
        }
    }

    rho_endpoint_vec_free(&sends);
    rho_endpoint_vec_free(&recvs);
    rho_vec_free(&components);
    return true;
}

typedef enum {
    RHO_RUN_LOAD,
    RHO_RUN_VALIDATE,
    RHO_RUN_NORMALIZE,
    RHO_RUN_SELECT,
    RHO_RUN_SELECTOR_RETIRE,
    RHO_RUN_COMMIT,
    RHO_RUN_COMPACT,
    RHO_RUN_COMPACT_COPY,
    RHO_RUN_COMPACT_COMMIT,
    RHO_RUN_EXPORT,
    RHO_RUN_EXPORT_COPY,
    RHO_RUN_EXPORT_NORMALIZE
} RhoRunPhase;

struct RhocalcRun {
    RhoMachine machine;
    RhocalcEvalContext context;
    _Atomic(RhocalcPayloadFailure) payload_failure;
    RhoCanonicalCursor cursor;
    RhoCheckCursor check;
    RhoNormalizeCursor normalization;
    AtomDeepCopySession *transfer;
    RhocalcRunAccount account;
    RhocalcCommAddress pending_comm, last_comm;
    RhoReductionResult result;
    Atom *input, *next, *transfer_root;
    RhoRunPhase phase;
    RhocalcRunStatus status;
    bool cursor_live, quiescent, atomic_selection, has_pending_comm, has_last_comm;
    bool retiring, normalization_retired;
    char error[256];
};

static void rho_run_retire_cursor(RhocalcRun *run) {
    if (!run->cursor_live) return;
    rho_canonical_cursor_account(&run->cursor,&run->account);
    rho_canonical_cursor_free(&run->cursor);
    run->cursor_live=false;
}

static bool rho_run_fail(RhocalcRun *run) {
    const char *message=rho_run_validation_error();
    snprintf(run->error,sizeof(run->error),"%s",
        message && *message ? message : "rho run transition failed");
    run->status=RHOCALC_RUN_FAILED;
    return false;
}

static RhocalcRun *rho_run_open(Arena *arena, Atom *proc,
                                const RhoRuntimeProfile *profile,
                                const RhocalcEvalContext *eval_context,
                                bool atomic_selection, bool held_input) {
    rho_validation_clear();
    if (!arena || !proc || !rho_runtime_profile_supported(profile)) return NULL;
    if (profile->threaded) {
        rho_validation_set("resumable rho runs require sequential execution");
        return NULL;
    }
    RhocalcRun *run=calloc(1u,sizeof(*run));
    if (!run) return NULL;
    atomic_init(&run->payload_failure,RHOCALC_PAYLOAD_FAILURE_NONE);
    if (eval_context) {
        run->context=*eval_context;
        run->context.payload_failure=&run->payload_failure;
    }
    rho_machine_init(&run->machine,arena,profile,eval_context ? &run->context : NULL);
    if (!atomic_selection) {
        arena_set_hashcons(&run->machine.process_arenas[0], NULL);
        arena_set_hashcons(&run->machine.process_arenas[1], NULL);
    }
    run->input=atomic_selection || held_input ? proc : atom_deep_copy(run->machine.arena,proc);
    if (!run->input) {
        rhocalc_run_close(run);
        return NULL;
    }
    run->phase=RHO_RUN_LOAD;
    run->status=RHOCALC_RUN_PENDING;
    run->atomic_selection=atomic_selection;
    return run;
}

RhocalcRun *rhocalc_run_open(Arena *arena, Atom *proc,
                            const RhoRuntimeProfile *profile,
                            const RhocalcEvalContext *eval_context) {
    return rho_run_open(arena,proc,profile,eval_context,false,false);
}

RhocalcRun *rhocalc_run_open_held(Arena *arena, Atom *proc,
                                 const RhoRuntimeProfile *profile,
                                 const RhocalcEvalContext *eval_context) {
    return rho_run_open(arena,proc,profile,eval_context,false,true);
}

/* A transfer borrows machine.current until its copy completes. In particular,
 * compaction cannot retire that generation, and export cannot publish its
 * destination root, while the copy session is pending. */
static bool rho_run_copy_begin(RhocalcRun *run, Arena *destination) {
    if (run->transfer) return false;
    run->transfer_root=NULL;
    run->transfer=atom_deep_copy_session_new(destination);
    return run->transfer!=NULL;
}

static AtomDeepCopyStep rho_run_copy_advance(RhocalcRun *run, uint64_t *account) {
    uint64_t used=0u;
    AtomDeepCopyStep status=atom_deep_copy_session_advance(run->transfer,
        run->machine.current,1u,&run->transfer_root,&used);
    if (used>1u || !rho_run_charge(account,used)) return ATOM_DEEP_COPY_REFUSED;
    if (status==ATOM_DEEP_COPY_COMPLETE) {
        atom_deep_copy_session_free(run->transfer);run->transfer=NULL;
    }
    return status;
}

static bool rho_run_advance(RhocalcRun *run) {
    RhoMachine *machine=&run->machine;
    switch (run->phase) {
    case RHO_RUN_LOAD:
        if (!run->atomic_selection) {
            run->check.allow_payloads=machine->eval_context!=NULL;
            if (!rho_check_cursor_push(&run->check,run->input,false)) return rho_run_fail(run);
            run->phase=RHO_RUN_VALIDATE;
            return true;
        }
        if (!rho_machine_load_process(machine,run->input)) return rho_run_fail(run);
        run->input=NULL;
        run->phase=RHO_RUN_SELECT;
        return true;
    case RHO_RUN_VALIDATE:
        if (!rho_run_charge(&run->account.validation_steps,1u)) return rho_run_fail(run);
        RhoCheckStatus checked=rho_check_cursor_advance(&run->check,&run->account);
        if (checked==RHO_CHECK_REFUSED || checked==RHO_CHECK_INCOMPATIBLE)
            return rho_run_fail(run);
        if (checked==RHO_CHECK_COMPLETE) {
            rho_check_cursor_free(&run->check);
            run->normalization.arena=machine->arena;
            if (!rho_normalize_cursor_push(&run->normalization,run->input,false)) return rho_run_fail(run);
            run->phase=RHO_RUN_NORMALIZE;
        }
        return true;
    case RHO_RUN_NORMALIZE:
        if (!rho_run_charge(&run->account.normalization_steps,1u) ||
            !rho_normalize_cursor_advance(&run->normalization,&run->account)) return rho_run_fail(run);
        if (run->normalization.done) {
            machine->current=run->normalization.returned;
            machine->current_canonical_order=true;
            rho_normalize_cursor_free(&run->normalization);
            run->input=NULL;
            run->phase=RHO_RUN_SELECT;
        }
        return true;
    case RHO_RUN_SELECT:
        if (run->atomic_selection || machine->profile.scheduler_policy==RUN_SCHEDULE_ROTATING) {
            if (!rho_machine_select_successor(machine,&run->next,&run->quiescent))
                return rho_run_fail(run);
        } else {
            if (!run->cursor_live) {
                rho_canonical_cursor_init(&run->cursor,machine);
                run->cursor_live=true;
            }
            run->account.selector_steps++;
            if (!rho_canonical_cursor_advance(&run->cursor)) return rho_run_fail(run);
            if (!run->cursor.done) return true;
            run->next=run->cursor.next;
            run->quiescent=run->cursor.quiescent;
            run->has_pending_comm=run->cursor.found;
            if (run->has_pending_comm) {
                RhoCanonicalCursor *cursor=&run->cursor;
                run->pending_comm=(RhocalcCommAddress){
                    .source_reductions=run->result.reductions_taken,
                    .send_component=rho_endpoint_at(&machine->sends,cursor->best_send)->component_index,
                    .recv_component=rho_endpoint_at(&machine->recvs,cursor->best_recv)->component_index,
                    .body_index=cursor->best_body_index,
                    .candidate_ordinal=cursor->best_ordinal};
            }
            run->phase=RHO_RUN_SELECTOR_RETIRE;
            return true;
        }
        run->phase=RHO_RUN_COMMIT;
        return true;
    case RHO_RUN_SELECTOR_RETIRE:
        run->account.selector_steps++;
        if (rho_canonical_storage_release_one(&run->cursor)) return true;
        rho_run_retire_cursor(run);
        run->phase=RHO_RUN_COMMIT;
        return true;
    case RHO_RUN_COMMIT:
        /* Preserve the public driver's select-before-limit ordering, including
         * payload work used to establish that another reduction exists. */
        if (run->quiescent || run->result.reductions_taken==machine->profile.reduction_limit) {
            run->result.status=run->quiescent ? RHOCALC_REDUCTION_QUIESCENT
                : RHOCALC_REDUCTION_LIMIT_EXHAUSTED;
            run->phase=RHO_RUN_EXPORT;
            return true;
        }
        machine->current=run->next;
        run->next=NULL;
        if (run->has_pending_comm) {
            run->last_comm=run->pending_comm;
            run->has_last_comm=true;
            run->has_pending_comm=false;
        }
        run->result.reductions_taken++;
        machine->reductions_since_compaction++;
        run->phase=rho_machine_compaction_enabled(machine) &&
            machine->reductions_since_compaction==RHO_MACHINE_COMPACTION_INTERVAL
                ? RHO_RUN_COMPACT : RHO_RUN_SELECT;
        return true;
    case RHO_RUN_COMPACT:
        if (run->atomic_selection) {
            if (!rho_machine_compact_current(machine)) return rho_run_fail(run);
            run->phase=RHO_RUN_SELECT;
        } else {
            if (!rho_run_copy_begin(run,&machine->process_arenas[1u-machine->active_process_arena]))
                return rho_run_fail(run);
            run->phase=RHO_RUN_COMPACT_COPY;
        }
        return true;
    case RHO_RUN_COMPACT_COPY: {
        AtomDeepCopyStep status=rho_run_copy_advance(run,&run->account.compaction_copy_steps);
        if (status==ATOM_DEEP_COPY_REFUSED) return rho_run_fail(run);
        if (status==ATOM_DEEP_COPY_COMPLETE) run->phase=RHO_RUN_COMPACT_COMMIT;
        return true;
    }
    case RHO_RUN_COMPACT_COMMIT:
        if (!rho_machine_commit_compaction(machine,run->transfer_root)) return rho_run_fail(run);
        run->transfer_root=NULL;run->phase=RHO_RUN_SELECT;
        return true;
    case RHO_RUN_EXPORT:
        if (run->atomic_selection) {
            run->result.residual=rho_machine_export_current(machine);
            if (!run->result.residual) return rho_run_fail(run);
            run->status=RHOCALC_RUN_DONE;
        } else if (!machine->current_canonical_order) {
            run->normalization.arena=machine->arena;
            if (!rho_normalize_cursor_push(&run->normalization,machine->current,false))
                return rho_run_fail(run);
            run->phase=RHO_RUN_EXPORT_NORMALIZE;
        } else {
            if (!rho_run_copy_begin(run,machine->result_arena)) return rho_run_fail(run);
            run->phase=RHO_RUN_EXPORT_COPY;
        }
        return true;
    case RHO_RUN_EXPORT_COPY: {
        AtomDeepCopyStep status=rho_run_copy_advance(run,&run->account.export_copy_steps);
        if (status==ATOM_DEEP_COPY_REFUSED) return rho_run_fail(run);
        if (status!=ATOM_DEEP_COPY_COMPLETE) return true;
        run->result.residual=run->transfer_root;run->transfer_root=NULL;
        run->status=RHOCALC_RUN_DONE;
        return true;
    }
    case RHO_RUN_EXPORT_NORMALIZE:
        if (!rho_run_charge(&run->account.normalization_steps,1u) ||
            !rho_normalize_cursor_advance(&run->normalization,&run->account)) return rho_run_fail(run);
        if (!run->normalization.done) return true;
        machine->current=run->normalization.returned;
        machine->current_canonical_order=true;
        rho_normalize_cursor_free(&run->normalization);
        run->phase=RHO_RUN_EXPORT;
        return true;
    }
    return rho_run_fail(run);
}

RhocalcRunStatus rhocalc_run_poll(RhocalcRun *run, uint64_t allowance, uint64_t *used) {
    uint64_t spent=0u;
    if (used) *used=0u;
    if (!run || run->retiring) return RHOCALC_RUN_FAILED;
    if (allowance && run->status==RHOCALC_RUN_PENDING) rho_validation_clear();
    while (spent<allowance && run->status==RHOCALC_RUN_PENDING) {
        if (run->account.driver_steps==UINT64_MAX) {
            rho_validation_set("rho driver step account exhausted");
            rho_run_fail(run);
            break;
        }
        run->account.driver_steps++;
        spent++;
        if (!rho_run_advance(run)) break;
    }
    if (used) *used=spent;
    return run->status;
}

bool rhocalc_run_result(const RhocalcRun *run, RhoReductionResult *out) {
    if (!run || run->retiring || !out || run->status!=RHOCALC_RUN_DONE) return false;
    *out=run->result;
    return true;
}

RhocalcRunAccount rhocalc_run_account(const RhocalcRun *run) {
    if (!run) return (RhocalcRunAccount){0};
    RhocalcRunAccount account=run->account;
    if (run->cursor_live) rho_canonical_cursor_account(&run->cursor,&account);
    account.reductions_taken=run->result.reductions_taken;
    return account;
}

bool rhocalc_run_last_comm(const RhocalcRun *run, RhocalcCommAddress *out) {
    if (!run || !out || !run->has_last_comm) return false;
    *out=run->last_comm;
    return true;
}

RhocalcPayloadFailure rhocalc_run_payload_failure(const RhocalcRun *run) {
    return run ? atomic_load_explicit(&run->payload_failure,memory_order_relaxed)
        : RHOCALC_PAYLOAD_FAILURE_NONE;
}

const char *rhocalc_run_error(const RhocalcRun *run) {
    return run && run->error[0] ? run->error : NULL;
}

CettaOwnedReleaseStep rhocalc_run_release_poll(RhocalcRun **owner,
    uint64_t allowance, bool allow_atomic, uint64_t *used) {
    uint64_t spent = 0u;
    if (used) *used = 0u;
    if (!owner || !*owner) return CETTA_OWNED_RELEASE_COMPLETE;
    RhocalcRun *run = *owner;
    if (!allowance) return CETTA_OWNED_RELEASE_PENDING;
    if (!run->retiring) { run->retiring = true; spent++; }
    while (spent < allowance) {
        if (run->normalization.frames.length) {
            rho_normalize_cursor_release_one(&run->normalization);
        } else if (run->normalization.frames.slots.blocks) {
            cetta_record_stack_release_storage_one(&run->normalization.frames);
        } else if (run->normalization.memo_cursor.grown.blocks) {
            cetta_segmented_array_release_one(&run->normalization.memo_cursor.grown);
        } else if (run->normalization.memo.slots.blocks) {
            cetta_node_memo_release_one(&run->normalization.memo);
        } else if (!run->normalization_retired) {
            rho_normalize_cursor_free(&run->normalization);
            run->normalization_retired = true;
        } else if (run->cursor_live && rho_canonical_storage_release_one(&run->cursor)) {
            /* One row disposition or backing block; opaque jobs and cache
             * finalizers remain retained for their separate admission. */
        } else {
            /* Copy metadata, nested payloads, canonical caches and arena
             * finalizers retain their existing indivisible providers.
             * A responsive caller must retain this owner until that work
             * is separately admitted; no pending prefix is discarded. */
            if (!allow_atomic) {
                if (used) *used = spent;
                return CETTA_OWNED_RELEASE_ATOMIC;
            }
            atom_deep_copy_session_free(run->transfer);
            rho_run_retire_cursor(run);
            rho_check_cursor_free(&run->check);
            rho_machine_free(&run->machine);
            free(run);
            *owner = NULL;
            spent++;
            if (used) *used = spent;
            return CETTA_OWNED_RELEASE_COMPLETE;
        }
        spent++;
    }
    if (used) *used = spent;
    return CETTA_OWNED_RELEASE_PENDING;
}

void rhocalc_run_close(RhocalcRun *run) {
    while (rhocalc_run_release_poll(&run, UINT64_MAX, true, NULL) !=
            CETTA_OWNED_RELEASE_COMPLETE) {}
}

#include "rhocalc_frontier.inc"

typedef struct {
    Atom *node;
    uint32_t next;
} RhoValueFrame;

struct RhocalcValueObservation {
    Arena *arena;
    Atom *root, *result;
    Atom **values;
    RhoValueFrame *stack;
    RhoValueFrame inline_stack[16];
    size_t depth, capacity, count, filled;
    RhocalcRunStatus status;
    enum { RHO_VALUES_COUNT, RHO_VALUES_ALLOCATE,
           RHO_VALUES_FILL, RHO_VALUES_FINISH } phase;
};

static bool rho_values_push(RhocalcValueObservation *o, Atom *node) {
    /* Preserve the synchronous observer's depth boundary. */
    if (!node || o->depth > 4096u) return false;
    if (o->depth == o->capacity) {
        size_t next = o->capacity ? o->capacity * 2u : 16u;
        RhoValueFrame *grown = realloc(o->stack == o->inline_stack ? NULL : o->stack,
            next * sizeof(*grown));
        if (!grown) return false;
        if (o->stack == o->inline_stack)
            memcpy(grown, o->stack, o->depth * sizeof(*grown));
        o->stack = grown; o->capacity = next;
    }
    o->stack[o->depth++] = (RhoValueFrame){.node = node};
    return true;
}

static bool rho_values_init(RhocalcValueObservation *o, Arena *arena, Atom *residual) {
    *o = (RhocalcValueObservation){.arena = arena, .root = residual,
        .stack = o->inline_stack, .capacity = sizeof(o->inline_stack) / sizeof(*o->inline_stack),
        .status = RHOCALC_RUN_PENDING};
    return arena && residual && rho_values_push(o, residual);
}

RhocalcValueObservation *rhocalc_values_open(Arena *arena, Atom *residual) {
    if (!arena || !residual) return NULL;
    RhocalcValueObservation *o = malloc(sizeof(*o));
    if (!o) return NULL;
    if (!rho_values_init(o, arena, residual)) {rhocalc_values_close(o); return NULL;}
    return o;
}

static bool rho_values_advance(RhocalcValueObservation *o) {
    if (o->phase == RHO_VALUES_ALLOCATE) {
        if (o->count > UINT32_MAX || o->count > SIZE_MAX / sizeof(*o->values))
            return false;
        if (o->count) {
            o->values = arena_alloc(o->arena, o->count * sizeof(*o->values));
            if (!o->values) return false;
        }
        o->phase = RHO_VALUES_FILL;
        return rho_values_push(o, o->root);
    }
    if (o->phase == RHO_VALUES_FINISH) {
        if (o->filled != o->count) return false;
        o->result = atom_expr(o->arena, o->values, (CettaExprLen)o->count);
        if (!o->result) return false;
        o->status = RHOCALC_RUN_DONE;
        return true;
    }
    if (!o->depth) {
        o->phase = o->phase == RHO_VALUES_COUNT
            ? RHO_VALUES_ALLOCATE : RHO_VALUES_FINISH;
        return true;
    }
    RhoValueFrame *frame = &o->stack[o->depth - 1u];
    RhoView view = rho_view(frame->node);
    if (view.kind == RHO_VAL) {
        if (o->phase == RHO_VALUES_COUNT) {
            if (o->count == UINT32_MAX) return false;
            o->count++;
        } else {
            if (o->filled >= o->count) return false;
            o->values[o->filled++] = view.args[0];
        }
        o->depth--;
    } else if (view.kind == RHO_PAR && frame->next < view.nargs) {
        Atom *child = view.args[frame->next++];
        return rho_values_push(o, child);
    } else o->depth--;
    return true;
}

RhocalcRunStatus rhocalc_values_poll(RhocalcValueObservation *o,
    uint64_t allowance, uint64_t *used) {
    if (used) *used = 0u;
    if (!o) return RHOCALC_RUN_FAILED;
    uint64_t spent = 0u;
    while (spent < allowance && o->status == RHOCALC_RUN_PENDING) {
        spent++;
        if (!rho_values_advance(o)) o->status = RHOCALC_RUN_FAILED;
    }
    if (used) *used = spent;
    return o->status;
}

Atom *rhocalc_values_result(const RhocalcValueObservation *o) {
    return o && o->status == RHOCALC_RUN_DONE ? o->result : NULL;
}

void rhocalc_values_close(RhocalcValueObservation *o) {
    if (o) {
        if (o->stack != o->inline_stack) free(o->stack);
        free(o);
    }
}
