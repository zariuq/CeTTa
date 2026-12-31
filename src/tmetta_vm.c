#include "tmetta_internal.h"
#include "relay.h"
#include "relay_type.h"
#include "grounded.h"
#include "fallible_alloc.h"
#include "transform_core.h"
#include "transform_tcalc.h"
#include "native/tcalc/tcalc_cetta_module.h"
#include "native/tcalc/tcalc_cli.h"
#include "call_outcome.h"
#include "foreign_provider.h"
#include "delay_service.h"
#include "library_work.h"
#include "shared_transition.h"
#include "native/mam/cetta_mam_read_memo.h"
#include "space_match_reader.h"
#include "space_type_evidence.h"
#include "ordered_space.h"
#include "term_canon.h"
#include "petta_semantics.h"
#include <stdlib.h>

typedef struct TmContinuation TmContinuation;
typedef struct TmCollector TmCollector;
typedef struct TmBranch TmBranch;
typedef struct TmTransaction TmTransaction;
typedef struct TmCallInput TmCallInput;

typedef struct {
    VarId *names;
    size_t len, capacity;
    CettaVarIndex index;
} TmCaptureSet;

static void capture_set_free(TmCaptureSet *set) {
    free(set->names);
    cetta_var_index_free(&set->index);
    *set = (TmCaptureSet){0};
}

typedef struct {
    VarId name;
    BindingValue value;
} TmCaptureObservation;

typedef struct TmReadKey {
    /* A null pattern retains only the outer constructor. No body or
     * local binder identity is needed to rule out a different head. */
    Atom *pattern;
    SymbolId head;
    CettaExprLen length;
    struct TmReadKey *next;
} TmReadKey;

typedef struct TmRead {
    TmCollector *collector;
    Atom *owner;
    SpaceReadToken version;
    /* A retained root can justify a disjoint data append. A null
     * key list pins the complete source, including a language switch. */
    TmReadKey *keys;
    /* The atoms of its own that the source had, and the state of the modules
     * it links. A scan reads the modules' atoms after its own. */
    CettaCount own;
    uint64_t modules;
    const TmCaptureObservation *captures;
    size_t capture_count;
    struct TmRead *next;
} TmRead;

typedef enum { K_BIND, K_HEAD, K_ARGUMENT, K_REFLECT, K_SERIALIZE, K_COUNT, K_EMPTY,
    K_IF, K_MATCH, K_FIRE, K_ROUTE, K_CASE_YIELD, K_SELECT, K_SEQUENCE, K_ITERATE, K_CHECK,
    K_LINEARIZE, K_FOLD, K_MEMO, K_FORCE, K_DISPATCH, K_CLOSE, K_IN, K_RESTORE, K_FIRST } TmContinuationKind;

/* A prefix can have several successors when the body has alternatives. */
typedef struct TmPrefix {
    Atom *element;
    CettaExprLen length;
    struct TmPrefix *previous;
} TmPrefix;

typedef struct {
    Atom *sequence;
    CettaExprIndex next;
    TmPrefix *prefix;
} TmIteration;

typedef struct {
    Atom *call, *sources, *target;
    bool into;
} TmTransform;

/* The still applicable instances of the written arrows. Each call opens
 * its own type variables. Alternatives retain their own surviving set. */
typedef struct TmArrow {
    const TmDeclaration *declaration;
    Atom *type;
    struct TmArrow *next;
} TmArrow;

struct TmContinuation {
    TmContinuationKind kind;
    TmCode *code;
    TmScope *scope;
    uint32_t position;
    union {
        Atom **arguments;
        Atom *call;
        Space *saved_space;
        TmIteration *iteration;
        TmContinuation *outer_choice;
        struct TmCaseScratch *case_scratch;
        TmTransform *transform;
    };
    Atom *expected;
    TmArrow *arrows;
    const TmStrategy *strategy;
    const AbtSignatureEntry *binding;
    uint32_t next_argument;
    CettaIndex *order;
    union {
        uint64_t evaluator;
        uint64_t since; /* K_FIRST: the newest branch or collection before it */
    };
    TmCollector *collector;
    TmContinuation *next;
};

/* A call with only pending heads retains one caller. Its candidates hold
 * separate solver images, while an input to the call refines all of them. */
typedef struct TmCallCensus {
    TmBranch *caller;
    size_t pending;
    bool yielded;
    TmCallInput *offered;
} TmCallCensus;

/* Fewer new frames than this are not worth the search of a collection. */
enum { TM_FRAME_ALLOWANCE = 256 };

/* A check on an already evaluated operand or result. The enclosing
 * continuation owns the value and the program pins own the declaration. */
typedef struct {
    const SpaceRuleGuard *rules;
    const SpaceRuleGuard *fixed;
    SpaceHeadSetStamp *postings;
    SpaceHeadSetStamp declarations;
    const TmProgram *source;
    const TmDeclaration *caller;
    Atom *question;
    struct TmReview *review;
    bool direct_miss;
    bool prior_unresolved;
} TmAwaitType;

/* Each return belongs to one path through a call. Siblings may
 * return different values through the same continuation. */
typedef struct TmDelivery {
    const SpaceRuleUse *use;
    TmContinuation *caller;
    Atom *answer;
    const struct TmDelivery *previous;
} TmDelivery;

typedef struct {
    const TmProgram *program;
    RelayJudgment first;
    RelayDataCursor fields;
    SpaceTheoryReads reads;
} TmDataCheck;

typedef struct {
    SpaceRuleHistory rules;
    const TmDelivery *pending, *delivered;
    struct TmMissScan *misses;
    struct TmNameRead *names;
    RelayCheckCursor *check;
    TmDataCheck *data;
} TmLiveReads;

static void finish_check(TmLiveReads *seen) {
    seen->misses = NULL;
    seen->check = NULL;
    seen->data = NULL;
}

typedef struct {
    TcalcStep *scan;
    Atom *call;              /* already evaluated operands */
    SpaceReadToken version;  /* empty for a direct transform:step */
} RelayStep;

static void relay_step_drop(RelayStep **slot) {
    if (!*slot) return;
    tcalc_step_close((*slot)->scan);
    free(*slot);
    *slot = NULL;
}

struct TmBranch {
    RelayStep *step;
    TmCode *code;
    CettaOwnedExecution *provider;
    /* A selected continuation can own a still unentered suffix. Only its
     * first occurrence is ready for dispatch in the physical queue. */
    struct TmReadSuffix *suffix;
    struct RelayPull *pull;  /* a take entered, but not yet delivered */
    Space *world;
    Atom *value;
    Bindings bindings;
    TmScope *scope;
    TmContinuation *continuation;
    TmContinuation *choice;  /* innermost first-answer delimiter, also inside collectors */
    TmCollector *collector;
    bool retry_constraints;
    bool contract_error;
    bool direct_miss; /* neutral call feeding the very next check */
    Atom *residual;
    TmAwaitType *await_type;
    CettaDelayService *delay;
    TmCallCensus *census;
    TmCallCensus *producer;
    /* The number of frames from which a collection pays for itself. */
    uint64_t allowance;
    TmBranch *next;
    TmBranch *allocated_next, *allocated_prev;
    uint64_t serial;
    TmLiveReads seen[]; /* one per live branch, none for a pinned reader */
};

typedef struct TmReadSuffix {
    SpaceMatchStream stream;
    Atom *body;
} TmReadSuffix;

static void release_read_suffix(TmReadSuffix *suffix) {
    if (!suffix) return;
    space_match_stream_release(&suffix->stream);
    free(suffix);
}

typedef struct {
    TmCaptureSet names;
    bool unrestricted;
} TmRowSupport;

struct TmCollector {
    AnswerBank *answers;
    TmRowSupport support;
    size_t live;
    TmBranch *caller;
    TmCollector *parent;
    TmScope *scope_boundary;
    SpaceTheoryToken program;
    TmRead *reads;
    /* The names that nobody outside of this collection can ask for, though
     * its reader has them (TmCode.own_names). */
    VarId *own;
    uint32_t own_count;
    bool closing;
    uint64_t serial;
    TmCollector *next;
};

typedef struct TmProgramPin {
    TmProgram *program;
    struct TmProgramPin *next;
} TmProgramPin;

typedef struct {
    Arena arena;
    TmScope scope;
} TmTail;

typedef struct TmNameRead {
    SymbolId key;
    uintptr_t identity;
    struct TmNameRead *next;
} TmNameRead;

/* A closed query never exports local assignments, but even a scalar
 * result must still be inspected for residual constraints. Read-only
 * execution alone says nothing about either of these observations. */
typedef enum {
    TM_WITH_BINDINGS,
    TM_CLOSED_ANSWERS,
    TM_VALUES_ONLY
} TmAnswerUse;

/* Positive syntax facts are private to a running evaluation. A slot
 * owns neither the atom nor the program; all programs stay pinned until
 * machine_dispose. A collision simply forgets the previous facts, and
 * many of them make the table grow. */
enum { TM_FACT_SLOTS = 128, TM_FACT_SLOTS_MAX = 1 << 16 };
typedef struct {
    uintptr_t address;
    const TmProgram *program;
    uint64_t epoch;
    uint32_t arena;
    bool parsed, scoped, normal, plain;
} TmSyntaxFacts;

typedef struct TmMachine {
    TmSyntaxFacts *facts;
    size_t fact_slots, facts_lost;
    CettaLibraryContext *context;
    Space *home;
    Space *space;
    Registry *registry;
    TmProgram *program;
    TmProgramPin *program_pins;
    /* A declined execution must not retry the same expensive suffix
     * recursively. The pinned program outlives this invocation. */
    const TmProgram *native_declined;
    TmText query;
    Arena arena;
    TmCollector root;
    AnswerBank output;
    BindingsBuilder scalar_trail;
    TmScope empty_scope;
    TmScope *input_scope;
    CettaVarMap entered_names;
    bool entered_indexed;
    Atom *exports;
    SpaceReadToken checkpoint;
    TmScope *scopes;
    TmCollector *collectors;
    TmBranch *pending;
    TmBranch *pending_tail;
    bool fifo;
    /* What a choice began no longer lies above all that was there before. */
    bool mixed;
    TmTail *tail;
    ArenaMark entry;
    TmCode *entry_code;
    uint64_t case_writes;
    TmCode *ready_call;
    TmBranch *suspended;
    TmBranch *active;
    TmContinuation *committed_choice;
    /* The newest first, numbered like the collections as they come. */
    TmBranch *branches;
    uint64_t serial;
    /* Words and whether a part of Relay takes them for its own, see relay_own_word. */
    uint64_t words[64];
    CettaFrameIdentityScope frames;
    CettaEvalEpisode episode;
    /* Dynamic extent of a borrowed page, never stored in a continuation. */
    struct RelayWatch *watches;
    bool tree_visit;
    bool pin_pull;         /* finish one explicitly budgeted outer dispatch */
    bool rationed;         /* this visit, or one around it, counts dispatches */
    bool partial_demand;   /* the current visit can stop at an answer or a work limit */
    CettaMamScalarRead charged_read;
    bool eager;
    bool read_only;
    bool live;
    bool line;          /* its input is an import line */
    bool retain_reads;
    bool direct_demand;
    TmNameRead *names_read;
    TmAnswerUse answer_use;
    /* Something outside this evaluation holds one of its variables. */
    bool escaped_locals;
    bool contract_error;
    TmTransaction *transaction;
    Atom *error;
} TmMachine;

static const char tm_frontier_kind[] = "tmetta-frontier";

static CettaCallOutcome evaluate(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel,
    const Bindings *seed, TmMachine *parent, TmAnswerUse use,
    AnswerBank *answers, CettaEvalEpisode *episode, TmProgram *prepared);
static Space *transaction_space(TmTransaction *transaction, Space *source);
static Space *transaction_local(TmTransaction *transaction, Atom *ref);
static Atom *contextual_normalize(TmMachine *machine, Bindings *bindings, Atom *source, int *status);

static struct CettaTmettaRuntime *tm_world(const TmMachine *machine) {
    return machine->context->tmetta_runtime;
}

static void *work(TmMachine *machine, size_t bytes) {
    void *value = arena_alloc(&machine->arena, bytes);
    if (value) memset(value, 0, bytes);
    return value;
}

static bool pin_program(TmMachine *machine, TmProgram *program) {
    if (!program) return false;
    for (TmProgramPin *pin = machine->program_pins; pin; pin = pin->next) {
        if (pin->program == program) {
            machine->program = program;
            machine->error = program->error;
            return true;
        }
    }
    TmProgramPin *pin = work(machine, sizeof *pin);
    if (!pin) return false;
    tm_program_retain(program);
    pin->program = program;
    pin->next = machine->program_pins;
    machine->program_pins = pin;
    machine->program = program;
    machine->error = program->error;
    return true;
}

static bool refresh_program(TmMachine *machine) {
    /* An import line names a space, a module or a file, and words. It calls
     * nothing of the program, which it is about to change. */
    if (machine->line)
        return machine->program || pin_program(machine, tm_bare_program(machine->context));
    SpaceTheoryToken token = space_theory_token(machine->space);
    if (tm_program_matches(machine->program, machine->query.relay, token)) return true;
    /* Crossing a language boundary can return to an earlier still-live
     * theory. Retain the plan, not an answer to a call made there. */
    if (machine->query.relay) {
        for (TmProgramPin *pin = machine->program_pins; pin; pin = pin->next) {
            if (!tm_program_matches(pin->program, true, token)) continue;
            machine->program = pin->program;
            machine->error = pin->program->error;
            return true;
        }
    }
    return pin_program(machine, tm_program(machine->context, machine->space));
}

static void raise_error(TmMachine *machine, Atom *source, const char *reason) {
    if (machine->error) return;
    Arena *a = &machine->arena;
    if (!source) source = atom_unit(a);
    Atom *message = atom_symbol(a, reason);
    if (source && message) machine->error = atom_error(a, source, message);
    if (!machine->error) machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
}

static TmScope *scope_view(TmMachine *machine, TmScope *parent,
    BindingsFrameSchema *schema, const VarId *keys, Atom **slots) {
    TmScope *scope = work(machine, sizeof *scope);
    if (!scope) return NULL;
    bindings_frame_schema_retain(schema);
    scope->schema = schema;
    scope->keys = keys;
    scope->slots = slots;
    scope->parent = parent;
    scope->allocated_next = machine->scopes;
    machine->scopes = scope;
    return scope;
}

/* A frame that no source names: its variables are told apart by position. */
static Atom *slot_variable(Arena *arena, uint32_t slot, VarId id) {
    char name[16];
    snprintf(name, sizeof name, "slot%u", slot);
    return atom_var_with_id(arena, name, id);
}

static TmScope *fresh_scope(TmMachine *machine, TmScope *parent,
    BindingsFrameSchema *schema, const VarId *keys) {
    uint32_t count = bindings_frame_schema_len(schema);
    if (!count) return parent ? parent : &machine->empty_scope;
    Atom **slots = work(machine, (size_t)count * sizeof *slots);
    TmScope *scope = slots ? scope_view(machine, parent, schema, keys, slots) : NULL;
    CettaFrameIdentity epoch;
    if (!scope || !cetta_frame_identity_scope_try(&machine->frames, &epoch)) return NULL;
    scope->identity = epoch;
    scope->collector = machine->active ? machine->active->collector : &machine->root;
    const VarId *ids = bindings_frame_schema_source_ids(schema);
    for (uint32_t i = 0; i < count; ++i) {
        /* Variables of one frame differ in print only by their names. */
        SymbolId name = bindings_frame_schema_spelling(schema, i);
        VarId id = var_epoch_id(ids[i], epoch);
        slots[i] = name == SYMBOL_ID_NONE ? slot_variable(&machine->arena, i, id) :
            atom_var_with_spelling(&machine->arena, name, id);
        if (!slots[i]) return NULL;
    }
    return scope;
}

static TmScope *open_scope_named(TmMachine *machine, TmScope *parent,
    BindingsFrameSchema *schema, Bindings *bindings, const VarId *keys) {
    TmScope *scope = fresh_scope(machine, parent, schema, keys);
    if (scope && bindings_frame_schema_len(schema) &&
        !bindings_register_complete_frame_schema(bindings, schema, scope->identity))
        return NULL;
    return scope;
}

static TmScope *open_scope(TmMachine *machine, TmScope *parent,
    BindingsFrameSchema *schema, Bindings *bindings) {
    return open_scope_named(machine, parent, schema, bindings, NULL);
}

/* The scope of text entered at run time. The text can also name variables
 * of other frames, which stay in use as long as it can run. */
static TmScope *enter_scope(TmMachine *machine, Bindings *bindings, Atom *text) {
    BindingsFrameSchema *schema = text ? tm_schema(text) : NULL;
    TmScope *scope = schema ? open_scope(machine, NULL, schema, bindings) : NULL;
    if (scope && atom_has_vars(text)) {
        if (scope == &machine->empty_scope) scope = scope_view(machine, NULL, schema, NULL, NULL);
        if (scope) scope->entered = text;
    }
    bindings_frame_schema_release(schema);
    return scope;
}

static Atom **scope_slot(const TmScope *scope, VarId name) {
    uint32_t slot;
    if (!scope->keys)
        return bindings_frame_schema_find_slot(scope->schema, name, &slot) ?
            &scope->slots[slot] : NULL;
    uint32_t lo = 0, hi = bindings_frame_schema_len(scope->schema);
    while (lo < hi) {
        slot = lo + (hi - lo) / 2;
        int cmp = var_id_cmp(scope->keys[slot], name);
        if (!cmp) return &scope->slots[slot];
        if (cmp < 0) lo = slot + 1;
        else hi = slot;
    }
    return NULL;
}

static Atom *scope_lookup(const TmScope *scope, VarId name) {
    Atom **slot = scope_slot(scope, name);
    return slot ? *slot : NULL;
}

static Atom *scope_variable(Arena *arena, Atom *variable, void *context) {
    (void)arena;
    for (TmScope *scope = context; scope; scope = scope->parent) {
        Atom *mapped = scope_lookup(scope, variable->var_id);
        if (mapped) return mapped;
    }
    return variable;
}

static Atom *syntax(TmMachine *machine, TmScope *scope, Atom *source) {
    return cetta_atom_rewrite_vars(&machine->arena, source, scope_variable, scope, true);
}

static bool named_binder(const Atom *node, void *context) {
    return abt_named_entry(context, (Atom *)node) != NULL;
}

static Atom *wait_variable(Arena *, Atom *, void *);

/* Avoid capture before the ordinary graph substitution can erase the
 * distinction between a name in a value and a use of the local binder. */
static Atom *apply_bindings(TmMachine *machine, Bindings *bindings, Atom *source) {
    AbtSignature *named = &machine->program->mixed;
    if (named->in_term_binders && source->kind == ATOM_EXPR && atom_has_vars(source)) {
        bool complete = false;
        bool nested = atom_graph_any_checked(source, named_binder, NULL, named, SIZE_MAX, &complete);
        if (!complete) return NULL;
        if (nested) {
            CettaVarMap vars;
            cetta_var_map_init(&vars);
            Arena *arena = &machine->arena;
            bool ok = cetta_atom_rewrite_vars(arena, source, wait_variable, &vars, true) != NULL;
            Atom **images = vars.len ? work(machine, vars.len * sizeof *images) : NULL;
            size_t count = 0;
            if (vars.len && !images) ok = false;
            for (uint32_t i = 0; ok && i < vars.len; ++i) {
                BindingValue binding = bindings_lookup_value_id(bindings, vars.items[i].source_id);
                if (!binding.skeleton) continue;
                Atom *image = bindings_apply_value(bindings, arena, binding);
                if (!image) ok = false;
                else images[count++] = image;
            }
            cetta_var_map_free(&vars);
            source = ok ? abt_avoid_capture(named, arena, source, images, count) : NULL;
            if (!source) return NULL;
        }
    }
    return bindings_apply_graph(bindings, &machine->arena, source);
}

static bool remember_name(TmMachine *m, TmNameRead **seen, SymbolId key, uintptr_t identity) {
    for (TmNameRead *r = *seen; r; r = r->next)
        if (r->key == key && r->identity == identity) return true;
    /* A live branch can shed its temporary frames in a tail call. */
    TmNameRead *read = arena_alloc(m->live ? &m->query.arena : &m->arena, sizeof *read);
    if (!read) return false;
    *read = (TmNameRead){key, identity, *seen};
    *seen = read;
    return true;
}

static bool names_current(const TmMachine *m, const TmNameRead *names) {
    for (const TmNameRead *r = names; r; r = r->next)
        if ((uintptr_t)registry_lookup_id(m->registry, r->key) != r->identity) return false;
    return true;
}

static Atom *value(TmMachine *machine, TmBranch *branch, Atom *source) {
    Atom *opened;
    if (source->kind == ATOM_VAR)
        opened = scope_variable(&machine->arena, source, branch->scope);
    else if (tm_scalar_leaf(source))
        opened = source;
    else
        opened = syntax(machine, branch->scope, source);
    if (!opened) return NULL;
    /* A lexical slot already holds a value. Even a symbol spelling an
     * active registry name must stay a symbol when it was quoted. */
    Atom *bound = machine->query.relay && source->kind == ATOM_VAR ? NULL :
        machine->query.relay && tm_named(opened, "&self") ?
        atom_space(&machine->arena, machine->space) : registry_lookup_ref(machine->registry, opened);
    if ((machine->retain_reads || machine->live) && source->kind == ATOM_SYMBOL &&
        !tm_named(opened, "&self")) {
        TmNameRead **names = machine->live ? &branch->seen->names : &machine->names_read;
        if (!remember_name(machine, names, atom_symbol_current_id(opened), (uintptr_t)bound)) return NULL;
    }
    if (bound) {
        opened = atom_deep_copy_single(&machine->arena, bound);
        if (!opened) return NULL;
    }
    int status = 1;
    Atom *result = contextual_normalize(machine, &branch->bindings, opened, &status);
    if (!result && status == 0) raise_error(machine, source, "ContextualArityRefused");
    return result;
}

typedef struct { TmCode *plan; Atom *result; TmScope *scope; } TmQuoteEntry;

static bool relay_overridden(const TmProgram *program, const TmCode *code, const Atom *head) {
    uint32_t found;
    return program->overrides.length && !code->home && code->head && head &&
        head->kind == ATOM_SYMBOL && cetta_u64_index_find(&program->overrides,
            tm_call_key(atom_symbol_current_id(head), code->arity), &found);
}

typedef struct {
    TmQuoteEntry *entries;
    size_t len, cap;
    size_t *index; /* position + 1, allocated once len >= 24 */
    size_t index_cap;
    bool separate_binders;
} TmQuoteMemo;

static void quote_memo_free(TmQuoteMemo *memo) {
    free(memo->entries);
    free(memo->index);
    memo->entries = NULL;
    memo->index = NULL;
    memo->len = memo->cap = memo->index_cap = 0;
}

static size_t quote_memo_hash(const TmCode *plan, const TmScope *scope) {
    uintptr_t h = ((uintptr_t)plan >> 3) ^ (((uintptr_t)scope >> 3) * (uintptr_t)0x9e3779b1u);
    h ^= h >> 17;
    h *= (uintptr_t)0xed5ad4bbu;
    h ^= h >> 11;
    return (size_t)h;
}

static bool quote_memo_index_grow(TmQuoteMemo *memo) {
    size_t nc = memo->index_cap ? memo->index_cap * 2 : 64;
    while (memo->len >= nc - nc / 4) {
        if (nc > SIZE_MAX / 2) return false;
        nc *= 2;
    }
    if (nc > SIZE_MAX / sizeof *memo->index) return false;
    size_t *slots = calloc(nc, sizeof *slots);
    if (!slots) return false;
    for (size_t i = 0; i < memo->len; ++i) {
        size_t pos = quote_memo_hash(memo->entries[i].plan, memo->entries[i].scope) & (nc - 1);
        while (slots[pos]) pos = (pos + 1) & (nc - 1);
        slots[pos] = i + 1;
    }
    free(memo->index);
    memo->index = slots;
    memo->index_cap = nc;
    return true;
}

static bool quote_memo_find(const TmQuoteMemo *memo, const TmCode *plan,
                            const TmScope *scope, Atom **out) {
    if (!memo->index) {
        for (size_t i = 0; i < memo->len; ++i)
            if (memo->entries[i].plan == plan && memo->entries[i].scope == scope) {
                *out = memo->entries[i].result;
                return true;
            }
        return false;
    }
    size_t mask = memo->index_cap - 1;
    size_t pos = quote_memo_hash(plan, scope) & mask;
    while (memo->index[pos]) {
        size_t idx = memo->index[pos] - 1;
        if (memo->entries[idx].plan == plan && memo->entries[idx].scope == scope) {
            *out = memo->entries[idx].result;
            return true;
        }
        pos = (pos + 1) & mask;
    }
    return false;
}

static bool quote_memo_reserve(TmQuoteMemo *memo, TmCode *plan, TmScope *scope, size_t *pos_out) {
    enum { QUOTE_LINEAR_NODES = 24 };
    if (memo->len == memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2 : 16;
        if (cap <= memo->cap || cap > SIZE_MAX / sizeof *memo->entries) return false;
        TmQuoteEntry *entries = realloc(memo->entries, cap * sizeof *entries);
        if (!entries) return false;
        memo->entries = entries;
        memo->cap = cap;
    }
    size_t position = memo->len++;
    memo->entries[position] = (TmQuoteEntry){.plan = plan, .scope = scope};
    if (memo->len >= QUOTE_LINEAR_NODES) {
        if (!memo->index || memo->len >= memo->index_cap - memo->index_cap / 4) {
            if (!quote_memo_index_grow(memo)) return false;
        } else {
            size_t mask = memo->index_cap - 1;
            size_t pos = quote_memo_hash(plan, scope) & mask;
            while (memo->index[pos]) pos = (pos + 1) & mask;
            memo->index[pos] = position + 1;
        }
    }
    *pos_out = position;
    return true;
}

/* An ordinary quotation retains the source's local slots. A detached
 * context contains several fragments in the same row; binders of the
 * same spelling in different fragments must not become one unknown. */
static TmScope *quote_scope(TmMachine *m, TmScope *outer, TmCode *code, TmQuoteMemo *memo) {
    if (memo->separate_binders)
        return fresh_scope(m, outer, code->schema, code->bound_names);
    return scope_view(m, outer, code->schema, code->bound_names, code->quote_slots);
}

typedef enum {
    QA_CLAUSE_ARMS,
    QA_CLAUSE_OTHER,
    QA_HEAD,
    QA_CHILDREN,
} TmQuoteStage;

typedef struct {
    TmCode *plan;
    TmScope *scope;
    TmScope *outer;
    TmScope *inner;
    TmScope *body_scope;
    size_t position;
    TmQuoteStage stage;
    uint32_t index;
    bool sequential;
    bool binds;
    bool changed;
    Atom **elems;
    Atom *pending_pattern;
} TmQuoteFrame;

/* Returns 0 on failure, 1 when *done_out is ready immediately,
 * 2 when a new compound frame was pushed onto *stack. */
static int quote_enter(TmMachine *machine, TmCode *plan, TmScope *scope,
                       TmQuoteMemo *memo, Atom **done_out,
                       TmQuoteFrame **stack, TmQuoteFrame *inline_stack,
                       size_t *sp, size_t *cap) {
    Atom *source = plan->source;
    if (!atom_has_vars(source)) { *done_out = source; return 1; }
    if (quote_memo_find(memo, plan, scope, done_out))
        return *done_out ? 1 : 0;
    size_t position;
    if (!quote_memo_reserve(memo, plan, scope, &position)) return 0;
    if (!plan->lexical) {
        Atom *opened = syntax(machine, scope, source);
        memo->entries[position].result = opened;
        *done_out = opened;
        return opened ? 1 : 0;
    }
    if (*sp == *cap) {
        size_t nc = (*cap) * 2;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) return 0;
        TmQuoteFrame *grown = *stack == inline_stack
            ? malloc(nc * sizeof *grown)
            : realloc(*stack, nc * sizeof *grown);
        if (!grown) return 0;
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = nc;
    }
    TmQuoteFrame fr = {
        .plan = plan,
        .scope = scope,
        .position = position,
    };
    if (plan->op == TM_CASE || plan->op == TM_LET_STAR) {
        /* Quoting preserves the authored grouping. Only let* carries a
         * pattern's scope into later clauses and into the final body. */
        fr.sequential = plan->op == TM_LET_STAR;
        fr.outer = scope;
        fr.elems = plan->clause_count ?
            work(machine, plan->clause_count * sizeof *fr.elems) : NULL;
        if (plan->clause_count && !fr.elems) return 0;
        fr.stage = QA_CLAUSE_ARMS;
    } else {
        fr.body_scope = scope;
        fr.binds = plan->binding && !relay_overridden(machine->program, plan, plan->head->source);
        if (fr.binds && bindings_frame_schema_len(plan->schema)) {
            fr.body_scope = quote_scope(machine, scope, plan, memo);
            if (!fr.body_scope) return 0;
        }
        fr.elems = work(machine, (plan->arity + 1) * sizeof *fr.elems);
        if (!fr.elems) return 0;
        fr.stage = QA_HEAD;
    }
    (*stack)[(*sp)++] = fr;
    return 2;
}

static Atom *quote_at(TmMachine *machine, TmCode *root_plan,
    TmScope *root_scope, TmQuoteMemo *memo) {
    TmQuoteFrame inline_stack[64];
    TmQuoteFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    Atom *child = NULL;
    bool has_child = false;
    int first = quote_enter(machine, root_plan, root_scope, memo, &child,
                            &stack, inline_stack, &sp, &cap);
    if (first == 0) return NULL;
    if (first == 1) return child;

    while (sp) {
        TmQuoteFrame *fr = &stack[sp - 1];
        TmCode *plan = fr->plan;
        if (fr->stage == QA_CLAUSE_ARMS) {
            if (has_child) {
                has_child = false;
                fr->elems[fr->index] = atom_expr2(&machine->arena, fr->pending_pattern, child);
                if (!fr->elems[fr->index]) goto fail;
                if (fr->sequential) fr->outer = fr->inner;
                ++fr->index;
            }
            bool pushed = false;
            while (fr->index < plan->clause_count) {
                uint32_t i = fr->index;
                TmCode *arm = plan->clauses[i];
                TmScope *inner = quote_scope(machine, fr->outer, arm, memo);
                if (!inner) goto fail;
                Atom *pattern = syntax(machine, inner, arm->children[0]->source);
                if (!pattern) goto fail;
                fr->inner = inner;
                fr->pending_pattern = pattern;
                int r = quote_enter(machine, arm->children[fr->sequential ? 1 : 2],
                                    fr->sequential ? fr->outer : inner, memo, &child,
                                    &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) { pushed = true; break; }
                fr = &stack[sp - 1];
                fr->elems[i] = atom_expr2(&machine->arena, pattern, child);
                if (!fr->elems[i]) goto fail;
                if (fr->sequential) fr->outer = inner;
                ++fr->index;
            }
            if (pushed) continue;
            fr->stage = QA_CLAUSE_OTHER;
            int r = quote_enter(machine, plan->children[fr->sequential ? 1 : 0], fr->outer,
                                memo, &child, &stack, inline_stack, &sp, &cap);
            if (r == 0) goto fail;
            if (r == 2) continue;
            has_child = true;
            fr = &stack[sp - 1];
        }
        if (fr->stage == QA_CLAUSE_OTHER) {
            has_child = false;
            Atom *group = atom_expr(&machine->arena, fr->elems, plan->clause_count);
            if (!group) goto fail;
            Atom *result = atom_expr3(&machine->arena, plan->head->source,
                                      fr->sequential ? group : child,
                                      fr->sequential ? child : group);
            if (!result) goto fail;
            memo->entries[fr->position].result = result;
            child = result;
            has_child = true;
            --sp;
            continue;
        }
        if (fr->stage == QA_HEAD) {
            if (!has_child) {
                int r = quote_enter(machine, plan->head, fr->scope, memo, &child,
                                    &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) continue;
                fr = &stack[sp - 1];
            }
            has_child = false;
            fr->elems[0] = child;
            fr->changed = child != plan->head->source;
            fr->index = 0;
            fr->stage = QA_CHILDREN;
        }
        if (fr->stage == QA_CHILDREN) {
            if (has_child) {
                has_child = false;
                uint32_t i = fr->index;
                fr->elems[i + 1] = child;
                fr->changed |= child != plan->children[i]->source;
                ++fr->index;
            }
            bool pushed = false;
            while (fr->index < plan->arity) {
                uint32_t i = fr->index;
                TmCode *field = plan->children[i];
                bool pattern = (fr->binds && i + 1 == plan->binding) ||
                    (plan->op == TM_FOLDL && i + 1 == 4);
                if (pattern) {
                    Atom *pat = syntax(machine, fr->body_scope, field->source);
                    if (!pat) goto fail;
                    fr->elems[i + 1] = pat;
                    fr->changed |= pat != field->source;
                    ++fr->index;
                    continue;
                }
                int r = quote_enter(machine, field,
                                    i + 1 == plan->arity ? fr->body_scope : fr->scope,
                                    memo, &child, &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) { pushed = true; break; }
                fr = &stack[sp - 1];
                fr->elems[i + 1] = child;
                fr->changed |= child != field->source;
                ++fr->index;
            }
            if (pushed) continue;
            Atom *result = fr->changed ?
                atom_expr(&machine->arena, fr->elems, plan->arity + 1) : plan->source;
            if (!result) goto fail;
            memo->entries[fr->position].result = result;
            child = result;
            has_child = true;
            --sp;
        }
    }
    if (stack != inline_stack) free(stack);
    return child;
fail:
    if (stack != inline_stack) free(stack);
    return NULL;
}

static Atom *quote_text(TmMachine *machine, TmBranch *branch, TmCode *plan, TmScope *scope) {
    TmQuoteMemo memo = {0};
    Atom *result = quote_at(machine, plan, scope, &memo);
    quote_memo_free(&memo);
    /* Resolve lexical sites before substituting. A named object binder
     * can enclose several lexical forms and must see every inserted name
     * before any of those forms materializes its operands. */
    return result && atom_has_vars(result) ?
        apply_bindings(machine, &branch->bindings, result) : result;
}

static TmBranch *allocate_branch(const TmMachine *machine) {
    return calloc(1, sizeof(TmBranch) + (machine->live ? sizeof(TmLiveReads) : 0));
}

static void link_branch(TmMachine *machine, TmBranch *branch) {
    branch->serial = ++machine->serial;
    branch->allocated_prev = NULL;
    branch->allocated_next = machine->branches;
    if (machine->branches) machine->branches->allocated_prev = branch;
    machine->branches = branch;
}

static void unlink_branch(TmMachine *machine, TmBranch *branch) {
    if (!branch->allocated_prev && machine->branches != branch) abort();
    if (branch->allocated_next) branch->allocated_next->allocated_prev = branch->allocated_prev;
    if (branch->allocated_prev) branch->allocated_prev->allocated_next = branch->allocated_next;
    else machine->branches = branch->allocated_next;
}

/* A reader may already own the complete child environment. Take it on
 * success instead of copying the parent's bindings a second time. */
static TmBranch *fork_branch(TmMachine *machine, TmBranch *source, Bindings *solution,
                             SpaceMatchStream *stream) {
    TmBranch *branch = allocate_branch(machine);
    if (!branch) return NULL;
    *branch = *source;
    if (machine->live) {
        *branch->seen = *source->seen;
        finish_check(branch->seen);
    }
    branch->step = NULL;
    branch->provider = NULL; /* an entered producer has only one owner */
    branch->suffix = NULL;
    bindings_init(&branch->bindings);
    if (stream) space_match_stream_take(stream, &branch->bindings);
    else if (solution) bindings_move(&branch->bindings, solution);
    else if (!bindings_clone(&branch->bindings, &source->bindings)) { free(branch); return NULL; }
    branch->delay = NULL;
    branch->next = NULL;
    link_branch(machine, branch);
    ++branch->collector->live;
    if (branch->producer) ++branch->producer->pending;
    return branch;
}

static TmBranch *clone_branch(TmMachine *machine, TmBranch *source) {
    return fork_branch(machine, source, NULL, NULL);
}

static void drop_branch(TmMachine *machine, TmBranch *branch) {
    unlink_branch(machine, branch);
    if (machine->active == branch) machine->active = NULL;
    if (branch->collector) --branch->collector->live;
    if (branch->producer) --branch->producer->pending;
    cetta_delay_service_free(branch->delay);
    release_read_suffix(branch->suffix);
    relay_step_drop(&branch->step);
    if (branch->provider) cetta_owned_execution_cancel(branch->provider);
    bindings_free(&branch->bindings);
    free(branch);
}

static void schedule(TmMachine *machine, TmBranch *branch) {
    const TmBranch *top = machine->pending;
    if (!top) {
        machine->pending_tail = branch;
        machine->mixed = false;
    } else if (top->choice && branch->serial <= top->choice->since) machine->mixed = true;
    branch->next = machine->pending;
    machine->pending = branch;
}

static TmContinuation *continuation(TmMachine *machine, TmBranch *branch,
    TmContinuationKind kind, TmCode *code) {
    TmContinuation *frame = work(machine, sizeof *frame);
    if (!frame) return NULL;
    frame->kind = kind;
    frame->code = code;
    frame->scope = branch->scope;
    frame->next = branch->continuation;
    return frame;
}

static bool start(TmMachine *machine, TmBranch *branch,
    TmContinuationKind kind, TmCode *code, TmCode *producer) {
    TmContinuation *frame = continuation(machine, branch, kind, code);
    if (!frame) return false;
    branch->continuation = frame;
    branch->code = producer;
    branch->value = NULL;
    return true;
}

/* The names somebody can still ask for. */
typedef struct {
    TmMachine *machine;
    Atom **atoms;
    size_t len, cap;
    const TmAnswers **bags;
    size_t bag_len, bag_cap;
    CettaU64Index known;
    Arena names;
    bool complete;
} TmReach;

static bool tm_captured(const struct CettaTmettaRuntime *world, VarId id);
static bool capture_contains(const TmCaptureSet *, VarId);
static bool capture_insert(TmCaptureSet *, VarId);

static void reach_open(TmReach *reach, TmMachine *machine) {
    *reach = (TmReach){.machine = machine, .complete = true};
    cetta_u64_index_init(&reach->known);
    arena_init(&reach->names);
}

static void reach_close(TmReach *reach) {
    free(reach->atoms);
    free(reach->bags);
    cetta_u64_index_free(&reach->known);
    arena_free(&reach->names);
}

static bool reach_bag(const Atom *node, void *context) {
    TmReach *reach = context;
    if (node->kind != ATOM_EXPR || !node->expr.len ||
        !atom_is_symbol_id(node->expr.elems[0], g_builtin_syms.native_handle)) return false;
    const TmAnswers *bag = tm_answers_get(reach->machine->context, (Atom *)node);
    uint32_t position;
    if (!bag || cetta_u64_index_find(&reach->known, (uint64_t)(uintptr_t)bag, &position)) return false;
    if (reach->bag_len == reach->bag_cap) {
        size_t cap = reach->bag_cap ? reach->bag_cap * 2 : 8;
        const TmAnswers **bags = realloc(reach->bags, cap * sizeof *bags);
        if (!bags) { reach->complete = false; return true; }
        reach->bags = bags;
        reach->bag_cap = cap;
    }
    if (reach->bag_len >= UINT32_MAX || cetta_u64_index_insert(&reach->known,
            (uint64_t)(uintptr_t)bag, (uint32_t)reach->bag_len) != CETTA_GSLT_U32_INDEX_INSERTED_V1) {
        reach->complete = false;
        return true;
    }
    reach->bags[reach->bag_len++] = bag;
    return false;
}

/* A handle is closed syntax, whatever its answers mention. */
static void reach_bags(TmReach *reach, const Atom *atom) {
    if (!atom || cetta_native_handle_id_absent(atom, NULL)) return;
    bool complete = false;
    if (atom_graph_any_checked(atom, reach_bag, cetta_native_handle_id_absent,
                               reach, SIZE_MAX, &complete) || !complete)
        reach->complete = false;
}

static void reach_atom(TmReach *reach, Atom *atom) {
    if (!atom) return;
    reach_bags(reach, atom);
    if (!atom_has_vars(atom)) return;
    if (reach->len == reach->cap) {
        size_t cap = reach->cap ? reach->cap * 2 : 64;
        Atom **atoms = realloc(reach->atoms, cap * sizeof *atoms);
        if (!atoms) { reach->complete = false; return; }
        reach->atoms = atoms;
        reach->cap = cap;
    }
    reach->atoms[reach->len++] = atom;
}

static void reach_name(TmReach *reach, VarId id) {
    Atom *name = atom_var_with_literal(&reach->names, "slot", id);
    if (name) reach_atom(reach, name);
    else reach->complete = false;
}

static void reach_value(TmReach *reach, BindingValue value) {
    Atom *atom = binding_value_materialize(&reach->names, value);
    if (atom) reach_atom(reach, atom);
    else if (value.skeleton) reach->complete = false;
}

/* Opening an answer rejoins its assignments with those of the reader, so
 * every name it speaks of has to stay. */
static void reach_answers(TmReach *reach, const AnswerBank *bank) {
    for (CettaIndex i = 0; i < bank->len && reach->complete; ++i) {
        const AnswerRecord *record = answer_bank_get(bank, i);
        if (variant_instance_present(&record->variant)) { reach->complete = false; return; }
        reach_atom(reach, record->result);
        BindingsIterator iterator = {.bindings = &record->bindings};
        Binding entry;
        while (bindings_iterator_next(&iterator, &entry)) {
            reach_name(reach, entry.var_id);
            reach_value(reach, entry.value);
        }
        for (uint32_t j = 0; j < record->bindings.eq_len; ++j) {
            reach_value(reach, record->bindings.constraints[j].lhs);
            reach_value(reach, record->bindings.constraints[j].rhs);
        }
    }
}

static void reach_scope(TmReach *reach, const TmScope *scope) {
    for (; scope; scope = scope->parent) {
        reach_atom(reach, scope->entered);
        if (!scope->slots) continue;
        uint32_t count = bindings_frame_schema_len(scope->schema);
        for (uint32_t i = 0; i < count; ++i) reach_atom(reach, scope->slots[i]);
    }
}

static void reach_branch(TmReach *reach, const TmBranch *branch) {
    reach_atom(reach, branch->value);
    reach_atom(reach, branch->residual);
    if (branch->await_type) reach_atom(reach, branch->await_type->question);
    reach_scope(reach, branch->scope);
    for (const TmContinuation *f = branch->continuation; f && reach->complete; f = f->next) {
        reach_scope(reach, f->scope);
        reach_atom(reach, f->expected);
        for (const TmArrow *it = f->arrows; it; it = it->next) reach_atom(reach, it->type);
        switch (f->kind) {
        case K_ARGUMENT:
            for (uint32_t i = 0; i <= f->code->arity; ++i) reach_atom(reach, f->arguments[i]);
            break;
        case K_LINEARIZE: case K_FOLD:
            if (f->arguments) reach_atom(reach, f->arguments[0]);
            break;
        case K_DISPATCH:
            reach_atom(reach, f->call);
            break;
        case K_FIRE:
            reach_atom(reach, f->transform->call);
            break;
        case K_ITERATE:
            reach_atom(reach, f->iteration->sequence);
            for (const TmPrefix *p = f->iteration->prefix; p; p = p->previous)
                reach_atom(reach, p->element);
            break;
        case K_CLOSE:
            reach_answers(reach, f->collector->answers);
            break;
        default:
            break;
        }
    }
}

/* The part of an image that the collected names lead to. A name can lead to
 * a collection, and its answers to further names. */
static bool reach_project(TmReach *reach, const Bindings *image, Bindings *kept) {
    size_t opened = 0;
    for (;;) {
        while (reach->complete && opened < reach->bag_len)
            reach_answers(reach, &reach->bags[opened++]->bank);
        if (!reach->complete ||
            !bindings_project_reachable(image, reach->atoms, reach->len, kept)) return false;
        BindingsIterator iterator = {.bindings = kept};
        Binding entry;
        while (bindings_iterator_next(&iterator, &entry)) reach_bags(reach, entry.value.skeleton);
        if (reach->complete && opened == reach->bag_len) return true;
        bindings_free(kept);
    }
}

/* A search may close over variables of the invoking program. These
 * identities do not appear in the schema of freshly opened query slots.
 * Both answer projection and later tells need the same boundary. */
static bool ensure_entered_names(TmMachine *m) {
    if (m->entered_indexed) return true;
    if (m->input_scope && m->input_scope->entered &&
        !cetta_atom_rewrite_vars(&m->arena, m->input_scope->entered, wait_variable,
                                 &m->entered_names, false)) return false;
    m->entered_indexed = true;
    return true;
}

/* An answer gives its reader a value and what this alternative learned about
 * names the reader has. Nobody can observe the other names opened on the way,
 * so two readings of one collection must not have to agree on them. */
static bool answer_image(TmMachine *machine, const TmBranch *branch, Bindings *image) {
    const Bindings *own = &branch->bindings;
    const TmCollector *collector = branch->collector;
    Bindings *reader = &branch->collector->caller->bindings;
    if (own->eq_len || own->prime_ext) return bindings_clone(image, own);
    TmReach reach;
    reach_open(&reach, machine);
    reach_atom(&reach, branch->value);
    BindingsIterator iterator = {.bindings = own};
    Binding entry;
    while (bindings_iterator_next(&iterator, &entry)) {
        bool unasked = false;
        for (uint32_t i = 0; !unasked && i < collector->own_count; ++i)
            unasked = var_id_eq(collector->own[i], entry.var_id);
        if (unasked) continue;
        if (!tm_captured(tm_world(machine), entry.var_id)) {
            if (bindings_owns_variable(own, entry.var_id) &&
                !bindings_owns_variable(reader, entry.var_id)) {
                if (!ensure_entered_names(machine)) {
                    reach_close(&reach);
                    return false;
                }
                if (!cetta_var_map_lookup(&machine->entered_names, entry.var_id)) continue;
            }
            BindingValue known = bindings_lookup_value_id(reader, entry.var_id);
            if (known.skeleton == entry.value.skeleton &&
                known.context == entry.value.context) continue;
        }
        reach_name(&reach, entry.var_id);
    }
    bool ok = reach_project(&reach, own, image);
    reach_close(&reach);
    return ok;
}

/* A call that has returned leaves its frame in the substitution, and
 * nothing can ask for its names again. Keep what the branch can still reach,
 * and what the collections it works for expect from it. Without a complete
 * view everything stays. */
static void release_frames(TmMachine *machine, TmBranch *branch) {
    branch->allowance = bindings_frame_count(&branch->bindings) + TM_FRAME_ALLOWANCE;
    if (machine->escaped_locals || machine->transaction ||
        (machine->answer_use == TM_WITH_BINDINGS && !machine->exports) ||
        branch->bindings.eq_len || branch->bindings.prime_ext || branch->retry_constraints ||
        branch->delay || branch->provider || branch->step) return;
    TmReach reach;
    reach_open(&reach, machine);
    reach_scope(&reach, machine->input_scope);
    for (const TmBranch *it = branch; it; it = it->collector ? it->collector->caller : NULL)
        reach_branch(&reach, it);
    if (tm_world(machine)->captured) {
        BindingsIterator iterator = {.bindings = &branch->bindings};
        Binding entry;
        while (bindings_iterator_next(&iterator, &entry))
            if (tm_captured(tm_world(machine), entry.var_id)) reach_name(&reach, entry.var_id);
    }
    Bindings kept;
    if (reach_project(&reach, &branch->bindings, &kept)) bindings_replace(&branch->bindings, &kept);
    /* The next one waits for as many new frames as this one has looked at. */
    uint64_t kept_frames = bindings_frame_count(&branch->bindings);
    branch->allowance = 2u * kept_frames + reach.len + TM_FRAME_ALLOWANCE;
    reach_close(&reach);
}

/* A closed row assigning closed terms can be affected only by a tell
 * on its domain. Open terms, aliases and heap obligations conservatively
 * require the full scoped comparison. No key is a proof of a match. */
static bool include_row_support(TmRowSupport *support, Atom *term, const Bindings *image) {
    if (support->unrestricted) return true;
    if (atom_has_vars(term) || image->eq_len || image->prime_ext) goto full;
    BindingsIterator iterator = {.bindings = image};
    Binding entry;
    while (bindings_iterator_next(&iterator, &entry)) {
        if (!entry.value.skeleton || binding_value_is_contextual(entry.value) ||
            atom_has_vars(entry.value.skeleton)) goto full;
        if (!capture_contains(&support->names, entry.var_id) &&
            !capture_insert(&support->names, entry.var_id)) return false;
    }
    return true;
full:
    capture_set_free(&support->names);
    support->unrestricted = true;
    return true;
}

/* A rejected parked caller has to drain its children, but must not
 * turn their failures into an empty bag, Empty arm or unmatched call. */
static TmCode rejected_branch = {.op = TM_FAIL};

static bool merge_names(TmMachine *m, TmBranch *caller, const TmBranch *child) {
    TmNameRead **names = &caller->seen->names;
    const TmNameRead *shared = *names;
    for (const TmNameRead *it = child->seen->names; it && it != shared; it = it->next)
        if (!remember_name(m, names, it->key, it->identity)) return false;
    return true;
}

/* A collector observes the absence of answers too. An Empty arm can
 * depend on every failed attempt in its producer. Independent choices
 * keep their own prefixes and do not inherit one another's reads. */
static bool finish_branch(TmMachine *machine, TmBranch *branch, bool answer) {
    TmCollector *collector = branch->collector;
    if (answer) {
        int status = 1;
        Atom *subject = branch->value;
        branch->value = contextual_normalize(machine, &branch->bindings, subject, &status);
        if (!branch->value) {
            if (status == 0) raise_error(machine, subject, "ContextualArityRefused");
            return false;
        }
    }
    bool closing = collector->live == 1 && collector->caller &&
        collector->caller->code != &rejected_branch;
    TmContinuation *close = closing ? continuation(machine, collector->caller, K_CLOSE, NULL) : NULL;
    if (closing && !close) return false;
    if (close) close->collector = collector;
    TmCallCensus *producer = branch->producer;
    if (machine->live) {
        if (collector->caller && !merge_names(machine, collector->caller, branch)) return false;
        if (producer && !producer->yielded && !merge_names(machine, producer->caller, branch))
            return false;
    }
    if (answer) {
        const Bindings *image = &branch->bindings;
        /* EvalOutcome observes a completed scalar directly. Other
         * evaluations export the full answer image. */
        if (collector == &machine->root && machine->answer_use == TM_VALUES_ONLY &&
            tm_scalar_leaf(branch->value)) image = NULL;
        Bindings told;
        bindings_init(&told);
        if (collector->caller) {
            if (!answer_image(machine, branch, &told)) return false;
            image = &told;
        }
        bool added = (!collector->caller || !machine->retain_reads ||
            include_row_support(&collector->support, branch->value, image)) &&
            answer_bank_add(collector->answers, branch->value, image, NULL, NULL);
        bindings_free(&told);
        if (!added) return false;
        if (branch->contract_error && collector == &machine->root) machine->contract_error = true;
    }
    if (machine->live) {
        if (collector->caller)
            space_rule_history_merge(&machine->arena, &collector->caller->seen->rules, &branch->seen->rules);
        if (producer && !producer->yielded)
            space_rule_history_merge(&machine->arena, &producer->caller->seen->rules, &branch->seen->rules);
    }
    drop_branch(machine, branch);
    if (producer && !producer->pending) {
        /* No producer alternative can still deliver a value. A previous
         * yield counts even when its chosen arm subsequently failed. */
        if (producer->yielded) producer->caller->code = &rejected_branch;
        schedule(machine, producer->caller);
    }
    if (!collector->live && collector->caller) {
        TmBranch *caller = collector->caller;
        collector->caller = NULL;
        capture_set_free(&collector->support.names);
        if (close) {
            collector->closing = true;
            caller->continuation = close;
            caller->value = NULL;
            caller->code = NULL;
        } else answer_bank_free(collector->answers);
        schedule(machine, caller);
    }
    return true;
}

static void suspend(TmMachine *machine, TmBranch *branch) {
    if (machine->active == branch) machine->active = NULL;
    if (machine->live) finish_check(branch->seen);
    branch->next = machine->suspended;
    machine->suspended = branch;
}

static Atom *wait_variable(Arena *arena, Atom *variable, void *context) {
    (void)arena;
    CettaVarMap *support = context;
    if (!cetta_var_map_lookup(support, variable->var_id) &&
        !cetta_var_map_add(support, variable->var_id, variable)) return NULL;
    return variable;
}

static bool prepare_delay(TmMachine *machine, Atom *term, bool lexical, CettaDelayService **prepared) {
    CettaVarMap support;
    cetta_var_map_init(&support);
    Atom *observed = cetta_atom_rewrite_vars(&machine->arena, term, wait_variable, &support, true);
    VarId *variables = support.len ? work(machine, support.len * sizeof *variables) : NULL;
    bool ok = observed && (!support.len || variables);
    uint32_t count = support.len;
    if (ok && count) {
        for (uint32_t i = 0; i < count; ++i) variables[i] = support.items[i].source_id;
        if (lexical) ok = tm_lexical_inputs(observed, variables, &count);
    }
    if (ok && count) {
        CettaDelayService *delay = cetta_delay_service_new();
        if (delay && cetta_delay_suspend(delay, 0, CETTA_DELAY_CLIENT_TMETTA,
                observed, variables, count, false)) {
            cetta_delay_commit(delay);
            *prepared = delay;
        } else {
            cetta_delay_service_free(delay);
            ok = false;
        }
    }
    cetta_var_map_free(&support);
    return ok;
}

static bool suspend_read(TmMachine *machine, TmBranch *branch, Atom *term) {
    if (!prepare_delay(machine, term, false, &branch->delay)) return false;
    suspend(machine, branch);
    return true;
}

static bool prepare_constraint_delay(TmMachine *machine, const Bindings *bindings,
                                     CettaDelayService **prepared) {
    /* A watcher needs just the residual pairs. Keep the assignment
     * frames alive in the owner, but don't enumerate their slots. */
    const Bindings equations = {.constraints = bindings->constraints, .eq_len = bindings->eq_len};
    Atom *snapshot = bindings_to_atom(&machine->arena, &equations);
    return snapshot && prepare_delay(machine, snapshot->expr.elems[2], false, prepared);
}

static bool suspend_constraints(TmMachine *machine, TmBranch *branch) {
    if (!prepare_constraint_delay(machine, &branch->bindings, &branch->delay)) return false;
    branch->retry_constraints = true;
    suspend(machine, branch);
    return true;
}

static bool scope_local_to(const TmScope *scope, const TmCollector *collector) {
    for (const TmCollector *owner = scope->collector; owner; owner = owner->parent)
        if (owner == collector) return true;
    return false;
}

static bool read_captures_current(const TmMachine *machine, const TmRead *read) {
    Bindings *captures = &tm_world(machine)->captures;
    for (size_t i = 0; i < read->capture_count; ++i) {
        const TmCaptureObservation *observed = &read->captures[i];
        BindingValue current = bindings_lookup_value_id(captures, observed->name);
        if (current.skeleton != observed->value.skeleton || current.context != observed->value.context)
            return false;
    }
    return true;
}

static bool collection_current(const TmMachine *machine, const TmCollector *collector) {
    if (!space_theory_token_matches_live_space(collector->program, collector->program.space))
        return false;
    for (const TmRead *read = collector->reads; read; read = read->next)
        if (!space_read_token_matches_live_space(read->version, read->owner->ground.ptr) ||
            !read_captures_current(machine, read)) return false;
    return true;
}

static bool prepare_read(TmMachine *machine, TmCollector *collector, Space *space,
                         SpaceReadToken version, const TmCaptureSet *captures, TmReadKey *keys,
                         TmRead **prepared) {
    Atom *owner = NULL;
    TmCaptureObservation *observed = NULL;
    if ((collector->parent || machine->retain_reads) && captures->len) {
        if (captures->len > SIZE_MAX / sizeof *observed) return false;
        observed = work(machine, captures->len * sizeof *observed);
        if (!observed) return false;
        Bindings *knowledge = &tm_world(machine)->captures;
        for (size_t i = 0; i < captures->len; ++i) {
            VarId name = captures->names[i];
            observed[i] = (TmCaptureObservation){name, bindings_lookup_value_id(knowledge, name)};
        }
    }
    for (; collector && (collector->parent || machine->retain_reads); collector = collector->parent) {
        TmRead *read = collector->reads;
        while (read && read->version.space != space) read = read->next;
        if (read) {
            if (!space_read_token_matches_live_space(read->version, space)) {
                machine->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
                return false;
            }
            if (!observed && (collector->parent || !read->keys || keys == read->keys)) continue;
        }
        read = work(machine, sizeof *read);
        if (!read) return false;
        if (!owner) owner = atom_space(&machine->arena, space);
        if (!owner) return false;
        read->collector = collector;
        read->owner = owner;
        read->version = version;
        if (!collector->parent && keys) {
            read->keys = keys;
            read->own = space_length64(space);
            read->modules = space_module_dependency_epoch(space);
        }
        read->captures = observed;
        read->capture_count = captures->len;
        read->next = *prepared;
        *prepared = read;
    }
    return true;
}

static void publish_read(TmRead *prepared) {
    while (prepared) {
        TmRead *read = prepared;
        prepared = read->next;
        read->next = read->collector->reads;
        read->collector->reads = read;
    }
}

static Atom *publish_collection(TmMachine *machine, TmCollector *collector) {
    if (!collection_current(machine, collector)) {
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
        return NULL;
    }
    size_t count = 0;
    for (TmScope *scope = machine->scopes; scope != collector->scope_boundary;
         scope = scope->allocated_next)
        if (scope_local_to(scope, collector)) ++count;
    CettaFrameIdentity *locals = count ? work(machine, count * sizeof *locals) : NULL;
    if (count && !locals) return NULL;
    size_t next = 0;
    for (TmScope *scope = machine->scopes; scope != collector->scope_boundary;
         scope = scope->allocated_next)
        if (scope_local_to(scope, collector)) locals[next++] = scope->identity;
    Atom *value = tm_answers_publish(machine->context, &machine->arena,
        collector->answers, NULL, false, locals, count);
    if (value) {
        collector->closing = false;
        answer_bank_free(collector->answers);
    }
    return value;
}

static bool contextual_application(Atom *term) {
    return term && term->kind == ATOM_EXPR && term->expr.len >= 2 && tm_named(term->expr.elems[0], "ctx");
}

static bool object_index(Atom *term, uint64_t *index) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len != 2 || !tm_named(term->expr.elems[0], "idx")) return false;
    Atom *number = term->expr.elems[1];
    if (number->kind != ATOM_GROUNDED || number->ground.gkind != GV_INT || number->ground.ival < 0) return false;
    *index = (uint64_t)number->ground.ival;
    return true;
}

typedef struct { Atom *source, *result; } TmReduction;
typedef struct {
    TmReduction *items;
    size_t len, cap;
    CettaU64Index nodes;
} TmReductions;

/* A traversal borrows its nodes from one live arena graph. The key is
 * identity within this traversal, never an address retained across edits.
 * A hit before completion is still a cycle (its result is NULL). */
static bool reduction_remember(TmReductions *memo, size_t position, Atom *term) {
    return position < UINT32_MAX && cetta_u64_index_insert(&memo->nodes,
        (uintptr_t)term, (uint32_t)position) == CETTA_GSLT_U32_INDEX_INSERTED_V1;
}

typedef enum {
    RC_CHILDREN,
    RC_BETA,
} TmReduceStage;

typedef struct {
    Atom *source;
    Atom **children;
    size_t position;
    CettaExprIndex index;
    TmReduceStage stage;
} TmReduceFrame;

/* Returns 0 on failure (or cycle), 1 when *done_out is ready immediately,
 * 2 when a new frame was pushed onto *stack. */
static int reduce_contextual_enter(Atom *source, TmReductions *memo, int *status,
                                   Atom **done_out, TmReduceFrame **stack,
                                   TmReduceFrame *inline_stack, size_t *sp, size_t *cap) {
    if (!source || source->kind != ATOM_EXPR || !atom_may_be_contextual(source)) {
        *done_out = source;
        return 1;
    }
    enum { LINEAR_NODES = 24 };
    if (memo->len <= LINEAR_NODES) {
        for (size_t i = 0; i < memo->len; ++i)
            if (memo->items[i].source == source) {
                *done_out = memo->items[i].result;
                return *done_out ? 1 : 0;
            }
        if (memo->len == LINEAR_NODES) {
            for (size_t i = 0; i < memo->len; ++i)
                if (!reduction_remember(memo, i, memo->items[i].source))
                    return 0;
        }
    } else {
        uint32_t i;
        if (cetta_u64_index_find(&memo->nodes, (uintptr_t)source, &i)) {
            *done_out = memo->items[i].result;
            return *done_out ? 1 : 0;
        }
    }
    if (memo->len >= LINEAR_NODES && !reduction_remember(memo, memo->len, source))
        return 0;
    if (memo->len == memo->cap) {
        if (memo->cap > SIZE_MAX / 2 / sizeof *memo->items) return 0;
        size_t cap_items = memo->cap ? memo->cap * 2 : 16;
        TmReduction *items = realloc(memo->items, cap_items * sizeof *items);
        if (!items) { *status = -1; return 0; }
        memo->items = items; memo->cap = cap_items;
    }
    size_t position = memo->len++;
    memo->items[position] = (TmReduction){.source = source};
    if (*sp == *cap) {
        size_t nc = (*cap) * 2;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) { *status = -1; return 0; }
        TmReduceFrame *grown = *stack == inline_stack
            ? malloc(nc * sizeof *grown)
            : realloc(*stack, nc * sizeof *grown);
        if (!grown) { *status = -1; return 0; }
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = nc;
    }
    (*stack)[(*sp)++] = (TmReduceFrame){
        .source = source,
        .children = NULL,
        .position = position,
        .index = 0,
        .stage = RC_CHILDREN,
    };
    return 2;
}

static Atom *reduce_contextual(TmMachine *machine, Bindings *bindings, Atom *root,
    TmReductions *memo, int *status) {
    TmReduceFrame inline_stack[64];
    TmReduceFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    Atom *child = NULL;
    bool has_child = false;
    int first = reduce_contextual_enter(root, memo, status, &child,
                                        &stack, inline_stack, &sp, &cap);
    if (first == 0) return NULL;
    if (first == 1) return child;

    while (sp) {
        TmReduceFrame *fr = &stack[sp - 1];
        Atom *source = fr->source;
        if (fr->stage == RC_CHILDREN) {
            if (has_child) {
                has_child = false;
                CettaExprIndex i = fr->index;
                Atom *old = source->expr.elems[i];
                if (!fr->children && child != old) {
                    if (source->expr.len > SIZE_MAX / sizeof *fr->children) { *status = -1; goto fail; }
                    fr->children = work(machine, source->expr.len * sizeof *fr->children);
                    if (!fr->children) { *status = -1; goto fail; }
                    if (i) memcpy(fr->children, source->expr.elems, i * sizeof *fr->children);
                }
                if (fr->children) fr->children[i] = child;
                ++fr->index;
            }
            bool pushed = false;
            while (fr->index < source->expr.len) {
                CettaExprIndex i = fr->index;
                Atom *old = source->expr.elems[i];
                int r = reduce_contextual_enter(old, memo, status, &child,
                                                &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) { pushed = true; break; }
                fr = &stack[sp - 1];
                if (!fr->children && child != old) {
                    if (source->expr.len > SIZE_MAX / sizeof *fr->children) { *status = -1; goto fail; }
                    fr->children = work(machine, source->expr.len * sizeof *fr->children);
                    if (!fr->children) { *status = -1; goto fail; }
                    if (i) memcpy(fr->children, source->expr.elems, i * sizeof *fr->children);
                }
                if (fr->children) fr->children[i] = child;
                ++fr->index;
            }
            if (pushed) continue;
            Atom *result = fr->children ?
                atom_expr(&machine->arena, fr->children, source->expr.len) : source;
            if (!result) { *status = -1; goto fail; }
            if (contextual_application(result)) {
                Atom *function = result->expr.elems[1];
                /* Closing a Relay lambda also closes free contextual heads.
                 * Their indices are neutral until the environment is opened.
                 * Check arity against the actual closure at that point. */
                uint64_t slot;
                bool neutral = machine->query.relay && object_index(function, &slot);
                if (function->kind != ATOM_VAR && !neutral) {
                    CettaExprLen arity = result->expr.len - 2;
                    if (function->kind != ATOM_EXPR || function->expr.len != 3 ||
                        !tm_named(function->expr.elems[0], "Contextual") ||
                        function->expr.elems[1]->kind != ATOM_GROUNDED ||
                        function->expr.elems[1]->ground.gkind != GV_INT ||
                        function->expr.elems[1]->ground.ival < 0 ||
                        (uint64_t)function->expr.elems[1]->ground.ival != arity) {
                        *status = 0;
                        goto fail;
                    }
                    Atom *body = function->expr.elems[2];
                    for (CettaExprIndex i = 0; i < arity; ++i) {
                        if (!body || body->kind != ATOM_EXPR || body->expr.len != 2 ||
                            !tm_named(body->expr.elems[0], "lam")) {
                            *status = 0;
                            goto fail;
                        }
                        body = abt_subst(&machine->program->binders, &machine->arena, 0,
                            result->expr.elems[i + 2], body->expr.elems[1]);
                        if (!body) { *status = -1; goto fail; }
                    }
                    body = apply_bindings(machine, bindings, body);
                    if (!body) { *status = -1; goto fail; }
                    fr->stage = RC_BETA;
                    int r = reduce_contextual_enter(body, memo, status, &child,
                                                    &stack, inline_stack, &sp, &cap);
                    if (r == 0) goto fail;
                    if (r == 2) continue;
                    fr = &stack[sp - 1];
                    result = child;
                }
            }
            memo->items[fr->position].result = result;
            child = result;
            has_child = true;
            --sp;
            continue;
        }
        /* RC_BETA */
        has_child = false;
        memo->items[fr->position].result = child;
        has_child = true;
        --sp;
    }
    if (stack != inline_stack) free(stack);
    return child;
fail:
    if (stack != inline_stack) free(stack);
    return NULL;
}

static Atom *reduce_opened(TmMachine *machine, Bindings *bindings, Atom *opened, int *status) {
    TmReductions memo = {0};
    Atom *result = opened ? reduce_contextual(machine, bindings, opened, &memo, status) : NULL;
    cetta_u64_index_free(&memo.nodes);
    free(memo.items);
    if (!result && *status == 1) *status = -1;
    return result;
}

static size_t fact_slot(uintptr_t address, size_t slots) {
    return ((address >> 4) ^ (address >> 13)) % slots;
}

static bool grow_facts(TmMachine *m) {
    size_t slots = m->facts ? m->fact_slots * 4 : TM_FACT_SLOTS;
    TmSyntaxFacts *facts = calloc(slots, sizeof *facts);
    m->facts_lost = 0;
    if (!facts) return false;
    for (size_t i = 0; i < m->fact_slots; ++i)
        if (m->facts[i].address) facts[fact_slot(m->facts[i].address, slots)] = m->facts[i];
    free(m->facts);
    m->facts = facts;
    m->fact_slots = slots;
    return true;
}

/* Keep only immutable, variable-free graphs in a machine-owned
 * allocation epoch. A child under a binder may be normal but need
 * outer binders; neither normality nor parsing licenses extraction. */
static TmSyntaxFacts *syntax_facts(TmMachine *m, const Atom *term) {
    if (!term || term->kind != ATOM_EXPR || !term->expr.len ||
        !m->query.relay || atom_has_vars(term) || !term->arena_id) return NULL;
    const Arena *owner = arena_owns_atom(&m->arena, term) ? &m->arena :
                         arena_owns_atom(&m->query.arena, term) ? &m->query.arena : NULL;
    if (!owner || !atom_graph_is_closed_for_arena(owner, term)) return NULL;
    if ((!m->facts || (m->facts_lost > m->fact_slots && m->fact_slots < TM_FACT_SLOTS_MAX)) &&
        !grow_facts(m) && !m->facts) return NULL;
    uintptr_t address = (uintptr_t)term;
    TmSyntaxFacts *entry = &m->facts[fact_slot(address, m->fact_slots)];
    if (entry->address != address || entry->program != m->program ||
        entry->arena != owner->identity || entry->epoch != owner->reset_epoch) {
        if (entry->address) ++m->facts_lost;
        *entry = (TmSyntaxFacts){.address = address, .program = m->program,
            .arena = owner->identity, .epoch = owner->reset_epoch};
    }
    return entry;
}

static bool syntax_known(void *machine, const Atom *term) {
    const TmSyntaxFacts *facts = syntax_facts(machine, term);
    return facts && facts->parsed;
}

static void syntax_learned(void *machine, const Atom *term) {
    TmSyntaxFacts *facts = syntax_facts(machine, term);
    if (facts) facts->parsed = true;
}

/* A term that mentions no binder is its own reading and in scope. It takes
 * no slot from the facts below, which cost a traversal to find again. */
static Atom *match_syntax(TmMachine *m, Atom *term) {
    if (!atom_may_mention_binder(term) || syntax_known(m, term)) return term;
    const AbtScopeMemo memo = {syntax_known, syntax_learned, m};
    Atom *read = abt_parse_or_scoped(&m->program->binders, &m->arena, term, &memo);
    if (read == term && !tm_capacity_failed()) syntax_learned(m, term);
    return read;
}

static bool match_closed(TmMachine *m, Atom *term) {
    if (!atom_may_mention_binder(term)) return true;
    TmSyntaxFacts *facts = syntax_facts(m, term);
    if (facts && (facts->scoped || facts->parsed)) return true;
    const AbtScopeMemo memo = {syntax_known, syntax_learned, m};
    if (!abt_scope_check_with(&m->program->binders, term, &memo)) return false;
    if ((facts = syntax_facts(m, term))) facts->scoped = true;
    return true;
}

static Atom *contextual_normalize(TmMachine *machine, Bindings *bindings, Atom *source, int *status) {
    if (source && !atom_has_vars(source) && !atom_may_be_contextual(source)) return source;
    TmSyntaxFacts *facts = syntax_facts(machine, source);
    if (facts && facts->normal) return source;
    Atom *opened = source ? apply_bindings(machine, bindings, source) : NULL;
    Atom *result = reduce_opened(machine, bindings, opened, status);
    if (result == source && (facts = syntax_facts(machine, source))) facts->normal = true;
    return result;
}

static Atom *contextual_projection(TmMachine *machine, uint32_t arity, Atom *helper,
    const uint32_t *positions, uint32_t count) {
    Atom **parts = work(machine, (count + 2) * sizeof *parts);
    if (!parts) return NULL;
    parts[0] = atom_symbol(&machine->arena, "ctx"); parts[1] = helper;
    for (uint32_t i = 0; i < count; ++i)
        parts[i + 2] = atom_expr2(&machine->arena, atom_symbol(&machine->arena, "idx"),
            atom_int(&machine->arena, arity - 1 - positions[i]));
    Atom *body = atom_expr(&machine->arena, parts, count + 2);
    for (uint32_t i = 0; body && i < arity; ++i)
        body = atom_expr2(&machine->arena, atom_symbol(&machine->arena, "lam"), body);
    return body ? atom_expr3(&machine->arena, atom_symbol(&machine->arena, "Contextual"),
        atom_int(&machine->arena, arity), body) : NULL;
}

static Atom *contextual_helper(TmMachine *machine, Bindings *bindings) {
    Atom *source = atom_var_with_id(&machine->arena, "context", fresh_var_id());
    BindingsFrameSchema *schema = source ? tm_schema(source) : NULL;
    TmScope *scope = schema ? open_scope(machine, NULL, schema, bindings) : NULL;
    bindings_frame_schema_release(schema);
    return scope ? scope_lookup(scope, source->var_id) : NULL;
}

/* After opening the ambient object context, its parameters are fresh rigid
 * markers. Flexible occurrences may forget forbidden parameters; rigid
 * occurrences of them cannot be abstracted. The actual binder operations
 * remain the common ABT close/substitution operations. */
typedef struct {
    Atom *term;
    Atom **parts;
    const AbtSignatureEntry *entry;
    uint64_t local_depth;
    CettaExprIndex index;
} TmPruneFrame;

static int contextual_prune_enter(TmMachine *machine, Bindings *bindings, Atom *term,
    Atom *solving, Atom **parameters, uint64_t depth, const bool *allowed,
    uint64_t local_depth, int *status, Atom **done_out,
    TmPruneFrame **stack, TmPruneFrame *inline_stack, size_t *sp, size_t *cap) {
    if (term->kind == ATOM_VAR) {
        if (var_id_eq(term->var_id, solving->var_id)) { *status = 0; return 0; }
        for (uint64_t i = 0; i < depth; ++i)
            if (var_id_eq(term->var_id, parameters[i]->var_id) && !allowed[i]) { *status = 0; return 0; }
        *done_out = term;
        return 1;
    }
    if (term->kind != ATOM_EXPR) { *done_out = term; return 1; }
    if (contextual_application(term)) {
        Atom *identity = term->expr.elems[1];
        if (identity->kind == ATOM_VAR) {
            if (var_id_eq(identity->var_id, solving->var_id)) { *status = 0; return 0; }
            uint32_t arity = (uint32_t)(term->expr.len - 2), count = 0;
            uint32_t *kept = work(machine, arity * sizeof *kept);
            if (arity && !kept) { *status = -1; return 0; }
            for (uint32_t i = 0; i < arity; ++i) {
                Atom *argument = term->expr.elems[i + 2];
                bool parameter = false, keep = false;
                uint64_t index;
                if (object_index(argument, &index) && index < local_depth) parameter = keep = true;
                for (uint64_t j = 0; !parameter && j < depth; ++j)
                    if (argument->kind == ATOM_VAR && var_id_eq(argument->var_id, parameters[j]->var_id)) {
                        parameter = true; keep = allowed[j];
                    }
                if (!parameter) { *status = 2; return 0; }
                for (uint32_t j = 0; j < i; ++j)
                    if (atom_eq(argument, term->expr.elems[j + 2])) { *status = 2; return 0; }
                if (keep) kept[count++] = i;
            }
            if (count < arity) {
                Atom *helper = contextual_helper(machine, bindings);
                Atom *body = helper ? contextual_projection(machine, arity, helper, kept, count) : NULL;
                if (!body) { *status = -1; return 0; }
                if (!bindings_add_var_acyclic(bindings, identity, body)) { *status = 0; return 0; }
                *done_out = contextual_normalize(machine, bindings, term, status);
                return *done_out ? 1 : 0;
            }
        }
    }
    Atom **parts = work(machine, term->expr.len * sizeof *parts);
    if (term->expr.len && !parts) { *status = -1; return 0; }
    const AbtSignatureEntry *entry = term->expr.len && term->expr.elems[0]->kind == ATOM_SYMBOL ?
        abt_signature_lookup(&machine->program->binders, atom_symbol_current_id(term->expr.elems[0]),
            (uint32_t)(term->expr.len - 1)) : NULL;
    if (*sp == *cap) {
        size_t nc = (*cap) * 2;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) { *status = -1; return 0; }
        TmPruneFrame *grown = *stack == inline_stack
            ? malloc(nc * sizeof *grown)
            : realloc(*stack, nc * sizeof *grown);
        if (!grown) { *status = -1; return 0; }
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = nc;
    }
    (*stack)[(*sp)++] = (TmPruneFrame){
        .term = term,
        .parts = parts,
        .entry = entry,
        .local_depth = local_depth,
        .index = 0,
    };
    return 2;
}

static Atom *contextual_prune(TmMachine *machine, Bindings *bindings, Atom *root_term,
    Atom *solving, Atom **parameters, uint64_t depth, const bool *allowed,
    uint64_t root_local_depth, int *status) {
    TmPruneFrame inline_stack[64];
    TmPruneFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    Atom *child = NULL;
    bool has_child = false;
    int first = contextual_prune_enter(machine, bindings, root_term, solving, parameters,
        depth, allowed, root_local_depth, status, &child, &stack, inline_stack, &sp, &cap);
    if (first == 0) return NULL;
    if (first == 1) return child;

    while (sp) {
        TmPruneFrame *fr = &stack[sp - 1];
        if (has_child) {
            has_child = false;
            fr->parts[fr->index++] = child;
        }
        bool pushed = false;
        while (fr->index < fr->term->expr.len) {
            CettaExprIndex i = fr->index;
            uint64_t next_depth = fr->local_depth +
                (fr->entry && i ? fr->entry->depths[i - 1] : 0);
            int r = contextual_prune_enter(machine, bindings, fr->term->expr.elems[i],
                solving, parameters, depth, allowed, next_depth, status, &child,
                &stack, inline_stack, &sp, &cap);
            if (r == 0) goto fail;
            if (r == 2) { pushed = true; break; }
            fr = &stack[sp - 1];
            fr->parts[fr->index++] = child;
        }
        if (pushed) continue;
        Atom *built = atom_expr(&machine->arena, fr->parts, fr->term->expr.len);
        if (!built) { *status = -1; goto fail; }
        child = built;
        has_child = true;
        --sp;
    }
    if (stack != inline_stack) free(stack);
    return child;
fail:
    if (stack != inline_stack) free(stack);
    return NULL;
}

/* The contextual pattern solver admits distinct, in-scope bound indices.
 * Other spines stay residual while their head is unresolved. */
static int contextual_spine(Atom *application, uint32_t arity, uint64_t depth,
                            uint64_t *indices) {
    for (uint32_t i = 0; i < arity; ++i) {
        if (!object_index(application->expr.elems[i + 2], &indices[i])) return 2;
        if (indices[i] >= depth) return 0;
        for (uint32_t j = 0; j < i; ++j)
            if (indices[i] == indices[j]) return 2;
    }
    return 1;
}

static int contextual_solve(TmMachine *machine, Bindings *bindings,
    Atom *application, Atom *target, uint64_t depth) {
    uint32_t arity = (uint32_t)(application->expr.len - 2);
    uint64_t *indices = work(machine, arity * sizeof *indices);
    if (arity && !indices) return -1;
    int spine = contextual_spine(application, arity, depth, indices);
    if (spine != 1) return spine;
    Atom *identity = application->expr.elems[1];
    if (identity->kind != ATOM_VAR) return 0;
    if (contextual_application(target) && target->expr.elems[1]->kind == ATOM_VAR) {
        uint32_t other_arity = (uint32_t)(target->expr.len - 2);
        uint64_t *other = work(machine, other_arity * sizeof *other);
        uint32_t *left = work(machine, arity * sizeof *left);
        uint32_t *right = work(machine, arity * sizeof *right);
        if ((other_arity && !other) || (arity && (!left || !right))) return -1;
        spine = contextual_spine(target, other_arity, depth, other);
        if (spine != 1) return spine;
        bool same = var_id_eq(identity->var_id, target->expr.elems[1]->var_id);
        if (same && arity != other_arity) return 0;
        uint32_t common = 0;
        for (uint32_t i = 0; i < arity; ++i)
            for (uint32_t j = 0; j < other_arity; ++j)
                if (indices[i] == other[j] && (!same || i == j)) {
                    left[common] = i; right[common++] = j;
                }
        Atom *helper = contextual_helper(machine, bindings);
        Atom *first = helper ? contextual_projection(machine, arity, helper, left, common) : NULL;
        Atom *second = helper && !same ? contextual_projection(machine, other_arity, helper, right, common) : NULL;
        if (!first || (!same && !second)) return -1;
        if (!bindings_add_var_acyclic(bindings, identity, first)) return 0;
        return same || bindings_add_var_acyclic(bindings, target->expr.elems[1], second) ? 1 : 0;
    }
    Atom **parameters = work(machine, depth * sizeof *parameters);
    bool *allowed = work(machine, depth * sizeof *allowed);
    if (depth && (!parameters || !allowed)) return -1;
    for (uint64_t i = 0; i < depth; ++i) {
        parameters[i] = atom_var_with_id(&machine->arena, "object-parameter", fresh_var_id());
        if (!parameters[i]) return -1;
    }
    for (uint32_t i = 0; i < arity; ++i) allowed[depth - 1 - indices[i]] = true;
    Atom *body = abt_subst_vars(&machine->program->binders, &machine->arena, parameters, depth, target);
    if (!body) return -1;
    int status = 1;
    body = contextual_prune(machine, bindings, body, identity, parameters, depth, allowed, 0, &status);
    if (!body) return status;
    for (uint32_t i = arity; body && i; --i) {
        body = abt_close(&machine->program->binders, &machine->arena, parameters[depth - 1 - indices[i - 1]], body);
        if (body) body = atom_expr2(&machine->arena, atom_symbol(&machine->arena, "lam"), body);
    }
    if (!body) return -1;
    if (!abt_scope_check(&machine->program->binders, 0, body)) return 0;
    Atom *closure = atom_expr3(&machine->arena, atom_symbol(&machine->arena, "Contextual"),
        atom_int(&machine->arena, arity), body);
    return closure && bindings_add_var_acyclic(bindings, identity, closure) ? 1 : -1;
}

/* A local disagreement underneath binders is not a standalone equation.
 * Keep its scoped origin, not an artificial term encoding a conjunction. */
typedef struct { Atom *left, *right; bool pending; } TmCondition;
typedef struct {
    Atom *left, *right;
    uint64_t depth;
    TmCondition *root;
    bool opened;
} TmPair;

typedef struct {
    TmPair local[16];
    TmPair *items;
    size_t len, cap;
} TmPairs;

static bool push_pair(TmPairs *stack, TmPair pair) {
    if (!stack->items) {
        stack->items = stack->local;
        stack->cap = sizeof stack->local / sizeof *stack->local;
    }
    if (stack->len == stack->cap) {
        if (stack->cap > SIZE_MAX / (2 * sizeof *stack->items)) return false;
        size_t cap = stack->cap * 2;
        bool local = stack->items == stack->local;
        TmPair *items = local ? malloc(cap * sizeof *items) :
            realloc(stack->items, cap * sizeof *items);
        if (!items) return false;
        if (local) memcpy(items, stack->local, stack->len * sizeof *items);
        stack->items = items;
        stack->cap = cap;
    }
    stack->items[stack->len++] = pair;
    return true;
}

/* Canonical ABT scope is checked before a logical variable may acquire a
 * body. Logical variables are nullary unless explicitly applied by ctx;
 * an object-bound index cannot escape through such a nullary variable. */
static int match_conjunction(TmMachine *machine, Bindings *bindings,
    TmCondition *roots, size_t count, BindingsBuilder *trail) {
    const AbtSignature *signature = &machine->program->binders;
    TmPairs first = {0}, second = {0};
    TmPairs *ready = &first, *waiting = &second;
    int result = 1;
    for (size_t i = 0; i < count; ++i) {
        TmCondition *root = &roots[i];
        root->left = match_syntax(machine, root->left);
        root->right = match_syntax(machine, root->right);
        root->pending = false;
        if (tm_capacity_failed()) { result = -1; goto done; }
        if (!root->left || !root->right) { result = 0; goto done; }
        if (!push_pair(ready, (TmPair){root->left, root->right, 0, root, false})) {
            result = -1;
            goto done;
        }
    }
    bool progressed = false;
    for (;;) {
        if (!ready->len) {
            if (!waiting->len || !progressed) break;
            TmPairs *previous = ready;
            ready = waiting;
            waiting = previous;
            progressed = false;
        }
        TmPair pair = ready->items[--ready->len];
        int normalized = 1;
        Atom *a = contextual_normalize(machine, bindings, pair.left, &normalized);
        Atom *b = a ? contextual_normalize(machine, bindings, pair.right, &normalized) : NULL;
        if (!a || !b) { result = normalized; break; }
        if (atom_eq(a, b)) continue;
        const AbtSignature *mixed = &machine->program->mixed;
        if (!pair.opened && mixed->in_term_binders && a->kind == ATOM_EXPR &&
            b->kind == ATOM_EXPR && !contextual_application(a) && !contextual_application(b) &&
            (abt_named_entry(mixed, a) || abt_named_entry(mixed, b))) {
            if (!abt_named_open_pair(mixed, signature, &machine->arena, &a, &b, &pair.depth)) {
                result = tm_capacity_failed() ? -1 : 0;
                break;
            }
            if (atom_eq(a, b)) continue;
            pair.opened = true;
        }
        if (contextual_application(a) || contextual_application(b)) {
            /* The in-place caller admits a first-order scalar pattern.
             * If a future caller presents a contextual application, its
             * writes still belong to the separately staged matcher. */
            if (trail) { result = 2; break; }
            int solved = contextual_application(a) ? contextual_solve(machine, bindings, a, b, pair.depth) :
                contextual_solve(machine, bindings, b, a, pair.depth);
            if (tm_capacity_failed()) { result = -1; break; }
            if (solved <= 0) { result = solved; break; }
            progressed |= solved == 1;
            if (!push_pair(solved == 2 ? waiting : ready, pair)) { result = -1; break; }
            continue;
        }
        if (a->kind == ATOM_VAR || b->kind == ATOM_VAR) {
            Atom *body = a->kind == ATOM_VAR ? b : a;
            if (!match_closed(machine, body) ||
                !(trail ? match_atoms_builder(a, b, trail, &machine->arena) :
                    match_atoms(a, b, bindings, &machine->arena))) {
                result = tm_capacity_failed() ? -1 : 0;
                break;
            }
            progressed = true;
            continue;
        }
        if (a->kind != ATOM_EXPR || b->kind != ATOM_EXPR || a->expr.len != b->expr.len) {
            result = 0; break;
        }
        const AbtSignatureEntry *entry = a->expr.len && a->expr.elems[0]->kind == ATOM_SYMBOL ?
            abt_signature_lookup(signature, atom_symbol_current_id(a->expr.elems[0]), (uint32_t)(a->expr.len - 1)) : NULL;
        for (CettaExprIndex i = 0; i < a->expr.len; ++i) {
            uint64_t depth = pair.depth + (entry && i ? entry->depths[i - 1] : 0);
            if (!push_pair(ready, (TmPair){a->expr.elems[i], b->expr.elems[i],
                                           depth, pair.root, pair.opened})) {
                result = -1;
                break;
            }
        }
        if (result < 0) break;
    }
    if (result == 1 && waiting->len) {
        for (size_t i = 0; i < waiting->len; ++i) waiting->items[i].root->pending = true;
        for (size_t i = 0; i < count; ++i) {
            if (!roots[i].pending) continue;
            int status = 1;
            Atom *a = contextual_normalize(machine, bindings, roots[i].left, &status);
            Atom *b = a ? contextual_normalize(machine, bindings, roots[i].right, &status) : NULL;
            if (!b) { result = status; goto done; }
            if (atom_eq(a, b)) continue;
            if (!bindings_add_constraint_owned(bindings, a, b)) { result = -1; goto done; }
            result = 2;
        }
    }
done:
    if (first.items != first.local) free(first.items);
    if (second.items != second.local) free(second.items);
    return result;
}

static int match_data_internal(TmMachine *machine, Bindings *bindings,
    Atom *left, Atom *right, BindingsBuilder *trail) {
    TmCondition condition = {left, right, false};
    return match_conjunction(machine, bindings, &condition, 1, trail);
}

static int match_data(TmMachine *machine, Bindings *bindings, Atom *left, Atom *right) {
    return match_data_internal(machine, bindings, left, right, NULL);
}

static SymbolId primitive(Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL) return SYMBOL_ID_NONE;
    SymbolId id = atom_symbol_current_id(head);
    if (id == g_builtin_syms.car_atom || id == g_builtin_syms.cdr_atom ||
        id == g_builtin_syms.cons_atom || id == g_builtin_syms.decons_atom ||
        id == g_builtin_syms.union_atom || is_grounded_op(id))
        return id;
    if (tm_named(head, "list:from")) return g_builtin_syms.lib_list_from_expression;
    if (tm_named(head, "tuple:from")) return g_builtin_syms.lib_list_to_expression;
    return SYMBOL_ID_NONE;
}

static bool relay_judgment_head(Atom *head, uint32_t arity);
static bool relay_eliminator(Atom *head, uint32_t arity);

bool cetta_relay_operation_named(SymbolId name) {
    Atom head, none;
    atom_init_symbol(&head, name);
    atom_init_expr_view(&none, NULL, 0u);
    Atom *items[] = {&head, &none, &none, &none, &none, &none};
    for (uint32_t len = 1; len <= sizeof items / sizeof *items; ++len) {
        Atom call;
        atom_init_expr_view(&call, items, len);
        TmOpcode op = tm_expression_opcode(&call, true);
        if (op != TM_CALL) return !tm_relay_default(op, &head);
    }
    return primitive(&head) != SYMBOL_ID_NONE;
}

bool cetta_relay_word_has_meaning(const AbtSignature *binders, SymbolId name) {
    return cetta_relay_word_interpreted(binders, name, 0u);
}

/* Whether the syntax of Relay itself uses this word, whatever the program is.
 * Every call asks this about its head, so a no is kept with the symbol. */
static bool relay_syntax_word(SymbolId name) {
    if (symbol_flags(g_symbols, name) & CETTA_SYMBOL_FLAG_NOT_RELAY_SYNTAX) return false;
    Atom head, none, call;
    atom_init_symbol(&head, name);
    atom_init_expr_view(&none, NULL, 0u);
    Atom *items[] = {&head, &none, &none, &none, &none, &none};
    for (uint32_t len = 1; len <= sizeof items / sizeof *items; ++len) {
        atom_init_expr_view(&call, items, len);
        if (tm_expression_opcode(&call, true) != TM_CALL) return true;
    }
    if (tm_relay_default(TM_CALL, &head)) return true;
    for (uint32_t arity = 0; arity <= 6; ++arity) {
        if (relay_judgment_head(&head, arity) || relay_eliminator(&head, arity))
            return true;
    }
    if (tm_named(&head, "ABTBind") || tm_named(&head, "idx") ||
        tm_named(&head, "fn") || tm_named(&head, "Pi") || tm_named(&head, "Sigma") ||
        tm_named(&head, "App") || tm_named(&head, "Fst") || tm_named(&head, "Snd") ||
        tm_named(&head, "lam") || tm_named(&head, "Closure") ||
        tm_named(&head, "capture") || tm_named(&head, ",") || tm_named(&head, "|"))
        return true;
    symbol_table_add_flags(g_symbols, name, CETTA_SYMBOL_FLAG_NOT_RELAY_SYNTAX);
    return false;
}

bool cetta_relay_word_interpreted(const AbtSignature *binders, SymbolId name,
                                  CettaExprLen answer_arity) {
    if (name == SYMBOL_ID_NONE || !binders) return true;
    Atom head;
    atom_init_symbol(&head, name);
    if (relay_syntax_word(name) || primitive(&head) != SYMBOL_ID_NONE) return true;
    for (uint32_t i = 0; i < binders->len; ++i) {
        const AbtSignatureEntry *entry = &binders->entries[i];
        if (entry->head != name) continue;
        if (!answer_arity || entry->kind != ABT_ENTRY_FIXED ||
            entry->arity != answer_arity || entry->prefix_len != 1u) return true;
        for (uint32_t j = 0; j < entry->arity; ++j)
            if (entry->depths[j]) return true;
    }
    return false;
}

static bool open_arrows(TmMachine *machine, TmBranch *branch, Atom *head,
                        uint32_t arity, TmArrow **tail) {
    const TmProgram *program = machine->program;
    for (const TmDeclaration *decl = tm_declaration(program, head); decl;
         decl = decl->next == UINT32_MAX ? NULL : &program->declarations[decl->next]) {
        /* A dependent arrow can be discharged in stages. A shorter
         * equation returns a function, whose remaining Pi binders
         * describe its result type. Fixed arrows still name
         * exactly one arity. */
        if (decl->dependent ? decl->count < arity : decl->count != arity) continue;
        TmArrow *arrow = work(machine, sizeof *arrow);
        if (!arrow) return false;
        arrow->declaration = decl;
        arrow->type = decl->type;
        if (decl->schema) {
            TmScope *scope = open_scope(machine, NULL, decl->schema, &branch->bindings);
            if (!scope) return false;
            arrow->type = syntax(machine, scope, decl->type);
            if (!arrow->type) return false;
        }
        *tail = arrow;
        tail = &arrow->next;
    }
    return true;
}

/* A type check can stop this answer without stopping the other answers
 * of the same search. Its caller must not run with the unchecked value. */
static bool contract_result(TmBranch *branch, Atom *result) {
    if (!result) return false;
    /* A type diagnostic bypasses the select continuations, including
     * those of enclosing cases. It is an answer at this delimiter, so none
     * of those producers may issue an additional empty alternative. */
    for (TmCallCensus *p = branch->producer; p; p = p->caller->producer)
        p->yielded = true;
    branch->code = NULL;
    branch->continuation = NULL;
    branch->value = result;
    return true;
}

typedef struct { TmMachine *machine; TmBranch *branch; SpaceTheoryReads *reads; } TmContractView;
static CettaNikOutcomeV1 unmatched_application(void *context, Atom *term);
static bool observations_current(TmMachine *m, TmBranch *b, TmAwaitType *wait,
                                 bool unchanged);

static bool same_arrow(Space *space, const TmDeclaration *d) {
    const Atom *arrow = space_single_arrow_declaration(space, d->head, d->count);
    return arrow && atom_eq((Atom *)arrow, d->type);
}

/* Only a live job can acquire a declaration. Watch a known operation
 * with no matching clause, never a proof obligation or arbitrary syntax.
 * The saved instruction retries the check, not the operand or its effects. */
static bool await_declaration(TmMachine *m, TmBranch *b, const TmDeclaration *d,
                              Atom *answer, Atom *question, uint32_t previous, bool broad) {
    if (!m->live || b->collector != &m->root || m->transaction || m->home != m->space ||
        !d || d->dependent || d->schema || d->next != UINT32_MAX ||
        answer->kind != ATOM_EXPR || answer->expr.len < 2 || atom_has_vars(answer) ||
        answer->expr.elems[0]->kind != ATOM_SYMBOL ||
        tm_declaration(m->program, answer->expr.elems[0]) ||
        !space_theory_token_cacheable(m->program->token) || !same_arrow(m->space, d)) return true;
    size_t first, end;
    tm_equation_range(m->program, atom_symbol_current_id(answer->expr.elems[0]), &first, &end);
    if (first == end) return true;
    TmContractView view = {.machine = m, .branch = b};
    CettaNikOutcomeV1 check = unmatched_application(&view, answer);
    if (check == CETTA_NIK_OUTCOME_INCOMPLETE) return false;
    if (check != CETTA_NIK_OUTCOME_ESTABLISHED) return true;
    TmAwaitType *wait = work(m, sizeof *wait);
    if (!wait) return false;
    SymbolId producer = atom_symbol_current_id(answer->expr.elems[0]);
    SpaceTheoryReads *fixed = &b->seen->rules.fixed;
    /* A head-only read cannot prove that a new arrow would have kept
     * the previous inputs and results. The lookup made by this pending
     * check itself is still owed and does not count as a past decision. */
    wait->prior_unresolved = broad;
    for (uint32_t i = 0; i < previous; ++i)
        if (fixed->heads[i] == producer) wait->prior_unresolved = true;
    space_theory_reads_note(fixed, d->head);
    if (!b->direct_miss) space_theory_reads_note(fixed, producer);
    /* Put the unanswered producer first. A new declaration there is
     * precisely what this job awaits. All other consulted names must
     * retain their declarations. A changed posting also needs either
     * an unchanged clock or the actual applications to compare. */
    SpaceTheoryReads all;
    space_rule_history_names(&b->seen->rules, &all);
    for (uint32_t i = 0; i < all.count; ++i)
        if (all.heads[i] == producer) {
            all.heads[i] = all.heads[0];
            all.heads[0] = producer;
            break;
        }
    CETTA_SCOPED_SPACE_OBSERVE(observe, m->space);
    wait->rules = space_rule_guard_capture(&m->arena, m->space, m->program->token, &all);
    wait->fixed = space_rule_guard_capture(&m->arena, m->space, m->program->token, fixed);
    if (!wait->rules || !wait->fixed) return false;
    /* A rebuild can move an unchanged occurrence. Only a posting
     * that actually changed needs comparison of individual uses. */
    if (wait->rules->stamp.active && b->seen->rules.count > 1) {
        wait->postings = work(m, all.count * sizeof *wait->postings);
        if (!wait->postings) return false;
        for (uint32_t i = 0; i < all.count; ++i)
            space_theory_head_set_clock_capture(m->space, wait->rules->heads + i, 1,
                SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS, &wait->postings[i]);
    }
    if (wait->rules->stamp.active && wait->rules->stamp.head_count > 1 &&
        wait->rules->heads[0] == producer)
        space_theory_head_set_clock_capture(m->space, wait->rules->heads + 1,
            wait->rules->stamp.head_count - 1, SPACE_THEORY_ROLE_DECLS, &wait->declarations);
    wait->source = m->program;
    wait->caller = d;
    wait->question = question;
    wait->direct_miss = b->direct_miss;
    fixed->count = previous;
    fixed->broad = broad;
    b->await_type = wait;
    suspend(m, b);
    return true;
}

static bool contract_current(TmMachine *m, TmBranch *b, TmAwaitType *wait) {
    if (!names_current(m, b->seen->names)) return false;
    const SpaceRuleGuard *rules = wait->rules;
    bool unchanged = space_rule_guard_current(rules, m->space);
    if (unchanged && space_theory_token_declarations_current(rules->token, m->space)) return true;
    if (!same_arrow(m->space, wait->caller) || !space_rule_guard_current(wait->fixed, m->space))
        return false;
    Atom *term = wait->question->expr.elems[1];
    const TmDeclaration *arrival = tm_declaration(m->program, term->expr.elems[0]);
    if (arrival && wait->prior_unresolved) return false;
    /* A sole new fixed arrow at the missing name needs no other
     * declaration comparisons, even when the head set overflowed. */
    SpaceHeadSetStamp declarations = wait->declarations;
    bool single = unchanged && arrival && !arrival->dependent && !arrival->schema &&
        arrival->next == UINT32_MAX &&
        m->program->token.declaration_revision == rules->token.declaration_revision + 1 &&
        same_arrow(m->space, arrival);
    if (!single && (!wait->declarations.active || rules->modules != space_module_dependency_epoch(m->space) ||
        !space_theory_head_set_clock_current(m->space, rules->heads + 1,
            declarations.head_count, &declarations) ||
        !tm_same_typing_context(wait->source, m->program))) return false;
    return observations_current(m, b, wait, unchanged);
}

static bool simple_arrow(Atom *type) {
    return type->kind == ATOM_EXPR && type->expr.len >= 3 && tm_named(type->expr.elems[0], "->");
}

static bool relay_lambda(Atom *fn);
static bool relay_closure(Atom *fn);

static Atom *written_arrow(TmMachine *m, Atom *name, Atom *arrow) {
    const TmDeclaration *d = tm_declaration(m->program, name);
    return d && !d->dependent && !d->schema && d->next == UINT32_MAX &&
        d->count == arrow->expr.len - 2 ? d->type : NULL;
}

/* A written domain constrains literals such as 4, which may be Nat or
 * Number. A function without a domain can instead learn it from 4. */
static unsigned contract_order(TmMachine *m, Atom *value, Atom *type) {
    if (!simple_arrow(type) || !atom_has_vars(type)) return 1;
    return (relay_lambda(value) && value->expr.len == 3) ||
        written_arrow(m, value, type) ? 0 : 2;
}

/* Read an ordinary function at the requested arity. Expand an equation
 * name under the same binders as a written lambda. Only the judgment
 * uses this reading, so the caller still receives its original value. */
static bool function_contract(TmMachine *m, Atom *arrow, Atom **body, Atom **type) {
    Arena *a = &m->arena;
    CettaExprLen count = arrow->expr.len - 2;
    bool named = (*body)->kind == ATOM_SYMBOL;
    Atom *domains = named && atom_has_vars(arrow) ? written_arrow(m, *body, arrow) : NULL;
    if (!domains) domains = arrow;
    if (named) {
        Atom **xs = work(m, (count + 1) * sizeof *xs);
        if (!xs) return false;
        xs[0] = *body;
        for (CettaExprLen i = 1; i <= count; ++i) {
            xs[i] = atom_expr2(a, atom_symbol(a, "idx"), atom_int(a, count - i));
            if (!xs[i]) return false;
        }
        *body = atom_expr(a, xs, count + 1);
    } else if (relay_lambda(*body) && (*body)->expr.len == 2 && atom_has_vars(arrow)) {
        /* Synthesis needs the domain inferred from the other operands. */
        *body = atom_expr3(a, (*body)->expr.elems[0], arrow->expr.elems[1], (*body)->expr.elems[1]);
    }
    *type = arrow->expr.elems[count + 1];
    for (CettaExprLen i = count; i; --i) {
        if (!*body || !*type) return false;
        if (named) *body = atom_expr3(a, atom_symbol(a, "Lam"), domains->expr.elems[i], *body);
        *type = atom_expr3(a, atom_symbol(a, "Pi"), arrow->expr.elems[i], *type);
    }
    return *body && *type;
}

static bool pending_check_current(TmMachine *m, const TmLiveReads *seen) {
    if (!seen->data && !seen->check) return true;
    if (!names_current(m, seen->names)) return false;
    if (seen->data) return seen->data->program == m->program &&
        space_theory_token_matches_live_space(seen->data->program->token, m->space);
    return relay_contract_check_current(seen->check, m->space);
}

static bool check_value(TmMachine *machine, TmBranch *branch, Atom *expected, Atom *answer,
                        const TmDeclaration *declaration, bool report, bool *fits,
                        Atom **exported, Atom **witness) {
    *fits = true;
    if (expected && atom_has_vars(expected)) {
        expected = bindings_apply_graph(&branch->bindings, &machine->arena, expected);
        if (!expected) return false;
    }
    if (machine->query.relay) {
        if (!expected || tm_named(expected, "Atom") || tm_named(expected, "%Undefined%"))
            return true;
        if (answer->kind == ATOM_VAR) return suspend_read(machine, branch, answer);
        Atom *subject = answer, *goal = expected;
        bool function = simple_arrow(expected) &&
            (answer->kind == ATOM_SYMBOL || relay_lambda(answer) || relay_closure(answer));
        if (function && !function_contract(machine, expected, &subject, &goal)) return false;
        bool infer = expected->kind == ATOM_VAR || (function && atom_has_vars(goal));
        uint32_t previous = machine->live ? branch->seen->rules.fixed.count : 0;
        bool broad = machine->live && branch->seen->rules.fixed.broad;
        SpaceTheoryReads *seen = machine->live ? &branch->seen->rules.fixed : NULL;
        bool resumable = seen && declaration && report && exported && !function && !infer &&
            !declaration->dependent && !declaration->schema && declaration->next == UINT32_MAX &&
            (!witness || declaration->count == 1) && !machine->transaction &&
            machine->home == machine->space && branch->collector == &machine->root;
        TmDataCheck *pending = resumable ? branch->seen->data : NULL;
        if (resumable && !pending_check_current(machine, branch->seen)) {
            Arena *a = &machine->arena;
            Atom *question = atom_expr3(a, atom_symbol(a, "type:check"), answer, goal);
            return question && contract_result(branch, atom_expr3(a, atom_symbol(a, "Residual"),
                atom_symbol(a, "stale-type-check"), question));
        }
        if (pending) *seen = pending->reads;
        RelayJudgment j = pending ? pending->first : resumable ?
            relay_judge_contract(machine->program, &machine->arena, &machine->episode,
                                 subject, goal, seen, &branch->seen->check) :
            relay_judge_record(machine->program, &machine->arena, &machine->episode,
                subject, infer ? NULL : goal, NULL,
                function ? RELAY_SOURCE : exported ? RELAY_CONTRACT : RELAY_SYNTHESIZE, NULL, seen);
        /* An interruption must roll back this instruction. In particular
         * a result check owns the frame that separates the value from its
         * consumer. Popping it on a fuel stop would deliver unchecked data. */
        if (j.outcome == CETTA_NIK_OUTCOME_INCOMPLETE) return false;
        if (j.declaration) {
            raise_error(machine, j.declaration, j.outcome == CETTA_NIK_OUTCOME_REFUTED ?
                "InvalidSignature" : "UnresolvedSignature");
            return true;
        }
        if (j.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT && !function && declaration &&
            !declaration->dependent && !declaration->schema) {
            /* The pending call has already recorded this lookup. Do
             * not turn the missing declaration into an irrevocable read. */
            SpaceTheoryReads *reads = machine->live && !branch->direct_miss ?
                &branch->seen->rules.fixed : NULL;
            TmContractView view = {machine, branch, reads};
            RelayDataCursor fields = pending ? pending->fields : (RelayDataCursor){0};
            CettaNikOutcomeV1 data = relay_data_contract(machine->program, machine->space,
                &machine->arena, &machine->episode, answer, expected, unmatched_application, &view,
                reads, resumable ? &fields : NULL);
            if (data == CETTA_NIK_OUTCOME_INCOMPLETE && fields.field &&
                machine->episode.completion == CETTA_EVAL_INCOMPLETE_FUEL) {
                if (!pending) pending = work(machine, sizeof *pending);
                if (!pending) return false;
                *pending = (TmDataCheck){machine->program, j, fields, *seen};
                branch->seen->data = pending;
            }
            if (data == CETTA_NIK_OUTCOME_ESTABLISHED) return true;
            if (data == CETTA_NIK_OUTCOME_INCOMPLETE) return false;
            j.outcome = data;
        }
        if (j.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT) {
            if (atom_has_vars(answer)) {
                CettaDelayService *inputs = NULL;
                if (!prepare_delay(machine, answer, true, &inputs)) return false;
                if (inputs) {
                    branch->delay = inputs;
                    suspend(machine, branch);
                    return true;
                }
            }
            *fits = false;
            if (!report) return true;
            Arena *a = &machine->arena;
            Atom *question = atom_expr3(a, atom_symbol(a, "type:check"), answer, expected);
            if (!question || !await_declaration(machine, branch, declaration, answer, question,
                                                 previous, broad)) return false;
            if (machine->active != branch) return true;
            return contract_result(branch, atom_expr3(a, atom_symbol(a, "Residual"),
                j.residual ? j.residual : atom_symbol(a, j.reason ? j.reason : "unknown"), question));
        }
        if (j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED) {
            if (!infer || match_atoms(goal, j.type, &branch->bindings, &machine->arena)) {
                if (exported && !function) *exported = j.normal;
                if (witness) *witness = function ? answer : j.witness ? j.witness : j.normal;
                return true;
            }
            if (tm_capacity_failed()) return false;
        }
        *fits = false;
        if (report) {
            branch->contract_error = true;
            return contract_result(branch, atom_error(&machine->arena, answer,
                atom_expr2(&machine->arena, atom_symbol(&machine->arena, "TypeMismatch"), expected)));
        }
        return true;
    }
    if (tm_type_demand(expected) != TM_DEMAND_VALUE) return true;
    if (answer->kind == ATOM_VAR) return suspend_read(machine, branch, answer);
    if ((tm_named(expected, "Expression") && answer->kind == ATOM_EXPR) ||
        (tm_named(expected, "Symbol") && answer->kind == ATOM_SYMBOL) ||
        (tm_named(expected, "Grounded") && answer->kind == ATOM_GROUNDED)) return true;
    Atom *actual = get_grounded_type(&machine->arena, answer);
    if (actual && atom_eq(actual, expected)) return true;
    /* An irreducible constructor application has the type derived from
     * its fields. Use the same derivations that get-type exposes. */
    Atom **types = NULL;
    uint32_t count = get_atom_types(machine->space, &machine->arena, answer, &types);
    if (tm_capacity_failed()) { free(types); return false; }
    if (count) actual = types[0];
    if (expected->kind == ATOM_VAR && actual) {
        free(types);
        return match_atoms(expected, actual, &branch->bindings, &machine->arena);
    }
    bool accepted = false;
    for (uint32_t i = 0; i < count; ++i) if (atom_eq(types[i], expected)) { accepted = true; break; }
    free(types);
    *fits = accepted;
    if (!accepted && report) machine->error = atom_error(&machine->arena, answer,
        atom_expr3(&machine->arena, atom_symbol(&machine->arena, "TypeMismatch"), expected,
            actual ? actual : atom_symbol(&machine->arena, "UnknownType")));
    return true;
}

/* One check per surviving arrow, one evaluation per operand. A type
 * mismatch is reported only when the last eligible arrow is refuted. */
static bool refine_arrows(TmMachine *machine, TmBranch *branch, TmArrow *arrows,
                          uint32_t position, TmArrow **survivors) {
    TmArrow *kept = NULL, **tail = &kept;
    for (TmArrow *it = arrows; it; it = it->next) {
        bool fits;
        Atom *expected = machine->query.relay ? it->type : it->type->expr.elems[position + 1];
        if (!check_value(machine, branch, expected, branch->value, it->declaration, !kept && !it->next, &fits,
                         machine->query.relay && !survivors ? &branch->value : NULL, NULL))
            return false;
        if (machine->active != branch || machine->error) return true;
        if (!fits) continue;
        if (!survivors) return true;
        if (!it->next) { *tail = it; break; }
        TmArrow *saved = work(machine, sizeof *saved);
        if (!saved) return false;
        saved->type = it->type;
        saved->declaration = it->declaration;
        *tail = saved;
        tail = &saved->next;
    }
    if (survivors) *survivors = kept;
    return true;
}

/* Evaluate operands once in the chosen order, then check against the
 * telescope in declaration order. The witness for an earlier slot, not
 * its written operand, is substituted into the remaining family. */
static bool relay_receive(TmMachine *m, TmBranch *b, Atom **input, TmArrow **arrows) {
    Atom *call = *input;
    TmArrow *accepted = NULL;
    TmArrow **tail = &accepted;
    bool overloaded = (*arrows)->next != NULL;
    for (TmArrow *it = *arrows; it; it = it->next) {
        Atom *remaining = it->type;
        Atom **fields = NULL;
        bool pi = it->declaration->dependent;
        bool fits = true;
        /* Only the order of checking changes. Operands have already run. */
        bool schema = !pi && it->declaration->schema;
        for (unsigned pass = 0; pass < (schema ? 3u : 1u) && fits; ++pass)
        for (uint32_t i = 0; i < b->code->arity; ++i) {
            Atom *expected = remaining->expr.elems[pi ? 1 : i + 1];
            Atom *received = call->expr.elems[i + 1];
            if (schema && contract_order(m, received, expected) != pass) continue;
            Atom *checked = received, *witness = received;
            if (!check_value(m, b, expected, received, it->declaration, !accepted && !it->next,
                             &fits, &checked, &witness)) return false;
            if (m->active != b || !b->code || m->error || m->episode.completion != CETTA_EVAL_COMPLETE) return true;
            if (!fits) break;
            if (checked != witness) {
                checked = overloaded ? witness :
                    relay_natural_argument(m->program, &m->arena, call, i+1, checked, witness);
                if (!checked) return false;
            }
            if (checked != received) {
                if (!fields) {
                    fields = work(m, call->expr.len * sizeof *fields);
                    if (!fields) return false;
                    memcpy(fields, call->expr.elems, call->expr.len * sizeof *fields);
                }
                fields[i + 1] = checked;
            }
            if (pi) {
                remaining = abt_subst(&m->program->binders, &m->arena, 0,
                                      witness, remaining->expr.elems[2]);
                if (!remaining) return false;
            }
        }
        if (!fits) continue;
        Atom *candidate = fields ? atom_expr(&m->arena, fields, call->expr.len) : call;
        if (!candidate) return false;
        if (accepted && !atom_eq(*input, candidate)) {
            raise_error(m, call, "AmbiguousArgumentConversion");
            return true;
        }
        *input = candidate;
        TmArrow *checked = work(m, sizeof *checked);
        if (!checked) return false;
        checked->declaration = it->declaration;
        checked->type = pi ? remaining : remaining->expr.elems[it->declaration->count + 1];
        *tail = checked;
        tail = &checked->next;
    }
    *arrows = accepted;
    return true;
}

static bool relay_judgment_head(Atom *head, uint32_t arity) {
    return (arity == 0 && tm_named(head, "type:declarations")) ||
        (arity == 1 && (tm_named(head, "type:infer") || tm_named(head, "type:normal") ||
            tm_named(head, "type:induction") || tm_named(head, "type:specialize") ||
            tm_named(head, "type:elaborate"))) ||
        (arity == 2 && (tm_named(head, "type:check") || tm_named(head, "type:uses") ||
            tm_named(head, "type:induction") || tm_named(head, "type:spine") ||
            tm_named(head, "type:levels"))) ||
        (arity == 3 && (tm_named(head, "type:equal") || tm_named(head, "type:uses") ||
            tm_named(head, "type:check"))) ||
        (arity == 4 && tm_named(head, "type:equal"));
}

static bool relay_eliminator(Atom *head, uint32_t arity) {
    return (arity >= 1 && tm_named(head, "Ref")) ||
        (arity == 6 && (tm_named(head, "J") || tm_named(head, "IndG"))) ||
        (arity == 2 && (tm_named(head, "Ann") || tm_named(head, "CodeApp"))) ||
        (arity == 1 && tm_named(head, "Unquote"));
}

/* Whether a part of Relay may take a call of this word for its own: its syntax,
 * or one of its libraries, whose words begin with the library's name. All other
 * calls are a matter for equations, operations and data alone. Every call and
 * every operand asks, so the machine remembers the answers. */
static bool relay_own_word(TmMachine *machine, const TmCode *code, const Atom *head) {
    if (!machine->query.relay || code->op != TM_CALL || !head || head->kind != ATOM_SYMBOL) return false;
    uint64_t name = atom_symbol_current_id(head);
    uint64_t *known = &machine->words[name % (sizeof machine->words / sizeof *machine->words)];
    if (*known >> 1 == name) return *known & 1;
    static const char *const libraries[] = {
        "__cetta_", "answers:", "document:", "float:", "inference:", "integer:", "list:",
        "mail:", "method:", "module:", "nik:", "scope:", "sequence:", "source:", "str:", "tf:",
        "tmetta:", "transform:", "tuple:", "type:", "vault:", "work:", "world:"
    };
    const char *text = symbol_bytes(g_symbols, (SymbolId)name);
    bool own = relay_syntax_word((SymbolId)name);
    for (size_t i = 0; !own && i < sizeof libraries / sizeof *libraries; ++i)
        own = !strncmp(text, libraries[i], strlen(libraries[i]));
    *known = name << 1 | own;
    return own;
}

static bool argument_is_value(TmMachine *machine, TmCode *code, Atom *head,
    const TmArrow *arrows, uint32_t position, const TmStrategy *strategy,
    uint32_t visit, const AbtSignatureEntry *binding) {
    TmCode *argument = code->children[position];
    if (machine->ready_call == code) return false;
    /* A binding field belongs to its object context. Marks inside it
     * are part of the body and take effect only after opening. */
    if (binding && binding->depths[position]) return false;
    if (strategy && strategy->capture && visit >= strategy->demanded) return false;
    bool own = relay_own_word(machine, code, head);
    if (own && (relay_judgment_head(head, code->arity) ||
        relay_eliminator(head, code->arity))) return false;
    /* A proposed rule, claim or proof is data even if it mentions an
     * effect. A producer may compute it first and pass a lexical slot. */
    if (own &&
        ((tm_named(head, "inference:admit") && code->arity == 1) ||
         ((tm_named(head, "inference:check") || tm_named(head, "inference:prove")) &&
          (code->arity == 3 || code->arity == 4) && (position == 1 || position == 2))))
        return false;
    if (own && code->arity == 3 && position == 2 &&
        tm_named(head, "work:replace")) return false;
    if (own && !code->authored && code->arity == 1 &&
        (tm_named(head, "search") || tm_named(head, "work:live"))) return false;
    if (code->op == TM_UNIFY && position >= 2) return false;
    if (argument->op == TM_HOLD) return false;
    if (argument->op == TM_RUN) return true;
    if (code->op == TM_EQUAL) return true;
    if (code->op == TM_UNIFY || code->op == TM_TYPE) return false;
    if (code->op == TM_EFFECT) return tm_named(head, "bind!") && position == 1;
    if (own && tm_named(head, "nik:check") && code->arity == 3)
        return false;
    /* A Relay type is not an implicit change of demand. */
    if (machine->program->relay) return !strategy || visit < strategy->demanded;
    bool all_held = arrows != NULL;
    for (const TmArrow *it = arrows; it; it = it->next) {
        TmDemand demand = it->declaration->parameters[position];
        if (demand == TM_DEMAND_VALUE) return true;
        if (demand == TM_DEMAND_DEFAULT) all_held = false;
    }
    if (all_held) return false;
    if (strategy) return visit < strategy->demanded;
    return primitive(head) != SYMBOL_ID_NONE || machine->eager;
}

/* While a module is imported, its target is read and written through the
 * import's work space, which the library publishes when the import completes;
 * a write to the target itself would be replaced by that publication. */
static Space *knowledge_space(TmMachine *machine, Atom *ref) {
    Space *local = transaction_local(machine->transaction, ref);
    if (local) return transaction_space(machine->transaction, local);
    Space *space = machine->query.relay && tm_named(ref, "&self") ? machine->space :
        ref && ref->kind == ATOM_GROUNDED && ref->ground.gkind == GV_SPACE
        ? ref->ground.ptr : ref ? resolve_space(machine->registry, ref) : NULL;
    space = cetta_library_import_execution_space(machine->context, space);
    return machine->transaction && space ? transaction_space(machine->transaction, space) : space;
}

typedef struct {
    Space *source, *prepared;
    SpaceReadToken version;
    bool changed;
} TmTransactionSpace;

struct TmTransaction {
    TmMachine *machine;
    TmBranch *branch;
    Atom *call;
    TmTransactionSpace *spaces;
    size_t len, cap;
    bool failed, pending;
    bool borrow_reads;
    TmCaptureSet common;
    TmCaptureSet *extensions;
    size_t extension_count;
    /* A delegated step has no ambient Space or evaluator authority. */
    Space *only;
    /* A whole-slot contraction is a stable deletion followed by makes.
     * An aggregate or partial edit does not furnish that evidence. */
    CettaIndex *removed;
    size_t removed_len;
    bool opaque;
};

static Space *transaction_local(TmTransaction *transaction, Atom *ref) {
    return transaction && transaction->only && tm_named(ref, "world:here") ?
        transaction->only : NULL;
}

/* ── Stored atoms ─────────────────────────────────────────────────────────
 * A stored atom's variables have one of two roles, fixed when the atom is
 * built.  A private variable belongs to the atom: every read opens all of
 * them in one fresh frame, so occurrences of one variable stay one variable
 * within the read, and no read is coupled to another.  A capture keeps its
 * identity: it names a cell of the runtime's capture world, and every read
 * sees the value committed to that cell.  The role is the identity's
 * namespace (the capture epoch), so it survives every representation of the
 * atom.  An ordinary write captures nothing; (capture (V ...) ATOM) captures
 * the unknowns of V ... . */

static bool tm_captured(const struct CettaTmettaRuntime *world, VarId id) {
    return id.epoch.word == world->capture_epoch.word;
}

static bool capture_contains(const TmCaptureSet *set, VarId name) {
    return cetta_var_index_find_records(&set->index, set->names, sizeof *set->names,
        set->len, name) != SIZE_MAX;
}

static bool capture_insert(TmCaptureSet *set, VarId name) {
    if (set->len == set->capacity) {
        if (set->capacity > SIZE_MAX / (2 * sizeof *set->names)) return false;
        size_t capacity = set->capacity ? set->capacity * 2 : 8;
        VarId *names = cetta_realloc(set->names, capacity * sizeof *names);
        if (!names) return false;
        set->names = names;
        set->capacity = capacity;
    }
    set->names[set->len] = name;
    if (!cetta_var_index_note_records(&set->index, set->names, sizeof *set->names, set->len + 1u))
        return false;
    ++set->len;
    return true;
}

typedef struct {
    struct CettaTmettaRuntime *world;
    TmCaptureSet *names;
} TmCaptureScan;

static bool collect_capture(const Atom *node, void *context) {
    TmCaptureScan *scan = context;
    if (node->kind != ATOM_VAR || !tm_captured(scan->world, node->var_id) ||
        capture_contains(scan->names, node->var_id))
        return false;
    return !capture_insert(scan->names, node->var_id);
}

static bool capture_dependency(TmMachine *machine, TmCaptureSet *set,
                               const Atom *term, bool follow) {
    TmCaptureScan scan = {tm_world(machine), set};
    if (!atom_has_vars(term) || !scan.world->captured) return true;
    size_t first = set->len;
    bool complete = false;
    if (atom_graph_any_checked(term, collect_capture, NULL, &scan, SIZE_MAX, &complete) || !complete)
        return false;
    for (size_t i = first; follow && i < set->len; ++i) {
        BindingValue known = bindings_lookup_value_id(&scan.world->captures, set->names[i]);
        if (atom_has_vars(known.skeleton) &&
            (atom_graph_any_checked(known.skeleton, collect_capture, NULL, &scan, SIZE_MAX, &complete) ||
             !complete))
            return false;
    }
    return true;
}

/* The complete schema of an opened frame of COUNT slots, shared by every
 * opening of that size: slot i is source identity i + 1. */
static BindingsFrameSchema *tm_slot_schema(struct CettaTmettaRuntime *world, uint32_t count) {
    if (count >= world->slot_schema_cap) {
        if (count == UINT32_MAX) return NULL;
        uint32_t cap = world->slot_schema_cap ? world->slot_schema_cap : 8;
        while (cap <= count && cap <= UINT32_MAX / 2u) cap *= 2;
        if (cap <= count) cap = count + 1u;
        BindingsFrameSchema **schemas = realloc(world->slot_schemas, cap * sizeof *schemas);
        if (!schemas) return NULL;
        memset(schemas + world->slot_schema_cap, 0, (cap - world->slot_schema_cap) * sizeof *schemas);
        world->slot_schemas = schemas;
        world->slot_schema_cap = cap;
    }
    if (!world->slot_schemas[count]) {
        VarId *ids = malloc(count * sizeof *ids);
        Atom **variables = malloc(count * sizeof *variables);
        bool ok = ids && variables;
        for (uint32_t i = 0; ok && i < count; ++i) {
            ids[i] = var_id_from_base((uint64_t)i + 1);
            variables[i] = slot_variable(&world->knowledge, i, ids[i]);
            ok = variables[i] != NULL;
        }
        world->slot_schemas[count] = ok ? bindings_frame_schema_new_presented(ids, variables, count) : NULL;
        free(ids);
        free(variables);
    }
    return world->slot_schemas[count];
}

/* Captures use the committed substitution, including aliases reached
 * through values of other captures. Private variables of stored atoms
 * have disjoint ids. */
static Atom *tm_resolve_captures(TmMachine *machine, Atom *term) {
    if (!term || !atom_has_vars(term)) return term;
    Bindings *known = &tm_world(machine)->captures;
    return bindings_has_bound_values(known)
        ? bindings_apply_graph(known, &machine->arena, term) : term;
}

typedef struct {
    TmMachine *machine;
    struct CettaTmettaRuntime *world;
    CettaFrameIdentity epoch;
    CettaVarMap slots;
    bool number_slots;
} TmOpening;

static Atom *opening_slot(Arena *arena, Atom *variable, uint32_t ordinal, void *context) {
    TmOpening *opening = context;
    if (!ordinal || (ordinal == 1u &&
        !cetta_frame_identity_scope_try(&opening->machine->frames, &opening->epoch))) return NULL;
    VarId id = var_epoch_id(var_id_from_base(ordinal), opening->epoch);
    return opening->number_slots ? slot_variable(arena, ordinal - 1, id) :
        atom_var_like(arena, variable, id);
}

static Atom *open_variable(Arena *arena, Atom *variable, void *context) {
    TmOpening *opening = context;
    if (opening->world && tm_captured(opening->world, variable->var_id)) return variable;
    return cetta_var_map_get_or_add(&opening->slots, arena, variable, opening_slot, opening);
}

/* Repeated occurrences of a variable share a fresh name within one copy.
 * A space read also preserves the identities of explicit captures. */
static Atom *open_variant(TmMachine *machine, Bindings *bindings, Atom *source, bool keep_captures,
                          bool number_slots) {
    if (!source || !atom_has_vars(source)) return source;
    struct CettaTmettaRuntime *world = tm_world(machine);
    TmOpening opening = {.machine = machine, .world = keep_captures ? world : NULL,
                         .number_slots = number_slots};
    cetta_var_map_init(&opening.slots);
    Atom *opened = cetta_atom_rewrite_vars(&machine->arena, source, open_variable, &opening, true);
    uint32_t count = opening.slots.len;
    cetta_var_map_free(&opening.slots);
    if (!opened) return NULL;
    if (count) {
        BindingsFrameSchema *schema = tm_slot_schema(world, count);
        /* Retain the frame for collection readback. This scope is outside
         * the ordinary lexical chain and needs no syntax lookup vector. */
        TmScope *scope = schema ? scope_view(machine, NULL, schema, NULL, NULL) : NULL;
        if (!scope || !bindings_register_complete_frame_schema(bindings, schema, opening.epoch))
            return NULL;
        scope->identity = opening.epoch;
        scope->collector = machine->active ? machine->active->collector : &machine->root;
    }
    return opened;
}

static Atom *fresh_variant(TmMachine *machine, Bindings *bindings, Atom *source, bool keep_captures) {
    return open_variant(machine, bindings, source, keep_captures, false);
}

static Atom *open_stored_atom(TmMachine *machine, Bindings *bindings, Atom *stored, bool persistent) {
    if (!stored) return NULL;
    Atom *source = persistent ? stored : atom_deep_copy(&machine->arena, stored);
    if (machine->query.relay)
        source = relay_record_view(&machine->program->binders, &machine->arena, source);
    if (!source || tm_capacity_failed()) return NULL;
    return fresh_variant(machine, bindings, tm_resolve_captures(machine, source), true);
}

typedef struct {
    const TmCaptureSet *captures;
    CettaVarMap slots;
    bool keeps_captures;
} TmCanon;

static Atom *private_slot(Arena *arena, Atom *variable, uint32_t ordinal, void *context) {
    (void)context;
    return ordinal ? atom_var_like(arena, variable, var_id_from_base(ordinal)) : NULL;
}

static Atom *canon_variable(Arena *arena, Atom *variable, void *context) {
    TmCanon *canon = context;
    if (capture_contains(canon->captures, variable->var_id)) {
        canon->keeps_captures = true;
        return variable;
    }
    return cetta_var_map_get_or_add(&canon->slots, arena, variable, private_slot, NULL);
}

/* (capture (V ...) ATOM) names the identities that ATOM keeps. */
static bool tm_capture_form(Atom *atom, Atom **names, Atom **body) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3 ||
        !tm_named(atom->expr.elems[0], "capture") || atom->expr.elems[1]->kind != ATOM_EXPR)
        return false;
    *names = atom->expr.elems[1];
    *body = atom->expr.elems[2];
    return true;
}

typedef struct {
    TmMachine *machine;
    Bindings *bindings;
} TmCapturing;

static Atom *capture_variable(Arena *arena, Atom *variable, void *context) {
    TmCapturing *capturing = context;
    struct CettaTmettaRuntime *world = tm_world(capturing->machine);
    if (tm_captured(world, variable->var_id) ||
        bindings_lookup_value_id(capturing->bindings, variable->var_id).skeleton)
        return variable;
    VarId name = var_epoch_id(fresh_var_id(), world->capture_epoch);
    Atom *capture = atom_var_with_literal(arena, "captured", name);
    world->captured = true;
    return capture && bindings_add_var(capturing->bindings, variable, capture) ? variable : NULL;
}

/* Capturing promotes only the explicitly listed unknowns, retaining aliases
 * in the writer. Allocating a name here installs no public knowledge. */
static Atom *tm_capture_unknowns(TmMachine *machine, Bindings *bindings, Atom *term) {
    Atom *resolved = bindings_apply_graph(bindings, &machine->arena, term);
    if (!resolved || !atom_has_vars(resolved)) return resolved;
    TmCapturing capturing = {.machine = machine, .bindings = bindings};
    if (!cetta_atom_rewrite_vars(&machine->arena, resolved, capture_variable, &capturing, true))
        return NULL;
    return bindings_apply_graph(bindings, &machine->arena, resolved);
}

/* An ordinary atom schematizes every unbound variable, even a variable
 * captured by a different atom. Only the explicit list chooses captures. */
static Atom *tm_stored_form(TmMachine *machine, Bindings *bindings, Atom *atom, bool adding,
                            bool *keeps_captures) {
    TmCaptureSet captures = {0};
    Atom *names, *body;
    if (tm_capture_form(atom, &names, &body)) {
        names = adding ? tm_capture_unknowns(machine, bindings, names)
            : bindings_apply_graph(bindings, &machine->arena, names);
        if (!names) return NULL;
        names = tm_resolve_captures(machine, names);
        if (!names) return NULL;
        atom = bindings_apply_graph(bindings, &machine->arena, body);
        if (!atom) return NULL;
    } else {
        names = NULL;
    }
    atom = tm_resolve_captures(machine, atom);
    if (!atom || !atom_has_vars(atom)) { *keeps_captures = false; return atom; }
    bool ok = capture_dependency(machine, &captures, names, false);
    TmCanon canon = {.captures = &captures};
    cetta_var_map_init(&canon.slots);
    Atom *stored = !ok ? NULL : captures.len
        ? cetta_atom_rewrite_vars(&machine->arena, atom, canon_variable, &canon, true)
        : cetta_compile_frame_syntax(&machine->arena, atom, &canon.slots);
    cetta_var_map_free(&canon.slots);
    *keeps_captures = canon.keeps_captures;
    capture_set_free(&captures);
    return stored;
}

static bool tm_admit_stored(Space *space, Arena *arena, Atom *stored, bool keeps_captures) {
    return (keeps_captures || (space_is_set(space) && atom_has_vars(stored)))
        ? space_admit_scoped_atom(space, arena, stored)
        : space_admit_atom_from_source_arena(space, NULL, arena, stored);
}

static bool capture_node(const Atom *node, void *context) {
    return node->kind == ATOM_VAR && tm_captured(context, node->var_id);
}

/* Withdrawal is by variant, never unification. In particular a public
 * capture is not a private variable that another caller can rename. */
static int same_record(TmMachine *m, Arena *scratch, Atom *row, Atom *key, bool captures) {
    if (!row) return -1;
    if (atom_eq(row, key)) return 1;
    if (!scratch) return 0;
    Atom *visible = relay_record_view(&m->program->binders, scratch, row);
    if (!visible || tm_capacity_failed()) return -1;
    if (visible != row && atom_eq(visible, key)) return 1;
    if (captures || !atom_has_vars(visible) || !atom_has_vars(key)) return 0;
    bool complete = false;
    if (atom_graph_any_checked(visible, capture_node, NULL, tm_world(m), SIZE_MAX, &complete))
        return 0;
    if (!complete) return -1;
    bool same = atom_alpha_eq(visible, key);
    return tm_capacity_failed() ? -1 : (int)same;
}

/* The selected position, not a normalized copy, identifies the
 * occurrence. Reclaim comparison syntax without resetting the VM. */
static int find_record(TmMachine *m, Space *space, Atom *key, bool captures, CettaIndex *at) {
    Arena scratch;
    ArenaMark start = {0};
    bool scoped = m->query.relay;
    if (scoped) {
        if (!arena_try_init_detached(&scratch)) return -1;
        start = arena_mark(&scratch);
    }
    int status = 0;
    CettaCount length = space_length64(space);
    for (CettaIndex i = 0; i < length; ++i) {
        status = same_record(m, scoped ? &scratch : NULL, space_get_at64(space, i), key, captures);
        if (tm_capacity_failed()) { status = -1; break; }
        if (status) { *at = i; break; }
        if (scoped) arena_reset(&scratch, start);
    }
    if (scoped) arena_free(&scratch);
    return status;
}

/* A selected footprint is accounted for only at commit preparation. The
 * enumeration and guards may have opened many rejected occurrences. */
static bool transaction_selected_occurrence(void *context, Atom *stored, size_t extension) {
    if (!atom_has_vars(stored)) return true;
    TmTransaction *transaction = context;
    TmCaptureSet *selected = &transaction->common;
    if (extension != SIZE_MAX) {
        if (extension >= transaction->extension_count) {
            size_t count = extension + 1;
            if (count > SIZE_MAX / sizeof *transaction->extensions) return false;
            TmCaptureSet *sets = cetta_realloc(transaction->extensions, count * sizeof *sets);
            if (!sets) return false;
            memset(sets + transaction->extension_count, 0,
                   (count - transaction->extension_count) * sizeof *sets);
            transaction->extensions = sets;
            transaction->extension_count = count;
        }
        selected = &transaction->extensions[extension];
    }
    return capture_dependency(transaction->machine, selected, stored, true);
}

/* Stage a compatible extension of the committed image. The copy session
 * keeps sharing across every told value, including values of other captures. */
static int stage_capture_tells(TmMachine *machine, const TmCaptureSet *selected,
    Bindings *answer, Bindings *staged, AtomDeepCopySession *copy, bool *changed) {
    for (size_t i = 0; i < selected->len; ++i) {
        VarId name = selected->names[i];
        if (!bindings_lookup_value_id(answer, name).skeleton) continue;
        Atom *variable = atom_var_with_literal(&machine->arena, "captured", name);
        Atom *value = !variable ? NULL : copy
            ? tm_capture_unknowns(machine, answer, variable)
            : bindings_apply_graph(answer, &machine->arena, variable);
        if (!value) return -1;
        if (value->kind == ATOM_VAR && var_id_eq(value->var_id, name)) continue;
        Atom *old = bindings_apply_graph(staged, &machine->arena, variable);
        Atom *resolved = bindings_apply_graph(staged, &machine->arena, value);
        if (!old || !resolved) return -1;
        if (atom_eq(old, resolved)) continue;
        Atom *owned = copy ? atom_deep_copy_session_copy(copy, value) : value;
        if (!owned) return -1;
        if (!bindings_add_var_owned(staged, variable, owned))
            return tm_capacity_failed() ? -1 : 0;
        *changed = true;
    }
    return 1;
}

static void clear_capture_footprint(TmTransaction *transaction) {
    capture_set_free(&transaction->common);
    for (size_t i = 0; i < transaction->extension_count; ++i)
        capture_set_free(&transaction->extensions[i]);
    free(transaction->extensions);
    transaction->extensions = NULL;
    transaction->extension_count = 0;
}

static int stage_selected_tells(TmTransaction *transaction, Bindings *known, size_t extension,
    Bindings *staged, AtomDeepCopySession *copy, bool *changed) {
    int status = stage_capture_tells(transaction->machine, &transaction->common, known,
        staged, copy, changed);
    if (status == 1 && extension < transaction->extension_count)
        status = stage_capture_tells(transaction->machine, &transaction->extensions[extension], known,
            staged, copy, changed);
    return status;
}

static int transaction_compatible_publications(void *context, Atom *const *publications, size_t count) {
    TmTransaction *transaction = context;
    TmMachine *machine = transaction->machine;
    int status = capture_dependency(machine, &transaction->common, transaction->call, true) ? 1 : -1;
    bool captures = transaction->common.len != 0u;
    for (size_t i = 0; !captures && i < transaction->extension_count; ++i)
        captures = transaction->extensions[i].len != 0u;
    if (status == 1 && captures) {
        Bindings probe;
        bindings_init(&probe);
        if (!bindings_clone(&probe, &tm_world(machine)->captures)) status = -1;
        for (size_t i = 0; status == 1 && i < count; ++i) {
            Atom *packet = publications[i];
            Bindings known;
            bindings_init(&known);
            bool changed = false;
            if (packet->kind != ATOM_EXPR || packet->expr.len != 3 ||
                !bindings_restore_captured_value(packet->expr.elems[2], &known))
                status = -1;
            else
                status = stage_selected_tells(transaction, &known, i, &probe, NULL, &changed);
            bindings_free(&known);
        }
        bindings_free(&probe);
    }
    clear_capture_footprint(transaction);
    if (status < 0) {
        transaction->failed = true;
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    return status;
}

static int transaction_open_atom(void *context, Arena *arena, BindingsBuilder *builder,
    Atom *stored, Atom **opened) {
    (void)arena;
    TmTransaction *transaction = context;
    Bindings next;
    bindings_init(&next);
    bool copied = bindings_clone(&next, bindings_builder_bindings(builder));
    *opened = copied ? open_stored_atom(transaction->machine, &next, stored, false) : NULL;
    bool ok = *opened && bindings_builder_try_merge(builder, &next);
    bindings_free(&next);
    if (!ok) {
        transaction->failed = true;
        transaction->machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    return ok ? 1 : -1;
}

static int transaction_unify(void *context, Arena *arena, BindingsBuilder *builder,
    Atom *left, Atom *right) {
    (void)arena;
    TmTransaction *transaction = context;
    TmMachine *machine = transaction->machine;
    Bindings next;
    bindings_init(&next);
    Atom *owned_left = atom_deep_copy(&machine->arena, left);
    Atom *owned_right = atom_deep_copy(&machine->arena, right);
    int decision = owned_left && owned_right && bindings_clone(&next, bindings_builder_bindings(builder)) ?
        match_data(machine, &next, owned_left, owned_right) : -1;
    if (decision == 1 && !bindings_builder_try_merge(builder, &next)) decision = -1;
    if (decision == 2) {
        transaction->pending = true;
        transaction->branch->residual = bindings_capture_value(&machine->arena, &next);
        if (!transaction->branch->residual) decision = -1;
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_SUSPENDED;
    }
    if (decision < 0) {
        transaction->failed = true;
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    bindings_free(&next);
    return decision;
}

static Atom *transaction_capture(void *context, Arena *arena, Atom *publication,
    const Bindings *bindings) {
    (void)context;
    Atom *knowledge = bindings_capture_value(arena, bindings);
    return knowledge ? atom_expr3(arena, atom_symbol(arena, "tmetta:publication"), publication, knowledge) : NULL;
}

static Space *transaction_view(TmTransactionSpace *entry) {
    return entry->prepared ? entry->prepared : entry->source;
}

/* A pure match can borrow the entry bag through selection. The first
 * write still goes into a separate image, never into that reader. */
static Space *transaction_write(TmTransaction *t, Space *view) {
    for (size_t i = 0; i < t->len; ++i) {
        TmTransactionSpace *entry = &t->spaces[i];
        if (transaction_view(entry) != view) continue;
        if (!entry->prepared && space_read_token_matches_live_space(entry->version, entry->source))
            entry->prepared = space_heap_clone_shallow(entry->source);
        if (entry->prepared) return entry->prepared;
        break;
    }
    t->failed = true;
    return NULL;
}

static Space *transaction_space(TmTransaction *transaction, Space *source) {
    if (transaction->only && source != transaction->only) {
        raise_error(transaction->machine, transaction->call, "ForeignSpace");
        transaction->failed = true;
        return NULL;
    }
    for (size_t i = 0; i < transaction->len; ++i)
        if (transaction->spaces[i].source == source || transaction->spaces[i].prepared == source)
            return transaction_view(&transaction->spaces[i]);
    if (transaction->len == transaction->cap) {
        size_t cap = transaction->cap ? transaction->cap * 2 : 4;
        TmTransactionSpace *spaces = realloc(transaction->spaces, cap * sizeof *spaces);
        if (!spaces) { transaction->failed = true; return NULL; }
        transaction->spaces = spaces;
        transaction->cap = cap;
    }
    SpaceReadToken version = space_read_token(source);
    if (transaction->borrow_reads && space_plan_is_bag(source) &&
        source->match_backend.kind == SPACE_ENGINE_NATIVE && !source->overlay_base &&
        !space_has_dependencies(source) && !space_imported_length(source) &&
        !space_dense_facts(source) && !space_reads_type_evidence(source)) {
        transaction->spaces[transaction->len++] = (TmTransactionSpace){source, NULL, version, false};
        return source;
    }
    Space *prepared = space_heap_clone_shallow(source);
    if (!prepared) { transaction->failed = true; return NULL; }
    transaction->spaces[transaction->len++] = (TmTransactionSpace){source, prepared, version, false};
    return prepared;
}

static Atom *transaction_error(TmTransaction *transaction, Atom *source, const char *reason) {
    transaction->failed = true;
    return atom_error(&transaction->machine->arena, source,
        atom_symbol(&transaction->machine->arena, reason));
}

static bool transaction_resolve(void *context, Atom *ref, Space **result) {
    TmTransaction *transaction = context;
    *result = knowledge_space(transaction->machine, ref);
    if (!*result && ref && ref->kind == ATOM_VAR) transaction->pending = true;
    return *result != NULL;
}

/* A selected equation or declaration changes the theory. Data-only marks
 * cannot express that edit. Contract those positions in the stable order. */
static int remove_selected(Space *space, const CettaIndex *positions, size_t count) {
    if (!count) return 1;
    if (positions[0] < space_imported_length(space)) return 0;
    if (space_remove_logical_positions(space, positions, count)) return 1;
    if (tm_capacity_failed()) return -1;
    CettaCount length = space_length64(space);
    if (positions[count - 1] >= length) return 0;
    uint8_t *mask = cetta_fallible_calloc((size_t)length, 1);
    if (!mask) return -1;
    for (size_t i = 0; i < count; ++i) mask[positions[i]] = 1;
    CettaCount removed = 0;
    bool ok = space_remove_occurrence_mask_stable(space, mask, length, &removed);
    free(mask);
    return ok && removed == count ? 1 : tm_capacity_failed() ? -1 : 0;
}

static int compare_positions(const void *p, const void *q) {
    CettaIndex a = *(const CettaIndex *)p, b = *(const CettaIndex *)q;
    return (a > b) - (a < b);
}

/* Check the same logical positions before contraction, including when
 * the first write materializes the private image. */
static Atom *transaction_take_selected(void *context, const CettaTransformSelection *batch,
                                       size_t count) {
    TmTransaction *transaction = context;
    CettaIndex *positions = work(transaction->machine, count * sizeof *positions);
    if (!positions) return transaction_error(transaction, transaction->call, "CapacityExhausted");
    size_t selected = 0;
    for (size_t i = 0; i < transaction->len; ++i) {
        TmTransactionSpace *entry = &transaction->spaces[i];
        Space *space = transaction_view(entry);
        size_t used = 0;
        for (size_t j = 0; j < count; ++j) {
            if (batch[j].space != space) continue;
            CettaIndex at = batch[j].position;
            Atom *stored = at < space_length64(space) ? space_get_at64(space, at) : NULL;
            if (!stored || !atom_eq(stored, batch[j].stored))
                return transaction_error(transaction, transaction->call, "TransformReadViewInvalidated");
            positions[used++] = at;
        }
        if (!used) continue;
        qsort(positions, used, sizeof *positions, compare_positions);
        for (size_t j = 1; j < used; ++j)
            if (positions[j] == positions[j - 1])
                return transaction_error(transaction, transaction->call, "TransformTakeRefused");
        space = transaction_write(transaction, space);
        if (!space) return transaction_error(transaction, transaction->call, "TransformReadViewInvalidated");
        int removed = remove_selected(space, positions, used);
        if (removed != 1) return transaction_error(transaction, transaction->call,
            removed < 0 ? "CapacityExhausted" : "TransformTakeRefused");
        if (transaction->only) {
            if (transaction->removed_len) transaction->opaque = true;
            transaction->removed = positions;
            transaction->removed_len = used;
        }
        entry->changed = true;
        selected += used;
    }
    return selected == count ? NULL :
        transaction_error(transaction, transaction->call, "TransformTakeRefused");
}

static Atom *transaction_take(void *context, Atom *ref, Atom *atom, size_t copies) {
    TmTransaction *transaction = context;
    transaction->opaque = true;
    Space *space = knowledge_space(transaction->machine, ref);
    if (!space) return transaction_error(transaction, ref, "ExpectedKnowledgeSpace");
    space = transaction_write(transaction, space);
    if (!space) return transaction_error(transaction, ref, "TransformReadViewInvalidated");
    CettaIndex *positions = copies ? malloc(copies * sizeof *positions) : NULL;
    if (copies && !positions) return transaction_error(transaction, atom, "CapacityExhausted");
    size_t found = 0;
    CettaCount count = space_length64(space);
    for (CettaIndex i = 0; i < count && found < copies; ++i)
        if (atom_eq(space_get_at64(space, i), atom)) positions[found++] = i;
    int removed = found == copies ? remove_selected(space, positions, found) : 0;
    free(positions);
    if (removed < 0) return transaction_error(transaction, atom, "CapacityExhausted");
    if (!removed) return transaction_error(transaction, atom, "TransformTakeRefused");
    for (size_t i = 0; i < transaction->len; ++i)
        if (transaction->spaces[i].prepared == space) transaction->spaces[i].changed = true;
    return NULL;
}

static Atom *transaction_remove(void *context, Atom *ref, Atom *atom) {
    return transaction_take(context, ref, atom, 1);
}

/* ATOM is already in stored form (prepare_transform_outputs). */
static Atom *transaction_add(void *context, Atom *ref, Atom *atom) {
    TmTransaction *transaction = context;
    TmMachine *machine = transaction->machine;
    Space *space = knowledge_space(machine, ref);
    if (space) space = transaction_write(transaction, space);
    bool complete = true;
    bool captures = atom_has_vars(atom) &&
        atom_graph_any_checked(atom, capture_node, NULL, tm_world(machine), SIZE_MAX, &complete);
    if (!complete || !space || !tm_admit_stored(space, &machine->arena, atom, captures))
        return transaction_error(transaction, atom, "TransformMakeRefused");
    for (size_t i = 0; i < transaction->len; ++i)
        if (transaction->spaces[i].prepared == space)
            transaction->spaces[i].changed = true;
    return NULL;
}

static bool transaction_spend(void *context, uint64_t units) {
    TmTransaction *transaction = context;
    if (eval_native_interrupted()) {
        transaction->machine->episode.completion = tm_capacity_failed() ?
            CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
        return false;
    }
    return !transaction->failed && cetta_eval_episode_step(&transaction->machine->episode, units);
}

static bool transaction_evaluate_bound(void *context, Arena *arena, Atom *expression,
    const Bindings *bindings, Atom *variables, Atom ***results, Atom ***givens,
    size_t *len, Atom **error) {
    TmTransaction *transaction = context;
    TmMachine *machine = transaction->machine;
    AnswerBank answers;
    if (transaction->only) {
        *results = NULL;
        *len = 0;
        if (givens) *givens = NULL;
        raise_error(machine, transaction->call, "DelegatedEvaluation");
        *error = machine->error;
        return false;
    }
    answer_bank_init(&answers);
    CettaEvalEpisode episode;
    CettaCallOutcome outcome = evaluate(machine->context, machine->space, machine->registry,
        arena, expression, -1, bindings, machine, TM_WITH_BINDINGS, &answers, &episode, NULL);
    *results = NULL; *len = 0; *error = NULL;
    if (givens) *givens = NULL;
    bool ok = outcome.kind != CETTA_CALL_RAISED && outcome.kind != CETTA_CALL_INTERRUPTED;
    if (outcome.kind == CETTA_CALL_RAISED) *error = outcome.term;
    if (outcome.kind == CETTA_CALL_SUSPENDED) transaction->pending = true;
    if (answers.len) {
        *results = malloc(answers.len * sizeof **results);
        if (givens && variables) *givens = malloc(answers.len * sizeof **givens);
        if (!*results || (givens && variables && !*givens)) ok = false;
        for (CettaIndex i = 0; ok && i < answers.len; ++i) {
            const AnswerRecord *record = answer_bank_get(&answers, i);
            Atom *result = bindings_apply_graph((Bindings *)&record->bindings, arena, record->result);
            (*results)[i] = result ? atom_deep_copy(arena, result) : NULL;
            ok = (*results)[i] != NULL;
            if (givens && variables) {
                Atom *given = bindings_apply_graph((Bindings *)&record->bindings, arena, variables);
                (*givens)[i] = given ? atom_deep_copy(arena, given) : NULL;
                ok = ok && (*givens)[i] != NULL;
            }
        }
    }
    if (ok) *len = answers.len;
    else if (!*error && episode.completion == CETTA_EVAL_COMPLETE) transaction->failed = true;
    answer_bank_free(&answers);
    return ok;
}

static bool transaction_evaluate(void *context, Arena *arena, Atom *expression,
    Atom ***results, size_t *len, Atom **error) {
    TmTransaction *transaction = context;
    return transaction_evaluate_bound(context, arena, expression,
        &transaction->branch->bindings, NULL, results, NULL, len, error);
}

static CettaTransformOutcome transaction_decide(void *context, Arena *arena,
    const CettaTransformFiring *firing, Atom **error) {
    if (firing->principal || firing->expected_count != 1 || !firing->port_count ||
        firing->check_count || firing->equation_count != firing->port_count ||
        firing->port_count > SIZE_MAX / sizeof(CettaTransformPort))
        return CETTA_TRANSFORM_DECLINED;
    Atom *packet = firing->expected[0];
    if (packet->kind != ATOM_EXPR || packet->expr.len != 3 ||
        !tm_named(packet->expr.elems[0], "tmetta:publication"))
        return CETTA_TRANSFORM_DECLINED;
    Atom *payload = packet->expr.elems[1];
    if (atom_has_vars(payload) || !atom_eq(payload, firing->publication))
        return CETTA_TRANSFORM_DECLINED;
    size_t count = firing->port_count;
    for (size_t i = 0; i < count; ++i) {
        const CettaTransformPort *port = &firing->ports[i];
        if (!port->space || atom_has_vars(port->receipt) ||
            !atom_eq(port->pattern, port->receipt))
            return CETTA_TRANSFORM_DECLINED;
    }
    CettaTransformPort *ports = arena_alloc(arena, count * sizeof *ports);
    if (!ports) return CETTA_TRANSFORM_DECLINED;
    memcpy(ports, firing->ports, count * sizeof *ports);
    for (size_t i = 0; i < count; ++i) ports[i].exact = true;
    /* The carrier checks the payload and exact occurrences. The common
     * commit publishes the original packet, including the captured store. */
    CettaTransformFiring projected = *firing;
    projected.ports = ports;
    projected.expected = &payload;
    return cetta_transform_tcalc_decide(context, arena, &projected, error);
}

typedef struct {
    Bindings bindings;
    AtomDeepCopySession *copy;
    bool changed;
    bool refused;
} TmCaptureCommit;

static bool prepare_capture_bindings(TmTransaction *transaction, TmCaptureCommit *commit,
                                     Bindings *known, size_t extension) {
    if (!commit->copy) return true;
    int status = stage_selected_tells(transaction, known, extension, &commit->bindings,
        commit->copy, &commit->changed);
    commit->refused = status == 0;
    return status == 1;
}

/* Solving one extension can bind a variable differently from another.
 * Its normalized makes and saved answer use that extension's image. */
static bool prepare_transform_outputs(TmTransaction *transaction, Atom *call,
    Atom *publications, Atom *extension_basis, Bindings *next, AnswerBank *made,
    TmCaptureCommit *commit, const TmTransform *run) {
    TmMachine *machine = transaction->machine;
    Atom **args = call->expr.elems;
    Atom *destination = call->expr.len == 5 ? args[4] : args[1];
    bool comma = args[3]->kind == ATOM_EXPR && args[3]->expr.len && tm_named(args[3]->expr.elems[0], ",");
    if (extension_basis && (!bindings_restore_captured_value(extension_basis, next) ||
        !prepare_capture_bindings(transaction, commit, next, SIZE_MAX))) return false;
    for (CettaExprIndex i = 0; i < publications->expr.len; ++i) {
        Atom *packet = publications->expr.elems[i];
        Bindings known;
        bindings_init(&known);
        if (packet->kind != ATOM_EXPR || packet->expr.len != 3 ||
            !tm_named(packet->expr.elems[0], "tmetta:publication")) {
            raise_error(machine, call, "MalformedTransformPublication");
            return false;
        }
        if (!bindings_restore_captured_value(packet->expr.elems[2], &known)) return false;
        Atom *payload = packet->expr.elems[1];
        int matched = match_data(machine, &known, call, payload->expr.elems[1]);
        if (matched != 1) {
            bindings_free(&known);
            if (matched == 0) raise_error(machine, call, "TransformBindingMismatch");
            transaction->pending = matched > 1;
            return false;
        }
        Atom *makes = payload->expr.elems[2];
        CettaExprLen count = comma ? makes->expr.len - 1 : 1;
        bool ok = prepare_capture_bindings(transaction, commit, &known, i);
        if (run && !run->target) {
            /* The continuation owns the written body. Deliver its binding
             * image once, even if a value bound here looks like a call. */
            Atom *unit = atom_unit(&machine->arena);
            ok = ok && unit && answer_bank_add(made, unit, &known, NULL, NULL);
            count = 0;
        }
        for (CettaExprIndex j = 0; ok && j < count; ++j) {
            Atom *item = comma ? makes->expr.elems[j + 1] : makes;
            int normalized = 1;
            item = contextual_normalize(machine, &known, item, &normalized);
            if (!item || !abt_scope_check(&machine->program->binders, 0, item)) {
                raise_error(machine, makes, "IllScopedPublication");
                ok = false;
                break;
            }
            if (run && !run->into) {
                ok = answer_bank_add(made, item, &known, NULL, NULL);
                continue;
            }
            Atom *names, *body;
            bool captures;
            Atom *stored = tm_stored_form(machine, &known, item, true, &captures);
            if (stored && tm_capture_form(item, &names, &body))
                item = bindings_apply_graph(&known, &machine->arena, body);
            if (!stored || !item) { ok = false; break; }
            ok = !transaction_add(transaction, destination, stored) && !transaction->failed &&
                answer_bank_add(made, item, &known, NULL, NULL);
        }
        if (ok && !extension_basis) bindings_replace(next, &known);
        bindings_free(&known);
        if (!ok) return false;
    }
    return true;
}

/* Retain a selected private successor without publishing its writes. The
 * capability that issued it is deliberately not stored in the observation. */
typedef struct {
    uint64_t grant;
    Atom *members;
    int64_t proposed;
    int64_t published;
    SpaceReadToken before;
    Space *after;
    Arena arena;
    Atom *made;
    bool consumed;
    bool stable;
    CettaIndex *removed;
    size_t removed_len;
    CettaTransformRoute route;
    CettaIndex through;
    SpaceTheoryToken interpretation;
} RelayProposal;

static bool relay_stage(RelayProposal *, TmTransaction *, const AnswerBank *);
static int transaction_indexable(void *, Space *, const Bindings *, Atom *, Atom *);

/* Read the normalized conjuncts after removing their original nesting. There must
 * be no evaluator callback between opening a bag and choosing rows. */
static bool transaction_can_borrow(Atom *list) {
    if (!list || list->kind != ATOM_EXPR || list->expr.len != 2 ||
        !tm_named(list->expr.elems[0], "tf:cs")) return false;
    Atom *items = list->expr.elems[1];
    if (items->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0; i < items->expr.len; ++i) {
        Atom *item = items->expr.elems[i];
        if (item->kind != ATOM_EXPR || !item->expr.len) return false;
        Atom *mode = item->expr.elems[0];
        if (!tm_named(mode, "read") && !tm_named(mode, "take") && !tm_named(mode, "absent"))
            return false;
    }
    return true;
}

static const CettaTransformLogic transform_logic = {
        .open_atom = transaction_open_atom,
        .unify = transaction_unify, .capture = transaction_capture,
        .selected_occurrence = transaction_selected_occurrence,
        .compatible_publications = transaction_compatible_publications, .exact_occurrences = true,
        .take_selected = transaction_take_selected,
        .indexable = transaction_indexable};

static CettaTransformHost transform_host(TmTransaction *transaction, const CettaTransformLogic *logic) {
    return (CettaTransformHost){.context = transaction, .dialect = CETTA_TRANSFORM_DIALECT_HE,
        .logic = logic,
        .environment = &transaction->branch->bindings, .resolve_space = transaction_resolve,
        .remove_atom = transaction_remove, .add_atom = transaction_add,
        .take_atom = transaction_take, .evaluate = transaction_evaluate,
        .evaluate_bound = transaction_evaluate_bound, .spend = transaction_spend,
        .spend_poll_only = !cetta_eval_episode_counts(&transaction->machine->episode),
        .decide_firing = cetta_transform_decision_requested() ? transaction_decide : NULL};
}

static void release_transaction(TmTransaction *transaction) {
    for (size_t i = 0; i < transaction->len; ++i) {
        Space *image = transaction->spaces[i].prepared;
        if (image) { space_free(image); free(image); }
    }
    free(transaction->spaces);
    clear_capture_footprint(transaction);
}

static bool transform(TmMachine *machine, TmBranch *branch, Atom *call,
                      RelayProposal *proposal, const TmTransform *run, Atom *guide) {
    if (call->expr.len != 4 && call->expr.len != 5) {
        raise_error(machine, call, "TransformArity"); return true;
    }
    TmTransaction transaction = {.machine = machine, .branch = branch, .call = call};
    if (proposal) transaction.only = (Space *)proposal->before.space;
    CettaTransformLogic logic = transform_logic;
    if (proposal && proposal->members) logic.route = &proposal->route;
    Atom *extension_basis = NULL;
    CettaTransformHost host = transform_host(&transaction, &logic);
    host.extension_basis_out = &extension_basis;
    Atom **args = call->expr.elems;
    Atom *conjuncts = run ? run->sources : NULL, *unused = NULL, *error = NULL;
    bool ok = run || cetta_transform_prepare(&machine->arena, args[2], args[3],
        host.dialect, false, true, NULL, &conjuncts, &unused, &error);
    transaction.borrow_reads = ok && machine->query.relay && !machine->transaction &&
        transaction_can_borrow(conjuncts);
    AnswerBank made;
    answer_bank_init(&made);
    Bindings next;
    bindings_init(&next);
    TmTransaction *previous = machine->transaction;
    machine->transaction = &transaction;
    Atom *publication = atom_expr3(&machine->arena,
        atom_symbol(&machine->arena, "tmetta:firing"), call, args[3]);
    ok = ok && publication && conjuncts;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = CETTA_TRANSFORM_ERROR;
    if (ok) {
        outcome = guide ? cetta_transform_step_guided(&machine->arena, args[1], conjuncts,
            publication, guide, &host, &answer) :
            cetta_transform_step(&machine->arena, args[1], conjuncts, publication, NULL, &host, &answer);
    }
    struct CettaTmettaRuntime *world = tm_world(machine);
    ArenaMark capture_start = arena_mark(&world->knowledge);
    TmCaptureCommit capture_commit = {0};
    bindings_init(&capture_commit.bindings);
    bool installed = false;
    ok = ok && !transaction.failed;
    if (outcome == CETTA_TRANSFORM_ERROR) {
        if (machine->episode.completion == CETTA_EVAL_COMPLETE) {
            if (answer) machine->error = answer;
            else if (error) machine->error = error;
            else if (ok) raise_error(machine, call, "MalformedTransform");
        }
    } else if (outcome == CETTA_TRANSFORM_FIRED && ok) {
        ok = capture_dependency(machine, &transaction.common, call, true);
        if (ok && (transaction.common.len || transaction.extension_count)) {
            ok = bindings_clone(&capture_commit.bindings, &world->captures);
            if (ok) capture_commit.copy = atom_deep_copy_session_new(&world->knowledge);
            ok = ok && capture_commit.copy;
        }
        if (ok) ok = prepare_transform_outputs(&transaction, call, answer->expr.elems[1],
            extension_basis, &next, &made, &capture_commit, run);
    } else if (outcome == CETTA_TRANSFORM_DECLINED && ok && !transaction.pending) {
        raise_error(machine, call, "MalformedTransform");
    }
    Atom *result = NULL;
    TmContinuation *deliver = NULL;
    if (ok && !machine->error && !transaction.pending &&
        machine->episode.completion == CETTA_EVAL_COMPLETE) {
        if (proposal) result = atom_unit(&machine->arena);
        else if (run && run->into) result = atom_int(&machine->arena, (int64_t)made.len);
        else {
            result = tm_answers_publish(machine->context, &machine->arena, &made, NULL, false, NULL, 0);
            if (run && result) {
                TmContinuation *route = continuation(machine, branch, K_ROUTE, branch->code);
                deliver = continuation(machine, branch, K_REFLECT, branch->code);
                if (!route || !deliver) result = NULL;
                else {
                    route->expected = run->target;
                    deliver->next = route;
                }
            }
        }
    }
    if (outcome == CETTA_TRANSFORM_FIRED && result && proposal) {
        if (capture_commit.changed || transaction.extension_count || transaction.common.len)
            raise_error(machine, call, "DelegatedCapture");
        else ok = relay_stage(proposal, &transaction, &made);
    } else if (outcome == CETTA_TRANSFORM_FIRED && result) {
        Space **destinations = work(machine, transaction.len * sizeof *destinations);
        Space **prepared = work(machine, transaction.len * sizeof *prepared);
        SpaceReadToken *versions = work(machine, transaction.len * sizeof *versions);
        if (transaction.len && (!destinations || !prepared || !versions)) ok = false;
        size_t count = 0;
        for (size_t i = 0; ok && i < transaction.len; ++i) {
            TmTransactionSpace *entry = &transaction.spaces[i];
            if (!space_read_token_matches_live_space(entry->version, entry->source)) {
                machine->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
                ok = false; break;
            }
            if (entry->changed) {
                destinations[count] = entry->source; prepared[count] = entry->prepared;
                versions[count++] = entry->version;
            }
        }
        if (ok && (count || capture_commit.changed) &&
            (machine->read_only || branch->collector->caller)) {
            raise_error(machine, call, "ReadOnlyCollection");
            ok = false;
        }
        if (ok && !space_publish_native_replacements(destinations, prepared, versions, count)) {
            raise_error(machine, call, "TransformPublicationRefused"); ok = false;
        }
        if (ok) {
            if (capture_commit.changed) {
                bindings_replace(&world->captures, &capture_commit.bindings);
                installed = true;
            }
            bindings_replace(&branch->bindings, &next);
        }
    }
    machine->transaction = previous;
    release_transaction(&transaction);
    atom_deep_copy_session_free(capture_commit.copy);
    bindings_free(&capture_commit.bindings);
    if (!installed) arena_reset(&world->knowledge, capture_start);
    bindings_free(&next);
    answer_bank_free(&made);
    if (machine->error) return true;
    if (proposal) {
        if (transaction.pending) return suspend_read(machine, branch, call);
        return ok || machine->episode.completion != CETTA_EVAL_COMPLETE;
    }
    /* A firing that would give a committed capture another value is not
     * admitted: the branch has no answer, as for a failed match. */
    if (capture_commit.refused) return finish_branch(machine, branch, false);
    if (transaction.pending) return suspend_read(machine, branch, call);
    if (machine->episode.completion != CETTA_EVAL_COMPLETE) return true;
    if (!ok || !result) return false;
    if (run && outcome == CETTA_TRANSFORM_NONE) return finish_branch(machine, branch, false);
    if (deliver) branch->continuation = deliver;
    branch->code = NULL;
    branch->value = result;
    return true;
}

static const char *file_named(const Atom *spec) {
    return spec->kind == ATOM_GROUNDED && spec->ground.gkind == GV_STRING ? spec->ground.sval :
        spec->kind == ATOM_SYMBOL ? symbol_bytes(g_symbols, atom_symbol_current_id(spec)) : NULL;
}

static bool effect(TmMachine *machine, TmBranch *branch, Atom *call) {
    ++machine->case_writes;
    Atom **args = call->expr.elems;
    uint64_t n = call->expr.len;
    if (machine->read_only || branch->collector->caller) {
        raise_error(machine, call, "ReadOnlyCollection"); return true;
    }
    Atom *answer = NULL;
    if (tm_named(args[0], "new-space") && n == 1) {
        answer = eval_new_managed_space(machine->space, &machine->arena);
    } else if (machine->query.relay && tm_named(args[0], "new-space")) {
        answer = eval_new_managed_ordered_space(machine->space, &machine->arena, call);
    } else if (tm_named(args[0], "bind!") && n == 3) {
        if (args[1]->kind != ATOM_SYMBOL) { raise_error(machine, call, "ExpectedRegistryName"); return true; }
        const Space *owner = machine->query.relay ?
            cetta_relay_owner(machine->context, atom_symbol_current_id(args[1])) : NULL;
        if (owner && owner != branch->code->home) {
            machine->error = atom_error(&machine->arena, call, atom_expr2(&machine->arena,
                atom_symbol(&machine->arena, "ModuleOwnsName"), args[1]));
            return true;
        }
        Arena *persistent = cetta_library_context_universe(machine->context)->persistent_arena;
        Atom *owned = atom_deep_copy(persistent, args[2]);
        if (!owned) return false;
        registry_bind_id(machine->registry, atom_symbol_current_id(args[1]), owned);
        if (atom_has_vars(owned)) machine->escaped_locals = true;
        answer = atom_unit(&machine->arena);
    } else if ((tm_named(args[0], "add-atom") || tm_named(args[0], "remove-atom")) && n == 3) {
        Space *space = knowledge_space(machine, args[1]);
        if (!space) { raise_error(machine, call, "ExpectedKnowledgeSpace"); return true; }
        bool adding = tm_named(args[0], "add-atom");
        answer = atom_unit(&machine->arena);
        if (!answer) return false;
        bool captures;
        Atom *stored = tm_stored_form(machine, &branch->bindings, args[2], adding, &captures);
        if (!stored) return false;
        if (adding) {
            Atom *refusal = machine->query.relay ? cetta_relay_refused_definition(
                machine->context, &machine->arena, space, branch->code->home, stored) : NULL;
            if (refusal) {
                machine->error = atom_error(&machine->arena, call, refusal);
                return true;
            }
            if (!tm_admit_stored(space, &machine->arena, stored, captures)) return false;
        } else {
            CettaIndex i;
            int found = find_record(machine, space, stored, captures, &i);
            if (found < 0) return false;
            if (found) {
                int removed = remove_selected(space, &i, 1);
                if (removed < 0) return false;
                if (!removed) {
                    raise_error(machine, call, "RemovalRefused");
                    return true;
                }
            }
        }
    } else if ((tm_named(args[0], "import!") &&
                (n == 3 || (n == 4 && machine->query.relay))) ||
               (tm_named(args[0], "import-as!") && n == 4)) {
        CettaLibraryContext *context = machine->context;
        Space *space = knowledge_space(machine, args[1]);
        if (!space) { raise_error(machine, call, "ExpectedKnowledgeSpace"); return true; }
        Atom *member = machine->query.relay ? cetta_library_member(args[2]) : NULL;
        const char *path = file_named(member ? member : args[2]);
        if (!path) { raise_error(machine, call, "ExpectedModuleName"); return true; }
        /* The module's own definitions under the given prefix, or those the
         * line lists; what the module imports for itself stays with its one
         * instance. */
        if (n == 4 && tm_named(args[0], "import!")) context->import_names = args[3];
        else if (n == 4) {
            if (!cetta_library_import_as_prefix(args[3], context->import_as_prefix,
                                                sizeof(context->import_as_prefix))) {
                raise_error(machine, call, "ExpectedPrefixName");
                return true;
            }
            context->import_as_destination = args[1];
        }
        Atom *error = NULL;
        context->import_line = machine->line;
        context->import_standard = member != NULL;
        bool imported = cetta_library_import_module(context, path, space, false, &machine->arena,
            cetta_library_context_universe(context)->persistent_arena, machine->registry, -1, NULL, &error);
        context->import_as_prefix[0] = '\0';
        context->import_as_destination = NULL;
        context->import_names = NULL;
        context->import_line = false;
        context->import_standard = false;
        if (!imported) {
            /* In Relay a failed import is an error, so a library whose own
             * import fails is not loaded: its document stops at the error. */
            if (error && machine->query.relay && !atom_is_error(error))
                error = atom_error(&machine->arena, call, error);
            if (error) machine->error = error;
            else raise_error(machine, call, "ImportFailed");
            return true;
        }
        answer = atom_unit(&machine->arena);
    } else if (tm_named(args[0], "include") && n == 2) {
        CettaLibraryContext *context = machine->context;
        const char *file = file_named(args[1]);
        if (!file) { raise_error(machine, call, "ExpectedFileName"); return true; }
        Atom *error = NULL;
        if (!cetta_relay_include(context, file, machine->space, machine->line, &machine->arena,
                cetta_library_context_universe(context)->persistent_arena, machine->registry,
                -1, &error)) {
            if (error && !atom_is_error(error)) error = atom_error(&machine->arena, call, error);
            if (error) machine->error = error;
            else raise_error(machine, call, "IncludeFailed");
            return true;
        }
        answer = atom_unit(&machine->arena);
    } else if (tm_named(args[0], "transform") || tm_named(args[0], "transform:commit-one"))
        return transform(machine, branch, call, NULL, NULL, NULL);
    else { raise_error(machine, call, "MalformedEffect"); return true; }
    if (!answer) return false;
    branch->code = NULL;
    branch->value = answer;
    return true;
}

static bool scalar_call(const Atom *call) {
    if (call->kind != ATOM_EXPR || !call->expr.len ||
        call->expr.elems[0]->kind != ATOM_SYMBOL || tm_named(call->expr.elems[0], "ctx"))
        return false;
    for (CettaExprIndex i = 1; i < call->expr.len; ++i)
        if (!tm_scalar_leaf(call->expr.elems[i])) return false;
    return true;
}

/* A single scalar match uses the same epoch and matcher as a fork, with
 * a trail in place of copying the live frame directory. */
static int match_scalar_in_place(TmMachine *machine, TmBranch *branch, TmScope *scope,
    BindingsFrameSchema *schema, Atom *pattern, Atom *value) {
    /* The empty writer keeps its scratch arrays between trials. The live
     * binding image returns to the branch before any continuation runs. */
    BindingsBuilder *trail = &machine->scalar_trail;
    bindings_move(&trail->current, &branch->bindings);
    uint32_t mark = bindings_builder_save(trail);
    bool registered = !bindings_frame_schema_len(schema) ||
        bindings_builder_register_complete_frame_schema(trail, schema, scope->identity);
    int result = registered ? match_data_internal(machine, &trail->current, pattern, value, trail) : -1;
    if (tm_capacity_failed()) result = -1;
    if (result != 1) bindings_builder_rollback(trail, mark);
    bindings_builder_commit(trail);
    bindings_move(&branch->bindings, &trail->current);
    return result;
}

/* Only a closed, solitary tail transfer may reclaim the scratch region.
 * Everything needed by the next step consists of the pinned equation and
 * its scalar environment. Root answers are independently owned. */
static bool can_rotate(const TmMachine *m, const TmBranch *b) {
    return m->arena.live_bytes >= 256u * 1024u && m->answer_use == TM_VALUES_ONLY &&
        m->input_scope == &m->empty_scope && !m->collectors && !m->root.reads && !m->names_read &&
        !m->transaction &&
        !m->program_pins->next && m->query.allocated == m->entry_code &&
        m->branches == b && !b->allocated_next && !b->continuation && !b->producer &&
        !b->census && !b->delay && !b->residual && !b->retry_constraints &&
        !b->bindings.prime_ext && bindings_logically_empty(&b->bindings) &&
        !m->suspended && !m->pending && b->collector == &m->root;
}

/* Allocate the replacement before releasing anything. On a refusal the
 * caller still has the old machine and an unchanged next instruction. */
static TmScope *rotate_arguments(TmMachine *m, const TmEquation *eq, Atom *call) {
    TmTail *tail = calloc(1, sizeof *tail);
    if (!tail || !arena_try_init_detached(&tail->arena)) { free(tail); return NULL; }
    uint32_t count = bindings_frame_schema_len(eq->schema);
    tail->scope.schema = eq->schema; /* borrowed from the pinned program */
    tail->scope.slots = arena_alloc(&tail->arena, (size_t)count * sizeof(Atom *));
    if (!tail->scope.slots) goto fail;
    for (uint32_t i = 0; i < count; ++i) {
        Atom *arg = call->expr.elems[eq->projection[i]];
        tail->scope.slots[i] = atom_deep_copy_single(&tail->arena, arg);
        if (!tail->scope.slots[i]) goto fail;
    }
    for (TmScope *s = m->scopes; s; s = s->allocated_next)
        bindings_frame_schema_release(s->schema);
    m->scopes = NULL;
    if (m->live) {
        space_rule_history_forget_inputs(&m->branches->seen->rules);
        m->branches->seen->pending = m->branches->seen->delivered = NULL;
        finish_check(m->branches->seen);
    }
    arena_reset(&m->arena, m->entry);
    if (m->tail) {
        arena_free(&m->tail->arena);
        free(m->tail);
    }
    m->tail = tail;
    return &tail->scope;
fail:
    arena_free(&tail->arena);
    free(tail);
    return NULL;
}

static int scalar_equation(TmMachine *machine, TmBranch *branch,
    const TmEquation *equation, Atom *call) {
    if (call->expr.len != equation->left->expr.len)
        return 0;
    /* The Relay interpreter substitutes ready scalar operands directly.
     * TMeTTa keeps its normal fresh frame when a compiled call declines. */
    if (machine->query.relay && equation->projection) {
        TmScope *scope;
        if (can_rotate(machine, branch)) {
            scope = rotate_arguments(machine, equation, call);
        } else {
            uint32_t count = bindings_frame_schema_len(equation->schema);
            Atom **slots = work(machine, (size_t)count * sizeof *slots);
            if (!slots) return -1;
            for (uint32_t i = 0; i < count; ++i)
                slots[i] = call->expr.elems[equation->projection[i]];
            scope = scope_view(machine, NULL, equation->schema, NULL, slots);
        }
        if (!scope) return -1;
        branch->scope = scope;
        branch->code = equation->body;
        branch->value = NULL;
        return 1;
    }
    TmScope *scope = fresh_scope(machine, NULL, equation->schema, NULL);
    Atom *opened = scope ? syntax(machine, scope, equation->left) : NULL;
    if (!opened) return -1;
    int result = match_scalar_in_place(machine, branch, scope, equation->schema, opened, call);
    if (result == 1) {
        branch->scope = scope;
        branch->code = equation->body;
        branch->value = NULL;
    }
    return result;
}

static Atom *relay_failed_judgment(Arena *a, RelayJudgment j, Atom *call) {
    bool rejected = j.outcome == CETTA_NIK_OUTCOME_REFUTED;
    if (j.declaration) {
        const char *tag = rejected ? "InvalidSignature" : "UnresolvedSignature";
        return atom_expr3(a, atom_symbol(a, tag), j.declaration, atom_symbol(a, j.reason));
    }
    Atom *reason = !rejected && j.residual ? j.residual : atom_symbol(a, j.reason);
    return atom_expr3(a, atom_symbol(a, rejected ? "Rejected" : "Residual"), reason, call);
}

/* Type queries read syntax, including open syntax. Each derivation is
 * an alternative, just as each equation occurrence is an alternative. */
static bool relay_judgment(TmMachine *m, TmBranch *b, Atom *call) {
    Atom **xs = call->expr.elems;
    Arena *a = &m->arena;
    if (tm_named(xs[0], "type:declarations")) {
        /* Reflection exposes the actual input, including a declaration
         * whose admission might fail. It does not assert a judgment. */
        const TmProgram *program = m->program;
        size_t count = 1;
        for (uint32_t t = 0; t < program->text_count; ++t)
            count += program->texts[t]->families.len;
        Atom **rows = work(m, count * sizeof *rows);
        if (!rows || !(rows[0] = atom_symbol(a, "Declarations"))) return false;
        size_t i = 1;
        for (uint32_t t = 0; t < program->text_count; ++t)
            for (const RelayDeclaration *d = program->texts[t]->math_declarations; d; d = d->next) {
                rows[i] = atom_expr3(a, atom_symbol(a, ":"), d->name, d->spec);
                if (!rows[i++]) return false;
            }
        b->code = NULL;
        b->value = atom_expr(a, rows, count);
        return b->value != NULL;
    }
    bool equal = tm_named(xs[0], "type:equal"), checking = tm_named(xs[0], "type:check");
    bool uses = tm_named(xs[0], "type:uses");
    bool normalize = tm_named(xs[0], "type:normal");
    bool specialize = tm_named(xs[0], "type:specialize");
    bool expand = tm_named(xs[0], "type:elaborate");
    bool spine = tm_named(xs[0], "type:spine");
    bool levels = tm_named(xs[0], "type:levels");
    bool publish = checking && call->expr.len == 4 && tm_named(xs[3], "Definition");
    Atom *limit = checking && !publish && call->expr.len == 4 ? xs[3] :
                  equal && call->expr.len == 5 ? xs[4] : NULL;
    bool describe = tm_named(xs[0], "type:induction");
    RelayRequest request = uses ? RELAY_USES : describe ? RELAY_INDUCTION :
        levels ? RELAY_LEVELS : expand ? RELAY_ELABORATE : spine ? RELAY_SPINE : specialize ? RELAY_SPECIALIZE :
        normalize ? RELAY_NORMALIZE : equal ? RELAY_SYNTHESIZE : publish ? RELAY_DEFINITION : RELAY_SOURCE;
    RelayJudgment j = relay_judge_record(m->program, a, &m->episode,
        equal ? xs[2] : xs[1],
        equal ? xs[1] : (checking || uses || levels || (describe && call->expr.len == 3)) ? xs[2] : NULL,
        spine ? xs[2] : equal || (uses && call->expr.len == 4) ? xs[3] : NULL, request, limit,
        m->live ? &b->seen->rules.fixed : NULL);
    if (m->episode.completion != CETTA_EVAL_COMPLETE) return true;
    Atom *answer;
    if (!j.declaration && j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED) {
        const char *tag = equal ? "Equal" : checking ? "Checked" : "Typed";
        answer = uses ? atom_expr2(a, atom_symbol(a, "Uses"), j.residual) :
            describe ? atom_expr3(a, atom_symbol(a, "Induction"), xs[1], j.residual) :
            expand ? atom_expr3(a, atom_symbol(a, "Elaborated"), j.type, j.residual) :
            spine || levels ? j.residual :
            specialize ? atom_expr3(a, atom_symbol(a, "Specialized"), j.type, j.residual) :
            normalize ? atom_expr3(a, atom_symbol(a, "Normal"), j.type, j.normal) :
            atom_expr2(a, atom_symbol(a, tag), publish ? j.residual : j.type);
    } else {
        if (j.retry && !j.declaration) {
            Atom *args[] = {xs[0], equal ? j.retry->expected : j.retry->term,
                equal ? j.retry->term : j.retry->expected,
                equal ? j.retry->other : uses && call->expr.len == 4 ? xs[3] : limit, limit};
            if (uses && !args[2]) args[2] = xs[2];
            call = atom_expr(a, args, call->expr.len);
            if (!call) return false;
        }
        answer = relay_failed_judgment(a, j, call);
    }
    if (!answer) return false;
    if (j.solutions && !j.declaration && j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED) {
        Bindings trial;
        if (!bindings_clone(&trial, &b->bindings)) return false;
        for (RelaySolution *it = j.solutions; it; it = it->next) {
            if (!match_atoms(it->slot, it->value, &trial, a)) {
                bindings_free(&trial);
                if (tm_capacity_failed()) return false;
                return finish_branch(m, b, false);
            }
        }
        bindings_replace(&b->bindings, &trial);
    }
    b->code = NULL;
    b->value = answer;
    return true;
}

static bool inspect_type(TmMachine *machine, TmBranch *branch, Atom *call) {
    Atom *subject = call->expr.elems[1];
    if (tm_named(call->expr.elems[0], "get-metatype")) {
        branch->code = NULL;
        branch->value = get_meta_type(&machine->arena, subject);
        return branch->value != NULL;
    }
    if (machine->query.relay) {
        /* get-type can inspect a live Space. The mathematical judgments
         * still treat host handles as opaque. Never resolve a quoted name
         * passed through a lexical slot as a second registry lookup. */
        Atom *arg = branch->code->children[0]->source;
        if (arg->kind == ATOM_SYMBOL && subject == arg &&
            (tm_named(arg, "&self") || registry_lookup_ref(machine->registry, arg))) {
            subject = value(machine, branch, arg);
            if (!subject) return false;
        }
        if (subject->kind != ATOM_GROUNDED || subject->ground.gkind != GV_SPACE)
            return relay_judgment(machine, branch, call);
        Atom *type = get_grounded_type(&machine->arena, subject);
        if (!type) return false;
        branch->code = NULL;
        branch->value = atom_expr2(&machine->arena, atom_symbol(&machine->arena, "Typed"), type);
        return branch->value != NULL;
    }
    Atom **types = NULL;
    uint32_t count = get_atom_types(machine->space, &machine->arena, subject, &types);
    bool ok = !tm_capacity_failed();
    for (uint32_t i = count; ok && i; --i) {
        TmBranch *alternative = clone_branch(machine, branch);
        if (!alternative) { ok = false; break; }
        alternative->code = NULL;
        alternative->value = types[i - 1];
        schedule(machine, alternative);
    }
    free(types);
    return ok && finish_branch(machine, branch, false);
}

/* Close lexical *values* separately from code. A value may itself be
 * executable syntax; replacing a free slot by that syntax instead would
 * silently turn a return into a call. Environment entries are outermost
 * first, exactly the convention of abt_subst_vars. Code of a module that
 * calls shared words also names the module: they stay data in it. */
static Atom *relay_capture(TmMachine *m, TmBranch *b, TmCode *code, bool suspend) {
    Atom *source = code->source;
    const char *module = code->home && (suspend ? tm_calls_shared_word(source) : code->names_module) ?
        cetta_relay_module_name(m->context, code->home) : NULL;
    if (!module && !atom_has_vars(source)) return source;
    Arena *a = &m->arena;
    BindingsFrameSchema *schema = tm_schema(source);
    if (!schema) return NULL;
    uint32_t n = bindings_frame_schema_len(schema);
    if (!n && !module) {
        bindings_frame_schema_release(schema);
        return quote_text(m, b, code, b->scope);
    }
    const VarId *ids = bindings_frame_schema_source_ids(schema);
    Atom **names = work(m, ((size_t)n + 1) * sizeof *names);
    Atom **values = work(m, ((size_t)n + 1) * sizeof *values);
    if (!names || !values) goto failed;
    for (uint32_t i = 0; i < n; ++i) {
        VarId id;
        if (!fresh_var_id_try(&id)) goto failed;
        names[i] = atom_var_with_literal(a, "free", id);
        if (!names[i]) goto failed;
    }
    TmScope mask = {.schema = schema, .slots = names};
    TmQuoteMemo memo = {0};
    Atom *body = quote_at(m, code, &mask, &memo);
    quote_memo_free(&memo);
    if (!body) goto failed;
    Atom *lam = atom_symbol(a, "Lam");
    if (!lam) goto failed;
    /* A suspended computation is a closure with an unused argument. */
    if (suspend) {
        body = atom_expr2(a, lam, body);
        if (!body) goto failed;
    }
    uint32_t count = 0;
    for (uint32_t i = n; i; --i) {
        Atom *closed = abt_close(&m->program->binders, a, names[i - 1], body);
        if (!closed) goto failed;
        /* A shadowed occurrence belongs to the inner lexical scope. */
        if (closed == body) continue;
        Atom *actual = NULL;
        for (TmScope *s = b->scope; s && !actual; s = s->parent)
            actual = scope_lookup(s, ids[i - 1]);
        if (!actual) goto failed;
        values[n - count] = apply_bindings(m, &b->bindings, actual);
        if (!values[n - count]) goto failed;
        body = atom_expr2(a, lam, closed);
        if (!body) goto failed;
        ++count;
    }
    bindings_frame_schema_release(schema);
    if (!count && !module) return suspend ? body->expr.elems[1] : body;
    values[n - count] = atom_symbol(a, "Env");
    Atom *env = atom_expr(a, values + (n - count), (CettaExprLen)count + 1);
    Atom *fields[] = {atom_symbol(a, "Closure"), env, body, module ? atom_symbol(a, module) : NULL};
    Atom *closure = env ? atom_expr(a, fields, module ? 4 : 3) : NULL;
    if (!closure || !suspend) return closure;
    return atom_expr3(a, atom_symbol(a, "App"), closure, atom_unit(a));
failed:
    bindings_frame_schema_release(schema);
    return NULL;
}

static bool relay_closure(Atom *fn) {
    return fn && fn->kind == ATOM_EXPR && (fn->expr.len == 3 || fn->expr.len == 4) &&
        tm_named(fn->expr.elems[0], "Closure");
}

static bool relay_lambda(Atom *fn) {
    return fn && fn->kind == ATOM_EXPR && (fn->expr.len == 2 || fn->expr.len == 3) &&
        tm_named(fn->expr.elems[0], "Lam");
}

/* Open the entire closure in a single traversal. A lexical site contains
 * the value exactly as supplied, including a quotation or a resource. */
static bool apply_lambda(TmMachine *machine, TmBranch *branch, Atom *fn, Atom *argument) {
    Arena *arena = &machine->query.arena;
    Atom *env = NULL;
    uint32_t n = 0;
    const Space *home = NULL;
    if (relay_closure(fn)) {
        if (fn->expr.len == 4 &&
            !(home = cetta_relay_module_space(machine->context, fn->expr.elems[3]))) goto malformed;
        env = fn->expr.elems[1];
        if (env->kind != ATOM_EXPR || !env->expr.len ||
            !tm_named(env->expr.elems[0], "Env") || env->expr.len >= UINT32_MAX) goto malformed;
        n = (uint32_t)env->expr.len - 1;
        fn = fn->expr.elems[2];
        for (uint32_t i = 0; i < n; ++i) {
            if (!relay_lambda(fn) || fn->expr.len != 2) goto malformed;
            fn = fn->expr.elems[1];
        }
    }
    if (!relay_lambda(fn)) goto malformed;
    if (fn->expr.len == 3) {
        Atom *domain = fn->expr.elems[1];
        for (uint32_t i = n; i; --i) {
            domain = abt_subst(&machine->program->binders, arena, 0, env->expr.elems[i], domain);
            if (!domain) return false;
        }
        bool fits;
        if (!check_value(machine, branch, domain, argument, NULL, true, &fits, &argument, NULL)) return false;
        if (!fits || machine->active != branch || machine->episode.completion != CETTA_EVAL_COMPLETE)
            return true;
    }
    Atom **parameters = work(machine, (n + 1) * sizeof *parameters);
    Atom **slots = work(machine, (n + 1) * sizeof *slots);
    VarId *ids = work(machine, (n + 1) * sizeof *ids);
    if (!parameters || !slots || !ids) return false;
    for (uint32_t i = 0; i <= n; ++i) {
        if (!fresh_var_id_try(&ids[i])) return false;
        parameters[i] = atom_var_with_literal(arena, "argument", ids[i]);
        if (!parameters[i]) return false;
        slots[i] = i == n ? argument : env->expr.elems[i + 1];
    }
    Atom *body = abt_subst_vars(&machine->program->binders, arena, parameters, n + 1,
                                fn->expr.elems[fn->expr.len - 1]);
    if (!body) return false;
    TmCode *code = tm_compile_in(&machine->query, home, body);
    if (!code) return false;
    BindingsFrameSchema *schema = bindings_frame_schema_new_presented(ids, parameters, n + 1);
    TmScope *scope = schema ? scope_view(machine, NULL, schema, NULL, slots) : NULL;
    bindings_frame_schema_release(schema);
    if (!scope) return false;
    scope->entered = body;
    branch->scope = scope;
    branch->code = code;
    branch->value = NULL;
    return true;
malformed:
    raise_error(machine, branch->code->source, "MalformedClosure");
    return true;
}

static bool relay_work_call(TmMachine *, TmBranch *, Atom *, bool *);
static bool relay_resume_pull(TmMachine *);
#include "relay_world.inc"
#include "relay_locals.inc"
#include "relay_method.inc"
#include "relay_pure.inc"
#include "relay_scope.inc"
#include "relay_scalar.inc"
#include "relay_proof.inc"
#include "relay_inference.inc"
#include "relay_module.inc"
#include "relay_provider.inc"

/* Whether nothing in a closed term leads back to the substitution of the
 * branch: no capture, nothing kept behind a handle, no resource. A term has
 * most of this in its summary; to look through it at every tail call would
 * cost a loop over a list the square of its length. */
static bool relay_leads_nowhere(const TmMachine *m, const Atom *term) {
    if (!term || atom_has_vars(term)) return false;
    return (!tm_world(m)->captured &&
            (term->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                                       ATOM_STRUCTURAL_HAS_INTERNAL_TAG | ATOM_STRUCTURAL_HAS_RATIONAL))
                == ATOM_STRUCTURAL_FACTS_VALID &&
            !(term->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED | ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE))) ||
        relay_data(term);
}

/* A closed tail call starts a new substitution. At the root value
 * observer the caller's private frame equations cannot be requested by
 * a subsequent continuation. Escape, capture, need, shared constraints
 * and outstanding alternatives all disable the projection. */
static void relay_release_tail(TmMachine *m, TmBranch *b, Atom *call) {
    if (!m->query.relay || m->answer_use != TM_VALUES_ONLY || m->exports || m->escaped_locals ||
        m->input_scope != &m->empty_scope || m->collectors || m->transaction ||
        b->continuation || b->world || b->producer || b->census || b->delay ||
        b->residual || b->retry_constraints || b->collector != &m->root ||
        m->pending || m->suspended || m->branches != b || b->allocated_next ||
        b->bindings.prime_ext || b->bindings.eq_len ||
        bindings_logically_empty(&b->bindings) || !relay_leads_nowhere(m, call))
        return;
    BindingsIterator iter = {.bindings = &b->bindings};
    Binding entry;
    while (bindings_iterator_next(&iter, &entry)) {
        if (cetta_frame_identity_is_none(entry.var_id.epoch) ||
            binding_value_is_contextual(entry.value) ||
            !relay_leads_nowhere(m, entry.value.skeleton)) return;
        const TmScope *owner = m->scopes;
        while (owner && !cetta_frame_identity_eq(owner->identity, entry.var_id.epoch))
            owner = owner->allocated_next;
        if (!owner || owner->collector != &m->root) return;
    }
    bindings_free(&b->bindings);
    bindings_init(&b->bindings);
}

/* The Space owns ordering and mutation. Relay opens each stored row
 * in a fresh frame, retaining dependencies on any captured variables. */
typedef struct {
    TmMachine *machine;
    TmBranch *branch;
    TmCaptureSet captures;
} RelayOrderedView;

static Atom *relay_ordered_view(void *context, Atom *stored) {
    RelayOrderedView *view = context;
    TmMachine *m = view->machine;
    TmCaptureSet *captures = m->transaction ? &m->transaction->common : &view->captures;
    if (!capture_dependency(m, captures, stored, true)) return NULL;
    return open_stored_atom(m, &view->branch->bindings, stored, false);
}

static bool relay_ordered_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    if (!call->expr.len || xs[0]->kind != ATOM_SYMBOL) return true;
    SpaceKind kind = SPACE_KIND_ATOM;
    bool length = atom_symbol_current_id(xs[0]) == g_builtin_syms.space_len;
    OrderedSpaceOperation op = eval_ordered_space_operation(atom_symbol_current_id(xs[0]), &kind);
    if (!length && op == ORDERED_SPACE_NONE) return true;
    if (call->expr.len != (ordered_space_indexed(op) ? 3u : 2u)) return true;
    *handled = true;
    bool writing = ordered_space_writes(op);
    if (writing && (m->transaction || m->read_only || b->collector->caller)) {
        raise_error(m, call, "ReadOnlyCollection");
        return true;
    }
    if (atom_has_vars(xs[1])) return suspend_read(m, b, xs[1]);
    Space *space = knowledge_space(m, xs[1]);
    if (!space) {
        raise_error(m, call, "ExpectedKnowledgeSpace");
        return true;
    }
    Atom *index = ordered_space_indexed(op) ? xs[2] : NULL;
    if (index && atom_has_vars(index)) return suspend_read(m, b, index);
    RelayOrderedView view = {.machine = m, .branch = b};
    SpaceReadToken version = space_read_token(space);
    Atom *result = length
        ? atom_int(&m->arena, (int64_t)eval_space_length_observe(space))
        : eval_ordered_space_apply(&m->arena, call, space, kind, op, index, relay_ordered_view, &view);
    TmRead *reads = NULL;
    bool ok = result && (writing || m->transaction ||
        prepare_read(m, b->collector, space, version, &view.captures, NULL, &reads));
    capture_set_free(&view.captures);
    if (!ok) return false;
    publish_read(reads);
    b->code = NULL;
    b->value = result;
    return true;
}

/* Only the argument and clock observations of the imported system
 * library are available here. The shared library owns their semantics.
 * The returned argument list is a value, even if its first word names
 * an equation in the caller's space. */
static bool relay_session_input(TmMachine *machine, TmBranch *branch, Atom *call,
                                bool *handled) {
    if (call->expr.len != 2u || call->expr.elems[0]->kind != ATOM_SYMBOL) return true;
    Atom **xs = call->expr.elems;
    SymbolId id = atom_symbol_current_id(xs[0]);
    bool clock = id == g_builtin_syms.lib_system_monotonic_ns;
    if (!clock && id != g_builtin_syms.lib_system_args &&
        id != g_builtin_syms.lib_system_arg && id != g_builtin_syms.lib_system_arg_count &&
        id != g_builtin_syms.lib_system_has_args && id != g_builtin_syms.lib_system_is_flag_arg)
        return true;
    if (!cetta_relay_file_loaded(machine->context, "system")) return true;
    *handled = true;
    if (clock && (machine->transaction || machine->read_only || branch->collector->caller)) {
        raise_error(machine, call, "ReadOnlyEffect");
        return true;
    }
    if (atom_has_vars(xs[1])) return suspend_read(machine, branch, xs[1]);
    CettaCallOutcome result;
    if (!cetta_library_call_native(machine->context, machine->space, &machine->arena,
            xs[0], xs + 1, 1u, &result) || result.kind != CETTA_CALL_VALUE || !result.term)
        return false;
    branch->code = NULL;
    branch->value = result.term;
    return true;
}

/* These are the data-to-data ports of the existing calculus. In particular
 * not its file loader or space-eval (which has a dialect fallback). */
static const char *relay_transform_port(Atom *head, CettaExprLen count) {
    if (count == 2 && tm_named(head, "transform:outcomes")) return "__cetta_lib_tcalc_outcomes";
    if (count == 1 && tm_named(head, "transform:pack")) return "__cetta_lib_tcalc_pack";
    if (count == 2 && tm_named(head, "transform:unpack")) return "__cetta_lib_tcalc_unpack";
    if (count == 3 && tm_named(head, "transform:planned-outcomes")) return "__cetta_lib_tcalc_planned_outcomes";
    if (count == 3 && tm_named(head, "transform:step")) return "__cetta_lib_tcalc_step";
    if (count == 3 && tm_named(head, "transform:query")) return "__cetta_lib_tcalc_query";
    if (count == 1 && tm_named(head, "transform:rules")) return "__cetta_lib_tcalc_rule_classes";
    if (count == 2 && tm_named(head, "transform:order")) return "__cetta_lib_tcalc_collection_order";
    return NULL;
}

/* A whole-sequence consumer has no slot for per-occurrence bindings.
 * Use exactly the same order and erasure check as tuple:from. */
static bool sequence_operand(TmMachine *m, TmBranch *b, Atom *source, Atom **seq) {
    if (!tm_handle_value(*seq)) return true;
    CettaCallOutcome projection;
    if (!tm_answers_project(m->context, &m->arena, g_builtin_syms.lib_list_to_expression,
            seq, 1, source, &b->bindings, &projection)) {
        raise_error(m, source, "ExpectedSequence");
        return false;
    }
    if (projection.kind == CETTA_CALL_VALUE) {
        *seq = projection.term;
        return true;
    }
    if (projection.kind == CETTA_CALL_RAISED) m->error = projection.term;
    else m->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    return false;
}

#include "relay_demand.inc"

static bool dispatch_call(TmMachine *machine, TmBranch *branch, Atom *call, TmArrow *arrows) {
    bool scalar = scalar_call(call);
    if (!scalar) {
        int normalized = 1;
        call = contextual_normalize(machine, &branch->bindings, call, &normalized);
        if (!call) {
            if (normalized == 0) { raise_error(machine, branch->code->source, "ContextualArityRefused"); return true; }
            return false;
        }
    }
    Atom *head = call;
    if (call->kind == ATOM_EXPR && call->expr.len) head = call->expr.elems[0];
    /* A failed lookup can select a fallback whose body later waits.
     * Record the normalized operator before any clause is attempted. */
    Atom *written_call = call;
    bool record = machine->live && machine->space == machine->home && !machine->transaction &&
        branch->code->op == TM_CALL && !branch->code->shared && !branch->code->home &&
        call->kind == ATOM_EXPR && call->expr.len > 1 && !atom_has_vars(call) &&
        (!arrows || (!arrows->next && !arrows->declaration->dependent && !arrows->declaration->schema)) &&
        /* Operands can edit the space between entry and dispatch.
         * Record a conversion only against the declaration that ran. */
        (arrows ? arrows->declaration : NULL) == tm_declaration(machine->program, head) &&
        relay_equation_head(head, branch->code->arity) &&
        !cetta_relay_word_has_meaning(&machine->program->binders, tm_equation_head(call)) &&
        relay_data(call);
    if (machine->live && !record)
        space_theory_reads_note(&branch->seen->rules.fixed, tm_equation_head(call));
    if (machine->query.relay && arrows) {
        if (!relay_receive(machine, branch, &call, &arrows)) return false;
        if (machine->active != branch || !branch->code || machine->error ||
            machine->episode.completion != CETTA_EVAL_COMPLETE) return true;
    }
    if (record) {
        TmLiveReads *seen = branch->seen;
        const SpaceRuleUse *previous = seen->rules.uses;
        space_rule_history_add(&machine->arena, &seen->rules, machine->program, written_call, call);
        record = seen->rules.uses != previous;
        if (record && !arrows && branch->continuation && !branch->collector->caller && !branch->producer) {
            TmDelivery *entry = work(machine, sizeof *entry);
            if (!entry) return false;
            *entry = (TmDelivery){seen->rules.uses, branch->continuation, NULL, seen->pending};
            seen->pending = entry;
        }
    }
    branch->direct_miss = false;
    if (branch->code->op == TM_EFFECT) return effect(machine, branch, call);
    if (machine->program->relay && !branch->code->authored && call->kind == ATOM_EXPR &&
        (head->kind != ATOM_SYMBOL || relay_own_word(machine, branch->code, head))) {
        if (head->kind == ATOM_GROUNDED && cetta_foreign_provider_callable_at(machine->space, head))
            return relay_enter_provider(machine, branch, call);
        /* Stable value order for data. The general sort-atom observer
         * orders printed keys, which need not order signed numbers. */
        if (call->expr.len == 2 && tm_named(head, "sequence:sort")) {
            Atom *seq = call->expr.elems[1];
            if (!sequence_operand(machine, branch, branch->code->source, &seq)) return true;
            if (atom_has_vars(seq)) return suspend_read(machine, branch, seq);
            Atom *const *items;
            CettaExprLen count;
            if (!atom_sequence_view(seq, &items, &count) || !relay_data(seq)) {
                branch->code = NULL;
                branch->value = call;
                return true;
            }
            /* Reserve one pass over the input and one per merge level. */
            uint64_t passes = 1;
            for (CettaExprLen runs = count; runs > 1; runs = runs / 2 + runs % 2) ++passes;
            if (count > UINT64_MAX / passes ||
                !cetta_eval_episode_step(&machine->episode, passes * count)) return false;
            Atom *sorted = petta_semantics_msort(&machine->arena, seq);
            if (!sorted) return false;
            branch->code = NULL;
            branch->value = sorted;
            return true;
        }
        if (call->expr.len == 3 && (tm_named(head, "vault:put") || tm_named(head, "vault:get"))) {
            if (machine->read_only || branch->collector->caller || machine->transaction) {
                raise_error(machine, call, "ReadOnlyEffect");
                return true;
            }
            if (!relay_guest_allowed(machine)) return true;
            Atom *result = relay_vault(machine->context, &machine->arena,
                tm_named(head, "vault:put"), call->expr.elems[1], call->expr.elems[2]);
            if (!result) return false;
            branch->code = NULL;
            branch->value = result;
            return true;
        }
        if (call->expr.len == 3 && (tm_named(head, "source:read") || tm_named(head, "source:write"))) {
            if (!relay_data(call)) {
                raise_error(machine, call, "ExpectedSourceData");
                return true;
            }
            if (!relay_guest_allowed(machine)) return true;
            Atom *result = relay_source(machine->context, &machine->arena,
                tm_named(head, "source:write"), call->expr.elems[1], call->expr.elems[2]);
            if (!result) return false;
            branch->code = NULL;
            branch->value = result;
            return true;
        }
        const char *port = call->expr.len ? relay_transform_port(head, call->expr.len - 1) : NULL;
        if (port) {
            if (!relay_data(call)) {
                raise_error(machine, call, "ExpectedTransformData");
                return true;
            }
            if (tm_named(head, "transform:step") && machine->episode.budget_limited)
                return relay_direct_step(machine, branch, call);
            if (!relay_guest_allowed(machine)) return true;
            CettaCallOutcome result;
            Atom *op = atom_symbol(&machine->arena, port);
            if (!op || !cetta_tcalc_module_call(machine->context, machine->space,
                    &machine->arena, op, call->expr.elems + 1,
                    (uint32_t)(call->expr.len - 1), &result)) return false;
            if (result.kind != CETTA_CALL_VALUE || !result.term) return false;
            if (tm_named(head, "transform:unpack") && !relay_data(result.term)) {
                raise_error(machine, call, "ExpectedTransformData");
                return true;
            }
            branch->code = NULL;
            branch->value = result.term;
            return true;
        }
        if (call->expr.len == 2 && tm_named(head, "answers:values")) {
            TmAnswers *answers = tm_answers_get(machine->context, call->expr.elems[1]);
            if (!answers) { raise_error(machine, call, "ExpectedAnswerSpace"); return true; }
            Atom *values = NULL;
            int ok = tm_answers_closed_values(&machine->arena, answers, &branch->bindings, &values);
            if (ok < 0) return false;
            if (!ok) { raise_error(machine, call, "ExpectedClosedValues"); return true; }
            branch->code = NULL;
            branch->value = values;
            return true;
        }
        if (relay_judgment_head(head, branch->code->arity))
            return relay_judgment(machine, branch, call);
        Atom *operator = call->expr.len == 2 ? head :
            call->expr.len == 3 && tm_named(head, "App") ? call->expr.elems[1] : NULL;
        if (relay_eliminator(head, branch->code->arity) ||
            (operator && relay_tagged(operator, "Ann") && operator->expr.len == 3)) {
            /* Reduction and checking share the pure judgment. In particular
             * the reflexive case is not executed before checking its motive. */
            RelayJudgment j = relay_judge(machine->program,
                &machine->arena, &machine->episode, call, NULL, NULL, RELAY_EXECUTE, NULL);
            if (machine->episode.completion != CETTA_EVAL_COMPLETE) return true;
            if (j.declaration) {
                raise_error(machine, j.declaration, j.outcome == CETTA_NIK_OUTCOME_REFUTED ?
                    "InvalidSignature" : "UnresolvedSignature");
                return true;
            }
            if (j.outcome == CETTA_NIK_OUTCOME_REFUTED) {
                raise_error(machine, call, j.reason);
                return true;
            }
            branch->code = NULL;
            branch->value = j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED ? j.normal : call;
            return true;
        }
        if (call->expr.len == 2 && (tm_named(head, "Fst") || tm_named(head, "Snd"))) {
            Atom *pair = call->expr.elems[1];
            if (pair->kind == ATOM_EXPR && pair->expr.len == 3 && tm_named(pair->expr.elems[0], "Pair")) {
                branch->code = NULL;
                branch->value = pair->expr.elems[tm_named(head, "Fst") ? 1 : 2];
                return true;
            }
        }
        if (call->expr.len == 4 && tm_named(head, "nik:check")) {
            Atom **xs = call->expr.elems;
            Atom *receipt = relay_replay(machine->context, &machine->arena,
                &machine->episode, xs[1], xs[2], xs[3]);
            if (!receipt) return machine->episode.completion != CETTA_EVAL_COMPLETE;
            branch->code = NULL;
            branch->value = receipt;
            return true;
        }
        bool handled;
        if (!relay_work_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_module_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_world_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_method_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_cut_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_scalar_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_ordered_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (call->expr.len == 4u && tm_named(head, "__cetta_lib_receive") &&
            cetta_relay_file_loaded(machine->context, "receiver")) {
            if (!relay_guest_allowed(machine)) return true;
            CettaCallOutcome result;
            if (!cetta_library_call_native(machine->context, machine->space, &machine->arena,
                    head, call->expr.elems + 1, 3u, &result) ||
                result.kind != CETTA_CALL_VALUE || !result.term) return false;
            branch->code = NULL;
            branch->value = result.term;
            return true;
        }
        if (!relay_session_input(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_inference_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        if (!relay_proof_call(machine, branch, call, &handled)) return false;
        if (handled) return true;
        Atom *fn = call->expr.len == 2 ? head :
            call->expr.len == 3 && tm_named(head, "App") ? call->expr.elems[1] : NULL;
        if (fn && relay_tagged(fn, "NativeHandle")) {
            RelayMethod *f = cetta_native_handle_get_owned(machine->context, relay_method_kind, fn);
            if (f) return relay_method_apply(machine, branch, f, call->expr.elems[call->expr.len - 1]);
        }
        if (relay_lambda(fn) || relay_closure(fn))
            return apply_lambda(machine, branch, fn, call->expr.elems[call->expr.len - 1]);
    }
    if (branch->code->op == TM_TYPE) return inspect_type(machine, branch, call);
    if (branch->code->op == TM_EQUAL) {
        branch->code = NULL;
        Atom *left = call->expr.elems[1], *right = call->expr.elems[2];
        bool resources = machine->query.relay && left->kind == ATOM_EXPR && right->kind == ATOM_EXPR &&
            (((left->structural_facts | right->structural_facts) & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) ||
             !(left->structural_facts & right->structural_facts & ATOM_STRUCTURAL_FACTS_VALID));
        bool equal = !resources && atom_eq(left, right);
        if (!equal && left->kind == ATOM_EXPR && right->kind == ATOM_EXPR) {
            const TmProgram *program = machine->program;
            Atom *a = match_syntax(machine, left);
            Atom *b = match_syntax(machine, right);
            if (a) left = a;
            if (b) right = b;
            if (resources) {
                int decided = tm_answers_equal(machine->context, &machine->arena,
                    &branch->bindings, left, right, &equal);
                if (decided < 0) return false;
                if (!decided) {
                    branch->value = call;
                    return true;
                }
            } else {
                equal = atom_eq(left, right);
                if (!equal && program->mixed.in_term_binders)
                    abt_named_alpha_equal(&program->mixed, &machine->arena, left, right, &equal);
            }
            if (tm_capacity_failed()) return false;
        }
        branch->value = atom_bool(&machine->arena, equal);
        return branch->value != NULL;
    }
    if (branch->code->op == TM_UNIFY && branch->code->arity == 4) {
        Bindings trial;
        bindings_init(&trial);
        int matched = bindings_clone(&trial, &branch->bindings) ?
            match_data(machine, &trial, call->expr.elems[1], call->expr.elems[2]) : -1;
        if (matched == 1) bindings_replace(&branch->bindings, &trial);
        bindings_free(&trial);
        if (matched < 0) return false;
        if (matched == 2) return suspend_read(machine, branch, call);
        branch->code = branch->code->children[matched ? 2 : 3];
        branch->value = NULL;
        return true;
    }
    if (branch->code->op == TM_UNIFY) {
        int matched = match_data(machine, &branch->bindings, call->expr.elems[1], call->expr.elems[2]);
        if (matched < 0) return false;
        if (!matched) return finish_branch(machine, branch, false);
        branch->code = NULL;
        branch->value = atom_bool(&machine->arena, true);
        return branch->value && (matched == 1 || suspend_constraints(machine, branch));
    }
    SymbolId operation = branch->code->authored ? SYMBOL_ID_NONE : primitive(head);
    /* A collector can construct text from closed data. Unlike printing,
     * this has no external effect. Do not format a live resource here or
     * admit formatting into type conversion. */
    if (machine->query.relay && operation != SYMBOL_ID_NONE &&
        (machine->read_only || branch->collector->caller || machine->transaction) &&
        !grounded_op_is_type_pure(operation) &&
        !tm_is_sequence_operation(operation, branch->code->arity) &&
        !(operation == g_builtin_syms.format_args && branch->code->arity == 2 &&
          !atom_has_vars(call) && relay_data(call)) &&
        operation != g_builtin_syms.cons_atom && operation != g_builtin_syms.decons_atom &&
        operation != g_builtin_syms.union_atom) {
        raise_error(machine, call, "ReadOnlyEffect");
        return true;
    }
    bool cons = operation == g_builtin_syms.cons_atom && branch->code->arity == 2;
    bool split = operation == g_builtin_syms.decons_atom && branch->code->arity == 1;
    if (cons || split) {
        Atom *seq = call->expr.elems[cons ? 2 : 1];
        if (seq->kind == ATOM_VAR) return suspend_read(machine, branch, seq);
        if (!sequence_operand(machine, branch, branch->code->source, &seq)) return true;
        Atom *const *elements;
        CettaExprLen length;
        if (!atom_sequence_view(seq, &elements, &length) || (split && !length))
            return finish_branch(machine, branch, false);
        Atom *result;
        if (split) {
            Atom *rest = atom_sequence_like(&machine->arena, seq, elements + 1, length - 1);
            result = rest ? atom_expr2(&machine->arena, elements[0], rest) : NULL;
        } else if (atom_is_list(seq)) {
            if (length >= SIZE_MAX / sizeof(Atom *)) return false;
            Atom **parts = work(machine, (length + 1) * sizeof *parts);
            if (!parts) return false;
            parts[0] = call->expr.elems[1];
            if (length) memcpy(parts + 1, elements, length * sizeof *parts);
            result = atom_list(&machine->arena, parts, length + 1);
        } else result = atom_expr_prepend(&machine->arena, call->expr.elems[1], seq);
        branch->value = result;
        branch->code = NULL;
        return result != NULL;
    }
    if (operation == g_builtin_syms.union_atom && branch->code->arity == 2) {
        Atom *front = call->expr.elems[1], *back = call->expr.elems[2];
        if (front->kind == ATOM_VAR || back->kind == ATOM_VAR)
            return suspend_read(machine, branch, front->kind == ATOM_VAR ? front : back);
        if (!sequence_operand(machine, branch, branch->code->source, &front) ||
            !sequence_operand(machine, branch, branch->code->source, &back)) return true;
        Atom *const *left, *const *right;
        CettaExprLen m, n;
        branch->code = NULL;
        branch->value = call;
        if (!atom_sequence_view(front, &left, &m) || !atom_sequence_view(back, &right, &n)) return true;
        branch->value = back;
        if (!m) return true;
        if (n > SIZE_MAX / sizeof(Atom *) - m) return false;
        Atom **parts = cetta_malloc((m + n) * sizeof *parts);
        memcpy(parts, left, m * sizeof *parts);
        if (n) memcpy(parts + m, right, n * sizeof *parts);
        branch->value = atom_is_list(back) ? atom_list(&machine->arena, parts, m + n) :
            atom_expr(&machine->arena, parts, m + n);
        free(parts);
        return branch->value != NULL;
    }
    /* Comparing variable sharing is a query on open terms themselves.
     * Waiting for them to become ground would destroy the observation. */
    if (operation != SYMBOL_ID_NONE && atom_has_vars(call) &&
        !(machine->query.relay && operation == g_builtin_syms.alpha_eq)) {
        if (call->kind != ATOM_EXPR ||
            !tm_is_sequence_operation(operation, (uint32_t)(call->expr.len - 1)))
            return suspend_read(machine, branch, call);
        /* The projection needs the sequence shape and any index. Its
         * elements can be open syntax, including captured variables. */
        Atom *waiting[2];
        CettaExprLen count = 0;
        for (CettaExprIndex i = 1; i < call->expr.len; ++i)
            if (call->expr.elems[i]->kind == ATOM_VAR) waiting[count++] = call->expr.elems[i];
        if (count)
            return suspend_read(machine, branch, count == 1 ? waiting[0] :
                atom_expr(&machine->arena, waiting, count));
    }
    TmContinuation *before_result = branch->continuation;
    /* Only carry a negative read over a direct return. Other operands,
     * evaluation inside a binder or a second call at the same head
     * would require their own evidence. */
    bool direct = record && !arrows && before_result && before_result->arrows &&
        !before_result->arrows->next && (before_result->kind == K_CHECK ||
            (before_result->kind == K_ARGUMENT && before_result->code->arity == 1));
    if (arrows) {
        TmContinuation *check = continuation(machine, branch, K_CHECK, branch->code);
        if (!check) return false;
        check->arrows = arrows;
        branch->continuation = check;
    }
    if (operation != SYMBOL_ID_NONE && call->kind == ATOM_EXPR) {
        Atom **arguments = call->expr.elems + 1;
        uint32_t arity = (uint32_t)(call->expr.len - 1);
        Atom *projected[2];
        if ((call->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) &&
            arity <= 2 && !tm_is_sequence_operation(operation, arity)) {
            bool sequence_result;
            uint32_t mask = grounded_sequence_operands(operation, arity, &sequence_result);
            /* These observers read tuples, but do not implement list lifting. */
            if (arity == 1 && operation == g_builtin_syms.sort_strings) mask = 1;
            if (arity == 2 && (operation == g_builtin_syms.format_args ||
                               operation == g_builtin_syms.print_alternatives_bang)) mask = 2;
            if (mask) {
                for (uint32_t i = 0; i < arity; ++i) {
                    projected[i] = arguments[i];
                    if ((mask & (1u << i)) &&
                        !sequence_operand(machine, branch, branch->code->source, &projected[i]))
                        return true;
                }
                arguments = projected;
            }
        }
        CettaCallOutcome result;
        Atom *op = operation == atom_symbol_current_id(head) ? head : atom_symbol_id(&machine->arena, operation);
        if (!op) return false;
        if (tm_answers_project(machine->context, &machine->arena, operation, arguments,
                arity, branch->code->source, &branch->bindings, &result) ||
            grounded_call(&machine->arena, op, arguments, arity, &result)) {
            switch (result.kind) {
            case CETTA_CALL_VALUE:
                branch->code = NULL;
                branch->value = result.term;
                return true;
            case CETTA_CALL_FAILURE: return finish_branch(machine, branch, false);
            case CETTA_CALL_RAISED: machine->error = result.term; return true;
            case CETTA_CALL_INTERRUPTED: return false;
            case CETTA_CALL_SUSPENDED:
                return suspend_read(machine, branch, result.delayed ? result.delayed : call);
            }
        }
    }
    bool matched = false;
    size_t pending = 0;
    TmBranch *earlier = machine->suspended;
    const TmProgram *program = machine->program;
    relay_release_tail(machine, branch, call);
    const TmCode *written = branch->code;
    SymbolId key = tm_equation_head(call);
    size_t named = 0, named_end = program->len, wildcard = 0, wildcard_end = 0;
    /* A grounded operator cannot unify with a symbol. Keep the unkeyed
     * equations, including literal and variable heads, in source order.
     * A contextual or unresolved operator can still acquire a name. */
    bool literal_head = call->kind == ATOM_EXPR && call->expr.len &&
        call->expr.elems[0]->kind == ATOM_GROUNDED;
    if (key != SYMBOL_ID_NONE) {
        tm_equation_range(program, key, &named, &named_end);
        tm_equation_range(program, SYMBOL_ID_NONE, &wildcard, &wildcard_end);
        /* A shared word is data in a module, though the program define it. */
        if (written->shared) named = named_end;
        bool single = scalar && named_end - named == 1 && wildcard == wildcard_end;
        /* Native TMeTTa passes unmarked operands as syntax. Only its eager
         * profile and Relay have the demand used by this lowering. */
        if ((program->relay || machine->eager) && !arrows &&
            named < named_end && wildcard == wildcard_end) {
            bool handled, warming = false;
            size_t ordinal = program->by_head[named].ordinal;
            if (single && program->equations[ordinal]->scalar_pattern) {
                if (!tm_auto_apply(machine, branch, ordinal, call, &handled, &warming)) return false;
                if (handled) return true;
            }
            if (program->relay && !warming) {
                if (!relay_pure_apply(machine, branch, call, &handled)) return false;
                if (handled) return true;
            }
        }
        if (single) {
            const TmEquation *equation = program->equations[program->by_head[named].ordinal];
            int selected = equation->scalar_pattern ? scalar_equation(machine, branch, equation, call) : 2;
            if (selected < 0) return false;
            if (selected == 1) return true;
            if (selected == 0) {
                if (machine->query.relay) branch->continuation = before_result;
                branch->direct_miss = direct;
                branch->code = NULL;
                branch->value = call;
                return true;
            }
        }
    } else if (literal_head) {
        named_end = 0;
        tm_equation_range(program, SYMBOL_ID_NONE, &wildcard, &wildcard_end);
    }
    /* An equation that names no head is about the functions of the module, or
     * the program, that it stands in, and about the calls written there. */
    const Space *about = NULL;
    if (key == SYMBOL_ID_NONE || wildcard < wildcard_end) {
        about = cetta_relay_owner(machine->context, key);
        if (!about && (key == SYMBOL_ID_NONE || named == named_end)) about = written->home;
    }
    Atom *read = call;
    int reading = named < named_end || wildcard < wildcard_end ?
        relay_local_value(machine, branch, &read) : 2;
    while (named < named_end || wildcard < wildcard_end) {
        size_t i;
        if (key == SYMBOL_ID_NONE && !literal_head) i = named++;
        else if (wildcard == wildcard_end || (named < named_end &&
                 program->by_head[named].ordinal < program->by_head[wildcard].ordinal))
            i = program->by_head[named++].ordinal;
        else i = program->by_head[wildcard++].ordinal;
        const TmEquation *equation = program->equations[i];
        if (!equation->names_head && equation->home != about) continue;
        TmScope *projected = NULL;
        int local = relay_local_scope(machine, reading, NULL, equation->schema, NULL,
                                      equation->local ? equation->left : NULL, read, &projected);
        if (local < 0) return false;
        if (!local) continue;
        TmBranch *candidate = clone_branch(machine, branch);
        if (!candidate) return false;
        if (local == 1) {
            if (relay_result_clash(machine, branch, equation->body, call)) {
                matched = true;
                if (!finish_branch(machine, candidate, false)) return false;
                continue;
            }
            candidate->scope = projected;
            candidate->code = equation->body;
            candidate->value = NULL;
            matched = true;
            schedule(machine, candidate);
            continue;
        }
        TmScope *scope = open_scope(machine, NULL, equation->schema, &candidate->bindings);
        if (!scope) return false;
        Atom *opened = syntax(machine, scope, equation->left);
        if (!opened) return false;
        int matched_data = match_data(machine, &candidate->bindings, opened, call);
        if (matched_data < 0) return false;
        if (!matched_data) {
            if (!finish_branch(machine, candidate, false)) return false;
            continue;
        }
        if (matched_data == 1 && relay_result_clash(machine, branch, equation->body, call)) {
            matched = true;
            if (!finish_branch(machine, candidate, false)) return false;
            continue;
        }
        candidate->scope = scope;
        candidate->code = equation->body;
        candidate->value = NULL;
        if (matched_data == 2) {
            if (!suspend_constraints(machine, candidate)) return false;
            ++pending;
        } else {
            matched = true;
            schedule(machine, candidate);
        }
    }
    if (matched) return finish_branch(machine, branch, false);
    /* A call with no matching rule remains syntax. Only a branch
     * that produced a result must check its type. */
    if (machine->query.relay) branch->continuation = before_result;
    branch->direct_miss = direct && !pending;
    branch->code = NULL;
    branch->value = call;
    if (pending) {
        TmCallCensus *census = work(machine, sizeof *census);
        if (!census) return false;
        census->caller = branch;
        census->pending = pending;
        for (TmBranch *candidate = machine->suspended; candidate != earlier; candidate = candidate->next)
            candidate->census = census;
        machine->active = NULL;
    }
    return true;
}

static bool call_arguments(TmMachine *machine, TmBranch *branch, TmCode *code,
    uint32_t first, Atom **arguments, Atom *head, TmArrow *arrows,
    const TmStrategy *strategy, const AbtSignatureEntry *binding) {
    arguments[0] = head;
    for (uint32_t visit = first; visit < code->arity; ++visit) {
        uint32_t i = strategy ? strategy->order[visit] : visit;
        if (argument_is_value(machine, code, head, arrows, i, strategy, visit, binding)) {
            TmContinuation *frame = continuation(machine, branch, K_ARGUMENT, code);
            if (!frame) return false;
            frame->position = i;
            frame->arguments = arguments;
            frame->arrows = arrows;
            frame->strategy = strategy;
            frame->binding = binding;
            frame->next_argument = visit + 1;
            if (i + 1 == code->arity && !strategy && !binding && !arrows) {
                Atom *wanted = relay_wanted(machine, frame->next);
                if (wanted && code->head && relay_same_form(wanted, code) &&
                    relay_shape_head(machine, branch, code, RELAY_CONSTRUCTOR))
                    frame->expected = wanted->expr.elems[i+1];
            }
            branch->continuation = frame;
            branch->code = code->children[i];
            branch->value = NULL;
            return true;
        }
        TmCode *operand = code->children[i];
        bool delayed = strategy && strategy->capture && visit >= strategy->demanded &&
            !(binding && binding->depths[i]);
        bool own = relay_own_word(machine, code, head);
        bool search = own && !code->authored && code->arity == 1 &&
            (tm_named(head, "search") || tm_named(head, "work:live"));
        bool suspend = machine->query.relay && machine->ready_call != code && (delayed || search);
        if (machine->ready_call != code && !suspend && operand->op == TM_HOLD &&
            !(binding && binding->depths[i]) &&
            !(own && (relay_judgment_head(head, code->arity) ||
              relay_eliminator(head, code->arity))))
            operand = operand->children[0];
        arguments[i + 1] = suspend ? relay_capture(machine, branch, operand, true) :
            quote_text(machine, branch, operand, branch->scope);
        if (!arguments[i + 1]) return false;
    }
    Atom *call = code->head ?
        atom_expr(&machine->arena, arguments, code->arity + 1) : head;
    if (!call) return false;
    TmContinuation *dispatch = continuation(machine, branch, K_DISPATCH, code);
    if (!dispatch) return false;
    dispatch->call = call;
    dispatch->arrows = arrows;
    branch->continuation = dispatch;
    branch->code = NULL;
    branch->value = call;
    return true;
}

static bool reflect(TmMachine *machine, TmBranch *branch, Atom *bag) {
    TmAnswers *answers = tm_answers_get(machine->context, bag);
    if (answers) {
        for (CettaIndex i = 0; i < answers->bank.len; ++i) {
            CettaIndex index = answers->ordered ? answers->bank.len - 1 - i : i;
            const AnswerRecord *record = answer_bank_get(&answers->bank, index);
            TmBranch *alternative = clone_branch(machine, branch);
            if (!alternative) return false;
            int opened = tm_answer_open(&machine->arena, record, &alternative->bindings,
                &alternative->value);
            if (opened < 0) return false;
            if (!opened) {
                if (!finish_branch(machine, alternative, false)) return false;
                continue;
            }
            alternative->code = NULL;
            schedule(machine, alternative);
        }
    } else {
        Atom *const *elements;
        CettaExprLen length;
        if (tm_handle_value(bag) || !atom_sequence_view(bag, &elements, &length)) {
            raise_error(machine, bag, "ExpectedAnswerSpaceOrSequence");
            return true;
        }
        bool ordered = atom_is_list(bag);
        for (CettaExprIndex i = 0; i < length; ++i) {
            TmBranch *alternative = clone_branch(machine, branch);
            if (!alternative) return false;
            alternative->code = NULL;
            alternative->value = elements[ordered ? length - 1 - i : i];
            schedule(machine, alternative);
        }
    }
    return finish_branch(machine, branch, false);
}

static int refine_bindings(TmMachine *, const Bindings *, Bindings *, Atom *, Atom *, bool);

typedef struct {
    Space *space;
    SpaceReadToken version;
    TmCaptureSet captures;
    Atom *pattern;
    bool consulted;
    bool indexed;
    bool watch;
    TmReadKey *keys;
} TmQuerySpace;

typedef struct {
    TmBranch *first, *last;
} TmMatches;

/* A comma in the written template contributes one body per part. Values
 * obtained from a variable are delivered intact, including executable code. */
static TmCode *match_body(TmMachine *m, TmCode *code) {
    TmCode *body = code->children[2];
    if (!tm_named(code->head->source, "transform") || !body->head ||
        !tm_named(body->head->source, ",")) return body;
    TmCode *parts = work(m, sizeof *parts);
    if (!parts) return NULL;
    *parts = *body;
    parts->op = body->arity ? TM_CHOICE : TM_FAIL;
    return parts;
}

/* Intermediate alternatives remain local to the read. Only complete
 * selections enter the ordinary evaluation queue. */
static bool accept_match(TmMachine *machine, TmBranch *answer, TmContinuation *frame,
                         Atom *enumerated, TmMatches *matches) {
    if (matches) {
        if (matches->last) matches->last->next = answer;
        else matches->first = answer;
        matches->last = answer;
        return true;
    }
    answer->code = NULL;
    answer->value = enumerated;
    if (!enumerated) {
        TmCode *body = frame->code->children[2];
        answer->value = quote_text(machine, answer, body, frame->scope);
        if (!answer->value) return false;
        if (machine->query.relay && body->op != TM_DATA) {
            /* The read has selected an occurrence. Keep its instantiated
             * template visible and its continuation protected until entry. */
            TmContinuation *route = continuation(machine, answer, K_ROUTE, frame->code);
            if (!route) return false;
            answer->continuation = route;
        }
    }
    if (answer->bindings.eq_len) return suspend_constraints(machine, answer);
    schedule(machine, answer);
    return true;
}

/* Only a complete selection returns to the caller. A later conjunct may
 * supply the information needed by a residual contextual equation. */
static SpaceMatchOccurrenceVerdict extend_match(TmMachine *machine, TmBranch *caller, TmContinuation *frame,
                         Atom *pattern, Atom *stored, bool lent, TmMatches *matches) {
    TmBranch *answer = clone_branch(machine, caller);
    if (!answer) return SPACE_MATCH_OCCURRENCE_FAILED;
    Atom *opened = open_stored_atom(machine, &answer->bindings, stored, lent);
    if (!opened) return SPACE_MATCH_OCCURRENCE_FAILED;
    int matched = 1;
    if (pattern && caller->bindings.eq_len) {
        /* Submit the pending equations and this read together. A plain
         * variable match would otherwise test the old equations before
         * the contextual solver could apply the newly learned closure. */
        Bindings refined;
        bindings_init(&refined);
        matched = refine_bindings(machine, &answer->bindings, &refined, pattern, opened, false);
        if (matched > 0) bindings_replace(&answer->bindings, &refined);
        bindings_free(&refined);
    } else if (pattern) matched = match_data(machine, &answer->bindings, pattern, opened);
    if (matched < 0) return SPACE_MATCH_OCCURRENCE_FAILED;
    if (!matched) return finish_branch(machine, answer, false)
        ? SPACE_MATCH_OCCURRENCE_UNMET : SPACE_MATCH_OCCURRENCE_FAILED;
    return accept_match(machine, answer, frame, pattern ? NULL : opened, matches)
        ? SPACE_MATCH_OCCURRENCE_MET : SPACE_MATCH_OCCURRENCE_FAILED;
}

/* A flat, rigid field can refute a candidate before opening its slots.
 * Contextual applications and declared binders go to the scoped matcher. */
static bool flat_read_key(const TmMachine *machine, const Atom *term) {
    if (!term || term->kind != ATOM_EXPR || !term->expr.len || term->expr.len - 1 > UINT32_MAX)
        return false;
    Atom *head = term->expr.elems[0];
    if (head->kind != ATOM_SYMBOL || tm_named(head, "ctx") ||
        abt_signature_lookup(&machine->program->binders, atom_symbol_current_id(head), (uint32_t)(term->expr.len - 1)))
        return false;
    for (CettaExprIndex i = 1; i < term->expr.len; ++i)
        if (term->expr.elems[i]->kind != ATOM_VAR && !tm_scalar_leaf(term->expr.elems[i])) return false;
    return true;
}

static bool notation_head(const Atom *head) {
    return head && head->kind == ATOM_SYMBOL &&
        (tm_named(head, "ABTBind") || tm_named(head, "fn") ||
         tm_named(head, "Pi") || tm_named(head, "Sigma"));
}

/* An already committed scalar can also rule out a stored atom. A retained read
 * records the actual cell it used, including when the atom is skipped. */
static int flat_read_refutes(const TmMachine *machine, const Atom *pattern, const Atom *stored,
                             TmCaptureSet *observed) {
    if (!stored || machine->program->mixed.in_term_binders ||
        atom_may_be_contextual(stored) || atom_structural_may_have_internal_tag(stored))
        return 0;
    if (stored->kind != ATOM_EXPR) return stored->kind == ATOM_VAR ? 0 : 1;
    if (!stored->expr.len) return 1;
    Atom *head = stored->expr.elems[0];
    if (head->kind != ATOM_SYMBOL) return head->kind == ATOM_VAR ? 0 : 1;
    if (notation_head(head)) return 0;
    if (pattern->expr.len != stored->expr.len ||
        atom_symbol_current_id(pattern->expr.elems[0]) != atom_symbol_current_id(head))
        return 1;
    struct CettaTmettaRuntime *world = tm_world(machine);
    for (CettaExprIndex i = 1; i < stored->expr.len; ++i) {
        Atom *left = pattern->expr.elems[i], *right = stored->expr.elems[i];
        if (left->kind == ATOM_VAR) continue;
        if (right->kind == ATOM_EXPR) return 1;
        if (right->kind != ATOM_VAR) {
            if (!atom_eq(left, right)) return 1;
            continue;
        }
        VarId name = right->var_id;
        if (!tm_captured(world, name)) continue;
        BindingValue value = bindings_lookup_value_id(&world->captures, name);
        if (!value.skeleton || binding_value_is_contextual(value) ||
            !tm_scalar_leaf(value.skeleton) || atom_eq(left, value.skeleton)) continue;
        if (observed && !capture_contains(observed, name) && !capture_insert(observed, name)) return -1;
        return 1;
    }
    return 0;
}

/* Use only scalar keys whose equality the index knows. A row must also
 * keep its physical form when opened: even a closed ctx can change heads. */
static bool rigid_key(const TmMachine *machine, const Atom *key) {
    if (!flat_read_key(machine, key) || tm_named(key->expr.elems[0], "ABTBind"))
        return false;
    for (CettaExprIndex i = 1; i < key->expr.len; ++i) {
        Atom *field = key->expr.elems[i];
        if (field->kind == ATOM_GROUNDED && field->ground.gkind == GV_FLOAT) return false;
    }
    return true;
}

static bool float_node(const Atom *x, void *unused) {
    (void)unused;
    return x->kind == ATOM_GROUNDED && x->ground.gkind == GV_FLOAT;
}

/* A closed atom of plain data with a literal head. A pattern with this value
 * asks whether the source has that very atom, however deep it is. */
static bool closed_key(const TmMachine *machine, const Atom *key) {
    if (!key || key->kind != ATOM_EXPR || !key->expr.len || key->expr.len - 1 > UINT32_MAX)
        return false;
    const Atom *head = key->expr.elems[0];
    if (head->kind != ATOM_SYMBOL || notation_head(head) || tm_named(head, "ctx") ||
        tm_named(head, ",") || tm_named(head, "|") ||
        abt_signature_lookup(&machine->program->binders, atom_symbol_current_id(head),
                             (uint32_t)(key->expr.len - 1)) ||
        !relay_pure_value_ok(machine->program, key))
        return false;
    bool complete = false;
    return !atom_graph_any_checked(key, float_node, NULL, NULL, SIZE_MAX, &complete) && complete;
}

/* Every visited leg participates, even when it yielded nothing.
 * Variables in this test are wildcards, not retained slot identities. */
static bool same_read_key(const TmReadKey *key, const Atom *b, bool flat) {
    const Atom *a = key->pattern;
    if (!a) return !flat && key->length == b->expr.len && key->head == atom_symbol_current_id(b->expr.elems[0]);
    if (!flat) return false;
    if (a->expr.len != b->expr.len) return false;
    for (CettaExprIndex i = 0; i < a->expr.len; ++i) {
        Atom *x = a->expr.elems[i], *y = b->expr.elems[i];
        if (x->kind == ATOM_VAR && y->kind == ATOM_VAR) continue;
        if (!atom_eq(x, y)) return false;
    }
    return true;
}

static bool watch_key(TmMachine *m, TmQuerySpace *source, Atom *pattern) {
    bool flat = rigid_key(m, pattern);
    if (!flat) {
        /* Opening a contextual field can change that field completely.
         * Only a literal, non-binding outer constructor survives. This
         * is a dependency approximation, never an index or a match. */
        Atom *head = pattern && pattern->kind == ATOM_EXPR && pattern->expr.len ?
            pattern->expr.elems[0] : NULL;
        if (!head || head->kind != ATOM_SYMBOL || notation_head(head) ||
            tm_named(head, "ctx") || tm_named(head, ",") || tm_named(head, "|") ||
            pattern->expr.len - 1 > UINT32_MAX ||
            abt_signature_lookup(&m->program->binders, atom_symbol_current_id(head), (uint32_t)(pattern->expr.len - 1))) {
            source->watch = false;
            return true;
        }
    }
    if (source->keys && same_read_key(source->keys, pattern, flat)) return true;
    /* An advancing generator can perform the same read indefinitely.
     * Reuse the latest immutable test, never a result or its bindings. */
    if (!source->keys) {
        TmRead *last = m->root.reads;
        while (last && last->version.space != source->space) last = last->next;
        if (last && last->keys && !last->keys->next &&
            same_read_key(last->keys, pattern, flat)) {
            source->keys = last->keys;
            return true;
        }
    }
    TmReadKey *key = work(m, sizeof *key);
    if (!key) return false;
    key->head = atom_symbol_current_id(pattern->expr.elems[0]);
    key->length = pattern->expr.len;
    key->pattern = flat ? atom_deep_copy_single(&m->arena, pattern) : NULL;
    if (flat && !key->pattern) return false;
    key->next = source->keys;
    source->keys = key;
    return true;
}

static bool query_form(const Atom *term, const char *head) {
    return term && term->kind == ATOM_EXPR && term->expr.len && tm_named(term->expr.elems[0], head);
}

/* Whether an atom that is not rigid can meet a leg of the pattern that is
 * read by its key. An atom keeps its head and its number of fields when it is
 * opened; a variable, a ctx or a computed head can meet any leg. */
static bool can_meet(const TmMachine *machine, const Atom *root_pattern, const Atom *stored) {
    if (stored->kind != ATOM_EXPR || !stored->expr.len) return stored->kind == ATOM_VAR;
    const Atom *head = stored->expr.elems[0];
    if (head->kind != ATOM_SYMBOL || tm_named(head, "ctx")) return true;
    const Atom *inline_stack[64];
    const Atom **stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    bool meets = false;
    stack[sp++] = root_pattern;
    while (sp) {
        const Atom *pattern = stack[--sp];
        if (!query_form(pattern, ",") && !query_form(pattern, "|")) {
            if (rigid_key(machine, pattern) && atom_symbol_current_id(pattern->expr.elems[0]) == atom_symbol_current_id(head) &&
                pattern->expr.len == stored->expr.len) {
                meets = true;
                break;
            }
            continue;
        }
        for (CettaExprIndex i = pattern->expr.len; i > 1; --i) {
            if (sp == cap) {
                size_t nc = cap * 2;
                if (nc <= cap || nc > SIZE_MAX / sizeof *stack) { meets = true; goto done; }
                const Atom **grown = stack == inline_stack
                    ? malloc(nc * sizeof *grown)
                    : realloc(stack, nc * sizeof *grown);
                if (!grown) { meets = true; goto done; }
                if (stack == inline_stack) memcpy(grown, inline_stack, sp * sizeof *grown);
                stack = grown; cap = nc;
            }
            stack[sp++] = pattern->expr.elems[i - 1];
        }
    }
done:
    if (stack != inline_stack) free(stack);
    return meets;
}

/* Certified whole-space indexability for rigid-key match queries.
 * An atom with no contextual applications, no internal carriers and no
 * top-level binder notation keeps its physical head, arity and scalar
 * coordinates across opening, so the native space index offers every
 * matching candidate, including stored and captured variables.
 * A contextual expression headed by a plain symbol taints only that head;
 * any top-level contextual, binder-notation or carrier atom taints all heads. */
enum { TM_SPACE_CERT_SLOTS = 64, TM_SPACE_TAINT_CAP = 32 };

typedef struct {
    SymbolId heads[TM_SPACE_TAINT_CAP];
    uint8_t count;
    bool all;
    /* Variable-bearing rows can read live captures. Their head remains
     * indexable but the answer environments must be formed at selection. */
    SymbolId open_heads[TM_SPACE_TAINT_CAP];
    uint8_t open_count;
    bool open_all;
} TmSpaceTaint;

typedef struct {
    SpaceReadToken version;
    uint64_t modules;
    CettaCount checked_own;
    TmSpaceTaint taint;
    bool valid;
} TmSpaceIndexCert;

static _Thread_local TmSpaceIndexCert tm_space_certs[TM_SPACE_CERT_SLOTS];

static size_t space_cert_slot(const Space *space) {
    uint64_t id = space_instance_id(space);
    return (size_t)((id ^ (id >> 7) ^ (id >> 14)) & (TM_SPACE_CERT_SLOTS - 1u));
}

static void space_taint_atom(TmSpaceTaint *taint, const Atom *stored) {
    if (taint->all) return;
    if (!stored || atom_structural_may_have_internal_tag(stored)) {
        taint->all = true;
        return;
    }
    bool expr = stored->kind == ATOM_EXPR && stored->expr.len;
    const Atom *head = expr ? stored->expr.elems[0] : NULL;
    if (!taint->open_all && atom_has_vars(stored)) {
        if (!head || head->kind != ATOM_SYMBOL) taint->open_all = true;
        else {
            uint8_t i = 0;
            while (i < taint->open_count && taint->open_heads[i] != atom_symbol_current_id(head)) ++i;
            if (i == TM_SPACE_TAINT_CAP) taint->open_all = true;
            else if (i == taint->open_count) taint->open_heads[taint->open_count++] = atom_symbol_current_id(head);
        }
    }
    if (head && notation_head(head)) {
        taint->all = true;
        return;
    }
    if (!atom_may_be_contextual(stored) && !atom_may_mention_binder(stored) &&
        !relay_record_needs_scope(stored)) return;
    if (head && head->kind == ATOM_SYMBOL && !tm_named(head, "ctx")) {
        SymbolId sym = atom_symbol_current_id(head);
        for (uint8_t i = 0; i < taint->count; ++i)
            if (taint->heads[i] == sym) return;
        if (taint->count < TM_SPACE_TAINT_CAP) {
            taint->heads[taint->count++] = sym;
            return;
        }
    }
    taint->all = true;
}

static bool space_taint_allows(const TmSpaceTaint *taint, SymbolId head) {
    if (taint->all) return false;
    for (uint8_t i = 0; i < taint->count; ++i)
        if (taint->heads[i] == head) return false;
    return true;
}

static bool space_index_eligible(const Space *space) {
    return space && space_plan_is_bag(space) && !space_dense_facts(space) &&
        !space->overlay_base && !space_imported_length(space) &&
        space_match_scan_admits(space) &&
        !space_match_reads_occurrences(space, space_view_length64(space));
}

static bool space_cert_current(const Space *space, SpaceReadToken live) {
    const TmSpaceIndexCert *cert = &tm_space_certs[space_cert_slot(space)];
    return cert->valid && cert->version.space == space &&
        cert->version.instance_id == live.instance_id &&
        space_read_token_matches_live_space(cert->version, space) &&
        cert->modules == space_module_dependency_epoch(space);
}

/* Append-only additions to a certified space inspect only the new own
 * tail. A changed prefix or dependency needs a fresh certificate. */
static const TmSpaceTaint *space_taint_current(Space *space, SpaceReadToken live) {
    TmSpaceIndexCert *cert = &tm_space_certs[space_cert_slot(space)];
    uint64_t modules = space_module_dependency_epoch(space);
    if (!cert->valid || cert->version.space != space ||
        cert->version.instance_id != live.instance_id)
        return NULL;
    if (space_read_token_matches_live_space(cert->version, space) &&
        cert->modules == modules)
        return &cert->taint;
    if (!cert->taint.all && space_read_token_prefix_intact(cert->version) &&
        cert->modules == modules) {
        CETTA_SCOPED_SPACE_OBSERVE(scan, space);
        CettaCount end = space_length64(space);
        if (end >= cert->checked_own && space_read_token_matches_live_space(live, space)) {
            for (CettaIndex i = cert->checked_own; !cert->taint.all && i < end; ++i)
                space_taint_atom(&cert->taint, space_get_at64(space, i));
            cert->version = live;
            cert->modules = space_module_dependency_epoch(space);
            cert->checked_own = end;
            return &cert->taint;
        }
    }
    return NULL;
}

/* 1 and 0 are the decision for this head. -1 needs a new scan. */
static int space_head_certified(Space *space, SpaceReadToken live, SymbolId head) {
    const TmSpaceTaint *taint = space_taint_current(space, live);
    return taint ? (int)space_taint_allows(taint, head) : -1;
}

static void space_record_taint_cert(const Space *space, SpaceReadToken version,
                                    uint64_t modules, CettaCount own,
                                    const TmSpaceTaint *taint) {
    if (!space) return;
    TmSpaceIndexCert *cert = &tm_space_certs[space_cert_slot(space)];
    cert->version = version;
    cert->modules = modules;
    cert->checked_own = own;
    cert->taint = *taint;
    cert->valid = true;
}

static const TmSpaceTaint *space_rows_at(Space *space, SpaceReadToken live) {
    TmSpaceIndexCert *cert = &tm_space_certs[space_cert_slot(space)];
    if (!space_taint_current(space, live)) {
        CETTA_SCOPED_SPACE_OBSERVE(scan, space);
        TmSpaceTaint taint = {0};
        uint64_t modules = space_module_dependency_epoch(space);
        CettaCount own = space_length64(space);
        for (CettaIndex i = 0; !taint.all && i < own; ++i)
            space_taint_atom(&taint, space_get_at64(space, i));
        if (tm_capacity_failed() || !space_read_token_matches_live_space(live, space) ||
            modules != space_module_dependency_epoch(space)) return NULL;
        space_record_taint_cert(space, live, modules, own, &taint);
    }
    return &cert->taint;
}

bool cetta_relay_space_plain_facts(const CettaLibraryContext *context, Space *space) {
    if (!space || (context && context->tmetta_runtime &&
                   context->tmetta_runtime->captured))
        return false;
    const TmSpaceTaint *rows = space_rows_at(space, space_read_token(space));
    return rows && !rows->all && rows->count == 0u;
}

/* The same certificate licenses initial and later Transform legs.
 * A first selection can stop before the last row: certify independently
 * of the walked prefix, or leave this selector open. */
static int transaction_indexable(void *context, Space *space, const Bindings *bindings,
                                  Atom *pattern, Atom *resolved) {
    TmTransaction *t = context;
    TmMachine *m = t->machine;
    if (!t->borrow_reads || bindings->eq_len || bindings->prime_ext ||
        m->program->mixed.in_term_binders || !rigid_key(m, pattern) || !rigid_key(m, resolved) ||
        !space_index_eligible(space) || space_has_dependencies(space)) return 0;
    SpaceReadToken live = space_read_token(space);
    SymbolId head = atom_symbol_current_id(resolved->expr.elems[0]);
    int cert = space_head_certified(space, live, head);
    if (cert >= 0) return cert;
    CETTA_SCOPED_SPACE_OBSERVE(scan, space);
    CettaCount count = space_length64(space);
    TmSpaceTaint taint = {0};
    for (CettaIndex i = 0; !taint.all && i < count; ++i) {
        if (!transaction_spend(t, 1)) return -1;
        space_taint_atom(&taint, space_get_at64(space, i));
    }
    if (tm_capacity_failed() || !space_read_token_matches_live_space(live, space)) {
        m->episode.completion = tm_capacity_failed() ?
            CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_INVALIDATED;
        return -1;
    }
    space_record_taint_cert(space, live, space_module_dependency_epoch(space), count, &taint);
    return space_taint_allows(&taint, head);
}

/* A certified space can narrow even the first rigid pattern through the native
 * space index. The index offers occurrences in slot order, never bindings;
 * the authored pattern and caller still decide every match. */
typedef struct {
    TmMachine *machine;
    TmBranch *branch;
    TmContinuation *frame;
    TmQuerySpace *source;
    Atom *pattern, *refute_key, *structural;
    TmCaptureSet *captures;
    TmMatches *matches;
    TmSpaceTaint *record;
    bool certify;
} TmSelection;

/* The pattern may have bound slots from earlier legs. A resolved rigid
 * pattern and a closed record without binder syntax need exactly the
 * structural reader. Open rows may introduce captured slots. Scoped rows
 * and pending equations must be opened together by the contextual solver. */
static SpaceMatchOccurrenceVerdict select_record(TmSelection *s, Atom *stored,
        const SpaceMatchScan *scan, SpaceMatchScanOccurrence read) {
    TmMachine *m = s->machine;
    if (s->record) space_taint_atom(s->record, stored);
    if (s->certify && !(rigid_key(m, stored) && !atom_has_vars(stored) &&
            (!m->query.relay ||
             relay_record_view(&m->program->binders, &m->arena, stored) == stored)))
        s->certify = !can_meet(m, s->source->pattern, stored);
    if (s->refute_key) {
        int refuted = flat_read_refutes(m, s->refute_key, stored, s->captures);
        if (refuted < 0) return SPACE_MATCH_OCCURRENCE_FAILED;
        if (refuted) return SPACE_MATCH_OCCURRENCE_UNMET;
    }
    if (scan && s->structural && stored && !atom_has_vars(stored) &&
        !atom_may_mention_binder(stored) && !atom_may_be_contextual(stored) &&
        !atom_structural_may_have_internal_tag(stored) &&
        (!m->query.relay || !relay_record_needs_scope(stored))) {
        Bindings solution;
        SpaceMatchOccurrenceVerdict met = space_match_scan_bind(scan, read, s->structural,
            &s->branch->bindings, &m->arena, &solution, NULL);
        if (met != SPACE_MATCH_OCCURRENCE_MET) return met;
        TmBranch *answer = fork_branch(m, s->branch, &solution, NULL);
        if (!answer) {
            bindings_free(&solution);
            return SPACE_MATCH_OCCURRENCE_FAILED;
        }
        return accept_match(m, answer, s->frame, NULL, s->matches)
            ? SPACE_MATCH_OCCURRENCE_MET : SPACE_MATCH_OCCURRENCE_FAILED;
    }
    if (s->captures && !capture_dependency(m, s->captures, stored, true))
        return SPACE_MATCH_OCCURRENCE_FAILED;
    return extend_match(m, s->branch, s->frame, s->pattern, stored, scan != NULL, s->matches);
}

static SpaceMatchOccurrenceVerdict select_occurrence(void *context,
        const SpaceMatchScan *scan, SpaceMatchScanOccurrence read) {
    return select_record(context, space_match_scan_occurrence_stored(scan, read), scan, read);
}

static bool reads_closed_records(TmMachine *, TmBranch *, TmQuerySpace *, Atom *);

/* Only a closed record can postpone matching without changing its
 * captured inputs. The certificate belongs to this exact space version.
 * The caller's template is opened once, while its source scope is live. */
static bool can_defer_selection(TmMachine *m, TmBranch *branch, TmContinuation *frame,
        TmQuerySpace *source, Atom *key) {
    return branch->collector == &m->root && !frame->code->children[2]->lexical &&
        reads_closed_records(m, branch, source, key);
}

static bool reads_closed_records(TmMachine *m, TmBranch *branch, TmQuerySpace *source, Atom *key) {
    if (m->transaction || branch->producer || !cetta_relay_pure_enabled() ||
        !space_match_scan_reads_as_engine(source->space) ||
        space_reads_newest_first(source->space))
        return false;
    SymbolId head = atom_symbol_current_id(key->expr.elems[0]);
    const TmSpaceTaint *rows = space_rows_at(source->space, source->version);
    if (!rows || rows->open_all || !space_taint_allows(rows, head)) return false;
    for (uint8_t i = 0; i < rows->open_count; ++i)
        if (rows->open_heads[i] == head) return false;
    return true;
}

static bool watch_selection_key(void *context, Atom *resolved) {
    TmSelection *selection = context;
    return watch_key(selection->machine, selection->source, resolved);
}

/* Eager selection pushes occurrences in slot order onto the pending stack.
 * Opening the same pin newest-first lets the first solution stand for the
 * entire segment, in exactly its eventual dispatch order. */
static SpaceMatchCursorStatus select_stream(TmMachine *m, TmBranch *branch,
        TmContinuation *frame, TmQuerySpace *source, Atom *key, bool joined) {
    Space *space = source->space;
    TmReadSuffix *suffix = calloc(1, sizeof *suffix);
    if (!suffix) return SPACE_MATCH_CURSOR_FAILED;
    SpaceMatchStream *stream = &suffix->stream;
    SpaceMatchCursorStatus opened = joined
        ? space_match_stream_open_join(stream, space, key->expr.elems + 1, key->expr.len - 1,
                                       &branch->bindings, SPACE_MATCH_SCAN_NEWEST_FIRST)
        : space_match_stream_open(stream, space, &m->arena, key, &branch->bindings,
                                  SPACE_MATCH_SCAN_NEWEST_FIRST);
    if (opened != SPACE_MATCH_CURSOR_READY) {
        free(suffix);
        return opened;
    }
    if (joined && source->watch) {
        TmSelection selection = {.machine = m, .source = source};
        if (!space_match_join_keys(stream->join, watch_selection_key, &selection)) {
            release_read_suffix(suffix);
            return SPACE_MATCH_CURSOR_FAILED;
        }
    }
    SpaceMatchScanStep step = space_match_stream_peek(stream);
    if (step != SPACE_MATCH_SCAN_OCCURRENCE) {
        if (step != SPACE_MATCH_SCAN_END)
            m->episode.completion = space_match_scan_incompletion(step);
        release_read_suffix(suffix);
        return step == SPACE_MATCH_SCAN_END ? SPACE_MATCH_CURSOR_READY : SPACE_MATCH_CURSOR_FAILED;
    }
    Atom *body = frame->code->children[2]->source;
    suffix->body = atom_has_vars(body) ? syntax(m, frame->scope, body) : body;
    if (!suffix->body || (space != m->home && !atom_space(&m->arena, space))) {
        release_read_suffix(suffix);
        return SPACE_MATCH_CURSOR_FAILED;
    }
    TmBranch *first = fork_branch(m, branch, NULL, stream);
    if (!first) {
        release_read_suffix(suffix);
        return SPACE_MATCH_CURSOR_FAILED;
    }
    first->suffix = suffix;
    return accept_match(m, first, frame, NULL, NULL)
        ? SPACE_MATCH_CURSOR_READY : SPACE_MATCH_CURSOR_FAILED;
}

static SpaceMatchScanStep next_selection(TmMachine *m, TmBranch *b, TmReadSuffix *suffix,
                                         TmBranch **out) {
    SpaceMatchScanStep step = space_match_stream_peek(&suffix->stream);
    if (step != SPACE_MATCH_SCAN_OCCURRENCE) return step;
    Atom *body = suffix->body;
    Atom *value = atom_has_vars(body)
        ? bindings_apply_graph(&suffix->stream.selected, &m->arena, body) : body;
    if (!value || tm_capacity_failed()) return SPACE_MATCH_SCAN_FAILED;
    TmBranch *next = fork_branch(m, b, NULL, &suffix->stream);
    if (!next) return SPACE_MATCH_SCAN_FAILED;
    next->value = value;
    next->suffix = suffix;
    *out = next;
    return SPACE_MATCH_SCAN_OCCURRENCE;
}

/* Detach a single selected occurrence from its logical successors. The
 * next one is inserted directly behind it before FIFO or DFS dispatch.
 * Failure leaves the links and the selected solution available for retry. */
static SpaceMatchScanStep split_selection(TmMachine *m, TmBranch *b) {
    TmBranch *next;
    SpaceMatchScanStep step = next_selection(m, b, b->suffix, &next);
    if (step == SPACE_MATCH_SCAN_END) {
        release_read_suffix(b->suffix);
        b->suffix = NULL;
    }
    if (step != SPACE_MATCH_SCAN_OCCURRENCE) return step;
    b->suffix = NULL;
    next->next = b->next;
    b->next = next;
    if (m->pending_tail == b) m->pending_tail = next;
    return SPACE_MATCH_SCAN_OCCURRENCE;
}

static bool ready_count(const TmMachine *m, CettaCount *out) {
    CettaCount count = 0;
    for (TmBranch *b = m->pending; b; b = b->next) {
        CettaCount extra = 0;
        if (b->suffix && !space_match_stream_remaining(&b->suffix->stream, &extra)) return false;
        if (extra >= UINT64_MAX - count) return false;
        count += 1 + extra;
    }
    *out = count;
    return true;
}

/* A full permutation or portable checkpoint can address each continuation
 * independently. No body runs and the ticket revision is unchanged. */
static bool expose_selections(TmMachine *m) {
    for (TmBranch *b = m->pending; b; b = b->next) {
        if (!b->suffix) continue;
        SpaceMatchScanStep step = split_selection(m, b);
        if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) return false;
    }
    return true;
}

/* The Space cursor visits a sequence in its declared order. The dispatcher
 * pushes final answers at the front. Reverse just this scan's contribution
 * to compensate, including prefixes that will be pushed by a later leg. */
static void order_selection(TmBranch **first, TmBranch **last, TmBranch *after) {
    TmBranch *it = *first, *prev = after;
    if (it == after) return;
    if (!after) *last = it;
    while (it != after) {
        TmBranch *next = it->next;
        it->next = prev;
        prev = it;
        it = next;
    }
    *first = prev;
}

static bool scan_matches(TmMachine *machine, TmBranch *branch, TmContinuation *frame,
                         TmQuerySpace *source, Atom *pattern, TmCaptureSet *captures, TmMatches *matches) {
    Space *space = source->space;
    SpaceMatchScan scan;
    space_match_scan_init_empty(&scan);
    bool borrowed = false, certify = false, record_cert = false;
    Atom *key = pattern;
    bool plain_branch = !branch->bindings.eq_len && !branch->bindings.prime_ext;
    bool rigid_pattern = rigid_key(machine, pattern);
    /* Without a pattern every atom is an answer. Where a variable or a nested
     * pattern stands for closed data, its value is the key. */
    if (plain_branch && pattern && (pattern->kind == ATOM_VAR || pattern->kind == ATOM_EXPR)) {
        Atom *value = apply_bindings(machine, &branch->bindings, pattern);
        if (!value) return false;
        if (flat_read_key(machine, pattern) || closed_key(machine, value)) key = value;
    }
    bool rigid_value = rigid_key(machine, key);
    if (!rigid_value && closed_key(machine, key)) rigid_value = rigid_pattern = true;
    if (rigid_value && pattern->kind == ATOM_VAR) rigid_pattern = true;
    if (source->watch && !watch_key(machine, source, rigid_pattern ? key : pattern)) return false;
    bool eligible = space_index_eligible(space) && !machine->program->mixed.in_term_binders;
    int cert = -1;
    bool ordered = space_is_ordered(space) && space_match_scan_admits(space);
    if (ordered) {
        Atom *any = atom_var_with_id(&machine->arena, "stored", fresh_var_id());
        if (!any || space_match_scan_open(&scan, space, &machine->arena, any,
                SPACE_MATCH_SCAN_INDEX_ORDER, NULL) != SPACE_MATCH_CURSOR_READY) return false;
        borrowed = true;
    } else if (space_plan_is_bag(space) && !space_dense_facts(space) && !space->overlay_base &&
        (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
         space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT)) {
        if (plain_branch && rigid_pattern && rigid_value &&
            space_read_token_matches_live_space(source->version, space)) {
            /* A prefix consumer can leave a suffix even in a tiny bag.
             * For a complete read below the store's indexing threshold,
             * bind directly without retaining a pin past this instruction. */
            if (!matches && (eligible || machine->partial_demand || branch->choice) &&
                !machine->program->mixed.in_term_binders &&
                can_defer_selection(machine, branch, frame, source, key)) {
                SpaceMatchCursorStatus status = select_stream(machine, branch, frame, source, key, false);
                if (status != SPACE_MATCH_CURSOR_DECLINED) return status == SPACE_MATCH_CURSOR_READY;
            }
            if (source->indexed) cert = 1;
            else if (eligible)
                cert = space_head_certified(space, source->version, atom_symbol_current_id(key->expr.elems[0]));
            if (cert == 1)
                borrowed = space_match_scan_open(&scan, space, &machine->arena, key,
                    SPACE_MATCH_SCAN_MODULE_ORDER, NULL) == SPACE_MATCH_CURSOR_READY;
        }
        if (!borrowed) {
            Atom *any = atom_var_with_id(&machine->arena, "stored", fresh_var_id());
            borrowed = any && space_match_scan_open(&scan, space, &machine->arena, any,
                SPACE_MATCH_SCAN_INDEX_ORDER, NULL) == SPACE_MATCH_CURSOR_READY;
            record_cert = borrowed && eligible && !source->consulted && cert < 0 &&
                !space_cert_current(space, source->version);
            certify = borrowed && matches && !source->consulted && !record_cert &&
                !machine->program->mixed.in_term_binders &&
                !space_match_reads_occurrences(space, space_view_length64(space));
        }
    }
    SpaceReadToken version =
        borrowed ? space_match_scan_read(&scan) : space_read_token(space);
    uint64_t modules = record_cert ? space_module_dependency_epoch(space) : 0;
    CettaCount own = record_cert ? space_length64(space) : 0;
    TmSpaceTaint taint = {0};
    bool ok = !tm_capacity_failed();
    Atom *refute_key = flat_read_key(machine, key) ? key :
                       (flat_read_key(machine, pattern) ? pattern : NULL);
    TmSelection selection = {
        .machine = machine, .branch = branch, .frame = frame, .source = source,
        .pattern = pattern, .refute_key = refute_key, .captures = captures, .matches = matches,
        .record = record_cert ? &taint : NULL, .certify = certify,
        .structural = plain_branch && rigid_pattern && rigid_value &&
            !machine->program->mixed.in_term_binders && cetta_relay_pure_enabled() ? key : NULL,
    };
    if (borrowed) {
        TmBranch *after = machine->pending;
        TmBranch *prefix = matches ? matches->last : NULL;
        /* One dispatch exposes every selected continuation to work:choices.
         * The reader only creates an ordinary child after a successful bind. */
        while (ok) {
            SpaceMatchScanStep next = space_match_scan_next(
                &scan, NULL, select_occurrence, &selection, NULL);
            if (next == SPACE_MATCH_SCAN_OCCURRENCE) continue;
            /* The matcher tells the cause of its own failure. */
            if (next != SPACE_MATCH_SCAN_END && next != SPACE_MATCH_SCAN_FAILED)
                machine->episode.completion = space_match_scan_incompletion(next);
            ok = next == SPACE_MATCH_SCAN_END;
            break;
        }
        if (ok && ordered) {
            if (matches)
                order_selection(prefix ? &prefix->next : &matches->first, &matches->last, NULL);
            else
                order_selection(&machine->pending, &machine->pending_tail, after);
        }
    } else {
        CettaCount length = space_view_length64(space);
        for (CettaIndex index = 0; ok && index < length; ++index)
            ok = select_record(&selection, space_view_get_at64(space, index), NULL,
                               (SpaceMatchScanOccurrence){0}) != SPACE_MATCH_OCCURRENCE_FAILED;
    }
    space_match_scan_release(&scan);
    if (ok && !space_read_token_matches_live_space(version, space)) {
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
        ok = false;
    }
    if (ok && record_cert && space_module_dependency_epoch(space) == modules)
        space_record_taint_cert(space, version, modules, own, &taint);
    if (ok && selection.certify) source->indexed = true;
    return ok;
}

/* Whether atoms added to S can be told from those that a reader has seen:
 * a bag keeps its own in place, before those of the modules it links. */
static bool append_readable(Space *s) {
    if (!space_plan_is_bag(s) || !space_match_scan_admits(s) ||
        space_imported_length(s) || s->match_backend.kind != SPACE_ENGINE_NATIVE) return false;
    space_dense_settle(s, SYMBOL_ID_NONE);
    return !space_dense_facts(s);
}

/* Comma threads each substitution through the remaining reads. Alternatives
 * start with the same caller and concatenate their results. In particular,
 * (,) contributes one unchanged substitution and (|) contributes none. */
typedef enum {
    SP_OR,
    SP_AND,
} TmSelectKind;

typedef struct {
    TmSelectKind kind;
    TmBranch *branch;
    TmBranch *frontier;
    TmBranch *active_prefix;
    Atom *pattern;
    CettaExprIndex index;
    size_t out_frame; /* SIZE_MAX => root_matches, else &stack[out_frame].next */
    TmMatches next;
} TmSelectFrame;

static bool select_pattern_push(TmSelectFrame **stack, TmSelectFrame *inline_stack,
                                size_t *sp, size_t *cap, TmSelectFrame fr) {
    if (*sp == *cap) {
        size_t nc = (*cap) * 2;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) return false;
        TmSelectFrame *grown = *stack == inline_stack
            ? malloc(nc * sizeof *grown)
            : realloc(*stack, nc * sizeof *grown);
        if (!grown) return false;
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = nc;
    }
    (*stack)[(*sp)++] = fr;
    return true;
}

static bool select_pattern(TmMachine *machine, TmBranch *root_branch, TmContinuation *frame,
                           TmQuerySpace *sources, CettaExprLen count,
                           Atom *root_pattern, TmMatches *root_matches) {
    /* A whole conjunction can borrow one entry view. Resolve and admit
     * every leg before the first answer. Contextual rows still require
     * scoped opening and the constraints of the written prefix. */
    if (count == 1 && !root_matches && query_form(root_pattern, ",") &&
        root_pattern->expr.len > 2 && !root_branch->bindings.eq_len &&
        !root_branch->bindings.prime_ext && !machine->program->mixed.in_term_binders &&
        space_read_token_matches_live_space(sources->version, sources->space)) {
        bool closed = true;
        for (CettaExprIndex i = 1; i < root_pattern->expr.len; ++i) {
            Atom *leg = root_pattern->expr.elems[i];
            if (query_form(leg, ",") || query_form(leg, "|") || !rigid_key(machine, leg) ||
                !can_defer_selection(machine, root_branch, frame, sources, leg)) {
                closed = false;
                break;
            }
        }
        if (closed) {
            SpaceMatchCursorStatus status =
                select_stream(machine, root_branch, frame, sources, root_pattern, true);
            if (status != SPACE_MATCH_CURSOR_DECLINED) {
                sources->consulted = true;
                return status == SPACE_MATCH_CURSOR_READY;
            }
        }
    }
    TmSelectFrame inline_stack[64];
    TmSelectFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;

    TmBranch *cur_branch = root_branch;
    Atom *cur_pattern = root_pattern;
    size_t cur_out = SIZE_MAX;
    bool have_work = true;

    for (;;) {
        if (have_work) {
            have_work = false;
            if (query_form(cur_pattern, "|")) {
                if (cur_pattern->expr.len > 1) {
                    if (!select_pattern_push(&stack, inline_stack, &sp, &cap, (TmSelectFrame){
                            .kind = SP_OR,
                            .branch = cur_branch,
                            .pattern = cur_pattern,
                            .index = 1,
                            .out_frame = cur_out,
                        })) goto fail;
                }
            } else if (query_form(cur_pattern, ",")) {
                if (cur_pattern->expr.len == 1) {
                    TmMatches *out = cur_out == SIZE_MAX ? root_matches : &stack[cur_out].next;
                    TmBranch *same = clone_branch(machine, cur_branch);
                    if (!same || !accept_match(machine, same, frame, NULL, out)) goto fail;
                } else {
                    if (!select_pattern_push(&stack, inline_stack, &sp, &cap, (TmSelectFrame){
                            .kind = SP_AND,
                            .branch = cur_branch,
                            .frontier = cur_branch,
                            .active_prefix = NULL,
                            .pattern = cur_pattern,
                            .index = 1,
                            .out_frame = cur_out,
                        })) goto fail;
                }
            } else {
                TmMatches *out = cur_out == SIZE_MAX ? root_matches : &stack[cur_out].next;
                for (CettaExprIndex i = 0; i < count; ++i) {
                    TmQuerySpace *source = &sources[i];
                    if (!scan_matches(machine, cur_branch, frame, source, cur_pattern,
                                      cur_branch->collector->parent || machine->retain_reads ?
                                      &source->captures : NULL, out)) goto fail;
                    source->consulted = true;
                }
            }
        }
        if (!sp) break;
        TmSelectFrame *fr = &stack[sp - 1];
        if (fr->kind == SP_OR) {
            if (fr->index < fr->pattern->expr.len) {
                cur_branch = fr->branch;
                cur_pattern = fr->pattern->expr.elems[fr->index++];
                cur_out = fr->out_frame;
                have_work = true;
            } else {
                --sp;
            }
            continue;
        }
        /* SP_AND */
        if (fr->active_prefix) {
            if (fr->active_prefix != fr->branch) drop_branch(machine, fr->active_prefix);
            fr->active_prefix = NULL;
        }
        if (!fr->frontier) {
            fr->frontier = fr->next.first;
            fr->next = (TmMatches){0};
            ++fr->index;
        }
        if (!fr->frontier || fr->index >= fr->pattern->expr.len) {
            --sp;
            continue;
        }
        TmBranch *prefix = fr->frontier;
        fr->frontier = prefix == fr->branch ? NULL : prefix->next;
        fr->active_prefix = prefix;
        cur_branch = prefix;
        cur_pattern = fr->pattern->expr.elems[fr->index];
        cur_out = fr->index + 1 == fr->pattern->expr.len ? fr->out_frame : (sp - 1);
        have_work = true;
    }

    if (stack != inline_stack) free(stack);
    return true;
fail:
    if (stack != inline_stack) free(stack);
    return false;
}

/* Keep the entry guides as ordinary alternatives. Each branch will
 * validate its own firing against the store when the scheduler visits it. */
static bool propose_transform(TmMachine *m, TmBranch *b, TmContinuation *frame,
                              TmTransform *run) {
    TmTransaction transaction = {.machine = m, .branch = b, .call = run->call,
        .borrow_reads = !m->transaction && transaction_can_borrow(run->sources)};
    CettaTransformHost host = transform_host(&transaction, &transform_logic);
    TmTransaction *previous = m->transaction;
    m->transaction = &transaction;
    Atom *args[] = {atom_symbol(&m->arena, "tf:propose"), run->call->expr.elems[1],
                    run->sources, run->call->expr.elems[3]};
    Atom *request = args[0] ? atom_expr(&m->arena, args, 4) : NULL;
    Atom *candidates = NULL;
    CettaTransformOutcome outcome = request ? cetta_transform_propose_eager(
        m->space, &m->arena, request, &host, &candidates) : CETTA_TRANSFORM_INTERRUPTED;
    m->transaction = previous;
    TmRead *reads = NULL;
    bool ok = !transaction.failed;
    for (size_t i = 0; ok && i < transaction.len; ++i) {
        TmTransactionSpace *s = &transaction.spaces[i];
        ok = prepare_read(m, b->collector, s->source, s->version, &transaction.common, NULL, &reads);
    }
    release_transaction(&transaction);
    if (m->error) return true;
    if (transaction.pending) {
        b->continuation = frame;
        return suspend_read(m, b, run->call);
    }
    if (!ok || outcome == CETTA_TRANSFORM_INTERRUPTED) return false;
    if (outcome == CETTA_TRANSFORM_ERROR && candidates) {
        m->error = candidates;
        return true;
    }
    if (outcome != CETTA_TRANSFORM_FIRED || !candidates || candidates->kind != ATOM_EXPR) {
        raise_error(m, run->call, "MalformedTransform");
        return true;
    }
    for (CettaExprIndex i = candidates->expr.len; i; --i) {
        Atom *candidate = candidates->expr.elems[i-1];
        if (atom_is_error(candidate)) { m->error = candidate; return true; }
        if (!relay_tagged(candidate, "tf:cand") || candidate->expr.len != 2) return false;
        TmBranch *arm = clone_branch(m, b);
        TmContinuation *fire = arm ? continuation(m, arm, K_FIRE, frame->code) : NULL;
        if (!fire) return false;
        fire->transform = run;
        fire->expected = candidate->expr.elems[1];
        arm->continuation = fire;
        arm->value = NULL;
        schedule(m, arm);
    }
    if (!finish_branch(m, b, false)) return false;
    publish_read(reads);
    return true;
}

/* Capture each source before the first read. No template or intervening
 * effect can run until every consulted source has passed its final check. */
#include "relay_count.inc"

static bool prepare_match(TmMachine *machine, TmBranch *branch, TmContinuation *frame) {
    Atom *ref = branch->value;
    bool union_space = query_form(ref, "|");
    CettaExprLen count = union_space ? ref->expr.len - 1 : 1;
    TmQuerySpace single = {0};
    if (count > SIZE_MAX / sizeof(TmQuerySpace)) return false;
    TmQuerySpace *sources = count <= 1 ? &single : work(machine, count * sizeof *sources);
    if (!sources) return false;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *name = union_space ? ref->expr.elems[i + 1] : ref;
        if (name->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, name);
        }
        Space *space = knowledge_space(machine, name);
        if (!space) {
            if (tm_capacity_failed()) return false;
            raise_error(machine, name, "ExpectedKnowledgeSpace");
            return true;
        }
        /* Matching reads occurrences: relations give their facts back. */
        space_dense_settle(space, SYMBOL_ID_NONE);
        sources[i].space = space;
        sources[i].version = space_read_token(space);
        sources[i].watch = machine->retain_reads && machine->space == machine->home &&
            !machine->program->mixed.in_term_binders && append_readable(space);
    }
    Atom *pattern = NULL;
    if (frame->code->arity != 1) {
        pattern = quote_text(machine, branch, frame->code->children[1], frame->scope);
        if (!pattern) return false;
        if (machine->query.relay && tm_named(frame->code->head->source, "transform")) {
            Arena *a = &machine->arena;
            TmCode *code = frame->code;
            Atom *body = quote_text(machine, branch, code->children[2], frame->scope);
            Atom *target = code->arity == 4 ?
                quote_text(machine, branch, code->children[3], frame->scope) : NULL;
            if (!body || (code->arity == 4 && !target)) return false;
            if (target && target->kind == ATOM_VAR) {
                branch->continuation = frame;
                return suspend_read(machine, branch, target);
            }
            if (tm_named(target, "tf:caller")) target = NULL;
            Atom *parts[] = {code->head->source, ref, pattern, body, target};
            Atom *conjuncts = NULL, *instance = NULL, *error = NULL;
            if (!cetta_transform_prepare(a, pattern, body, CETTA_TRANSFORM_DIALECT_HE,
                    true, true, NULL, &conjuncts, &instance, &error)) {
                machine->error = error;
                return error != NULL;
            }
            if (!cetta_transform_read_pattern(a, conjuncts, &pattern)) return false;
            if (!pattern || target) {
                TmTransform *run = work(machine, sizeof *run);
                Atom *call = atom_expr(a, parts, target ? 5 : 4);
                if (!run || !call) return false;
                *run = (TmTransform){.call = call, .sources = conjuncts, .target = target,
                    .into = target && knowledge_space(machine, target)};
                return propose_transform(machine, branch, frame, run);
            }
        }
        for (CettaExprIndex i = 0; i < count; ++i) sources[i].pattern = pattern;
    }
    bool ok, collected = false;
    if (frame->code->own_count && !frame->code->names_asked && count == 1 && pattern &&
        !relay_collect_values(machine, branch, frame, sources, pattern, &collected)) ok = false;
    else ok = collected || select_pattern(machine, branch, frame, sources, count, pattern, NULL);
    TmRead *reads = NULL;
    for (CettaExprIndex i = 0; i < count; ++i) {
        TmQuerySpace *source = &sources[i];
        if (ok && source->consulted) {
            if (!space_read_token_matches_live_space(source->version, source->space)) {
                machine->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
                ok = false;
            } else {
                ok = prepare_read(machine, branch->collector, source->space,
                                  source->version, &source->captures, source->watch ? source->keys : NULL, &reads);
            }
        }
        capture_set_free(&source->captures);
    }
    if (!ok || !finish_branch(machine, branch, false)) return false;
    publish_read(reads);
    return true;
}

static bool scalar_binding(const TmCode *code, const Atom *value) {
    return value && code->pattern->kind == ATOM_VAR &&
        tm_scalar_leaf(value);
}

static bool bind_value(TmMachine *machine, TmBranch *branch, TmCode *code,
    TmScope *parent, TmCode *body) {
    TmScope *projected = NULL;
    Atom *read = branch->value;
    int reading = relay_local_value(machine, branch, &read);
    int local = relay_local_scope(machine, reading, parent, code->schema, code->bound_names,
                                  relay_local_pattern(machine, code), read, &projected);
    if (local < 0) return false;
    if (!local) return finish_branch(machine, branch, false);
    if (local == 1) {
        branch->scope = projected;
        branch->code = body;
        branch->value = NULL;
        return true;
    }
    bool scalar = scalar_binding(code, branch->value);
    TmScope *scope = scalar ? fresh_scope(machine, parent, code->schema, code->bound_names) :
        open_scope_named(machine, parent, code->schema, &branch->bindings, code->bound_names);
    if (!scope) return false;
    Atom *pattern = syntax(machine, scope, code->pattern);
    if (!pattern) return false;
    int matched = scalar ? match_scalar_in_place(machine, branch, scope, code->schema,
        pattern, branch->value) : match_data(machine, &branch->bindings, pattern, branch->value);
    if (matched < 0) return false;
    if (matched == 0) return finish_branch(machine, branch, false);
    branch->scope = scope;
    branch->code = body;
    branch->value = NULL;
    return matched == 1 || suspend_constraints(machine, branch);
}

static bool enter_runtime_code(TmMachine *machine, TmBranch *branch, const Space *home, Atom *owned) {
    if (owned && machine->query.relay) {
        Atom *err = NULL;
        Atom *scoped = relay_scope(&machine->program->binders, &machine->query.arena, owned, &err);
        if (!scoped) {
            if (!err) return false;
            raise_error(machine, owned, "IllScopedTerm");
            return true;
        }
        owned = scoped;
    }
    TmCode *code = tm_compile_in(&machine->query, home, owned);
    if (!code) return false;
    TmScope *scope = enter_scope(machine, &branch->bindings, owned);
    if (!scope) return false;
    branch->code = code;
    branch->scope = scope;
    branch->value = NULL;
    return true;
}

static bool force_need(TmMachine *machine, TmBranch *branch, Atom *reference) {
    const PrimeNeedSnapshot *base = bindings_need_view(&branch->bindings);
    uint64_t id;
    if (reference->kind == ATOM_VAR) return suspend_read(machine, branch, reference);
    if (!prime_need_ref_belongs_to(reference, base, &id)) {
        raise_error(machine, reference, "ExpectedNeedInCurrentBranch"); return true;
    }
    PrimeNeedCellView cell;
    if (!prime_need_snapshot_lookup(base, id, &cell)) return false;
    if (cell.cache_state == PRIME_NEED_CACHE_VALUE) {
        branch->code = NULL;
        branch->value = atom_deep_copy_single(&machine->arena, cell.cached);
        return branch->value != NULL;
    }
    if (cell.cache_state == PRIME_NEED_CACHE_STABLE_FAULT) {
        machine->error = cell.cached; return true;
    }
    if (cell.cache_state == PRIME_NEED_CACHE_EVALUATING) { suspend(machine, branch); return true; }
    Atom *origin = atom_deep_copy_single(&machine->query.arena, cell.origin);
    if (!origin) return false;
    TmContinuation *memo = continuation(machine, branch, K_MEMO, branch->code);
    CettaFrameIdentity evaluator;
    PrimeNeedSnapshot *next = bindings_need_mut(&branch->bindings);
    if (!memo || !next || !cetta_frame_identity_scope_try(&machine->frames, &evaluator)) return false;
    if (!prime_need_snapshot_start_evaluation(&machine->arena, base, id, evaluator.word, next)) return false;
    memo->expected = reference;
    memo->evaluator = evaluator.word;
    branch->continuation = memo;
    return enter_runtime_code(machine, branch, NULL, origin);
}

static bool exact_number(const Atom *term) {
    return term && term->kind == ATOM_GROUNDED &&
        (term->ground.gkind == GV_INT || term->ground.gkind == GV_BIGINT ||
         term->ground.gkind == GV_RATIONAL);
}

static bool boolean(const Atom *term) {
    return term && term->kind == ATOM_GROUNDED && term->ground.gkind == GV_BOOL;
}

/* The caller parked by case already protects its environment. A
 * solitary producer can allocate many short-lived lexical scopes
 * before returning a small value. Record this boundary only in the
 * ordinary, closed Relay evaluator. A live choice or solver image
 * needs the normal lifetime of the whole machine. */
typedef struct TmCaseScratch {
    ArenaMark mark;
    TmScope *boundary;
    TmCollector *collectors;
    TmCode *runtime;
    TmProgramPin *pins;
    CettaIndex answers;
    uint64_t writes;
    bool indexed;
} TmCaseScratch;

/* A directive containing a lexical pattern can have one unbound
 * input frame. Its slots were opened before any call in the query. */
static bool case_input_frames(const TmMachine *m, const Bindings *bindings) {
    uint32_t count = bindings_frame_count(bindings);
    if (!count) return true;
    const TmScope *input = m->input_scope;
    if (count != 1 || !input || !input->slots || !bindings_frame_schema_len(input->schema))
        return false;
    const Atom *key = input->slots[0];
    return key && key->kind == ATOM_VAR && bindings_owns_variable(bindings, key->var_id);
}

static bool case_is_local(const TmMachine *m, const TmBranch *b) {
    return m->query.relay && m->answer_use == TM_VALUES_ONLY &&
        b->collector == &m->root && m->branches == b && !m->root.reads &&
        !m->pending && !m->suspended && !m->fifo && !m->committed_choice && !m->watches &&
        !m->names_read && !m->transaction && !m->exports && !m->checkpoint.instance_id &&
        !m->escaped_locals && !m->error && !m->ready_call && !m->arena.read_elsewhere &&
        !m->retain_reads && !m->partial_demand && !m->direct_demand && !m->tree_visit &&
        !b->choice && !b->delay && !b->residual && !b->retry_constraints &&
        !b->pull && !b->census && !b->provider && !b->suffix && !b->bindings.prime_ext &&
        bindings_logically_empty(&b->bindings) && case_input_frames(m, &b->bindings);
}

static TmCaseScratch *case_scratch(TmMachine *m, TmBranch *b) {
    if (m->arena.live_bytes < 8u * 1024u * 1024u || b->code->op == TM_DATA ||
        !case_is_local(m, b) || b->producer->caller != b->allocated_next) return NULL;
    TmCaseScratch *r = work(m, sizeof *r);
    if (r) *r = (TmCaseScratch){.mark = arena_mark(&m->arena), .boundary = m->scopes,
        .collectors = m->collectors, .runtime = m->query.allocated, .pins = m->program_pins,
        .answers = m->output.len, .writes = m->case_writes, .indexed = m->entered_indexed};
    return r;
}

/* First and last yield of this producer, immediately above the
 * same caller. The continuation and its scope predate the mark.
 * Newly compiled code, effects, live collectors or opaque results can refer
 * to the producer, so in those cases leave all allocations alone. */
static void release_case_scratch(TmMachine *m, TmBranch *b, const TmCaseScratch *r) {
    TmCallCensus *p = b->producer;
    if (!r || p->pending != 1 || p->yielded || p->offered || p->caller != b->allocated_next ||
        m->arena.live_bytes < r->mark.live_bytes + 1024u * 1024u || !case_is_local(m, b) ||
        r->runtime != m->query.allocated || r->pins != m->program_pins || r->answers != m->output.len ||
        r->writes != m->case_writes || r->indexed != m->entered_indexed ||
        !b->value || atom_has_vars(b->value) || !relay_data(b->value)) return;
    for (TmCollector *c = m->collectors; c != r->collectors; c = c->next)
        if (!c || c->live || c->caller || c->closing) return;

    Arena temporary;
    if (!arena_try_init_detached(&temporary)) return;
    Atom *saved = atom_deep_copy(&temporary, b->value);
    if (saved && temporary.live_bytes <= (m->arena.live_bytes - r->mark.live_bytes) / 3 &&
        atom_graph_is_closed_for_arena(&temporary, saved)) {
        while (m->collectors != r->collectors) {
            TmCollector *c = m->collectors;
            capture_set_free(&c->support.names);
            answer_bank_free(c->answers);
            m->collectors = c->next;
        }
        while (m->scopes != r->boundary) {
            TmScope *s = m->scopes;
            bindings_frame_schema_release(s->schema);
            m->scopes = s->allocated_next;
        }
        arena_reset(&m->arena, r->mark);
        b->value = atom_deep_copy(&m->arena, saved);
        if (!b->value) m->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    arena_free(&temporary);
}

/* Preserve the caller until the producer is exhausted. Results pass
 * straight through, so choosing an arm needs neither an answer bag nor
 * a read-only delimiter. A suspended producer keeps its place. */
static bool start_case(TmMachine *machine, TmBranch *branch, TmCode *code) {
    TmCallCensus *producer = work(machine, sizeof *producer);
    TmContinuation *select = continuation(machine, branch, K_SELECT, code);
    TmContinuation *yield = continuation(machine, branch, K_CASE_YIELD, code);
    Atom *empty = atom_empty(&machine->arena);
    if (!producer || !select || !yield || !empty) return false;
    TmBranch *child = clone_branch(machine, branch);
    if (!child) return false;
    producer->caller = branch;
    producer->pending = 1;
    branch->continuation = select;
    branch->code = NULL;
    branch->value = empty;
    if (child->producer) --child->producer->pending;
    child->producer = producer;
    child->continuation = yield;
    yield->next = select;
    child->code = code->children[0];
    yield->case_scratch = case_scratch(machine, child);
    machine->active = NULL;
    schedule(machine, child);
    return true;
}

static bool select_case(TmMachine *machine, TmBranch *branch, TmContinuation *frame) {
    Atom *read = branch->value;
    int reading = relay_local_value(machine, branch, &read);
    for (uint32_t i = 0; i < frame->code->clause_count; ++i) {
        TmCode *arm = frame->code->clauses[i];
        TmScope *projected = NULL;
        int local = relay_local_scope(machine, reading, frame->scope, arm->schema, arm->bound_names,
                relay_local_pattern(machine, arm), read, &projected);
        if (local < 0) return false;
        if (!local) continue;
        if (local == 1) {
            branch->scope = projected;
            branch->code = arm->children[2];
            branch->value = NULL;
            return true;
        }
        Bindings trial;
        bindings_init(&trial);
        TmScope *scope = bindings_clone(&trial, &branch->bindings) ?
            open_scope_named(machine, frame->scope, arm->schema, &trial, arm->bound_names) : NULL;
        Atom *pattern = scope ? syntax(machine, scope, arm->children[0]->source) : NULL;
        int matched = pattern ? match_data(machine, &trial, pattern, branch->value) : -1;
        if (matched == 1) bindings_replace(&branch->bindings, &trial);
        bindings_free(&trial);
        if (matched < 0) return false;
        if (!matched) continue;
        if (matched == 2) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        branch->scope = scope;
        branch->code = arm->children[2];
        branch->value = NULL;
        return true;
    }
    return finish_branch(machine, branch, false);
}

/* Map, filter and left fold differ in what is retained after a body
 * returns. Each invocation opens its pattern with the ordinary lexical
 * binder. An unfinished invocation owns its remaining sequence. */
static bool iterate_sequence(TmMachine *machine, TmBranch *branch, TmContinuation *frame) {
    TmCode *code = frame->code;
    bool initial = frame->kind == K_SEQUENCE;
    TmIteration cursor = initial ? (TmIteration){.sequence = branch->value} : *frame->iteration;
    Atom *const *items;
    CettaExprLen length;
    if (cursor.sequence->kind == ATOM_VAR) {
        branch->continuation = frame;
        return suspend_read(machine, branch, cursor.sequence);
    }
    if (initial && tm_handle_value(cursor.sequence)) {
        TmAnswers *answers = machine->query.relay ?
            tm_answers_get(machine->context, cursor.sequence) : NULL;
        if (answers && !answers->ordered) {
            int plain = tm_answers_closed_values(&machine->arena, answers,
                &branch->bindings, &cursor.sequence);
            if (plain < 0) return false;
            if (!plain) {
                raise_error(machine, code->source, "ConstrainedAnswerProjection");
                return true;
            }
        } else if (!sequence_operand(machine, branch, code->source, &cursor.sequence)) return true;
    }
    if (!atom_sequence_view(cursor.sequence, &items, &length)) {
        raise_error(machine, cursor.sequence, "ExpectedSequence");
        return true;
    }
    if (!initial && code->op != TM_FOLDL) {
        bool include = true;
        if (code->op == TM_FILTER) {
            if (branch->value->kind == ATOM_VAR) {
                branch->continuation = frame;
                return suspend_read(machine, branch, branch->value);
            }
            include = tm_named(branch->value, "True") ||
                (boolean(branch->value) && branch->value->ground.bval);
        }
        if (include) {
            TmPrefix *prefix = work(machine, sizeof *prefix);
            if (!prefix) return false;
            prefix->element = code->op == TM_MAP ? branch->value : items[cursor.next - 1];
            prefix->previous = cursor.prefix;
            prefix->length = cursor.prefix ? cursor.prefix->length + 1 : 1;
            cursor.prefix = prefix;
        }
    }
    if (cursor.next == length && !(initial && code->op == TM_FOLDL)) {
        if (code->op == TM_FOLDL) return true;
        CettaExprLen kept = cursor.prefix ? cursor.prefix->length : 0;
        if (!cetta_expr_len_mul_fits_size(kept, sizeof(Atom *))) return false;
        Atom **output = kept ? work(machine, kept * sizeof *output) : NULL;
        if (kept && !output) return false;
        for (TmPrefix *p = cursor.prefix; p; p = p->previous)
            output[p->length - 1] = p->element;
        branch->value = atom_sequence_like(&machine->arena, cursor.sequence, output, kept);
        return branch->value != NULL;
    }
    if (machine->query.relay && !cursor.next && !(initial && code->op == TM_FOLDL)) {
        bool handled;
        if (!relay_pure_iterate(machine, branch, frame, cursor.sequence, items, length, &handled))
            return false;
        if (handled) return true;
    }
    TmContinuation *next = continuation(machine, branch, K_ITERATE, code);
    if (!next) return false;
    next->iteration = work(machine, sizeof *next->iteration);
    if (!next->iteration) return false;
    branch->continuation = next;
    if (initial && code->op == TM_FOLDL) {
        *next->iteration = cursor;
        branch->code = code->children[1];
        branch->value = NULL;
        return true;
    }
    Atom *item = items[cursor.next++];
    *next->iteration = cursor;
    branch->value = code->op == TM_FOLDL ? atom_expr2(&machine->arena, branch->value, item) : item;
    return branch->value &&
        bind_value(machine, branch, code, frame->scope, code->children[code->arity - 1]);
}

static bool enter_call(TmMachine *machine, TmBranch *branch, TmCode *code, Atom *head) {
    Atom **arguments = work(machine, (code->arity + 1) * sizeof *arguments);
    if (!head) return false;
    if (relay_overridden(machine->program, code, head)) {
        /* Pin the decision across operand evaluation, including a suspended
         * operand. Compiled syntax can be shared by several live revisions. */
        TmCode *call = work(machine, sizeof *call);
        if (!call) return false;
        *call = *code;
        call->op = TM_CALL;
        call->binding = 0;
        call->authored = true;
        if (machine->ready_call == code) machine->ready_call = call;
        branch->code = code = call;
    }
    TmArrow *arrows = NULL;
    if ((code->op == TM_CALL || code->op == TM_EFFECT) && !code->shared &&
        !open_arrows(machine, branch, head, code->arity, &arrows)) return false;
    /* Pin the chosen order with the declaration across every argument.
     * A later call can see a new strategy after a space edit. */
    const TmStrategy *strategy = NULL;
    const AbtSignatureEntry *binding = NULL;
    if (code->op == TM_CALL && code->head && head->kind == ATOM_SYMBOL) {
        binding = abt_signature_lookup(&machine->program->binders, atom_symbol_current_id(head), code->arity);
        for (const TmStrategy *it = code->shared ? NULL : machine->program->strategies; it;
             it = it->next) {
            if (it->head != atom_symbol_current_id(head)) continue;
            if (it->error) { machine->error = it->error; return true; }
            if (it->arity != code->arity) continue;
            strategy = it;
            break;
        }
    }
    return arguments && call_arguments(machine, branch, code, 0, arguments, head,
                                       arrows, strategy, binding);
}

static bool apply_continuation(TmMachine *machine, TmBranch *branch) {
    TmContinuation *frame = branch->continuation;
    if (machine->live) {
        TmLiveReads *seen = branch->seen;
        while (seen->pending && seen->pending->caller == frame) {
            const TmDelivery *entry = seen->pending;
            Atom *result = branch->value;
            if (result && !atom_has_vars(result) && relay_data(result)) {
                TmDelivery *closed = work(machine, sizeof *closed);
                if (!closed) return false;
                *closed = (TmDelivery){entry->use, NULL, result, seen->delivered};
                seen->delivered = closed;
            }
            seen->pending = entry->previous;
        }
    }
    if (branch->await_type) {
        TmAwaitType *wait = branch->await_type;
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        /* Recheck at use as well as scheduling. In particular a budget
         * cut can separate the two by another edit. */
        branch->await_type = NULL;
        if (!contract_current(machine, branch, wait)) {
            if (machine->episode.completion != CETTA_EVAL_COMPLETE || tm_capacity_failed()) return false;
            Arena *a = &machine->arena;
            return contract_result(branch, atom_expr3(a, atom_symbol(a, "Residual"),
                atom_symbol(a, "stale-type-check"), wait->question));
        }
        /* The saved caller has just been checked against the new
         * program. Only the unfinished judgment can still belong to
         * an older one. Start that judgment over at the same value. */
        if (!pending_check_current(machine, branch->seen)) finish_check(branch->seen);
        branch->direct_miss = wait->direct_miss;
    }
    branch->continuation = frame->next;
    branch->scope = frame->scope;
    switch (frame->kind) {
    case K_FIRST:
        branch->choice = frame->outer_choice;
        machine->committed_choice = frame;
        return true;
    case K_IN: {
        Atom *target = branch->value;
        if (target->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, target);
        }
        Space *world = knowledge_space(machine, target);
        if (!world || machine->transaction) {
            raise_error(machine, frame->code->source, "ExpectedLanguageSpace");
            return true;
        }
        if (!atom_space(&machine->arena, world)) return false;
        TmContinuation *restore = continuation(machine, branch, K_RESTORE, frame->code);
        if (!restore) return false;
        if (branch->collector->parent || machine->retain_reads) {
            TmRead *reads = NULL;
            if (!prepare_read(machine, branch->collector, world, space_read_token(world),
                              &(TmCaptureSet){0}, NULL, &reads)) return false;
            publish_read(reads);
        }
        restore->saved_space = branch->world;
        branch->world = world;
        branch->continuation = restore;
        branch->code = frame->code->children[1];
        branch->value = NULL;
        return true;
    }
    case K_RESTORE:
        branch->world = frame->saved_space;
        return true;
    case K_HEAD:
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        return enter_call(machine, branch, frame->code, branch->value);
    case K_CLOSE:
        branch->value = publish_collection(machine, frame->collector);
        return branch->value != NULL;
    case K_DISPATCH: {
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        Atom *call = frame->code->head ? frame->call :
            value(machine, branch, frame->code->source);
        if (!call) return false;
        branch->code = frame->code;
        bool ok = dispatch_call(machine, branch, call, frame->arrows);
        if ((machine->active == branch && machine->episode.completion != CETTA_EVAL_COMPLETE) ||
            machine->suspended == branch) {
            branch->code = NULL;
            branch->continuation = frame;
        }
        return ok;
    }
    case K_SEQUENCE: case K_ITERATE:
        return iterate_sequence(machine, branch, frame);
    case K_CASE_YIELD: {
        TmCallCensus *producer = branch->producer;
        release_case_scratch(machine, branch, frame->case_scratch);
        producer->yielded = true;
        branch->producer = producer->caller->producer;
        if (branch->producer) ++branch->producer->pending;
        if (!--producer->pending) drop_branch(machine, producer->caller);
        return true;
    }
    case K_SELECT:
        return select_case(machine, branch, frame);
    case K_BIND: {
        return bind_value(machine, branch, frame->code, frame->scope, frame->code->children[2]);
    }
    case K_ARGUMENT: {
        Atom **arguments = work(machine, sizeof *arguments * (frame->code->arity + 1));
        if (!arguments) return false;
        memcpy(arguments, frame->arguments, sizeof *arguments * (frame->code->arity + 1));
        arguments[frame->position + 1] = branch->value;
        TmArrow *arrows = frame->arrows;
        if (!machine->query.relay && arrows && frame->code->children[frame->position]->op != TM_RUN) {
            if (!refine_arrows(machine, branch, arrows, frame->position, &arrows)) return false;
            if (machine->active != branch) { branch->continuation = frame; return true; }
            if (machine->error) return true;
        }
        branch->code = frame->code;
        /* A computed operator has already made its choice. Do not recover
         * the original expression, or re-run it after every operand. */
        Atom *head = machine->query.relay && frame->code->head->source->kind == ATOM_EXPR ?
            apply_bindings(machine, &branch->bindings, arguments[0]) :
            value(machine, branch, frame->code->head->source);
        return head && call_arguments(machine, branch, frame->code,
            frame->next_argument, arguments, head, arrows, frame->strategy, frame->binding);
    }
    case K_REFLECT:
        if (branch->value->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        return reflect(machine, branch, branch->value);
    case K_FORCE: {
        bool ok = force_need(machine, branch, branch->value);
        if (machine->active != branch) branch->continuation = frame;
        return ok;
    }
    case K_COUNT: case K_EMPTY: {
        if (branch->value->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        TmAnswers *answers = tm_answers_get(machine->context, branch->value);
        if (!answers) { raise_error(machine, branch->value, "ExpectedAnswerSpace"); return true; }
        branch->value = frame->kind == K_COUNT ? atom_int(&machine->arena, (int64_t)answers->bank.len) :
            atom_bool(&machine->arena, answers->bank.len == 0);
        break;
    }
    case K_IF: {
        if (branch->value->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        if (machine->query.relay && !boolean(branch->value) &&
            !tm_named(branch->value, "True") && !tm_named(branch->value, "False")) {
            Atom *yes = quote_text(machine, branch, frame->code->children[1], frame->scope);
            Atom *no = quote_text(machine, branch, frame->code->children[2], frame->scope);
            Atom *guarded[] = {frame->code->head->source, branch->value, yes, no};
            branch->value = yes && no ? atom_expr(&machine->arena, guarded, 4) : NULL;
            return branch->value != NULL;
        }
        bool truth = tm_named(branch->value, "True") ||
            (branch->value->kind == ATOM_GROUNDED && branch->value->ground.gkind == GV_BOOL && branch->value->ground.bval);
        branch->code = frame->code->children[truth ? 1 : 2];
        branch->value = NULL;
        break;
    }
    case K_MATCH: return prepare_match(machine, branch, frame);
    case K_FIRE: {
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        branch->code = frame->code;
        bool ok = transform(machine, branch, frame->transform->call, NULL,
                            frame->transform, frame->expected);
        if (machine->suspended == branch || (machine->active == branch &&
                machine->episode.completion != CETTA_EVAL_COMPLETE)) {
            branch->continuation = frame;
            branch->code = NULL;
        }
        return ok;
    }
    case K_ROUTE: {
        if (!frame->expected) {
            branch->code = match_body(machine, frame->code);
            branch->value = NULL;
            return branch->code != NULL;
        }
        Arena *a = &machine->query.arena;
        Atom *item = atom_deep_copy_single(a, branch->value);
        Atom *target = atom_deep_copy_single(a, frame->expected);
        Atom *held = item ? atom_expr2(a, atom_symbol(a, "quote"), item) : NULL;
        Atom *apply = target && held ? atom_expr2(a, target, held) : NULL;
        return apply && enter_runtime_code(machine, branch, frame->code->home, apply);
    }
    case K_SERIALIZE: {
        if (branch->value->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        TmAnswers *answers = tm_answers_get(machine->context, branch->value);
        if (!answers) { raise_error(machine, branch->value, "ExpectedAnswerSpace"); return true; }
        CettaCount count = answers->bank.len;
        if (count > SIZE_MAX / sizeof(CettaIndex)) return false;
        if (frame->code->order == TM_ORDER_ANY) {
            if (count > UINT32_MAX) return false;
            TmContinuation *linear = continuation(machine, branch, K_LINEARIZE, frame->code);
            if (!linear) return false;
            linear->position = 0;
            linear->arguments = work(machine, sizeof *linear->arguments);
            linear->order = work(machine, count * sizeof *linear->order);
            if (!linear->arguments || (count && !linear->order)) return false;
            linear->arguments[0] = branch->value;
            branch->continuation = linear;
            return true;
        }
        CettaIndex *order = work(machine, count * sizeof *order);
        if (count && !order) return false;
        int ordered = tm_answers_canonical_order(machine->context, &machine->arena, answers, order);
        if (ordered == 0) {
            raise_error(machine, frame->code->source, "CanonicalAnswerOrderUndefined");
            return true;
        }
        if (ordered < 0) return false;
        branch->value = tm_answers_publish(machine->context, &machine->arena,
            &answers->bank, order, true, answers->local_frames, answers->local_frame_count);
        return branch->value != NULL;
    }
    case K_LINEARIZE: {
        TmAnswers *answers = tm_answers_get(machine->context, frame->arguments[0]);
        if (!answers) return false;
        if (frame->position < answers->bank.len) {
            for (CettaIndex i = 0; i < answers->bank.len; ++i) {
                bool used = false;
                for (uint32_t j = 0; j < frame->position; ++j) if (frame->order[j] == i) used = true;
                if (used) continue;
                TmBranch *alternative = clone_branch(machine, branch);
                if (!alternative) return false;
                TmContinuation *next = continuation(machine, alternative, K_LINEARIZE, frame->code);
                if (!next) return false;
                next->position = frame->position + 1;
                next->arguments = frame->arguments;
                next->order = work(machine, answers->bank.len * sizeof *next->order);
                if (!next->order) return false;
                memcpy(next->order, frame->order, frame->position * sizeof *next->order);
                next->order[frame->position] = i;
                alternative->continuation = next;
                alternative->code = NULL;
                schedule(machine, alternative);
            }
            return finish_branch(machine, branch, false);
        }
        branch->value = tm_answers_publish(machine->context, &machine->arena,
            &answers->bank, frame->order, true, answers->local_frames, answers->local_frame_count);
        return branch->value != NULL;
    }
    case K_FOLD: {
        if (branch->value->kind == ATOM_VAR) {
            branch->continuation = frame;
            return suspend_read(machine, branch, branch->value);
        }
        TmAnswers *answers = tm_answers_get(machine->context, branch->value);
        if (!answers) { raise_error(machine, branch->value, "ExpectedAnswerSpace"); return true; }
        Atom *operation = frame->arguments ? frame->arguments[0] :
            value(machine, branch, frame->code->children[0]->source);
        Atom *accumulator = frame->expected ? frame->expected :
            value(machine, branch, frame->code->children[1]->source);
        if (!operation || !accumulator) return false;
        bool logical = tm_named(operation, "and") || tm_named(operation, "or");
        bool minimum = tm_named(operation, "min"), maximum = tm_named(operation, "max");
        if (!logical && !minimum && !maximum && !tm_named(operation, "+") && !tm_named(operation, "*")) {
            raise_error(machine, operation, "ExpectedCommutativeFold");
            return true;
        }
        if (atom_has_vars(accumulator)) {
            branch->continuation = frame;
            return suspend_read(machine, branch, accumulator);
        }
        if (logical ? !boolean(accumulator) : !exact_number(accumulator)) {
            raise_error(machine, accumulator, "FoldValueRefused");
            return true;
        }
        if (frame->position == answers->bank.len) {
            branch->value = accumulator;
            return true;
        }
        if (frame->position == UINT32_MAX) return false;
        const AnswerRecord *record = answer_bank_get(&answers->bank, frame->position);
        Atom *item = bindings_apply_graph((Bindings *)&record->bindings, &machine->arena, record->result);
        if (!item) return false;
        if (atom_has_vars(item)) {
            branch->continuation = frame;
            suspend(machine, branch);
            return true;
        }
        if (logical ? !boolean(item) : !exact_number(item)) {
            raise_error(machine, item, "FoldValueRefused");
            return true;
        }
        Atom *next_value = NULL;
        if (minimum || maximum) {
            if (!petta_numeric_min_max(&machine->arena, minimum, accumulator, item, &next_value)) return false;
        } else {
            Atom *arguments[] = {accumulator, item};
            next_value = grounded_dispatch(&machine->arena, operation, arguments, 2);
        }
        if (!next_value) return false;
        TmContinuation *next = continuation(machine, branch, K_FOLD, frame->code);
        if (!next) return false;
        next->arguments = frame->arguments ? frame->arguments : work(machine, sizeof *next->arguments);
        if (!next->arguments) return false;
        if (!frame->arguments) next->arguments[0] = operation;
        next->expected = next_value;
        next->position = frame->position + 1;
        branch->continuation = next;
        return true;
    }
    case K_CHECK: {
        bool fits;
        bool ok = frame->arrows ?
            refine_arrows(machine, branch, frame->arrows, frame->code->arity, NULL) :
            check_value(machine, branch, frame->expected, branch->value, NULL, true, &fits, &branch->value, NULL);
        if (machine->active != branch) branch->continuation = frame;
        branch->direct_miss = false;
        return ok;
    }
    case K_MEMO: {
        uint64_t id;
        const PrimeNeedSnapshot *base = bindings_need_view(&branch->bindings);
        PrimeNeedSnapshot *next = bindings_need_mut(&branch->bindings);
        if (!next || !prime_need_ref_belongs_to(frame->expected, base, &id)) return false;
        return prime_need_snapshot_resolve_ready_value(&machine->arena, base, id,
            frame->evaluator, branch->value, next);
    }
    }
    return true;
}

static bool activate_text(TmMachine *machine, TmBranch *branch, TmCode *child) {
    Atom *text = child->source;
    /* Substitute before choosing demand. An applied contextual variable
     * can reveal a call anywhere inside the activated syntax. */
    if (text->kind != ATOM_VAR && !child->contextual) {
        branch->code = child;
    } else {
        if (text->kind == ATOM_VAR) {
            text = value(machine, branch, text);
        } else {
            text = quote_text(machine, branch, child, branch->scope);
            int status = 1;
            text = reduce_opened(machine, &branch->bindings, text, &status);
            if (!text && status == 0) {
                raise_error(machine, child->source, "ContextualArityRefused");
                return true;
            }
        }
        if (!text) return false;
        if (text->kind == ATOM_VAR) return suspend_read(machine, branch, text);
        if (contextual_application(text))
            return suspend_read(machine, branch, text->expr.elems[1]);
        Atom *owned = atom_deep_copy_single(&machine->query.arena, text);
        return enter_runtime_code(machine, branch, child->source->kind == ATOM_VAR ? NULL : child->home,
                                  owned);
    }
    return branch->code != NULL;
}

/* A contextual operand is code only at a demand site. Quoted and binding
 * fields never enter argument evaluation. */
static bool demand_contextual(const TmBranch *branch) {
    return branch->code && branch->code->op == TM_DATA &&
        branch->continuation && branch->continuation->kind == K_ARGUMENT &&
        contextual_application(branch->code->source);
}


/* Siblings occupy a single level of the frontier. Nesting a binary
 * choice would change the turns observed by FIFO. Only authored code
 * reaches this operation, never elements obtained by reflection. */
static bool choose_branches(TmMachine *machine, TmBranch *branch, TmCode *first,
                            TmCode **rest, uint32_t count) {
    while (count) {
        TmBranch *other = clone_branch(machine, branch);
        if (!other) return false;
        other->code = rest[--count];
        schedule(machine, other);
    }
    branch->code = first;
    return true;
}

static bool activate_world(TmMachine *machine, TmBranch *branch) {
    if (machine->query.relay) {
        Space *active = branch->world ? branch->world : machine->home;
        if (active != machine->space) {
            machine->space = active;
            if (!refresh_program(machine)) return false;
        }
    }
    return true;
}

static bool collect_own_names(TmMachine *m, const TmBranch *b, const TmCode *match, TmCollector *c) {
    if (!m->query.relay || match->op != TM_MATCH || match->names_asked || !match->own_count) return true;
    c->own = work(m, (size_t)match->own_count * sizeof *c->own);
    if (!c->own) return false;
    for (uint32_t i = 0; i < match->own_count; ++i) {
        const Atom *name = NULL;
        for (const TmScope *scope = b->scope; scope && !name; scope = scope->parent)
            name = scope_lookup((TmScope *)scope, match->own_names[i]);
        c->own[c->own_count++] = name && name->kind == ATOM_VAR ? name->var_id : match->own_names[i];
    }
    return true;
}

static bool execute(TmMachine *machine, TmBranch *branch) {
    if (branch->provider) return relay_pull_provider(machine, branch);
    if (!activate_world(machine, branch)) return false;
    if (machine->error) return true;
    if (branch->step) {
        Atom *call = branch->step->call;
        if (!branch->step->version.space) return relay_direct_step(machine, branch, call);
        bool handled;
        return relay_world_call(machine, branch, call, &handled) && handled;
    }
    TmCode *code = branch->code;
    if (!code) {
        if (branch->continuation) return apply_continuation(machine, branch);
        return finish_branch(machine, branch, true);
    }
    if (demand_contextual(branch)) return activate_text(machine, branch, code);
    if (machine->query.relay && code->head && !code->home && code->op != TM_CALL &&
        tm_relay_default(code->op, code->head->source)) {
        if (machine->live)
            space_theory_reads_note(&branch->seen->rules.fixed, tm_equation_head(code->source));
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        if (relay_overridden(machine->program, code, code->head->source) &&
            !(code->op == TM_MATCH && tm_named(code->head->source, "transform") &&
              cetta_library_transform_program_current(machine->context, machine->space)))
            return enter_call(machine, branch, code, code->head->source);
    }
    switch (code->op) {
    case TM_FIRST: {
        if (!start(machine, branch, K_FIRST, code, code->children[0])) return false;
        branch->continuation->outer_choice = branch->choice;
        branch->continuation->since = machine->serial;
        branch->choice = branch->continuation;
        unlink_branch(machine, branch);
        link_branch(machine, branch);
        return true;
    }
    case TM_IN: return start(machine, branch, K_IN, code, code->children[0]);
    case TM_COPY_TERM: {
        Atom *text = quote_text(machine, branch, code->children[0], branch->scope);
        branch->value = fresh_variant(machine, &branch->bindings, text, false);
        branch->code = NULL;
        return branch->value != NULL;
    }
    case TM_DATA: case TM_HOLD:
        if (code->op == TM_HOLD)
            branch->value = quote_text(machine, branch, code->children[0], branch->scope);
        else if (atom_is_list_form(code->source))
            branch->value = quote_text(machine, branch, code, branch->scope);
        else branch->value = value(machine, branch, code->source);
        branch->code = NULL;
        return branch->value != NULL;
    case TM_CALL: case TM_EFFECT: case TM_UNIFY: case TM_TYPE: case TM_EQUAL: {
        if (!refresh_program(machine)) return false;
        if (machine->error) return true;
        /* Looking up a stored value is not a zero-argument call.
         * In particular do not dispatch the root of a quoted program.
         * An application with this reference as its head still calls it. */
        if (machine->query.relay && !code->head && code->source->kind == ATOM_SYMBOL &&
            (tm_named(code->source, "&self") ||
             registry_lookup_ref(machine->registry, code->source))) {
            branch->value = value(machine, branch, code->source);
            branch->code = NULL;
            return branch->value != NULL;
        }
        if (machine->query.relay && code->op == TM_CALL &&
            (relay_lambda(code->source) || relay_closure(code->source))) {
            branch->value = relay_lambda(code->source) ? relay_capture(machine, branch, code, false) :
                quote_text(machine, branch, code, branch->scope);
            branch->code = NULL;
            return branch->value != NULL;
        }
        if (code->op == TM_CALL && machine->program->mixed.in_term_binders &&
            abt_named_entry(&machine->program->mixed, code->source)) {
            /* The declaration and its body share one object scope. Opening
             * them as separate operands could capture an inserted name. */
            Atom *call = quote_text(machine, branch, code, branch->scope);
            TmContinuation *dispatch = continuation(machine, branch, K_DISPATCH, code);
            if (!call || !dispatch) return false;
            dispatch->call = call;
            branch->continuation = dispatch;
            branch->code = NULL;
            branch->value = call;
            return true;
        }
        if (machine->query.relay && machine->ready_call != code &&
            code->head && code->head->source->kind == ATOM_EXPR)
            return start(machine, branch, K_HEAD, code, code->head);
        return enter_call(machine, branch, code,
                          value(machine, branch, code->head ? code->head->source : code->source));
    }
    case TM_LET_STAR:
        branch->code = code->clause_count ? code->clauses[0] : code->children[1];
        return true;
    case TM_CASE: return start_case(machine, branch, code);
    case TM_MAP: case TM_FILTER: case TM_FOLDL:
        return start(machine, branch, K_SEQUENCE, code, code->children[0]);
    case TM_LET: return start(machine, branch, K_BIND, code, code->children[2 - code->binding]);
    case TM_DELAY: {
        TmCode *body = code->children[code->binding != 0];
        Atom *origin = machine->query.relay ? relay_capture(machine, branch, body, true) :
            quote_text(machine, branch, body, branch->scope);
        PrimeNeedSnapshot *heap = bindings_need_mut(&branch->bindings);
        if (!origin || !heap) return false;
        if (!prime_need_snapshot_present(heap) && !prime_need_snapshot_begin(heap)) return false;
        uint64_t id;
        if (!prime_need_snapshot_allocate(&machine->arena, heap, origin, heap, &id)) return false;
        branch->value = prime_need_ref(&machine->arena, heap, id);
        branch->code = NULL;
        if (!branch->value) return false;
        if (code->binding) return bind_value(machine, branch, code, branch->scope, code->children[2]);
        return true;
    }
    case TM_FORCE: return start(machine, branch, K_FORCE, code, code->children[0]);
    case TM_NEW: {
        if (machine->read_only || branch->collector->caller) {
            raise_error(machine, code->source, "ReadOnlyCollection"); return true;
        }
        branch->value = eval_new_managed_space(machine->space, &machine->arena);
        return branch->value && bind_value(machine, branch, code, branch->scope, code->children[1]);
    }
    case TM_RUN: {
        TmCode *child = code->children[0];
        return activate_text(machine, branch, child->op == TM_HOLD ? child->children[0] : child);
    }
    case TM_CHOICE:
        return choose_branches(machine, branch, code->children[0], code->children + 1,
                               code->arity - 1);
    case TM_FAIL: return finish_branch(machine, branch, false);
    case TM_COLLECT: {
        TmCollector *collector = work(machine, sizeof *collector);
        if (!collector) return false;
        collector->answers = work(machine, sizeof *collector->answers);
        if (!collector->answers) return false;
        answer_bank_init(collector->answers);
        collector->parent = branch->collector;
        collector->scope_boundary = machine->scopes;
        collector->program = space_theory_token(machine->space);
        if (!collect_own_names(machine, branch, code->children[0], collector)) return false;
        collector->serial = ++machine->serial;
        collector->next = machine->collectors;
        machine->collectors = collector;
        TmBranch *child = clone_branch(machine, branch);
        if (!child) return false;
        /* Undo the clone's count when moving it to the child collector.
         * The parked caller keeps its place in the parent collector. */
        --branch->collector->live;
        collector->live = 1;
        collector->caller = branch;
        child->collector = collector;
        /* The caller represents this entire subcomputation in its case. */
        if (child->producer) --child->producer->pending;
        child->producer = NULL;
        child->continuation = NULL;
        child->code = code->children[0];
        branch->code = NULL;
        machine->active = NULL;
        schedule(machine, child);
        return true;
    }
    case TM_REFLECT: {
        TmCode *operand = code->children[0];
        if (code->scatter == TM_ALTERNATIVES && operand->op == TM_CALL && operand->head)
            return choose_branches(machine, branch, operand->head, operand->children, operand->arity);
        /* In Relay even a tuple headed by an effect word is data here.
         * A variable or a bound name supplies an already computed value. */
        if (code->scatter == TM_HELD_TUPLE && operand->head &&
            (machine->query.relay ? operand->op != TM_HOLD : operand->op == TM_CALL)) {
            Atom *sequence = quote_text(machine, branch, operand, branch->scope);
            return sequence && reflect(machine, branch, sequence);
        }
        return start(machine, branch, K_REFLECT, code, operand);
    }
    case TM_COUNT: {
        bool taken;
        if (!relay_count_path(machine, branch, code, &taken)) return false;
        return taken || start(machine, branch, K_COUNT, code, code->children[0]);
    }
    case TM_EMPTY: return start(machine, branch, K_EMPTY, code, code->children[0]);
    case TM_SERIALIZE:
        if (code->order == TM_ORDER_INVALID) {
            raise_error(machine, code->source,
                code->arity == 1 ? "ExplicitOrderRequired" : "UnknownSerializeMode");
            return true;
        }
        return start(machine, branch, K_SERIALIZE, code, code->children[code->arity - 1]);
    case TM_FOLD: return start(machine, branch, K_FOLD, code, code->children[2]);
    case TM_MATCH: return start(machine, branch, K_MATCH, code, code->children[0]);
    case TM_IF: return start(machine, branch, K_IF, code, code->children[0]);
    case TM_CHECK: {
        TmContinuation *frame = continuation(machine, branch, K_CHECK, code);
        if (!frame) return false;
        frame->expected = code->children[0]->source;
        branch->continuation = frame;
        branch->code = code->children[1];
        break;
    }
    }
    return true;
}

static bool machine_start(TmMachine *machine, CettaLibraryContext *context,
    Space *space, Registry *registry, Atom *expression, const Bindings *seed,
    TmMachine *parent, bool read_only, TmAnswerUse use, TmProgram *prepared) {
    machine->context = context;
    machine->home = space;
    machine->space = space;
    machine->registry = registry;
    machine->transaction = parent ? parent->transaction : NULL;
    machine->read_only = read_only;
    machine->answer_use = use;
    machine->query.relay = context->session.language_id == CETTA_LANGUAGE_RELAY;
    machine->line = machine->query.relay && !parent && cetta_relay_import_line(expression);
    machine->eager = context->session.profile &&
        context->session.profile->id == CETTA_PROFILE_TMETTA_EAGER;
    answer_bank_init(&machine->output);
    cetta_var_map_init(&machine->entered_names);
    machine->root.answers = &machine->output;
    if (!bindings_builder_init(&machine->scalar_trail, NULL) ||
        !arena_try_init_detached(&machine->arena) ||
        !arena_try_init_detached(&machine->query.arena)) return false;
    /* The caller can lend an installed module's immutable theory. Pin
     * independent ownership for this invocation, not the caller's heap. */
    if (prepared && tm_program_matches(prepared, machine->query.relay, space_theory_token(space))) {
        if (!pin_program(machine, prepared)) return false;
    } else if (!refresh_program(machine)) return false;
    if (machine->error) return true;
    TmBranch *branch = allocate_branch(machine);
    if (!branch) return false;
    if (machine->live) tm_note_open_equation_heads(&branch->seen->rules.fixed);
    bindings_init(&branch->bindings);
    if (seed && !bindings_clone(&branch->bindings, seed)) {
        bindings_free(&branch->bindings);
        free(branch);
        return false;
    }
    machine->escaped_locals = seed != NULL;
    Atom *source = atom_deep_copy(&machine->query.arena, expression);
    if (machine->query.relay) {
        source = relay_scope(&machine->program->binders, &machine->query.arena,
                             source, &machine->error);
        if (!source) {
            bindings_free(&branch->bindings);
            free(branch);
            return machine->error != NULL;
        }
    }
    /* A directive in a module's file is that module's text. */
    const Space *home = machine->query.relay && cetta_relay_module_name(context, space) ? space : NULL;
    branch->code = tm_compile_in(&machine->query, home, source);
    if (machine->query.relay && !seed && branch->code &&
        !tm_mark_collections(&machine->query, branch->code, NULL, source)) branch->code = NULL;
    branch->scope = enter_scope(machine, &branch->bindings, source);
    if (!branch->code || !branch->scope) {
        bindings_free(&branch->bindings);
        free(branch);
        return false;
    }
    branch->collector = &machine->root;
    branch->allowance = TM_FRAME_ALLOWANCE;
    machine->input_scope = branch->scope;
    if (machine->query.relay) {
        machine->entry = arena_mark(&machine->arena);
        machine->entry_code = machine->query.allocated;
    }
    machine->root.live = 1;
    link_branch(machine, branch);
    schedule(machine, branch);
    return true;
}

/* These instructions either leave the current image alone or restore their
 * own writes on failure. Control and queue rollback always apply. */
static bool preserves_bindings_on_failure(const TmMachine *m, const TmBranch *branch) {
    if (branch->step) return true;
    if (branch->code) {
        if (demand_contextual(branch)) return false;
        switch (branch->code->op) {
        case TM_DATA: case TM_HOLD: case TM_LET: case TM_CHOICE: case TM_FAIL:
        case TM_COLLECT: case TM_REFLECT: case TM_SERIALIZE: case TM_COUNT:
        case TM_EMPTY: case TM_MATCH: case TM_IF: case TM_CHECK: case TM_FOLD:
        case TM_FORCE:
            return true;
        default:
            return false;
        }
    }
    if (!branch->continuation) return true;
    switch (branch->continuation->kind) {
    case K_BIND:
        return scalar_binding(branch->continuation->code, branch->value);
    case K_DISPATCH: {
        const TmContinuation *frame = branch->continuation;
        if (frame->code->op != TM_CALL || !frame->code->head) return false;
        if (frame->arrows) return false;
        if (m->query.relay && !m->escaped_locals && !frame->next &&
            !bindings_logically_empty(&branch->bindings)) return false;
        Atom *head = frame->call->expr.elems[0];
        return head->kind == ATOM_SYMBOL && !tm_named(head, "ctx") &&
            !tm_is_sequence_operation(primitive(head), frame->code->arity);
    }
    case K_CLOSE: case K_REFLECT: case K_SERIALIZE: case K_COUNT: case K_EMPTY:
    case K_IF: case K_MATCH: case K_LINEARIZE: case K_FOLD:
        return true;
    default:
        return false;
    }
}

static bool inside_choice(const TmBranch *branch, const TmContinuation *choice) {
    for (const TmContinuation *p = branch->choice; p; p = p->outer_choice)
        if (p == choice) return true;
    return false;
}

/* Take the branches that a choice began out of a queue, LEFT of them at most.
 * On a stack they lie above everything that was there before the choice. */
static void unlink_choices(TmBranch **queue, TmBranch **tail, const TmContinuation *choice,
                           size_t *left, bool stack) {
    TmBranch *last = NULL;
    while (*left && *queue && !(stack && (*queue)->serial <= choice->since)) {
        TmBranch *b = *queue;
        if (inside_choice(b, choice)) {
            *queue = b->next;
            --*left;
        } else {
            last = b;
            queue = &b->next;
        }
    }
    if (tail && !*queue) *tail = last;
}

/* The winner has left the delimiter with its own bindings. Dispose of
 * all its siblings, including parked callers and nested private rows.
 * The ordinary failure path would wake callers of the abandoned work.
 * Whatever the choice began is newer than the choice, so this costs what
 * there is to dispose of, however much else is waiting. */
static void discard_choices(TmMachine *m, const TmContinuation *choice) {
    size_t left = 0;
    for (TmBranch *b = m->branches; b && b->serial > choice->since; b = b->allocated_next)
        left += inside_choice(b, choice);
    unlink_choices(&m->pending, &m->pending_tail, choice, &left, !m->fifo && !m->mixed);
    unlink_choices(&m->suspended, NULL, choice, &left, false);
    for (TmCollector *c = m->collectors; c && c->serial > choice->since; c = c->next) {
        if (!c->caller || !inside_choice(c->caller, choice)) continue;
        c->caller = NULL;
        capture_set_free(&c->support.names);
        answer_bank_free(c->answers);
    }
    TmBranch *next;
    for (TmBranch *b = m->branches; b && b->serial > choice->since; b = next) {
        next = b->allocated_next;
        if (!inside_choice(b, choice)) continue;
        if (b->continuation && b->continuation->kind == K_CLOSE) {
            TmCollector *c = b->continuation->collector;
            c->closing = false;
            answer_bank_free(c->answers);
        }
        drop_branch(m, b);
    }
}

static void machine_advance(TmMachine *machine, CettaIndex stop,
                            uint64_t allowance, uint64_t *transitions) {
    machine->partial_demand = stop != (CettaIndex)-1 || allowance != UINT64_MAX ||
                              machine->episode.budget_limited;
    while (allowance && machine->pending && !machine->error &&
           machine->output.len < stop &&
           machine->episode.completion == CETTA_EVAL_COMPLETE) {
        if (eval_native_interrupted()) {
            machine->episode.completion = tm_capacity_failed() ?
                CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
            break;
        }
        /* Resuming a borrow is not another entry into the same call.
         * The selected leaf pays for its instruction. */
        if (machine->pending->pull) {
            --allowance;
            if (transitions) ++*transitions;
            if (!relay_resume_pull(machine)) {
                cetta_eval_completion_record(&machine->episode.completion,
                                             CETTA_EVAL_INCOMPLETE_CAPACITY);
                break;
            }
            continue;
        }
        if (!cetta_eval_episode_step(&machine->episode, 1)) break;
        --allowance;
        if (transitions) ++*transitions;
        TmBranch *branch = machine->pending;
        if (branch->suffix) {
            SpaceMatchScanStep step = split_selection(machine, branch);
            if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) {
                machine->episode.completion = space_match_scan_incompletion(step);
                break;
            }
        }
        machine->pending = branch->next;
        if (!machine->pending) machine->pending_tail = NULL;
        branch->next = NULL;
        machine->active = branch;
        if (bindings_frame_count(&branch->bindings) > branch->allowance)
            release_frames(machine, branch);
        TmBranch saved = *branch;
        uint32_t fixed_count = machine->live ? branch->seen->rules.fixed.count : 0;
        bool fixed_broad = machine->live && branch->seen->rules.fixed.broad;
        Bindings saved_bindings;
        bindings_init(&saved_bindings);
        TmBranch *allocated = machine->branches;
        TmBranch *pending = machine->pending;
        TmBranch *suspended = machine->suspended;
        bool checkpoint = !preserves_bindings_on_failure(machine, branch);
        if (checkpoint && !bindings_clone(&saved_bindings, &branch->bindings)) {
            bindings_free(&saved_bindings);
            schedule(machine, branch);
            machine->active = NULL;
            machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
            break;
        }
        if (!execute(machine, branch)) {
            machine->pending = pending;
            machine->suspended = suspended;
            while (machine->branches != allocated) drop_branch(machine, machine->branches);
            if (machine->active == branch) {
                if (checkpoint) bindings_replace(&branch->bindings, &saved_bindings);
                branch->code = saved.code;
                branch->world = saved.world;
                branch->value = saved.value;
                branch->scope = saved.scope;
                branch->continuation = saved.continuation;
                branch->retry_constraints = saved.retry_constraints;
                branch->residual = saved.residual;
                branch->await_type = saved.await_type;
                branch->direct_miss = saved.direct_miss;
                if (machine->live) {
                    branch->seen->rules.fixed.count = fixed_count;
                    branch->seen->rules.fixed.broad = fixed_broad;
                }
                schedule(machine, branch);
                machine->active = NULL;
            }
            bindings_free(&saved_bindings);
            if (!machine->error) cetta_eval_completion_record(&machine->episode.completion,
                CETTA_EVAL_INCOMPLETE_CAPACITY);
            break;
        }
        bindings_free(&saved_bindings);
        if (machine->active) {
            if (machine->live) finish_check(machine->active->seen);
            schedule(machine, machine->active);
            machine->active = NULL;
        }
        /* Successors were prepended in source order. A fair turn appends
         * that whole segment behind the previously waiting occurrences.
         * Defer the splice until success so a failed step can still undo it. */
        if (machine->fifo && pending && pending != machine->pending &&
            !(machine->pin_pull && machine->pending->pull)) {
            TmBranch *last = machine->pending;
            while (last->next != pending) last = last->next;
            machine->pending_tail->next = machine->pending;
            last->next = NULL;
            machine->pending_tail = last;
            machine->pending = pending;
            machine->mixed = true;
        }
        if (machine->committed_choice) {
            discard_choices(machine, machine->committed_choice);
            machine->committed_choice = NULL;
        }
    }
}

static void machine_run_to(TmMachine *machine, CettaIndex stop) {
    machine_advance(machine, stop, UINT64_MAX, NULL);
}

static void machine_run(TmMachine *machine) {
    machine_run_to(machine, (CettaIndex)-1);
}

static void machine_dispose(TmMachine *machine) {
    while (machine->branches) drop_branch(machine, machine->branches);
    free(machine->facts);
    cetta_var_map_free(&machine->entered_names);
    bindings_builder_free(&machine->scalar_trail);
    for (TmCollector *collector = machine->collectors; collector; collector = collector->next) {
        capture_set_free(&collector->support.names);
        answer_bank_free(collector->answers);
    }
    for (TmScope *scope = machine->scopes; scope; scope = scope->allocated_next)
        bindings_frame_schema_release(scope->schema);
    answer_bank_free(&machine->output);
    cetta_frame_identity_scope_clear(&machine->frames);
    tm_text_dispose(&machine->query);
    for (TmProgramPin *pin = machine->program_pins; pin; pin = pin->next)
        tm_program_release(pin->program);
    if (machine->tail) {
        arena_free(&machine->tail->arena);
        free(machine->tail);
    }
    arena_free(&machine->arena);
}

static CettaCallOutcome machine_outcome(TmMachine *machine, Arena *output) {
    if (machine->episode.completion != CETTA_EVAL_COMPLETE)
        return cetta_call_interrupted();
    if (machine->error) {
        Atom *error = atom_deep_copy(output, machine->error);
        if (error) return cetta_call_raised(error);
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        return cetta_call_interrupted();
    }
    if (machine->suspended) {
        TmBranch *branch = machine->suspended;
        TmCode *code = branch->code;
        if (!code && branch->continuation) code = branch->continuation->code;
        Atom *goal = code ? code->source : branch->value;
        return (CettaCallOutcome){.kind = CETTA_CALL_SUSPENDED, .term = goal,
            .delayed = branch->residual};
    }
    const AnswerRecord *first = answer_bank_get(&machine->output, 0);
    return first ? cetta_call_completed_value(first->result) : cetta_call_failure();
}

static CettaCallOutcome evaluate(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel,
    const Bindings *seed, TmMachine *parent, TmAnswerUse use,
    AnswerBank *answers, CettaEvalEpisode *episode, TmProgram *prepared) {
    TmMachine machine = {0};
    machine.episode = cetta_eval_episode_begin(&parent->episode, fuel);
    if (machine_start(&machine, context, space, registry, expression, seed, parent, true, use, prepared))
        machine_run(&machine);
    else machine.episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    CettaCallOutcome outcome = machine_outcome(&machine, output);
    if (outcome.kind == CETTA_CALL_SUSPENDED) {
        outcome.term = expression;
        outcome.delayed = NULL;
    }
    if (outcome.kind == CETTA_CALL_VALUE) {
        CettaIndex offset = answers->len;
        if (answer_bank_append(answers, &machine.output))
            outcome = cetta_call_completed_value(answer_bank_get(answers, offset)->result);
        else {
            machine.episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
            outcome = cetta_call_interrupted();
        }
    }
    (void)cetta_eval_episode_end(&machine.episode);
    *episode = machine.episode;
    machine_dispose(&machine);
    return outcome;
}

static bool export_root_answers(TmMachine *machine, Arena *output, ResultSet *values) {
    size_t initial = values->len;
    ArenaMark mark = arena_mark(output);
    AnswerBank *answers = &machine->output;
    for (CettaIndex i = 0; i < answers->len; ++i) {
        const AnswerRecord *record = answer_bank_get(answers, i);
        Atom *observed = bindings_apply_graph((Bindings *)&record->bindings, output, record->result);
        Atom *answer = observed ? atom_deep_copy(output, observed) : NULL;
        if (answer) result_set_add(values, answer);
        if (values->len != initial + i + 1) {
            values->len = initial;
            arena_reset(output, mark);
            return false;
        }
    }
    return true;
}

bool cetta_relay_preview_pending(CettaLibraryContext *ctx, Atom *frontier,
                                 Arena *output, ResultSet *values) {
    struct CettaTmettaRuntime *runtime = ctx->tmetta_runtime;
    if (!runtime || pthread_mutex_lock(&runtime->mutex)) return false;
    TmMachine *m = cetta_native_handle_get_owned(ctx, tm_frontier_kind, frontier);
    bool ok = m && m->query.relay && m->suspended && !m->error &&
        export_root_answers(m, output, values);
    pthread_mutex_unlock(&runtime->mutex);
    return ok;
}

static void machine_export(TmMachine *machine, Arena *output, EvalOutcome *result) {
    CettaCallOutcome outcome = machine_outcome(machine, output);
    size_t initial = result->results.len;
    if (outcome.kind == CETTA_CALL_RAISED) {
        result_set_add(&result->results, outcome.term);
        if (result->results.len == initial)
            machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    } else if (outcome.kind == CETTA_CALL_VALUE &&
               !export_root_answers(machine, output, &result->results)) {
        machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    result->completion = outcome.kind == CETTA_CALL_SUSPENDED ?
        CETTA_EVAL_INCOMPLETE_SUSPENDED : machine->episode.completion;
    result->relay_contract_error = machine->contract_error && outcome.kind != CETTA_CALL_RAISED;
    result->budget_limited = machine->episode.budget_limited;
    result->budget_initial = machine->episode.budget_initial;
    result->budget_remaining = machine->episode.budget_remaining;
    result->steps_spent = machine->episode.steps_spent;
}

static void frontier_free(void *resource) {
    TmMachine *machine = resource;
    machine_dispose(machine);
    free(machine);
}

void cetta_tmetta_eval(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel, EvalOutcome *result) {
    cetta_transform_machine_eval(context, space, registry, output, expression, fuel, false, result);
}

void cetta_transform_machine_eval(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel, bool ready, EvalOutcome *result) {
    /* The tmetta runtime is a world resource with its own engine lock;
     * the world channel is taken before that lock and before any space. */
    CETTA_SCOPED_WORLD(transition);
    struct CettaTmettaRuntime *runtime = tm_runtime(context);
    if (!runtime || pthread_mutex_lock(&runtime->mutex)) {
        result->completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        return;
    }
    result->frontier = NULL;
    TmMachine *machine = calloc(1, sizeof *machine);
    if (!machine || !machine_start(machine, context, space, registry, expression,
                                  NULL, NULL, false, TM_VALUES_ONLY, NULL)) {
        result->completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        if (machine) frontier_free(machine);
        pthread_mutex_unlock(&runtime->mutex);
        return;
    }
    if (ready && machine->query.relay && machine->pending)
        machine->ready_call = machine->pending->code;
    if (!ready && machine->query.relay && machine->pending)
        machine->direct_demand = relay_direct_question(machine, machine->pending);
    machine->episode = cetta_eval_episode_begin(NULL, fuel);
    machine_run(machine);
    machine_export(machine, output, result);
    uint64_t id;
    if (result->completion != CETTA_EVAL_COMPLETE && !machine->error &&
        cetta_native_handle_alloc(context, tm_frontier_kind, machine, frontier_free, &id)) {
        machine->checkpoint = space_read_token(space);
        result->frontier = cetta_native_handle_owned_atom(context, output, tm_frontier_kind, id);
        if (!result->frontier) (void)cetta_native_handle_close(context, tm_frontier_kind, id);
    } else frontier_free(machine);
    pthread_mutex_unlock(&runtime->mutex);
}

typedef struct TmWake {
    TmBranch *branch;
    Bindings bindings;
    Atom *value;
    CettaDelayService *delay;
    int status;
    struct TmWake *next;
} TmWake;

struct TmCallInput {
    TmCallCensus *census;
    Bindings bindings;
    TmCallInput *next;
};

/* Retain the solved assignments, add the new input and submit the entire
 * residual conjunction to the contextual matcher. The original image owns
 * the equations until the new assignment and residual are both staged. */
static int refine_image(TmMachine *machine, const Bindings *before, Bindings *after,
                        const TmCondition *inputs, size_t n) {
    Bindings assignments = *before;
    assignments.constraints = NULL;
    assignments.eq_len = assignments.eq_cap = assignments.private_constraint_count = 0;
    if (!bindings_clone(after, &assignments)) return -1;
    size_t count = before->eq_len;
    if (n > SIZE_MAX / sizeof(TmCondition) - count) return -1;
    TmCondition local[4];
    TmCondition *terms = count + n <= 4 ? local : malloc((count + n) * sizeof *terms);
    if (!terms) return -1;
    int result = -1;
    for (size_t i = 0; i < count; ++i) {
        terms[i].left = binding_value_materialize(&machine->arena, before->constraints[i].lhs);
        terms[i].right = binding_value_materialize(&machine->arena, before->constraints[i].rhs);
        if (!terms[i].left || !terms[i].right) goto done;
    }
    if (n) memcpy(terms + count, inputs, n * sizeof *terms);
    result = match_conjunction(machine, after, terms, count + n, NULL);
done:
    if (terms != local) free(terms);
    return result;
}

static int refine_bindings(TmMachine *machine, const Bindings *before, Bindings *after,
                           Atom *target, Atom *input, bool waking) {
    TmCondition term = {target, input, false};
    if (waking && target->kind == ATOM_VAR && !before->eq_len)
        return bindings_clone(after, before) && bindings_add_var_acyclic(after, target, input) ? 1 : -1;
    return refine_image(machine, before, after, &term, !atom_eq(target, input));
}

static bool stage_caller_input(TmMachine *machine, TmCallCensus *census,
                               Atom *input, Atom *given, Atom **owned, TmCallInput **prepared) {
    if (!census || !census->caller || census->offered) return true;
    Atom *target = bindings_apply_graph(&census->caller->bindings, &machine->arena, input);
    if (!target) return false;
    if (target->kind != ATOM_VAR) return true;
    if (!*owned) *owned = atom_deep_copy_single(&machine->arena, given);
    TmCallInput *offer = *owned ? calloc(1, sizeof *offer) : NULL;
    if (!offer) return false;
    offer->census = census;
    offer->next = *prepared;
    census->offered = *prepared = offer;
    return bindings_clone(&offer->bindings, &census->caller->bindings) &&
        bindings_add_var_acyclic(&offer->bindings, target, *owned);
}

static bool stage_call_inputs(TmMachine *machine, Atom *input, Atom *given,
                              Atom **owned, TmCallInput **prepared) {
    for (TmBranch *candidate = machine->suspended; candidate; candidate = candidate->next) {
        if ((!candidate->census && !candidate->producer) || !candidate->delay) continue;
        Atom *target = bindings_apply_graph(&candidate->bindings, &machine->arena, input);
        if (!target) return false;
        if (target->kind != ATOM_VAR || !cetta_delay_watches(candidate->delay, target->var_id)) continue;
        if (!stage_caller_input(machine, candidate->census, input, given, owned, prepared)) return false;
        /* Empty may be chosen at any surrounding case. The input belongs
         * to the saved caller as well as to its suspended alternative. */
        for (TmCallCensus *p = candidate->producer; p; p = p->caller->producer)
            if (!stage_caller_input(machine, p, input, given, owned, prepared)) return false;
    }
    return true;
}

static void finish_call_inputs(TmCallInput *prepared, bool publish) {
    while (prepared) {
        TmCallInput *offer = prepared;
        prepared = offer->next;
        if (publish)
            bindings_replace(&offer->census->caller->bindings, &offer->bindings);
        bindings_free(&offer->bindings);
        offer->census->offered = NULL;
        free(offer);
    }
}

static void decide_call_candidate(TmMachine *machine, TmBranch *branch, bool admitted) {
    TmCallCensus *census = branch->census;
    branch->census = NULL;
    if (!census || !census->caller) return;
    --census->pending;
    if (admitted) {
        drop_branch(machine, census->caller);
        census->caller = NULL;
    } else if (!census->pending) {
        schedule(machine, census->caller);
        census->caller = NULL;
    }
}

static void discard_wakes(TmWake *ready) {
    while (ready) {
        TmWake *wake = ready;
        ready = wake->next;
        cetta_delay_service_free(wake->delay);
        bindings_free(&wake->bindings);
        free(wake);
    }
}

static TmWake *stage_wake(TmMachine *machine, TmBranch *branch,
                          const TmCondition *inputs, size_t count, bool delivery) {
    TmWake *wake = calloc(1, sizeof *wake);
    if (!wake) return NULL;
    wake->branch = branch;
    bindings_init(&wake->bindings);
    wake->status = delivery ?
        refine_bindings(machine, &branch->bindings, &wake->bindings, inputs->left, inputs->right, true) :
        refine_image(machine, &branch->bindings, &wake->bindings, inputs, count);
    if (wake->status < 0 || tm_capacity_failed()) goto failed;
    if (wake->status == 2 &&
        !prepare_constraint_delay(machine, &wake->bindings, &wake->delay))
        goto failed;
    if (wake->status != 0 && branch->value) {
        wake->value = apply_bindings(machine, &wake->bindings, branch->value);
        if (!wake->value) goto failed;
    }
    return wake;

failed:
    discard_wakes(wake);
    return NULL;
}

/* The list is a subsequence of the suspension queue. Allocation, scope
 * checks, solving and creation of any replacement watches are finished. */
static void publish_wakes(TmMachine *machine, TmWake *ready) {
    TmBranch **link = &machine->suspended;
    while (ready) {
        TmWake *wake = ready;
        ready = wake->next;
        TmBranch *branch = wake->branch;
        while (*link != branch) link = &(*link)->next;
        *link = branch->next;
        bindings_replace(&branch->bindings, &wake->bindings);
        branch->value = wake->value;
        cetta_delay_service_free(branch->delay);
        branch->delay = wake->delay;
        branch->residual = NULL;
        branch->retry_constraints = wake->status == 2;
        if (branch->retry_constraints) {
            branch->next = *link;
            *link = branch;
            link = &branch->next;
        } else {
            decide_call_candidate(machine, branch, wake->status == 1);
            if (!wake->status) branch->code = &rejected_branch;
            schedule(machine, branch);
        }
        free(wake);
    }
}

/* Stage every wake before replacing any binding image or delay service. */
static bool wake_input(TmMachine *machine, Atom *variable, Atom *given, size_t *count) {
    if (!variable || variable->kind != ATOM_VAR || !given || atom_has_vars(given) ||
        !machine->input_scope || !abt_scope_check(&machine->program->binders, 0, given))
        return true;
    Atom *input = scope_lookup(machine->input_scope, variable->var_id);
    if (!input) {
        if (cetta_frame_identity_is_none(variable->var_id.epoch)) return true;
        input = variable;
    }
    TmWake *ready = NULL, **next = &ready;
    size_t selected = 0;
    Atom *owned = NULL;
    TmCallInput *offers = NULL;
    if (!stage_call_inputs(machine, input, given, &owned, &offers)) goto failed;
    for (TmBranch *branch = machine->suspended; branch; branch = branch->next) {
        TmCallCensus *census = branch->census;
        bool shared_input = census && census->offered;
        if (!shared_input && (!branch->delay ||
                (branch->bindings.eq_len && !branch->retry_constraints) ||
                (census && census->caller))) continue;
        Atom *target = bindings_apply_graph(&branch->bindings, &machine->arena, input);
        if (!target) goto failed;
        if (!shared_input &&
            (target->kind != ATOM_VAR || !cetta_delay_watches(branch->delay, target->var_id)))
            continue;
        if (!owned) owned = atom_deep_copy_single(&machine->arena, given);
        if (!owned) goto failed;
        TmCondition input_eq = {target, owned, false};
        TmWake *wake = stage_wake(machine, branch, &input_eq, 1, true);
        if (!wake) goto failed;
        *next = wake;
        next = &wake->next;
        ++selected;
    }

    finish_call_inputs(offers, true);
    publish_wakes(machine, ready);
    *count += selected;
    return true;

failed:
    finish_call_inputs(offers, false);
    discard_wakes(ready);
    return false;
}

size_t cetta_tmetta_resume_with_value(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *frontier, Atom *variable,
    Atom *value, int fuel, EvalOutcome *result) {
    CETTA_SCOPED_WORLD(transition);
    struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    size_t woken = 0;
    result->frontier = NULL;
    result->completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
    if (!runtime || pthread_mutex_lock(&runtime->mutex)) return 0;
    TmMachine *machine = cetta_native_handle_get_owned(context, tm_frontier_kind, frontier);
    if (machine && registry == machine->registry &&
        space_read_token_matches_live_space(machine->checkpoint, space)) {
        for (TmCollector *collector = machine->collectors; collector; collector = collector->next) {
            if ((collector->caller || collector->closing) && !collection_current(machine, collector)) {
                pthread_mutex_unlock(&runtime->mutex);
                return 0;
            }
        }
        uint64_t id;
        if (cetta_native_handle_arg(frontier, tm_frontier_kind, &id)) {
            Atom *kept = atom_deep_copy(output, frontier);
            if (!kept) result->completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
            else {
                machine->episode = cetta_eval_episode_begin(NULL, fuel);
                if (wake_input(machine, variable, value, &woken))
                    machine_run(machine);
                else machine->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
                machine_export(machine, output, result);
                if (result->completion == CETTA_EVAL_COMPLETE) {
                    (void)cetta_native_handle_close(context, tm_frontier_kind, id);
                } else {
                    machine->checkpoint = space_read_token(space);
                    result->frontier = kept;
                }
            }
        }
    }
    pthread_mutex_unlock(&runtime->mutex);
    return woken;
}

void cetta_tmetta_resume(CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *frontier, int fuel, EvalOutcome *result) {
    (void)cetta_tmetta_resume_with_value(context, space, registry, output, frontier,
        NULL, NULL, fuel, result);
}

#include "relay_work.inc"

bool cetta_tmetta_frontier_info(CettaLibraryContext *context, Atom *frontier,
    CettaTmettaFrontier *info) {
    struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    if (!info || !runtime || pthread_mutex_lock(&runtime->mutex)) return false;
    TmMachine *machine = cetta_native_handle_get_owned(context, tm_frontier_kind, frontier);
    if (machine) {
        *info = (CettaTmettaFrontier){.completed = machine->output.len};
        CettaCount runnable;
        if (!ready_count(machine, &runnable) || runnable > SIZE_MAX) {
            pthread_mutex_unlock(&runtime->mutex);
            return false;
        }
        info->runnable = (size_t)runnable;
        for (TmBranch *branch = machine->suspended; branch; branch = branch->next) ++info->suspended;
        for (TmCollector *collector = machine->collectors; collector; collector = collector->next) {
            if (!collector->caller && !collector->closing) continue;
            ++info->collecting;
            for (TmRead *read = collector->reads; read; read = read->next)
                ++info->observed_spaces;
        }
    }
    pthread_mutex_unlock(&runtime->mutex);
    return machine != NULL;
}
