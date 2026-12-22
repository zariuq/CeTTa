#ifndef CETTA_PROLOG_INTERNAL_H
#define CETTA_PROLOG_INTERNAL_H

#include "prolog.h"
#include "atom.h"
#include "arena_inline.h"
#include "term_domain.h"
#include "term_constructors.h"
#include "native_memory.h"
#include "u64_index.h"
#include <setjmp.h>
#include <inttypes.h>
#include <limits.h>
#include <stdlib.h>
#include <math.h>

typedef struct PlTerm Term;
typedef struct PlGoal Goal;
typedef struct PlRow {
    struct PlRow *next;
    Term *values[3];
} Row;
typedef struct {
    Row *first, *last;
} Rows;
typedef enum {
    PL_INSPECT_NONE, PL_INSPECT_PREDICATES, PL_INSPECT_OPERATORS,
    PL_INSPECT_FLAGS, PL_INSPECT_CONVERSIONS
} PlEnvironmentQuery;
/* Per-operation map of physical graph nodes. The scratch arena owns the
 * entries. A visit never outlives the bindings against which it was made. */
typedef struct {
    struct PlEntry *slots;
    size_t len, cap;
} PlMap;
typedef struct PlPredicate Pred;
typedef struct PlClause Clause;
typedef struct PlSpace PlSpace;
typedef struct PlHandler Handler;
typedef struct PlCollector Collector;
typedef struct PlStream Stream;
typedef struct PlSession Pl;
typedef struct PlNameSymbol {
    const char *name;
    SymbolId symbol;
    Term *constant;
} PlNameSymbol;
/* A name is interned for the life of the session: it is the spelling of
 * a symbol in the session's table, or an escaped spelling kept in the
 * session's database. Its address therefore identifies its spelling,
 * which lets the session compare names and cache their symbols by address. */
typedef const char *Name;

/* Where a goal enters the machine. A query asks for every answer and
 * shows its bindings. A directive or an initializer asks for its first
 * answer and shows nothing. Loading outside any goal, structured calls
 * and predicate imports are further entries that observation tells apart. */
typedef enum {
    PL_ENTRY_LOAD,        /* reading and compiling source, outside any goal */
    PL_ENTRY_QUERY,       /* a text query: command line, REPL, ?- or the C text API */
    PL_ENTRY_STRUCTURED,  /* cetta_prolog_query_atoms, including prolog:begin */
    PL_ENTRY_DIRECTIVE,   /* :- Goal */
    PL_ENTRY_INITIALIZER, /* initialization/1 and initialization/2 other than main */
    PL_ENTRY_MAIN,        /* initialization(Goal,main) */
    PL_ENTRY_PROVIDER,    /* a PeTTa predicate import */
    PL_ENTRY_KINDS
} PlEntryKind;
#include "observe.h"

typedef enum {
    VARIABLE,
    INTEGER,
    REAL,
    FUNCTOR,
    FORWARDED,
    PL_NIL,
    PL_TEXT_STRING,
    PL_BIGINT,
    PL_OPAQUE,
    PL_NULLARY
} Tag;
typedef struct {
    Name name;
    Term *var;
    unsigned uses;
} Variable;
typedef struct {
    Variable *items;
    size_t len, cap;
} Vars;
typedef struct PlOperator {
    Name name, spec;
    int priority;
    struct PlOperator *next;
} Operator;

typedef struct {
    const char *text;
    FILE *file;
    Name origin;
    int look[4 * 4]; /* four UTF-8 characters of lexical lookahead */
    unsigned buffered, line, column, term_line;
    unsigned error_line, error_column;
    uint64_t consumed;
} Input;
struct PlStream {
    Stream *next;
    Input input;
    FILE *file;
    Name path, alias, mode, eof_action;
    unsigned id;
    uint64_t written;
    bool binary, reposition, standard, past;
};

typedef enum {
    CALL,
    ARITHMETIC,
    UNIFY,
    CHECK_UNIFY,
    REFUTE_UNIFY,
    IDENTICAL,
    DISTINCT,
    COPY_TERM,
    BOTH,
    EITHER,
    IF,
    CUT,
    META,
    NEGATE,
    CATCH_GOAL,
    THROW_GOAL,
    COLLECT,
    COMMIT,
    REJECT,
    LEAVE_SNAPSHOT,
    ARM_CLEANUP,
    CLEANUP_EXIT,
    CLEANUP_FAIL,
    CLEANUP_DONE,
    PROPAGATE,
    TRY_CLAUSE,
    MATCH_ATOMS,
    INSPECT_ATOMS,
    BUILD_OUTPUT,
    ENTER_ATOMS,
    RESTORE_ATOMS,
    RETRY_BUILTIN,
    NEXT_ROW,
    NEXT_SLICE,
    NEXT_SPLIT,
    FINISH_BAG,
    SAVE_SOLUTION,
    TRY_BAG,
    TABLE_ENTER,
    TABLE_SAVE,
    TABLE_JOIN,
    TABLE_FINISH,
    TABLE_NEXT,
    WORK_STEP,
    SUCCEED,
    FAIL,
    SOFT_IF,
    PRUNE_ELSE,
    SCOPE_BEGIN,
    SCOPE_FAIL,
    SCOPE_SUCCEED,
    UNFREEZE
} Op;
static inline bool pl_binary_term_op(Op op) {
    return op >= UNIFY && op <= COPY_TERM;
}
typedef enum {
    PL_SUPPLY_NONE, PL_SUPPLY_PROCEDURE, PL_SUPPLY_COMMAND, PL_SUPPLY_TEST,
    PL_SUPPLY_STANDARD, PL_SUPPLY_ORDER, PL_SUPPLY_FIELD, PL_SUPPLY_FUNCTOR,
    PL_SUPPLY_PARTS, PL_SUPPLY_LEFT, PL_SUPPLY_RIGHT
} PlSupplier;
typedef struct Code {
    Op op;
    union {
        /* One-based slots proven private on entering a straight-line catch. */
        struct { uint16_t output, pattern; };
        /* Upper bound on transitions of a read-only condition and its commit. */
        uint32_t guard_steps;
        /* Commands carry their output mask but still require predicate lookup.
         * A protected term operation can supply a private slot directly. */
        struct {
            uint16_t kind;
            union { uint16_t first, accepted, outputs; };
        } supply;
    };
    Term *term;
    union {
        struct {
            struct Code *left, *right;
        };
        Atom *literal[2];
        Pred *declaration;
    };
} Code;
static inline bool pl_static_term(const Code *code) {
    return pl_binary_term_op(code->op) || (code->op == CALL && code->supply.kind >= PL_SUPPLY_TEST);
}
typedef struct PlLink {
    Clause *clause;
    struct PlLink *next;
} Link;
typedef struct {
    Link *first, *last;
    size_t count;
} Chain;
typedef struct PlBucket {
    uint64_t key;
    Chain rows;
    struct PlBucket *next;
} Bucket;
typedef struct {
    Bucket **slots;
    size_t capacity, used;
} Postings;
typedef struct {
    Name file, unit;
    unsigned line;
} PlSourceSite;
struct PlClause {
    Atom *syntax;
    Term *head, *body;
    Code *code;
    Pred *owner;
    Name context;
    PlSourceSite *source;
    size_t bytes;
    uint64_t born, died;
    int64_t order;
    uint32_t slots, head_slots, computed_from, computed_to;
    bool datalog, distinct_variables, has_reference;
    /* An edit still held by a transaction cannot be trimmed. A hidden
     * occurrence is omitted from the committed Space projection. */
    bool held : 1, hidden : 1;
    bool after_command : 1, integer_rule : 1;
    uint16_t input, child;
    /* A leading type test on a plain head operand. */
    uint16_t tested_argument, accepted;
};
struct PlPredicate {
    Pred *next, *imported;
    Name name, module;
    unsigned arity;
    /* A protected predicate is a built-in that no user file can define.
     * A weak import, made by use_module/1, gives way to a local definition. */
    bool dynamic, defined, multifile, sourced, protected, exported, weak, tabled;
    /* Largest number of edges in a complete shape posting. */
    uint32_t deep_bound;
    struct PlTableJoin *join;
    Chain all;
    uint64_t revision;
    /* A column of just variables cannot narrow a selection. Bits
     * may collide or outlive a posting, costing only another probe. */
    uint64_t rigid_columns, deep_columns;
    uint64_t meta_arguments;
    size_t rules;
    Postings index;
    struct PlProjection *projection;
};
typedef struct {
    Link *exact, *wild;
    uint64_t generation;
} Cursor;

/* An occurrence has the same birth generation across database rebuilds.
 * A storage epoch identifies the arena a suspended call can still use. */
typedef struct ClauseStore {
    Arena arena;
    uint64_t epoch;
    struct ClauseStore *older;
} ClauseStore;
typedef struct {
    uint32_t events, count;
} WakeMark;
typedef struct {
    struct CettaDelayService *service;
    Term **roots;
    size_t seen, capacity;
    WakeMark mark;
} Delays;
typedef struct {
    size_t trail;
    uint64_t serial, epoch;
    ArenaMark heap;
    struct PlSnapshot *snapshot;
    WakeMark wake;
    size_t assignments;
} Mark;

/* A saved cursor needs the original first link even if a subsequent
 * asserta or reclaim changes the live index. The rollback mark pins
 * those links and the generation test excludes later append operations. */
typedef struct PlSnapshot {
    Mark boundary;
    struct PlSnapshot *outer;
    int64_t id;
    uint64_t generation;
    size_t count;
    struct {
        Pred *pred;
        Link *first;
    } roots[];
} Snapshot;
typedef enum {
    CATCH_EXCEPTION,
    CLEAN_EXIT,
    CLEAN_FAIL,
    CLEAN_CUT,
    CLEAN_ERROR,
    CLEAN_EXTERNAL
} Termination;
struct PlHandler {
    Mark mark;
    size_t depth;
    /* A shared handler owns a binding checkpoint. Its pattern and
     * recovery are rooted before that checkpoint, just like rest. */
    Goal *checkpoint;
    union {
        struct {
            Term *pattern, *recovery;
        };
        struct {
            Goal *scope;
            Atom *original;
        };
    };
    Goal *rest;
    Handler *outer;
    Termination finalizer;
    Term *live_pattern;
};
/* Shared activation variables and the temporary slot vector used by a
 * cell instruction. The frame chain follows allocation order, so a
 * materialized branch observes the caller's original variable order. */
typedef struct PlFrame {
    struct PlFrame *parent;
    Term **cells;
    uint32_t count, pending;
    /* Earlier activations already own the head arguments up to
     * this position. They cannot introduce a new variable here. */
    uint32_t inherited;
    /* 0 is an ordinary frame. A single-result integer call writes to
     * its original argument (1) or to a caller's fresh slot (slot + 2). */
    uint32_t delivery;
    uint64_t label_base;
    Atom *slots[];
} PlFrame;
struct PlInvocation;
struct PlGoal {
    Op op;
    /* A cut in a condition prunes only that condition. */
    bool conditional;
    Term *term;
    Goal *next;
    Handler *handler;
    size_t cut;
    union {
        struct {
            Code *code;
            union {
                Term **slots;
                Atom *syntax;
            };
            union {
                PlFrame *frame;
                Term *imported;
            };
        } compiled;
        struct PlInvocation *invocation;
        struct PlAgePoint *ages;
        struct PlBuild *build;
        Goal *target;
        struct {
            Term *notice;
            bool explicit_ball, selected;
        } propagation;
        struct {
            Goal *outer;
            size_t returned;
            struct PlScope *scope;
        } cleanup;
        Cursor cursor;
        struct {
            union {
                Row *row;
                struct PlSlice *slice;
            };
            Atom *const *row_inputs;
        };
        struct {
            union {
                Pred *predicate;
                struct PlTable *source;
            };
            Atom *call;
            uint32_t position, end;
        } table;
        struct {
            uint64_t pos;
            void *data;
        } retry;
        struct {
            Collector *collector;
            Atom *capture;
            Term *imported_capture;
        };
    };
};
typedef struct {
    Mark mark;
    Goal *resume;
} Choice;

/* The initial unrolling of the ordered comparison is observable on
 * cycles whose first arguments never differ. */
enum { PL_ORDER_PREFIX = 16, PL_INPUT_LIMIT = 32 };
#define PL_MAX_ARITY 65535u
#define PL_PRED_BUCKETS 1024
typedef struct PlConversion {
    int from, to;
    struct PlConversion *next;
} Conversion;
/* Search roots move together. The session keeps the reserved query
 * arenas fixed, so paused goals and variable cells retain their addresses. */
typedef struct {
    Goal *todo;
    Choice *choices;
    size_t depth, capacity;
    Term **trail;
    size_t trailed, trail_cap;
    /* The current instruction supplies the handler for newly scheduled
     * subgoals and for an allocation fault before the next dispatch. */
    Handler *step_handler;
    Snapshot *snapshot;
    /* Each pending cleanup owns one ordinary alternative. Its mark
     * predates the protected goal and follows successful setup. */
    Goal *cleanup;
    size_t finishing;
    bool closing, halting;
    Collector *collecting;
    struct PlProducer *producer;
    size_t work_depth;
    /* End of a newly materialized answer list in the current heap. */
    size_t answers_end;
    Vars vars;
    Delays delays;
    Term *projection;
    struct PlScan *scan;
    uint64_t steps;
    bool yielded, finished, failed;
    /* The entry asked for its first answer only. The machine commits
     * when the goal first succeeds, before reporting the answer. */
    bool first;
    /* The activation's variables carry reader names. Only then does an
     * answer publish their values to the reader's cells for display. */
    bool named;
} PlControl;

/* Names belong to a session. Values belong to the same graph as
 * ordinary terms until the query releases its last continuation. */
typedef struct PlGlobal {
    struct PlGlobal *next;
    Name name;
    Term *value;
    size_t assignment;
} Global;
typedef struct {
    Global *entry;
    Term *previous;
    size_t older;
} PlAssignment;
typedef struct PlUpdate {
    Term *owner;
    Term **slot;
} Update;
typedef struct {
    Global *names;
    size_t count; /* All live values, including those saved for retry. */
    PlAssignment *history;
    size_t assignments, room;
    struct {
        ArenaMark heap;
        uint64_t epoch;
    } frozen;
    /* Each different field written below a choice contributes one
     * root. The latest value wins even when that choice is retried. */
    Update *updates;
    size_t fields, capacity;
    CettaU64Index changed;
    Arena *transfer;
    bool moving, rescued;
} Globals;

typedef enum { PL_SOURCE, PL_ASSERT, PL_HOST_ASSERT } PlInsertion;
typedef struct {
    Clause *row;
    enum { PL_CHANGE_ADDED, PL_CHANGE_ERASED, PL_CHANGE_EXTERNAL, PL_CHANGE_UNDONE } kind;
} PlChange;
typedef struct {
    PlChange *items;
    size_t count, capacity, depth;
} PlJournal;

struct PlSession {
    CettaTermDomain *domain;
    CettaNativeMemory *recovery;
    struct BindingsFrameSchema *reader_schema;
    /* Only the current conversion can have live cell variables. */
    struct {
        uint64_t first, *items;
        size_t count, capacity;
    } labels;
    SymbolTable *symbols;
    Arena db, scratch, spaces[2];
    Arena *heap, *saved;
    ClauseStore *clauses;
    PlSpace *space;
    struct PlHeadIndex *heads;
    bool owns_domain;
    Code fact;
    size_t live_dynamic, retired_clauses;
    uint64_t serial, generation, borrowed_epoch;
    int64_t next_snapshot;
    Pred *preds[PL_PRED_BUCKETS];
    Operator *ops;
    CettaTermConstructors lists;
    Name double_quotes, unknown, debug, list_cons, list_nil;
    struct PlEscapedName *escaped;
    CettaProfileId profile;
    bool conversion, strict;
    Conversion *conversions;
    Stream *streams, *free_streams, *in, *out, *user_in, *user_out;
    unsigned stream_id;
    struct PlProcess *processes;
    FILE *err, *opening;
    int exit_code;
    bool halt, active;
    Term *error, *memory_error;
    ClauseStore *building;
    CettaU64Index reader_names;
    /* The symbol of each name converted so far, by its address. */
    struct PlNameSymbol *name_symbols;
    Term *empty_list;
    size_t name_count, name_capacity;
    SymbolId atom_epoch;
    Mark load_mark;
    size_t collect_after;
    Name context;
    unsigned context_arity;
    Collector *collections;
    struct PlTables *tables;
    struct PlWork *work;
    struct PlJob *caller;
    Arena *local;
    int64_t budget;
    struct PlSource *files;
    struct PlReload *reload;
    Name source_directory, library_root;
    int argc;
    char *const *argv;
    struct Init *startup, *last_startup;
    Term *main_goal;
    bool optimise, autoload_enabled, deferring;
    /* A published session may acquire new executable clauses between
     * any two transitions, including while its continuation is held. */
    bool exclusive_writer;
    Name source_origin, source_unit;
    unsigned source_line;
    struct PlAutoload *autoload;
    struct PlLibraryModule *library_modules;
    struct Init *pending_init;
    unsigned libraries;
    Globals *globals;
    struct PlFlag *flags;
    struct CettaPettaRuntimeState *random_state;
    /* What statistics/2 reports: the session's start, its collection time,
     * and the readings each "since last" value is measured from. */
    struct {
        double started, collecting, last_wall;
        int64_t last_runtime, last_real;
    } statistics;
    /* The environment's LC_TIME locale, made when first used. */
    void *time_locale;
    bool time_locale_made;
    struct CettaForeignRuntime *python;
    PlJournal journal;
    PlControl run;
    struct PlSuspension *suspended;
    bool (*extension)(Pl *, Goal *, bool *);
    void *host;
#ifdef CETTA_PROLOG_OBSERVE
    struct PlObserver *observer;
#endif
};

/* Only allocation failure unwinds the C stack. Ordinary throw/1 and
 * backtracking are transitions of the Prolog machine. */
typedef struct PlGuard {
    struct PlGuard *outer;
    struct PlBuffer *base;
    CettaNativeMemoryScope memory;
    bool selected;
    jmp_buf jump;
} PlGuard;
bool pl_select_memory(Pl *, CettaNativeMemoryScope *);
void pl_enter(Pl *, PlGuard *);
void pl_leave(PlGuard *);
void pl_memory_fault(Pl *, PlGuard *);
void pl_keep(void *);
_Noreturn void pl_exhausted(void);
void pl_discard_build(Pl *);
static inline void *pl_raw(Arena *pool, size_t n) {
    void *at = arena_alloc_in_block(pool, n);
    if (__builtin_expect(at != NULL, 1))
        return at;
    if (!arena_try_reserve(pool, n) || !(at = arena_alloc(pool, n)))
        pl_exhausted();
    return at;
}
static inline void *pl_alloc(Arena *pool, size_t n) {
    return memset(pl_raw(pool, n), 0, n);
}
SymbolId pl_spelling_id(SymbolTable *, Arena *, Name);
SymbolId pl_name_symbol(Pl *, Name);
Term *pl_shared_symbol(Pl *, Name, bool);
bool pl_current_atom(Pl *, Goal *, Term *);
bool pl_arithmetic_functions(Pl *, Goal *, Term *);
void pl_collect_atoms(Pl *, Goal *);
Name pl_escaped_name(Pl *, Name);
bool pl_space_new(Pl *);
void pl_space_free(Pl *);
void pl_publish(Pl *, Clause *);
void pl_unpublish(Pl *, Clause *);
Clause *pl_live(Pl *, uint64_t);
void pl_relocate(Pl *, Clause *);
uint64_t pl_space_identity(Pl *);
struct Space;
bool pl_public_rows(Pl *, struct Space *);
bool pl_fact_rows(Pl *, Pred *, struct Space *);
bool pl_open_scan(Pl *, const Atom *, const Atom *);
bool pl_open_parsed(Pl *, Term *, Term *, bool, bool);
void pl_scan_readout(Pl *);
void pl_publish_variables(Pl *, Atom *);
void pl_close_scan(Pl *);
void pl_recall(Pl *);
size_t pl_scan_bytes(const struct PlScan *);
size_t pl_collected_bytes(const Collector *);
void pl_free_index(Pl *);
bool pl_term_operation(Name, unsigned, Op);
int pl_command_outputs(Pl *, Name, unsigned);
bool pl_scan_enter(Pl *);
bool pl_scan_step(Pl *, Goal *);
/* Called only for an available transition. A negative budget is unlimited. */
static inline void pl_charge_step(Pl *p, int64_t *budget) {
    ++p->run.steps;
    if (*budget > 0)
        --*budget;
}
bool pl_build_step(Pl *, Goal *, int64_t *);
PlFrame **pl_frame_order(Pl *, PlFrame *, size_t *);
void pl_import_frames(Pl *, const Atom *, const Atom *, PlFrame *);
Atom *pl_capture_term(Pl *, Term *, Arena *);
Atom *pl_frame_atom(Pl *, Arena *, Term *, PlFrame *);
Atom *pl_reader_atom(Pl *, Arena *, Term *, PlFrame *);
Goal *pl_scan_prepare(Pl *, Goal *, Goal *);
Goal *pl_scan_save(Pl *, Goal *);
Goal *pl_scan_restore(Pl *, Goal *);
Goal *pl_syntax_goal(Pl *, Atom *, Goal *, size_t);
Goal *pl_shared_code(Pl *, Code *, PlFrame *, Goal *, size_t);
Goal *pl_cell_goals(Pl *, Goal *);
const Atom *pl_scan_resolve(Pl *, const Atom *);
Atom *pl_scan_image(Pl *, VarId);
Atom *pl_scan_answer(Pl *, Arena *);
Atom *pl_transport_graph(Pl *, Atom *, Arena *);
bool pl_import_goal(Pl *, const Atom *, const Atom *, bool);
typedef enum {
    PL_RELATION_OK,
    PL_RELATION_FAIL,
    PL_RELATION_TYPE,
    PL_RELATION_MEMORY
} PlRelationResult;
typedef PlRelationResult (*PlRelation)(Arena *, Atom **, unsigned);
PlRelationResult pl_petta_relation(Pl *, Arena *, Term *, PlRelation);
struct PlClauseRef;
bool pl_is_reference(const Atom *);
Term *pl_reference(Pl *, const Clause *);
Atom *pl_reference_atom(Pl *, Arena *, const Clause *);
void pl_reference_published(Pl *, Term *);
bool pl_clause_property(Pl *, Goal *, Term *, Term *);
Clause *pl_dereference(Pl *, Term *);
bool pl_petta_assert(Pl *, Atom *, bool, struct PlClauseRef *);
typedef struct {
    Atom **names;
    size_t count;
    Atom *carried;
} PlArguments;
bool pl_petta_open(Pl *, Arena *, Atom *, bool, PlArguments *);
Atom **pl_petta_images(Pl *, Arena *, const PlArguments *, Atom **);
Term *pl_residuals(Pl *, Term *);
bool pl_dif(Pl *, Term *);
static inline Name intern(Pl *p, const char *s) {
    if (strchr(s, 0xc0))
        return pl_escaped_name(p, s);
    SymbolId id = symbol_try_intern_bytes(p->symbols, (const uint8_t *)s, strlen(s));
    if (!id)
        pl_exhausted();
    return symbol_bytes(p->symbols, id);
}

static inline bool pl_swi(const Pl *p) {
    return p->profile == CETTA_PROFILE_PROLOG_SWI;
}
/* The persistent part of one logical worker. Clauses and interned
 * spellings always live in the enclosing session. */
static inline Arena *pl_local(Pl *p) {
    return p->local ? p->local : &p->db;
}
/* Finite reals have two encodings of zero. Term comparison may
 * distinguish them even though arithmetic comparison always ties. */
static inline int pl_real_order(const Pl *p, double x, double y) {
    if (isnan(x) || isnan(y))
        return !!isnan(y) - !!isnan(x);
    if (x != y)
        return x > y ? 1 : -1;
    return pl_swi(p) ? !!signbit(y) - !!signbit(x) : 0;
}

#include "cells.h"

/* An assignment preserves storage across rollback. Its ordinary
 * variable bindings and active snapshot still follow the choice. */
static inline void pl_freeze_values(Pl *p) {
    p->globals->frozen.heap = arena_mark(p->heap);
    p->globals->frozen.epoch = p->borrowed_epoch;
}
static inline void pl_unfreeze_values(Globals *gs) {
    gs->frozen.heap = (ArenaMark){0};
    gs->frozen.epoch = 0;
}

static inline Mark mark(Pl *p) {
    return (Mark){p->run.trailed,      p->serial,       p->borrowed_epoch,
                  arena_mark(p->heap), p->run.snapshot, p->run.delays.mark,
                  p->globals ? p->globals->assignments : 0};
}

void *pl_grow(void *, size_t *, size_t, bool);
void pl_drop(void *);
#define PL_PUSH(v, n, cap, x, temp)                                                                \
    do {                                                                                           \
        if ((n) == (cap))                                                                          \
            (v) = pl_grow((v), &(cap), sizeof(*(v)), temp);                                        \
        (v)[(n)++] = (x);                                                                          \
    } while (0)
#define PUSH(v, n, cap, x) PL_PUSH(v, n, cap, x, false)
#define PUSH_TEMP(v, n, cap, x) PL_PUSH(v, n, cap, x, true)
/* A full local vector spills into the current recovery scope. Only
 * the spill is registered, so unwinding never frees a stack address. */
static inline void *pl_spill(void *items, void *local, size_t *cap, size_t width) {
    if (items != local)
        return pl_grow(items, cap, width, true);
    size_t count = *cap;
    void *next = pl_grow(NULL, cap, width, true);
    return memcpy(next, local, count * width);
}
void pl_reset(Pl *, Mark);
void *pl_lookup(PlMap *, const void *);
void pl_remember(Pl *, PlMap *, const void *, void *);
bool pl_first_visit(Pl *, PlMap *, const void *, const void *);
bool pl_unify(Pl *, Term *, Term *, bool);
bool pl_unify_argument(Pl *, Term *, unsigned, Term *, Term *, bool);
bool pl_unify_operands(Pl *, Term *, Term *, Term *, bool);
static inline bool unify(Pl *p, Term *x, Term *y) {
    PL_OBSERVE(p, PL_SEEN_CELL_UNIFY);
    return pl_unify(p, x, y, false);
}
bool pl_contains(Pl *, Term *, Term *);
bool pl_acyclic(Pl *, Term *);
int pl_compare(Pl *, Term *, Term *);
Goal *pl_compact_tail(Pl *, Goal *, bool);
Term *pl_copy(Pl *, Arena *, Term *, bool);
Term *pl_copy_answer(Pl *, Arena *, Term *, const Mark *);
bool pl_match_head(Pl *, Clause *, Term *, Term ***);
Term *pl_instance(Pl *, Term *, Term **);
Term *pl_list(Pl *, Term *const *, size_t);
bool pl_error(Pl *, const char *, const char *, Term *);
bool pl_permission(Pl *, Name, Name, Term *);
bool pl_permission_term(Pl *, Term *, Name, Term *);
bool pl_type(Pl *, Name, Term *);
bool pl_domain(Pl *, Name, Term *);
bool pl_uninstantiation(Pl *, Term *);
bool pl_instantiation(Pl *);
Term *pl_indicator(Pl *, Name, unsigned);
/* Classify source bytes identically for the scanner and writer, regardless
 * of the embedding application's character locale. A non-ASCII scalar is
 * an extended small letter. The private encoding of U+0000 needs quotes. */
static inline bool pl_small_letter(int c) {
    return (c >= 'a' && c <= 'z') || (c >= 128 && c != 0xc0);
}
static inline bool pl_variable_start(int c) {
    return (c >= 'A' && c <= 'Z') || c == '_';
}
static inline bool pl_word_byte(int c) {
    return pl_small_letter(c) || pl_variable_start(c) || (c >= '0' && c <= '9');
}
static inline bool pl_graphic(int c) {
    return c > 0 && strchr("#$&*+-./:<=>?@^~\\", c);
}

void pl_operators(Pl *);
bool pl_op(Pl *, int, Name, Name);
bool pl_spec(Name);
Term *pl_read(Pl *, Input *, Vars *);
int pl_get(Input *);
int pl_peek(Input *, unsigned);
int pl_input_code(Input *, unsigned, unsigned *);
size_t pl_write(Pl *, FILE *, Term *, bool, bool, bool);
void pl_bindings(Pl *, FILE *);
Op pl_opcode(Pl *, Term *);
Term *pl_goal_term(Pl *, Term *);
void pl_prepare(Pl *);
void pl_begin(Pl *, Term *, bool);
Pred *pl_by_indicator(Pl *, Term *, bool);
static inline Pred *pl_effective_pred(Pred *entry) {
    return entry && entry->imported ? entry->imported : entry;
}
Pred *pl_pred(Pl *, Name, unsigned, bool);
bool pl_add(Pl *, Term *, bool, PlInsertion);
static inline bool pl_assertion(const Pl *p, Name name, unsigned arity) {
    if (*name != 'a' || (arity != 1 && (arity != 2 || !pl_swi(p))))
        return false;
    return !strcmp(name, "asserta") || !strcmp(name, "assertz") ||
           (arity == 1 && pl_swi(p) && !strcmp(name, "assert"));
}
/* The first argument designates a predicate in the caller's module.
 * The reference consumed by erase/1 already identifies its store. */
static inline bool pl_clause_operation(const Pl *p, Name name, unsigned arity) {
    switch (*name) {
    case 'a': return pl_assertion(p, name, arity) || (arity == 1 && !strcmp(name, "abolish"));
    case 'c': return (arity == 2 || (arity == 3 && pl_swi(p))) && !strcmp(name, "clause");
    case 'r': return arity == 1 && (!strcmp(name, "retract") || !strcmp(name, "retractall"));
    default: return false;
    }
}
void pl_begin_reload(Pl *, Name);
void pl_finish_reload(Pl *);
void pl_release_reload(struct PlReload *);
void pl_publish_retirement(Pl *, Clause *);
void pl_flush_retired(Pl *);
void pl_host_retire(Pl *, Clause *);
void pl_end_transaction(Pl *, size_t, bool);
bool pl_enter_scope(Pl *, Term *, Goal *);
bool pl_leave_scope(Pl *, Goal *, bool);
struct PlOutput;
bool pl_begin_output(Pl *, Term *, Goal *, struct PlOutput **);
bool pl_end_output(Pl *, struct PlOutput *, Term *, bool);
bool pl_update_flag(Pl *, Term *);
bool pl_python(Pl *, Term *);
void pl_free_delays(Pl *);
void pl_host_free(Pl *);
void pl_reset_delays(Pl *, WakeMark, size_t);
void pl_wake(Pl *);
Term *pl_attribute_variable(Pl *, Term *);
bool pl_freeze(Pl *, Goal *, Term *);
bool pl_unfreeze(Pl *, Goal *, Term *);
bool pl_constraint(Pl *, Term *);
bool pl_attribute(Pl *, Term *);
bool pl_copy_attributes(Pl *, Term *, Term *, Term *);
bool pl_flag_overflow(Pl *, Term *);
void pl_retire(Pl *, Clause *, uint64_t);
static inline bool pl_reclaim_due(const Pl *p) {
    return p->retired_clauses >= 256 && p->retired_clauses >= p->live_dynamic && !p->journal.depth;
}
void pl_dynamic(Pl *, Pred *);
void pl_abolish(Pl *, Pred *);
void pl_release_older(Pl *, uint64_t);
void pl_collect_clauses(Pl *, uint64_t);
Cursor pl_cursor(Pl *, Pred *, Term *);
Pred *pl_clause_access(Pl *, Name, Name, unsigned, bool);
Pred *pl_writable_predicate(Pl *, Name, Name, unsigned);
Term *pl_owner_indicator(Pl *, const Pred *);
bool pl_inspect_step(Pl *, Goal *);
void pl_trim_retired(Chain *);
/* Both argument presentations open the same ordered occurrence log
 * at the current revision, then refine it with their own key readers. */
static inline Cursor pl_open_rows(Pl *p, Pred *pred) {
    if (pred->dynamic)
        p->borrowed_epoch = p->clauses->epoch;
    if (p->retired_clauses)
        pl_trim_retired(&pred->all);
    return (Cursor){.exact = pred->all.first, .generation = p->generation};
}
bool pl_refine_inputs(Pl *, Pred *, Atom *const *, Cursor *);
static inline bool pl_atom_inputs(Pl *p, Pred *pred, Atom *const *inputs, Cursor *out) {
    p->context = pred->name;
    p->context_arity = pred->arity;
    *out = pl_open_rows(p, pred);
    return pred->all.count > 1 && pred->rigid_columns && pl_refine_inputs(p, pred, inputs, out);
}
static inline bool pl_atom_cursor(Pl *p, Pred *pred, const Atom *goal, Cursor *cursor) {
    return pl_atom_inputs(p, pred, pred->arity ? goal->expr.elems + 1 : NULL, cursor);
}
Atom *pl_ground_view(Arena *, Term *);
Atom *pl_clause_head(Pl *, Clause *, Arena *);
Clause *pl_take(Cursor *);
bool pl_unique_constructor(Clause *);
static inline Goal *pl_goal(Pl *p, Op op, Term *t, Goal *rest, Handler *handler, size_t cut) {
    Goal *g = pl_raw(p->heap, sizeof(*g));
    g->op = op;
    g->conditional = false;
    g->term = t;
    g->next = rest;
    g->handler = handler;
    g->cut = cut;
    return g;
}
void pl_choice(Pl *, Goal *);
Goal *pl_alternative(Pl *, Goal *, Op, size_t);
void pl_add_row(Pl *, Rows *, Term *, Term *, Term *);
bool pl_rows(Pl *, Goal *, Rows);
void pl_retry(Pl *, Goal *, uint64_t, void *);
Term *pl_list_tail(Term *, size_t *, bool);
bool pl_items(Pl *, Term *, bool, Term ***, size_t *);
bool pl_structural(Pl *, Goal *, bool *);
bool pl_environment(Pl *, Goal *, bool *);
PlEnvironmentQuery pl_environment_query(Name, unsigned);
bool pl_environment_rows(Pl *, PlEnvironmentQuery, Term **, Rows *);
int pl_type_test(Name, Tag, bool);
bool pl_type_test_name(Name);
bool pl_builtin(Pl *, Goal *, bool *);
typedef struct {
    Name name;
    unsigned arity;
} PlSignature;
bool pl_known(Name, unsigned);
void pl_builtin_rows(Pl *, Rows *, Term *);
void pl_signature_rows(Pl *, Rows *, Term *, const PlSignature *, size_t);
void pl_swi_rows(Pl *, Rows *, Term *);
bool pl_swi_known(const Pl *, Name, unsigned);
bool pl_load_goal(Pl *, Goal *, Term *);
bool pl_begin_load(Pl *, Term *, Term ***, size_t *, ArenaMark *);
int pl_begin_autoload(Pl *, Name, unsigned, Term ***, size_t *, ArenaMark *);
void pl_end_load(Pl *, ArenaMark);
bool pl_auto_declared(Pl *, Name, Name, unsigned);
bool pl_auto_call(Pl *, Goal *, Name, Name, unsigned);
bool pl_auto_reflection(Pl *, Goal *, Term *);
static inline bool pl_reserved(const Pl *p, Name name, unsigned arity) {
    return pl_known(name, arity) || (pl_swi(p) && pl_swi_known(p, name, arity));
}
bool pl_swi_iso(Name, unsigned);
/* The built-ins that no user file can define. In the ISO profiles every
 * built-in predicate and control construct is a static procedure
 * (ISO/IEC 13211-1 7.5.2), so a clause for one is a permission error
 * (8.9.1.3, 8.9.2.3). SWI-Prolog protects only the predicates it marks
 * as ISO. Another of its built-ins can be defined, and that definition
 * then answers calls from user code. */
static inline bool pl_protected(const Pl *p, Name name, unsigned arity) {
    return pl_swi(p) ? pl_swi_iso(name, arity) : pl_known(name, arity);
}
/* The predicate that MODULE is about to define, or NULL after an error. */
Pred *pl_definition(Pl *, Name module, Name, unsigned);
/* A library module resolves built-ins in the system, never in user. */
void pl_remember_library_module(Pl *, Name);
bool pl_library_module(const Pl *, Name);
/* Call a built-in directly, never a user definition of its name. */
bool pl_builtin_call(Pl *, Goal *, bool *found);
Op pl_name_opcode(const Pl *, Name, unsigned);
bool pl_swi_terms(Pl *, Goal *, bool *);
bool pl_swi_builtin(Pl *, Goal *, bool *);
bool pl_global_builtin(Pl *, Term *, Goal *);
bool pl_global_name(Name, unsigned);
bool pl_global_by_value(Pl *, Term *);
Term *pl_store_value(Pl *, Term *, Term *);
void pl_save_globals(Pl *);
void pl_finish_assignments(Globals *, size_t, bool);
void pl_forget_updates(Globals *);
void pl_filter_updates(Globals *, const Mark *);
bool pl_mutable_query(Pl *, Term *);
/* Each reachable reason that the SWI profile's admission declines: its
 * kind, the operation or predicate, and the rules that reach it. */
#define PL_MUTABLE_PATH 16
typedef void (*PlMutableNote)(void *, const char *kind, Name, unsigned, Pred *const *path,
                              unsigned depth);
bool pl_mutable_reasons(Pl *, Term *, PlMutableNote, void *);
bool pl_load_operation(Name, unsigned);
bool pl_start_cleanup(Pl *, Goal *);
void pl_finish_query(Pl *);
void pl_free_execution(Pl *);
bool pl_work_begin(Pl *, Goal *);
bool pl_work_step(Pl *, Goal *, int64_t *);
void pl_work_end(Pl *);
uint64_t pl_work_epoch(const Pl *, uint64_t);
ArenaMark pl_scratch_floor(const Pl *);
bool pl_nested_query(Pl *, bool (*run)(void *), void *);
struct ResultSet;
typedef bool (*PlHostOperation)(Arena *, Name, Atom *, struct ResultSet *);
bool pl_host_answers(Pl *, Goal *, Arena *, PlHostOperation);
bool pl_qualified_call(Pl *, Goal *, Term *);
bool pl_call_meta_predicate(Pl *, Goal *, Pred *, Name, Term *);
Pred *pl_pred_in(Pl *, Name, Name, unsigned, bool);
Pred *pl_lookup_procedure(Pl *, Name, Name, unsigned);
Term *pl_strip_module(Pl *, Term *, Name *);
Term *pl_module_body(Pl *, Name, Term *);
Term *pl_expand_dcg(Pl *, Term *);
bool pl_phrase(Pl *, Goal *);
bool pl_nonterminal(Pl *, Name, unsigned);
bool pl_expand_phrase(Pl *, Term *, Term *);
bool pl_dispatch(Pl *, Goal *, Cursor, size_t);
bool pl_table_call(Pl *, Goal *, Pred *);
bool pl_table_step(Pl *, Goal *);
bool pl_table_declare(Pl *, Term *, bool);
bool pl_tables_clear(Pl *);
void pl_tables_free(Pl *);
size_t pl_tables_bytes(const struct PlTables *);
void pl_tables_prune(Pl *, size_t);
void pl_table_forget(Pl *, Pred *);
bool pl_inspect(Pl *, Goal *, Term *, Term *, Cursor);
bool pl_arithmetic(Pl *, Term *, Term **);
bool pl_frame_arithmetic(Pl *, Term *, PlFrame *);
bool pl_integer_guard(Term *, Atom *const *);
Stream *pl_select_stream(Pl *, Term *, bool, int);
bool pl_io(Pl *, Goal *, bool *);
bool pl_record(Pl *, Term *, Term *, Stream *, bool);
/* The caller owns the pointer vector. Cells remain in the term graph. */
Term **pl_vars(Pl *, Term *, Term *, size_t *);
bool pl_term_singletons(Pl *, Term *, Term *);
size_t pl_term_size(Pl *, Term *);
bool pl_subsumes(Pl *, Term *, Term *);
bool pl_host_variant(Pl *, Term *, Term *);
bool pl_variant(Pl *, Atom *, Atom *);
int pl_compare_images(Pl *, Atom *, Atom *);
size_t pl_sort(Pl *, Term **, size_t, bool, bool);
bool pl_collection(Pl *, Goal *);
void pl_prune(Pl *, size_t);
void pl_free_collections(Pl *);
int pl_character(Pl *, Term *, bool);
Term *pl_read_number(Pl *, Name);
bool pl_read_term_text(Pl *, Term *, Term *, Term *);
void pl_number_string(Term *, char *);
bool pl_text(Pl *, Goal *, bool *);
Goal *pl_slice_goal(Pl *, Goal *, Term *, Atom *const *, bool);
bool pl_next_slice(Pl *, Goal *);
bool pl_host_text(Pl *, Goal *, bool *);
Name pl_as_text(Pl *, Term *);
Atom *pl_input_string(Pl *, Term *);
Name pl_atomic_text(Pl *, Term *);
Name pl_library_name(Pl *, Term *, unsigned);
bool pl_path_builtin(Pl *, Goal *, bool *);
Name pl_absolute_path(Pl *, Name, Name);
bool pl_path_name(Name, unsigned);
int pl_swi_libraries(Pl *, const char *);
bool pl_heap_op(Name, unsigned *);
unsigned pl_host_arity(Name, unsigned);
enum {
    PL_HEAPS = 1,
    PL_FILESEX = 2,
    PL_PROCESS = 4,
    PL_RANDOM = 8,
    PL_READUTIL = 16,
    PL_PCRE = 32
};
bool pl_host_builtin(Pl *, Term *, unsigned, bool *);
/* CPU seconds used by the calling thread. */
double pl_thread_cputime(void);
Term *pl_string_text(Pl *, Name);
Name pl_string_spelling(Pl *, Term *);
bool pl_utf8(char *, uint32_t);
int pl_code(const char **);
Term *pl_chars(Pl *, const char *, bool);
#endif
