#ifndef CETTA_PROLOG_INTERNAL_H
#define CETTA_PROLOG_INTERNAL_H

#include "prolog.h"
#include "atom.h"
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
typedef struct PlRow Row;
typedef struct {
    Row *first, *last;
} Rows;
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
typedef const char *Name;

typedef enum { VARIABLE, INTEGER, REAL, FUNCTOR, FORWARDED, PL_TEXT_STRING } Tag;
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
    unsigned buffered, line, column;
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
    TRY_CLAUSE,
    MATCH_ATOMS,
    ENTER_ATOMS,
    RESTORE_ATOMS,
    RETRY_BUILTIN,
    NEXT_ROW,
    FINISH_BAG,
    SAVE_SOLUTION,
    TRY_BAG,
    SUCCEED,
    FAIL
} Op;
static inline bool pl_binary_term_op(Op op) {
    return op >= UNIFY && op <= COPY_TERM;
}
typedef struct Code {
    Op op;
    Term *term;
    struct Code *left, *right;
} Code;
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
struct PlClause {
    Atom *syntax;
    Term *head;
    Code *code;
    Pred *owner;
    uint64_t born, died;
    int64_t order;
    uint32_t slots, head_slots;
    bool datalog, distinct_variables, computed_locals;
};
struct PlPredicate {
    Pred *next;
    Name name;
    unsigned arity;
    bool dynamic, defined, multifile, sourced, reserved;
    Chain all;
    uint64_t revision;
    size_t rules;
    Bucket **index;
    size_t index_size, keys;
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
    size_t trail;
    uint64_t serial, epoch;
    ArenaMark heap;
} Mark;
struct PlHandler {
    Mark mark;
    size_t depth;
    Term *pattern, *recovery;
    Goal *rest;
    Handler *outer;
};
/* Shared activation variables and the temporary slot vector used by a
 * cell instruction. The frame chain follows allocation order, so a
 * materialized branch observes the caller's original variable order. */
typedef struct PlFrame {
    struct PlFrame *parent;
    Term **cells;
    uint32_t count, pending;
    Atom *slots[];
} PlFrame;
struct PlInvocation;
struct PlGoal {
    Op op;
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
        Goal *target;
        Cursor cursor;
        Row *row;
        struct {
            uint64_t pos;
            void *data;
        } retry;
        Collector *collector;
    };
};
typedef struct {
    Mark mark;
    Goal *resume;
} Choice;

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
    Handler *memory_handler;
    Collector *collecting;
    Vars vars;
    Term *projection;
    struct PlScan *scan;
    uint64_t steps;
    bool yielded, finished, failed;
} PlControl;

struct PlSession {
    CettaTermDomain *domain;
    CettaNativeMemory *recovery;
    struct BindingsFrameSchema *reader_schema;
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
    Pred *preds[PL_PRED_BUCKETS];
    Operator *ops;
    CettaTermConstructors lists;
    Name double_quotes, unknown, debug, list_cons;
    struct PlEscapedName *escaped;
    bool conversion, strict;
    Conversion *conversions;
    Stream *streams, *free_streams, *in, *out, *user_in, *user_out;
    unsigned stream_id;
    FILE *err, *opening;
    int exit_code;
    bool halt, active;
    Term *error, *memory_error;
    ClauseStore *building;
    CettaU64Index reader_names;
    Mark load_mark;
    size_t collect_after;
    Name context;
    unsigned context_arity;
    Collector *collections;
    int64_t budget;
    struct PlSource *files;
    PlControl run;
    struct PlSuspension *suspended;
    bool (*extension)(Pl *, Goal *, bool *);
    void *host;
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
    if ((!pool->head || n > pool->head->capacity - pool->head->used) && !arena_try_reserve(pool, n))
        pl_exhausted();
    return arena_alloc(pool, n);
}
static inline void *pl_alloc(Arena *pool, size_t n) {
    return memset(pl_raw(pool, n), 0, n);
}
SymbolId pl_spelling_id(SymbolTable *, Arena *, Name);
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
bool pl_open_parsed(Pl *, Term *);
void pl_scan_readout(Pl *);
void pl_publish_variables(Pl *, Atom *);
void pl_close_scan(Pl *);
void pl_recall(Pl *);
size_t pl_scan_bytes(const struct PlScan *);
size_t pl_collected_bytes(const Collector *);
void pl_free_index(Pl *);
bool pl_scan_enter(Pl *);
bool pl_scan_step(Pl *, Goal *);
PlFrame **pl_frame_order(Pl *, PlFrame *, size_t *);
void pl_import_frames(Pl *, const Atom *, const Atom *, PlFrame *);
Atom *pl_frame_atom(Pl *, Arena *, Term *, PlFrame *);
Atom *pl_reader_atom(Pl *, Arena *, Term *, PlFrame *);
Goal *pl_scan_prepare(Pl *, Goal *);
Goal *pl_scan_save(Pl *, Goal *);
Goal *pl_scan_restore(Pl *, Goal *);
Goal *pl_syntax_goal(Pl *, Atom *, Goal *, size_t);
Goal *pl_shared_code(Pl *, Code *, PlFrame *, Goal *, size_t);
Goal *pl_cell_goals(Pl *, Goal *);
const Atom *pl_scan_resolve(Pl *, const Atom *);
Atom *pl_scan_image(Pl *, VarId);
Atom *pl_scan_answer(Pl *, Arena *);
Atom *pl_transport_graph(Pl *, Atom *, Arena *);
bool pl_import_goal(Pl *, const Atom *, const Atom *);
typedef enum {
    PL_RELATION_OK,
    PL_RELATION_FAIL,
    PL_RELATION_TYPE,
    PL_RELATION_MEMORY
} PlRelationResult;
typedef PlRelationResult (*PlRelation)(Arena *, Atom **, unsigned);
PlRelationResult pl_petta_relation(Pl *, Arena *, Term *, PlRelation);
struct PlClauseRef;
bool pl_petta_assert(Pl *, Atom *, bool, struct PlClauseRef *);
typedef struct {
    Atom **names;
    size_t count;
} PlArguments;
bool pl_petta_open(Pl *, Arena *, Atom *, bool, PlArguments *);
Atom **pl_petta_images(Pl *, Arena *, const PlArguments *);
static inline Name intern(Pl *p, const char *s) {
    if (strchr(s, 0xc0))
        return pl_escaped_name(p, s);
    SymbolId id = symbol_try_intern_bytes(p->symbols, (const uint8_t *)s, strlen(s));
    if (!id)
        pl_exhausted();
    return symbol_bytes(p->symbols, id);
}

#include "cells.h"

static inline Mark mark(Pl *p) {
    return (Mark){p->run.trailed, p->serial, p->borrowed_epoch, arena_mark(p->heap)};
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
bool pl_unify(Pl *, Term *, Term *, bool);
static inline bool unify(Pl *p, Term *x, Term *y) {
    return pl_unify(p, x, y, false);
}
bool pl_contains(Pl *, Term *, Term *);
bool pl_acyclic(Pl *, Term *);
int pl_compare(Pl *, Term *, Term *);
Goal *pl_compact_tail(Pl *, Goal *);
Term *pl_copy(Pl *, Arena *, Term *, bool);
bool pl_match_head(Pl *, Clause *, Term *, Term ***);
Term *pl_instance(Pl *, Term *, Term **);
Term *pl_list(Pl *, Term *const *, size_t);
bool pl_error(Pl *, const char *, const char *, Term *);
bool pl_permission(Pl *, Name, Name, Term *);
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
Op pl_opcode(Term *);
Term *pl_goal_term(Pl *, Term *);
void pl_prepare(Pl *);
void pl_begin(Pl *, Term *);
Pred *pl_by_indicator(Pl *, Term *, bool);
Pred *pl_pred(Pl *, Name, unsigned, bool);
bool pl_add(Pl *, Term *, bool, bool);
void pl_retire(Pl *, Clause *, uint64_t);
static inline bool pl_reclaim_due(const Pl *p) {
    return p->retired_clauses >= 256 && p->retired_clauses >= p->live_dynamic;
}
void pl_dynamic(Pl *, Pred *);
void pl_abolish(Pl *, Pred *);
void pl_release_older(Pl *, uint64_t);
void pl_collect_clauses(Pl *, uint64_t);
Cursor pl_cursor(Pl *, Pred *, Term *);
bool pl_atom_inputs(Pl *, Pred *, Atom *const *, Cursor *);
static inline bool pl_atom_cursor(Pl *p, Pred *pred, const Atom *goal, Cursor *cursor) {
    return pl_atom_inputs(p, pred, pred->arity ? goal->expr.elems + 1 : NULL, cursor);
}
Atom *pl_ground_view(Arena *, Term *);
Atom *pl_clause_head(Pl *, Clause *, Arena *);
Clause *pl_take(Cursor *);
Goal *pl_goal(Pl *, Op, Term *, Goal *, Handler *, size_t);
void pl_choice(Pl *, Goal *);
Goal *pl_alternative(Pl *, Goal *, Op, size_t);
void pl_add_row(Pl *, Rows *, Term *, Term *, Term *);
bool pl_rows(Pl *, Goal *, Rows);
void pl_retry(Pl *, Goal *, uint64_t, void *);
Term *pl_list_tail(Term *, size_t *);
bool pl_items(Pl *, Term *, bool, Term ***, size_t *);
bool pl_structural(Pl *, Goal *, bool *);
bool pl_environment(Pl *, Goal *, bool *);
int pl_type_test(Name, Tag, bool);
bool pl_builtin(Pl *, Goal *, bool *);
bool pl_known(Name, unsigned);
bool pl_arithmetic(Pl *, Term *, Term **);
bool pl_frame_arithmetic(Pl *, Term *, PlFrame *);
bool pl_io(Pl *, Goal *, bool *);
/* The caller owns the pointer vector. Cells remain in the term graph. */
Term **pl_vars(Pl *, Term *, Term *, size_t *);
bool pl_subsumes(Pl *, Term *, Term *);
bool pl_host_variant(Pl *, Term *, Term *);
size_t pl_sort(Pl *, Term **, size_t, bool, bool);
bool pl_collection(Pl *, Goal *);
void pl_prune(Pl *, size_t);
void pl_free_collections(Pl *);
int pl_character(Pl *, Term *, bool);
Term *pl_read_number(Pl *, Name);
void pl_number_string(Term *, char *);
bool pl_text(Pl *, Goal *, bool *);
bool pl_host_text(Pl *, Goal *, bool *);
Name pl_as_text(Pl *, Term *);
unsigned pl_host_arity(Name, unsigned);
enum { PL_HEAPS = 1, PL_FILESEX = 2, PL_PROCESS = 4, PL_RANDOM = 8 };
bool pl_host_builtin(Pl *, Term *, unsigned, bool *);
Term *pl_string_text(Pl *, Name);
Name pl_string_spelling(Pl *, Term *);
bool pl_utf8(char *, uint32_t);
int pl_code(const char **);
Term *pl_chars(Pl *, const char *, bool);
#endif
