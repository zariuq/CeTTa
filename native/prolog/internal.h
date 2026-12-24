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

typedef enum {
    VARIABLE,
    INTEGER,
    REAL,
    FUNCTOR,
    PL_NIL,
    PL_TEXT_STRING,
    PL_BIGINT,
    PL_FRACTION,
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

typedef enum { PL_UTF_8, PL_LATIN_1, PL_ASCII, PL_UTF_16BE, PL_UTF_16LE, PL_WIDE } PlEncoding;
typedef struct {
    const char *text;
    FILE *file;
    Name origin;
    int look[5 * 4]; /* four UTF-8 characters of lexical lookahead, and one being decoded */
    unsigned buffered, line, column, term_line;
    unsigned error_line, error_column;
    uint64_t consumed, characters;
    char *pushed; /* text to read before the rest of the file */
    size_t n_pushed, taken;
    uint8_t encoding; /* a PlEncoding, or 0 for UTF-8 */
    uint8_t escape;   /* as in a PlPosition */
    bool dos;         /* ignore the carriage returns */
    bool term_text;   /* the text of a single term, which needs no full stop */
    bool functional;  /* a term was read that takes a value from a dict */
} Input;
/* The flags of the syntax. Each module that is loaded has its own, and
 * what a running program reads follows those of user. */
typedef struct {
    Name double_quotes, back_quotes;
    bool no_escapes;        /* a backslash in quotes is a character */
    bool var_prefix;        /* only an underscore starts a variable */
    bool natural_rationals; /* 1/3 is a fraction */
} PlSyntax;
/* Where the next character of an output goes. Lines count from 0. */
typedef struct {
    uint64_t line, column, characters;
    uint8_t escape; /* the part of an escape sequence that has come before */
} PlPosition;
/* How numbers are written for people. GROUPING has a byte for the size of
 * each group of digits, from the right. The last size holds for the rest of
 * the digits as well, unless PL_UNGROUPED follows it. */
typedef struct PlLocale {
    struct PlLocale *next;
    Name alias, point, separator, grouping;
} PlLocale;
enum { PL_UNGROUPED = 127 };
struct PlStream {
    Stream *next;
    Input input;
    FILE *file;
    Name path, mode, eof_action, encoding;
    unsigned id;
    uint64_t written;
    PlPosition at;
    bool binary, reposition, standard, past, bom;
    bool unwritten; /* a character that the encoding lacks was left out */
    Name buffer;    /* full, line or false, where a program has said so */
    Name tty;       /* true or false, where a program has said so */
    unsigned buffer_size;
    int last;       /* the last character of the output */
    PlLocale locale; /* without a decimal point, the session's one counts */
};
/* The newest name of a stream comes last. */
typedef struct {
    Name name;
    Stream *stream;
} PlAlias;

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
    /* What has to succeed exactly once: $/1 or a call of a predicate that
     * det/1 declares, and what follows $/0 up to the end of its body. */
    DETERMINE,
    DETERMINE_REST,
    REST_END,
    DETERMINED,
    UNDETERMINED,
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
    PL_SUPPLY_NONE, PL_SUPPLY_PROCEDURE, PL_SUPPLY_QUALIFIED, PL_SUPPLY_COMMAND, PL_SUPPLY_TEST,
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
        /* Commands still require predicate lookup. A protected term
         * operation can supply a private slot directly. */
        struct {
            uint16_t kind;
            union { uint16_t first, accepted; };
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
/* A call whose procedure is declared. A qualified one names the module too. */
static inline bool pl_names_procedure(const Code *code) {
    return code->supply.kind == PL_SUPPLY_PROCEDURE || code->supply.kind == PL_SUPPLY_QUALIFIED;
}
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
/* What a program says of a predicate that does not change how it runs. */
enum {
    PL_PUBLIC = 1,
    PL_VOLATILE = 2,
    PL_THREAD_LOCAL = 4,
    PL_DET = 8,
    PL_TRANSPARENT = 16,
    PL_NOPROFILE = 32
};
struct PlPredicate {
    Pred *next, *imported;
    Name name, module;
    unsigned arity;
    /* A protected predicate is a built-in that no user file can define.
     * A weak import, made by use_module/1, gives way to a local definition. */
    bool dynamic, defined, multifile, sourced, protected, exported, weak, tabled;
    bool enclosed; /* a call goes through its table or a check of its answers */
    bool nonterminal; /* defined by the rules of a grammar */
    bool discontiguous;
    unsigned char marks;
    /* Largest number of edges in a complete shape posting. */
    uint32_t deep_bound;
    struct PlTableJoin *join;
    Chain all;
    uint64_t revision;
    /* A column of just variables cannot narrow a selection. Bits
     * may collide or outlive a posting, costing only another probe. */
    uint64_t rigid_columns, deep_columns;
    uint64_t meta_arguments;
    Name uses; /* of every argument one character, as meta_predicate/1 has it */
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
    bool read;
} ClauseStore;
typedef struct {
    uint32_t events, count;
} WakeMark;
/* What one of the atoms below belongs to. FIRST is the slot in which it was
 * suspended, at EVENT. With VARS it waits for them for good, in every state
 * that the query can return to: a rollback that removes it suspends it again,
 * as the last event of the mark, where a later rollback to that mark leaves
 * it alone. */
typedef struct {
    size_t first;
    uint32_t event, count;
    VarId *vars;
} PlWait;
typedef struct {
    struct CettaDelayService *service;
    PlWait *waits;
    bool lasts;
    Atom **atoms;
    size_t capacity;
    /* What waited before this many is looked at by call_residue_vars/2. */
    size_t observed;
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
    /* The bindings to return to. The catcher and the recovery goal of SCOPE
     * are rooted before that checkpoint, just like rest. */
    Goal *checkpoint, *scope;
    Atom *original;
    Goal *rest;
    Handler *outer;
    Termination finalizer;
};
/* The variables of an activation. The chain follows allocation order, which
 * is the standard order of the variables. */
typedef struct PlFrame {
    struct PlFrame *parent;
    /* Survivors of a collection come from many frames. If one of them
     * has a printed name, each keeps its own. */
    uint64_t *labels;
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
#define PL_OWN_LABELS UINT64_MAX
struct PlInvocation;
struct PlGoal {
    Op op;
    /* A cut in a condition prunes only that condition. */
    bool conditional;
    /* The goals that this one holds in its control constructs were looked at
     * with the body or the call around it. One that is a variable is called. */
    bool fixed;
    /* The image of the call that a built-in reads. Or a MATCH_ATOMS goal is
     * the first call of a clause, and gives this compiled call its outputs. */
    Term *term;
    Goal *next;
    Handler *handler;
    size_t cut;
    union {
        struct {
            Code *code; /* reads its variables in FRAME */
            Atom *syntax;
            PlFrame *frame;
        } compiled;
        struct PlInvocation *invocation;
        struct PlAgePoint *ages;
        struct PlBuild *build;
        Goal *target;
        /* An exception between two cleanups. Without a BALL it is the error
         * for want of memory. A NOTICE is what the cleanups are told
         * instead. */
        struct {
            Atom *ball, *notice;
            bool explicit_ball, selected;
        } propagation;
        struct {
            Goal *outer;
            size_t returned;
            union {
                struct PlScope *scope;
                Atom *call;
            };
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
        /* What has to succeed exactly once, CALL or one of PREDICATE, and the
         * declaration. Without either it is the rest of a call/1. */
        struct {
            Pred *predicate;
            Atom *call;
            Name declared;
        } once;
        /* A built-in that has further answers. DATA is the call, which the
         * next answer reads again. */
        struct {
            uint64_t pos;
            void *data;
        } retry;
        struct {
            Collector *collector;
            Atom *capture;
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
    /* How often in a row its start after an exception was refused memory. */
    unsigned refused;
    size_t finishing;
    bool closing, halting;
    Collector *collecting;
    struct PlProducer *producer;
    size_t work_depth;
    Vars vars;
    Delays delays;
    struct PlScan *scan;
    /* The session as the first goal of the scan found it. Below lie only the
     * cells that receive an answer. */
    Mark floor;
    uint64_t steps;
    bool yielded, finished, failed;
    /* The entry asked for its first answer only. The machine commits
     * when the goal first succeeds, before reporting the answer. */
    bool first;
    /* The activation's variables carry reader names. Only then does an
     * answer publish their values to the reader's cells for display. */
    bool named;
    /* A term that no retry takes back can refer to clauses of this epoch. */
    uint64_t linked;
} PlControl;

/* What a global variable holds. A symbol, the empty list, a small integer or a
 * float is kept here. Any other term lives in the shared store: as the running
 * query has it, with its variables and the places of its arguments, or copied
 * to where no retry reaches it. */
typedef struct {
    enum {
        PL_UNSET,
        PL_HELD_LIVE,
        PL_HELD_SYMBOL,
        PL_HELD_NIL,
        PL_HELD_INTEGER,
        PL_HELD_REAL
    } kind;
    union {
        struct {
            Atom *term, *moved;
        };
        SymbolId symbol;
        int64_t integer;
        double real;
    };
} PlValue;
/* Names belong to a session. */
typedef struct PlGlobal {
    struct PlGlobal *next;
    Name name;
    PlValue value;
    size_t assignment;
} Global;
typedef struct {
    Global *entry;
    PlValue previous;
    size_t older;
} PlAssignment;
typedef struct {
    Global *names;
    PlAssignment *history;
    size_t assignments, room;
    /* Between two queries the terms lie in the store that the next query goes
     * on with, together with what waits for their variables. They can refer to
     * clauses of EPOCH. WRITTEN since then: some name got or lost a term. After
     * its latest collection between two queries the store HELD so many bytes. */
    struct PlScan *scan;
    Delays delays;
    uint64_t epoch;
    size_t held;
    bool written;
} Globals;

/* The constructors whose arguments a program assigns, from the text of its
 * clauses and queries. ALL stands for a target that the text does not show.
 * A program that links a term to a global variable only needs the ages of its
 * variables: one without a NAME stands for that. LINKS: it can store a term
 * for good without a copy, also nb_setarg/3, whose new value can have the old
 * one as a part. ADDITIONS counts how often a goal that ran has brought some. */
typedef struct {
    struct PlConstructor {
        Name name;
        int64_t arity; /* or -1 for every arity */
    } *items;
    size_t count, room;
    unsigned additions;
    bool all, links;
} PlAssigned;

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
    size_t live_dynamic, retired_clauses, retired_bytes;
    uint64_t serial, generation, borrowed_epoch;
    int64_t next_snapshot;
    Pred *preds[PL_PRED_BUCKETS];
    Operator *ops;
    CettaTermConstructors lists;
    Name unknown, list_cons, list_nil;
    Name type_check; /* of bytes on text streams and characters on binary ones */
    struct PlEscapedName *escaped;
    CettaProfileId profile;
    bool conversion, strict;
    Conversion *conversions;
    Stream *streams, *free_streams, *in, *out, *user_in, *user_out;
    PlAlias *aliases;
    Name prompt, next_prompt; /* shown before a line is read from a terminal */
    size_t n_aliases, alias_cap;
    unsigned stream_id;
    struct PlProcess *processes;
    /* The output operation just called has to run goals, which a library
     * predicate does. This is 1 more than the column where it stopped. */
    uint64_t handed_on;
    FILE *err, *opening;
    int exit_code;
    bool halt, active;
    Term *error, *memory_error;
    ClauseStore *building;
    CettaU64Index reader_names;
    CettaU64Index kinds;     /* how a call of a built-in name runs */
    CettaU64Index functions; /* what a name means in arithmetic */
    /* The symbol of each name converted so far, by its address. */
    struct PlNameSymbol *name_symbols;
    Term *empty_list;
    size_t name_count, name_capacity;
    /* current_atom/1 shows each name that is new since the last sweep, and of
     * the others those that had a holder when a collection last looked. */
    struct {
        SymbolId since;
        SymbolId swept; /* the next one gives up what nobody holds, up to here */
        uint64_t *held; /* a bit for each name before SINCE */
        bool wanted;
    } names;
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
    bool optimise, autoload_enabled, catalog_read;
    /* A published session may acquire new executable clauses between
     * any two transitions, including while its continuation is held. */
    bool exclusive_writer;
    Name source_origin, source_unit;
    unsigned source_line;
    struct PlAutoload *autoload, *catalog;
    struct PlModule *modules;
    bool user_inherits, limits_programs;
    Name typein, source_module; /* of the queries, and of what no text says */
    struct Init *waiting, *last_waiting; /* for the end of the next text */
    /* What is being loaded, the count of goals that asked for loads, the
     * worst that happened (as cetta_prolog_load returns it), and the
     * predicates of user and of system that rewrite what is read. */
    struct PlLoad *loading;
    uint64_t load_requests;
    int load_status;
    bool load_ended; /* by a ball that is no error */
    bool drives_loads; /* the clauses that run the goals of a load are there */
    Pred *hooks[8];
    unsigned libraries;
    Globals *globals;
    PlAssigned assigned;
    bool read_text; /* the running built-in has read a term */
    struct PlFlag *flags;
    struct CettaPettaRuntimeState *random_state;
    struct PlTemporary *temporary;
    unsigned temporaries;
    /* Flags of arithmetic: which special floats are answers (but whether an
     * underflow is an error), a rounding direction, whether / on integers
     * gives a fraction, and whether 1/3 is written for one. */
    unsigned char special_floats, rounding;
    bool prefer_rationals, iso, debug;
    bool redefines; /* a built-in that is otherwise protected */
    bool short_escapes; /* write control characters as \x1\, not \u0001 */
    PlSyntax syntax;
    struct PlFlag *flags_of_program;
    /* What statistics/2 reports: the session's start, its collection time,
     * and the readings each "since last" value is measured from. */
    struct {
        double started, collecting, last_wall;
        int64_t last_runtime, last_real;
        /* Messages that were printed, and the steps of the queries before. */
        uint64_t errors, warnings, steps, last_steps;
    } statistics;
    struct PlHostLocale *host_locale; /* the C library's, made when first used */
    PlLocale locale, *locales; /* for new streams, and those with a name */
    struct CettaForeignRuntime *python;
    PlJournal journal;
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
Term *pl_shared_symbol(Pl *, Name);
bool pl_current_atom(Pl *, Goal *);
bool pl_arithmetic_functions(Pl *, Goal *, Term *);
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
bool pl_reads_directly(Pl *, const Atom *, const Atom *);
bool pl_open_scan(Pl *, const Atom *, const Atom *);
void pl_open_parsed(Pl *, Term *, Term *, bool, bool);
void pl_scan_readout(Pl *);
void pl_publish_variables(Pl *, Atom *);
void pl_close_scan(Pl *);
size_t pl_terms_held(const Pl *);
void pl_renew_clauses(Pl *);
/* garbage_collect/0. The next goal that is entered collects. */
bool pl_ask_collection(Pl *);
void pl_rewind_scan(Pl *);
void pl_recall(Pl *);
size_t pl_scan_bytes(const struct PlScan *);
size_t pl_collected_bytes(const Collector *);
void pl_free_index(Pl *);
bool pl_term_operation(Name, unsigned, Op);
bool pl_scan_enter(Pl *);
bool pl_scan_step(Pl *, Goal *);
/* Called only for an available transition. A negative budget is unlimited. */
static inline void pl_charge_step(Pl *p, int64_t *budget) {
    ++p->run.steps;
    if (*budget > 0)
        --*budget;
}
bool pl_build_step(Pl *, Goal *, int64_t *);
/* Whatever follows a goal that never returns is never run. */
bool pl_never_returns(Pl *, const Goal *);
Atom *pl_capture_term(Pl *, Term *, Arena *);
/* The cells that stand for a CALL, and for each of its variables. */
typedef struct {
    Atom *call;
    Term *goal;
    struct PlInput *inputs;
    size_t count;
} PlImage;
PlImage pl_image(Pl *, Atom *call);
/* The same for a built-in that makes TEXT of its arguments. A variable has the
 * same name in every text. */
PlImage pl_printed_image(Pl *, Atom *call);
bool pl_return_image(Pl *, const PlImage *);
Atom *pl_image_term(Pl *, const PlImage *, Term *);
bool pl_match_terms(Pl *, Atom *const *, Term *const *, size_t, PlMap *);
Atom *pl_frame_atom(Pl *, Arena *, Term *, PlFrame *);
Atom *pl_reader_atom(Pl *, Arena *, Term *, PlFrame *);
Goal *pl_scan_prepare(Pl *, Goal *, Goal *);
Goal *pl_scan_save(Pl *, Goal *);
Goal *pl_scan_restore(Pl *, Goal *);
Goal *pl_syntax_goal(Pl *, Atom *, Goal *, size_t);
Goal *pl_shared_code(Pl *, Code *, PlFrame *, Goal *, size_t);
Goal *pl_call_term(Pl *, Term *, Goal *, Handler *);
Atom *pl_scan_resolve(Pl *, const Atom *);
Atom *pl_scan_image(Pl *, VarId);
Atom *pl_scan_answer(Pl *, Arena *);
Atom *pl_transport_graph(Pl *, Atom *, Arena *);
typedef enum {
    PL_RELATION_OK,
    PL_RELATION_FAIL,
    PL_RELATION_TYPE,
    PL_RELATION_MEMORY
} PlRelationResult;
typedef PlRelationResult (*PlRelation)(Arena *, Atom **, unsigned);
PlRelationResult pl_petta_relation(Pl *, Arena *, Term *, PlRelation);
struct PlClauseRef;
Name pl_reference_text(const Atom *, char[40]);
bool pl_is_reference(const Atom *);
Term *pl_reference(Pl *, const Clause *);
Atom *pl_reference_atom(Pl *, Arena *, const Clause *);
void pl_reference_published(Pl *, Atom *);
bool pl_clause_property(Pl *, Goal *, Term *, Term *);
Clause *pl_dereference(Pl *, Term *);
Clause *pl_referenced(Pl *, const Atom *reference);
bool pl_petta_assert(Pl *, Atom *, bool, struct PlClauseRef *);
typedef struct {
    Atom **names;
    size_t count;
    Atom *carried;
} PlArguments;
bool pl_petta_open(Pl *, Arena *, Atom *, bool, PlArguments *);
Atom **pl_petta_images(Pl *, Arena *, const PlArguments *, Atom **);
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
void **pl_entry(Pl *, PlMap *, const void *, const void *);
void pl_remember(Pl *, PlMap *, const void *, void *);
bool pl_first_visit(Pl *, PlMap *, const void *, const void *);
bool pl_unify(Pl *, Term *, Term *, bool);
static inline bool unify(Pl *p, Term *x, Term *y) {
    return pl_unify(p, x, y, false);
}
bool pl_contains(Pl *, Term *, Term *);
bool pl_acyclic(Pl *, Term *);
int pl_compare(Pl *, Term *, Term *);
Term *pl_copy(Pl *, Arena *, Term *, bool);
void pl_visit_slots(Pl *, Term *, void (*)(void *, uint32_t), void *);
Term *pl_list(Pl *, Term *const *, size_t);
bool pl_fault(Pl *, Term *);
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
/* What a character can be part of. ISO leaves characters beyond ASCII to the
 * system, and there all of them are letters. SWI follows Unicode, where a
 * symbol or a punctuation mark is an atom by itself. */
typedef enum {
    CHAR_OTHER,
    CHAR_LETTER,
    CHAR_CAPITAL,
    CHAR_EXTENDER,
    CHAR_GRAPHIC,
    CHAR_SOLO,
    CHAR_CONNECTOR, /* continues a name, but is one by itself */
    CHAR_BRACKET,   /* or a quotation mark, on either side */
    CHAR_LAYOUT
} CharClass;
CharClass pl_unicode_class(int);
bool pl_has_property(int, const char *);
/* The functor of a dict. Its arguments are the tag and, in the standard order
 * of the keys, every value followed by its key. Keys are atoms and small
 * integers. */
#define PL_DICT "C'dict'"
bool pl_dict_key(Term *);
/* The character beyond ASCII that ends what this one opens, which is a quoted
 * text if QUOTES, or -1. */
int pl_closing(int, bool *quotes);
uint32_t pl_change_case(uint32_t, bool upper);
static inline CharClass pl_char_class(Pl *p, int c) {
    if (c >= 128)
        return pl_swi(p) ? pl_unicode_class(c) : CHAR_LETTER;
    return pl_small_letter(c)       ? CHAR_LETTER
           : pl_variable_start(c)   ? CHAR_CAPITAL
           : c >= '0' && c <= '9'   ? CHAR_EXTENDER
           : pl_graphic(c)          ? CHAR_GRAPHIC
                                    : CHAR_OTHER;
}
static inline bool pl_word_class(CharClass c) {
    return c == CHAR_LETTER || c == CHAR_CAPITAL || c == CHAR_EXTENDER || c == CHAR_CONNECTOR;
}

void pl_operators(Pl *);
bool pl_op(Pl *, int, Name, Name);
bool pl_spec(Name);
/* What read_term/2 asks for beyond a term and its variables. */
typedef struct {
    PlSyntax syntax;
    bool places, comments;
    Term *place, *found; /* where each part of the term stands, and the comments */
    uint64_t at[4];      /* characters, line, column and bytes before the term */
} PlReading;
/* The syntax that a module starts with. */
PlSyntax pl_plain_syntax(Pl *);
Term *pl_read(Pl *, Input *, Vars *);
Term *pl_read_with(Pl *, Input *, Vars *, PlReading *);
Term *pl_position(Pl *, const uint64_t[4]);
int pl_get(Input *);
int pl_peek(Input *, unsigned);
int pl_input_code(Input *, unsigned, unsigned *);
int pl_get_code(Input *);
/* Text under construction, freed with pl_drop. */
typedef struct {
    char *bytes;
    size_t len, cap;
} PlText;
void pl_put(PlText *, const char *, size_t);
void pl_put_text(PlText *, const char *, size_t);
/* How to write a term. SWI's profile offers all of it, ISO the first four
 * and the names. */
typedef struct {
    bool quoted, numbervars, ignore_ops, plain_braces;
    bool dotlists, no_lists; /* lists as terms with the functor . or their own */
    bool spaced;             /* a space after each comma */
    bool literal, unicode;   /* no escapes in quoted text, or \uXXXX for control characters */
    bool ascii;              /* quote names with other characters */
    bool letters;            /* name the variables of the term */
    bool no_cycles;
    bool portray, portrayed; /* ask portray/1 first, or it has been asked */
    bool full_stop, new_line;
    bool partial; /* a part of the text that the stream ends in */
    int priority;
    int64_t depth; /* the deepest level to write, 0 for all */
    size_t longest; /* shorten names and strings, to one character less than this */
    Term *truncated; /* is unified with whether anything has been left out */
    Name float_format;
    const Vars *names;
} PlStyle;
extern const PlStyle pl_canonical_style;
/* The style with what the flags say about escapes. */
PlStyle pl_flagged(Pl *, PlStyle);
/* Long text goes to the stream piece by piece, the rest stays in the text. */
bool pl_write(Pl *, PlText *, Stream *, Term *, const PlStyle *);
void pl_send(Stream *, PlText *);
void pl_name_stream(Pl *, Stream *, Name);
/* Can the stream's encoding represent the character? */
bool pl_writable(const Stream *, uint32_t);
void pl_decode(Input *);
void pl_free_input(Input *);
bool pl_contains_code(Name, int);
void pl_advance(PlPosition *, const char *, size_t);
uint64_t pl_next_column(uint64_t column, uint8_t *escape, uint32_t c);
bool pl_portrays(Pl *);
bool pl_variable_name(Pl *, Name);
bool pl_plain_name(Pl *, Name);
/* Is the name one of these words? */
bool pl_one_of(const char *, Name);
/* Report the error of the session, in the text that is read. */
void pl_diagnostic(Pl *, Input *);
bool pl_format(Pl *, PlText *, PlPosition, const PlLocale *, Term *, Term *, uint64_t *);
bool pl_write_with(Pl *, PlText *, Term *, Term *, bool *);
const PlLocale *pl_locale(Pl *);
bool pl_read_locale(Pl *, Term *, PlLocale *);
Term *pl_locale_term(Pl *, const PlLocale *);
bool pl_locale_service(Pl *, Term *, bool *);
bool pl_time_service(Pl *, Term *, bool *);
void pl_free_host_locale(Pl *);
bool pl_hand_over(Pl *, Term *, PlText *, bool);
bool pl_format_number(Pl *, PlText *, Name, Term *);
void pl_float_string(double, int, char *);
void pl_radix_text(Pl *, PlText *, Term *, unsigned, bool);
void pl_bindings(Pl *, FILE *);
Op pl_opcode(Pl *, Term *);
/* What is visited inside a goal: those of its arguments whose bits are in
 * GOALS, each as a control expression in MODULE. */
typedef struct {
    Term *module; /* NULL if no qualifier stands before it */
    unsigned goals;
} PlInside;
typedef Term *PlGoalMap(Pl *, Term *, PlInside *, void *);
Term *pl_map_goals(Pl *, Term *, PlGoalMap *, void *);
Term *pl_goal_term(Pl *, Term *);
void pl_prepare(Pl *);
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
           (pl_swi(p) && !strcmp(name, "assert"));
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
bool pl_check_scope(Pl *, Name, unsigned arity, Term *);
bool pl_enter_scope(Pl *, Goal *, Atom *call);
/* What a marker in the chain of cleanups protects. */
typedef enum { PL_CLEANUP, PL_TRANSACTION, PL_MUTEX, PL_OUTPUT } PlProtected;
PlProtected pl_protected_by(const Goal *marker, Atom **call);
bool pl_deliver_output(Pl *, Goal *);
void pl_leave_scope(Pl *, Goal *, bool);
Atom **pl_move_scope(Goal *marker, Arena *);
void pl_scope_moved(const Goal *from, const Goal *to);
struct PlOutput;
bool pl_begin_output(Pl *, Term *, Goal *, struct PlOutput **);
bool pl_collected(Pl *, struct PlOutput *, Term *dest);
void pl_end_output(Pl *, struct PlOutput *);
bool pl_update_flag(Pl *, Term *);
bool pl_python(Pl *, Term *);
void pl_free_delays(Pl *);
void pl_release_delays(Delays *);
void pl_host_free(Pl *);
void pl_reset_delays(Pl *, WakeMark);
void pl_wake(Pl *);
bool pl_unfreeze(Pl *, Goal *);
bool pl_flag_overflow(Pl *, Term *);
void pl_retire(Pl *, Clause *, uint64_t);
/* Removed clauses are freed once they are as many as those that are left, or
 * hold half of the store. */
static inline bool pl_reclaim_due(const Pl *p) {
    bool many = p->retired_clauses >= 256 && p->retired_clauses >= p->live_dynamic;
    bool large = p->retired_bytes >= (1u << 20) &&
                 p->retired_bytes >= p->clauses->arena.live_bytes / 2;
    return (many || large) && !p->journal.depth;
}
void pl_dynamic(Pl *, Pred *);
void pl_abolish(Pl *, Pred *);
void pl_release_older(Pl *, uint64_t);
void pl_collect_clauses(Pl *, uint64_t);
uint64_t pl_clause_epoch(Pl *, const void *);
void pl_release_unread(Pl *);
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
static inline Goal *pl_goal(Pl *p, Op op, Goal *rest, Handler *handler, size_t cut) {
    Goal *g = pl_raw(p->heap, sizeof(*g));
    g->op = op;
    g->conditional = g->fixed = false;
    g->term = NULL;
    g->next = rest;
    g->handler = handler;
    g->cut = cut;
    return g;
}
/* VALUE is a part of the goal G. */
static inline Goal *pl_goal_inside(Pl *p, const Goal *g, Atom *value, Goal *rest, size_t cut) {
    Goal *inner = pl_syntax_goal(p, value, rest, cut);
    inner->fixed = g->fixed;
    return inner;
}
void pl_choice(Pl *, Goal *);
void pl_add_row(Pl *, Rows *, Term *, Term *, Term *);
bool pl_rows(Goal *, Rows);
void pl_retry(Goal *, uint64_t);
Term *pl_list_tail(Term *, size_t *, bool);
bool pl_items(Pl *, Term *, bool, Term ***, size_t *);
/* The parts of a declaration that are left to read, in order. */
typedef struct PlDeclared {
    struct PlDeclared *next;
    Term *part;
    Name module; /* of the qualifiers around it */
    bool listed;
} PlDeclared;
PlDeclared *pl_declared(Pl *, Term *, Name);
bool pl_next_declared(Pl *, PlDeclared **);
bool pl_structural(Pl *, Term *, bool *);
bool pl_environment(Pl *, Term *, bool *);
PlEnvironmentQuery pl_environment_query(Name, unsigned);
void pl_free_flags(Pl *);
bool pl_environment_rows(Pl *, PlEnvironmentQuery, Term **, Rows *);
int pl_type_test(Name, Tag, bool);
bool pl_type_test_name(Name);
bool pl_builtin(Pl *, Goal *, bool *);
/* A command reads the cells of its call and binds them, so any store can
 * run it on an image of the call. Some commands have several answers. */
typedef enum {
    PL_NO_COMMAND,
    PL_COMMAND,
    PL_ANSWERS,
    /* It replaces an argument of a term. */
    PL_ASSIGNS,
    /* It reads or changes what waits for a variable. */
    PL_ATTRIBUTES,
    PL_SUSPENDS
} PlCommand;
typedef bool (*PlOperation)(Pl *, Goal *, Term *);
typedef struct {
    Name name;
    uint16_t arity, kind;
    PlOperation run; /* if this alone decides what it does */
} PlSignature;
PlCommand pl_command(Pl *, Name, unsigned);
PlOperation pl_operation(Pl *, Name, unsigned);
PlOperation pl_swi_operation(uint32_t);
uint32_t pl_swi_number(const PlSignature *);
const PlSignature *pl_swi_signature(Name, unsigned);
bool pl_known(Name, unsigned);
void pl_builtin_rows(Pl *, Rows *, Term *);
void pl_signature_rows(Pl *, Rows *, Term *, const PlSignature *, size_t);
void pl_swi_rows(Pl *, Rows *, Term *);
bool pl_swi_known(const Pl *, Name, unsigned);
bool pl_load_next(Pl *, Term *, Term *);
bool pl_load_outcome(Pl *, Term *, Term *);
bool pl_load_terms(Pl *, Term *, Term *);
bool pl_load_end(Pl *, Term *);
bool pl_load_context(Pl *, Term *, Term *);
bool pl_load_clauses(Pl *, Term *);
bool pl_load_defines(Pl *, Term *, Term *, Term *);
bool pl_load_hooks(Pl *, Term *, Term *, Term *);
bool pl_begin_load(Pl *, Term *, Term ***, size_t *, ArenaMark *);
/* Whether a missing predicate may load the library that provides it. */
static inline bool pl_autoloads(const Pl *p) {
    return p->autoload || p->library_root;
}
int pl_begin_autoload(Pl *, Name, Name, unsigned, Term ***, size_t *, ArenaMark *);
bool pl_auto_clauses(Pl *, Name, Name, unsigned);
Name pl_autoload_file(Pl *, Name, Name, unsigned);
bool pl_library_builtin(Pl *, Name, unsigned);
void pl_library_builtin_rows(Pl *, Rows *, Term *);
void pl_end_load(Pl *, ArenaMark);
bool pl_auto_declared(Pl *, Name, Name, unsigned);
Term *pl_unloaded_subject(Pl *, Term *, Name *);
static inline bool pl_reserved(const Pl *p, Name name, unsigned arity) {
    return pl_known(name, arity) || (pl_swi(p) && pl_swi_known(p, name, arity));
}
bool pl_swi_iso(Name, unsigned);
bool pl_redefined(Pl *, Name, unsigned);
/* The built-ins that no user file can define. In the ISO profiles every
 * built-in predicate and control construct is a static procedure
 * (ISO/IEC 13211-1 7.5.2), so a clause for one is a permission error
 * (8.9.1.3, 8.9.2.3). SWI-Prolog protects only the predicates it marks
 * as ISO. Another of its built-ins can be defined, and that definition
 * then answers calls from user code. */
static inline bool pl_protected(Pl *p, Name name, unsigned arity) {
    return pl_swi(p) ? pl_swi_iso(name, arity) && !(p->redefines && pl_redefined(p, name, arity))
                     : pl_known(name, arity);
}
/* The predicate that MODULE is about to define, or NULL after an error. */
Pred *pl_definition(Pl *, Name module, Name, unsigned);
typedef struct PlModule PlModule;
PlModule *pl_module(Pl *, Name);
void pl_module_text(Pl *, Name, Name, unsigned, bool, Term *);
void pl_module_class(Pl *, Name, Name);
/* A library module resolves built-ins in the system, never in user. */
bool pl_library_module(const Pl *, Name);
bool pl_system_module(const Pl *, Name);
void pl_share_operators(Pl *, Name, Name, Term *);
Pred *pl_inherited(Pl *, Name, Name, unsigned, Pred *);
bool pl_program_space(Pl *, const Pred *, Term *);
Name pl_source_module(Pl *);
void pl_set_source_module(Pl *, Name);
bool pl_import_predicate(Pl *, Name, Name, Pred *, Name, bool);
bool pl_declare(Pl *, Goal *, Term *);
bool pl_declare_meta(Pl *, Goal *, Term *);
bool pl_initialization(Pl *, Goal *, Term *);
bool pl_current_module(Pl *, Goal *, Term *);
bool pl_module_property(Pl *, Goal *, Term *);
bool pl_set_module(Pl *, Goal *, Term *);
bool pl_import_modules(Pl *, Goal *, Term *);
bool pl_add_import_module(Pl *, Goal *, Term *);
bool pl_delete_import_module(Pl *, Goal *, Term *);
bool pl_export(Pl *, Goal *, Term *);
bool pl_import(Pl *, Goal *, Term *);
bool pl_context_module(Pl *, Goal *, Term *);
bool pl_source_modules(Pl *, Goal *, Term *);
/* Call a built-in directly, never a user definition of its name. */
bool pl_builtin_call(Pl *, Goal *, bool *found);
bool pl_define_operator(Pl *, Term *);
Op pl_name_opcode(const Pl *, Name, unsigned);
bool pl_swi_builtin(Pl *, Goal *, bool *);
bool pl_global_builtin(Pl *, Term *, Goal *);
bool pl_global_name(Name, unsigned);
/* The label of a variable that is named by its number in the store. */
#define PL_NUMBERED (UINT64_C(1) << 63)
/* Whether some argument can be assigned in the shared store, or a term linked.
 * Until then no term there needs places for its arguments, and variables keep
 * the order of their activations. */
static inline bool pl_assigns(const Pl *p) {
    return p->assigned.all || p->assigned.count;
}
bool pl_assigned(const Pl *, Name, uint64_t arity);
/* The constructors only become more. KNOWN tells how many there were. */
static inline size_t pl_assigned_by_now(const Pl *p) {
    return p->assigned.all ? SIZE_MAX : p->assigned.count;
}
bool pl_assigned_before(const Pl *, size_t known, Name, uint64_t arity);
void pl_note_assignments(Pl *, Term *);
void pl_note_assigned(Pl *, Name, unsigned arity);
void pl_note_linking(Pl *);
bool pl_mentions_assignment(Pl *, Term *);
typedef enum {
    PL_VALUE_FAILS,
    PL_VALUE_HOLDS,
    PL_VALUE_IMAGE,
    PL_VALUE_NAMES,
    PL_VALUE_AGAIN
} PlValueUse;
PlValueUse pl_global_operation(Pl *, Name, unsigned arity, Atom *const *args);
bool pl_shallow_name(Name, unsigned arity);
PlValueUse pl_shallow_operation(Pl *, Name, Atom *const *args);
size_t pl_live_values(Globals *);
void pl_release_values(Globals *);
void pl_each_value(Globals *, void (*)(PlValue *, void *), void *);
void pl_finish_assignments(Globals *, size_t, bool);
void pl_keep_assignments(Globals *, const size_t *at);
bool pl_load_operation(Name, unsigned);
Goal *pl_cleanup_goal(Pl *, Goal *, Atom *call);
bool pl_check_callable(Pl *, Atom *);
Goal *pl_call_atom(Pl *, Atom *, Goal *rest, Handler *, size_t cut);
void pl_finish_query(Pl *);
void pl_free_execution(Pl *);
/* Rows of the clause database as a scope found them on entry. */
Snapshot *pl_take_snapshot(Pl *);
void pl_enter_snapshot(Pl *, Snapshot *);
Snapshot *pl_snapshot(Pl *, Term *id, Pred *, Name, unsigned arity, bool clauses);
Cursor pl_snapshot_cursor(const Snapshot *, const Pred *);
/* The goal that runs next. */
Goal *pl_work_goal(Pl *, Goal *, Atom *call);
bool pl_work_step(Pl *, Goal *, int64_t *);
void pl_work_end(Pl *);
uint64_t pl_work_epoch(const Pl *, uint64_t);
ArenaMark pl_scratch_floor(const Pl *);
bool pl_nested_query(Pl *, bool (*run)(void *), void *);
struct ResultSet;
typedef bool (*PlHostOperation)(Arena *, Name, Atom *, struct ResultSet *);
bool pl_host_answers(Pl *, Goal *, Arena *, PlHostOperation);
Pred *pl_pred_in(Pl *, Name, Name, unsigned, bool);
Pred *pl_lookup_procedure(Pl *, Name, Name, unsigned);
Term *pl_strip_module(Pl *, Term *, Name *);
Term *pl_strip_module_as(Pl *, Term *, Name *, const char *);
Term *pl_without_modules(Pl *, Term *);
Term *pl_module_body(Pl *, Name, Term *);
/* What a call of a built-in from a module hands on, one bit per argument:
 * GOALS are control expressions, resolved leaf by leaf, and a NAMED
 * argument takes the module as its qualifier. */
typedef struct {
    unsigned goals, named;
} PlModuleUse;
PlModuleUse pl_module_use(Pl *, Name, unsigned);
bool pl_unknown(Pl *, Name module, Name, unsigned);
Term *pl_expand_dcg(Pl *, Term *);
Term *pl_phrase_goal(Pl *, Term *);
bool pl_nonterminal(Pl *, Name, unsigned);
bool pl_expand_phrase(Pl *, Term *, Term *);
bool pl_table_call(Pl *, Goal *, Pred *);
bool pl_table_step(Pl *, Goal *);
bool pl_table_declare(Pl *, Term *, bool);
bool pl_tables_clear(Pl *);
void pl_tables_free(Pl *);
size_t pl_tables_bytes(const struct PlTables *);
void pl_tables_prune(Pl *, size_t);
void pl_table_forget(Pl *, Pred *);
static inline void pl_enclose(Pred *pred) {
    pred->enclosed = pred->tabled || (pred->marks & PL_DET);
}
Name pl_flag_atom(Pl *, const char *);
unsigned pl_workers(Pl *);
bool pl_compute(Pl *, Term *result, Term *expression);
enum {
    PL_FLOAT_OVERFLOW = 1,
    PL_FLOAT_ZERO_DIV = 2,
    PL_FLOAT_UNDEFINED = 4,
    PL_FLOAT_UNDERFLOW = 8
};
int pl_rounding_mode(Name);
Term *pl_fraction(Pl *, Name, bool);
Name pl_exact_text(Pl *, Term *);
Name pl_rounding_name(int);
int pl_number_order(Pl *, Term *, Term *);
int pl_number_image_order(Pl *, Atom *, Atom *);
bool pl_frame_arithmetic(Pl *, Term *, PlFrame *);
bool pl_integer_guard(Term *, Atom *const *);
Stream *pl_select_stream(Pl *, Term *, bool, int);
Term *pl_stream_term(Pl *, Stream *);
Stream *pl_source_stream(Pl *, FILE *, Name);
bool pl_stream_encoding(Pl *, Stream *, Term *);
int pl_close_stream(Pl *, Stream *);
bool pl_io(Pl *, Goal *, bool *);
bool pl_record(Pl *, Term *, Term *, Stream *, bool);
/* The caller owns the pointer vector. Cells remain in the term graph. */
Term **pl_vars(Pl *, Term *, size_t *);
bool pl_term_singletons(Pl *, Term *, Term *);
Term **pl_singletons(Pl *, Term *, size_t *);
size_t pl_term_size(Pl *, Term *);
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
bool pl_text(Pl *, Term *, bool *);
Goal *pl_slice_goal(Pl *, Goal *, Term *, Atom *const *, bool);
bool pl_next_slice(Pl *, Goal *);
bool pl_host_text(Pl *, Term *, bool *);
bool pl_character_type(Pl *, Goal *, bool codes);
/* What a text argument may be, besides an atom or a string. */
enum {
    PL_TEXT_NUMBER = 1,  /* the written form of a number */
    PL_TEXT_LIST = 2,    /* a list of codes or of characters, [] being empty */
    PL_TEXT_NO_ATOM = 4, /* strings and lists only */
    PL_TEXT_WHOLE = 8,   /* a wrong list is one wrong argument */
    PL_TEXT_OPEN = 16    /* a list with a variable is no error, but no text either */
};
Name pl_text_of(Pl *, Term *, unsigned, const char *);
Name pl_as_text(Pl *, Term *);
Atom *pl_input_string(Pl *, Term *);
Name pl_atomic_text(Pl *, Term *);
bool pl_path_builtin(Pl *, Term *, bool *);
bool pl_path_service(Pl *, Term *, bool *);
Name pl_temporary_directory(Pl *);
void pl_free_temporary(Pl *);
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
    PL_PCRE = 16
};
bool pl_host_builtin(Pl *, Term *, unsigned, bool *);
/* CPU seconds used by the calling thread. */
double pl_thread_cputime(void);
int64_t pl_random_between(Pl *, int64_t, int64_t);
Term *pl_string_text(Pl *, Name);
Name pl_string_spelling(Pl *, Term *);
bool pl_utf8(char *, uint32_t);
int pl_code(const char **);
Term *pl_chars(Pl *, const char *, bool);
#endif
