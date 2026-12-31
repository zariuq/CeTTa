#ifndef CETTA_PROLOG_INTERNAL_H
#define CETTA_PROLOG_INTERNAL_H

#include "prolog.h"
#include "atom.h"
#include "answer_storage.h"
#include "arena_inline.h"
#include "term_domain.h"
#include "term_constructors.h"
#include "term_unify.h"
#include "native_memory.h"
#include "projection_rent.h"
#include "producer_dependencies.h"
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
typedef struct PlSignature PlSignature;
typedef struct PlNameSymbol {
    const char *name;
    SymbolId symbol;
    Term *constant;
    struct PlOperator *operators;
    struct PlModule *module;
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
    Term *attributes; /* declarations sharing the reader variables */
    Term *quotations; /* one list for the entire term, sharing the same variables */
} Vars;
/* What a name is as an operator before, between or after its operands in one
 * module. With priority 0 it is none there, whatever the module inherits. With
 * a negative one the module says nothing about it. */
enum { PL_PREFIX, PL_INFIX, PL_POSTFIX };
typedef struct PlOperator {
    Name name, spec, module;
    int kind, priority;
    struct PlOperator *next;  /* of all */
    struct PlOperator *other; /* of the same name */
} Operator;

typedef enum { PL_UTF_8, PL_LATIN_1, PL_ASCII, PL_UTF_16BE, PL_UTF_16LE, PL_WIDE } PlEncoding;
static inline unsigned pl_unit_width(PlEncoding e) {
    return e == PL_WIDE ? 4 : e >= PL_UTF_16BE ? 2 : 1;
}
/* A code from PL_WRONG on stands for bytes that are no character of the
 * encoding, and says why. A program of the SWI profile reads U+FFFD there. */
enum { PL_REPLACEMENT = 0xfffd, PL_WRONG = 0x110000 };
/* With PL_DOS a line ends in two characters, which a program sees as one. An
 * input that is to DETECT them becomes such a stream at the first pair. */
typedef enum { PL_POSIX, PL_DOS, PL_DETECT } PlNewline;
/* Where the next character of a text comes from, or goes. */
typedef struct {
    uint64_t line, column, characters, bytes;
    uint8_t escape; /* the part of an escape sequence that has come before */
} PlPosition;
/* The bytes of a file between the system and whoever reads them. */
typedef struct {
    char *bytes;
    size_t held, room;
    size_t block;    /* so many are asked for at once */
    double patience; /* the seconds to wait for them, if it is LIMITED */
    int failed;      /* an errno: why the system gave none */
    bool limited, ended;
    bool prompted;
    double deadline; /* a pending refill keeps its original deadline */
    bool line_ended;            /* the byte before the next one ends a line */
    struct PlSession *terminal; /* where somebody can be asked for the next line */
    /* The program whose signals the running operation gives way to. It then starts
     * again at the byte BEGAN, which is where the place FROM was. */
    struct PlSession *heeding;
    size_t began;
    PlPosition from;
} PlBuffer;
/* The next characters of an input, and how many of its bytes each of them is. */
enum { PL_LOOKAHEAD = 4 };
typedef struct {
    int code;
    uint32_t bytes;
} PlSeen;
typedef struct {
    const char *text;
    FILE *file;
    Name origin;
    PlSeen look[PL_LOOKAHEAD];
    unsigned buffered, term_line;
    unsigned error_line, error_column;
    PlPosition at;
    PlBuffer *buffer; /* of the file, if it has one */
    Stream *copy;     /* what goes through here goes there as well */
    size_t taken;     /* so many bytes of the buffer have been looked at */
    uint32_t part;    /* and these belong to the character being decoded */
    uint8_t encoding; /* a PlEncoding, or 0 for UTF-8 */
    uint8_t newline;  /* a PlNewline */
    bool direct;      /* the file is read by blocks, and not with stdio */
    bool decodes;     /* its bytes are not the text itself */
    bool keeps;       /* what it has taken stays in the buffer, for another reader */
    bool exact;       /* whoever reads wrong bytes wants to know */
    bool term_text;   /* the text of a single term, which needs no full stop */
    bool functional;  /* a term was read that takes a value from a dict */
    bool assigns;     /* the name of an operation was read that changes terms in place */
} Input;
/* Each reader starts with its module's lexical conventions and the
 * calling execution's policy for Unicode. Explicit read options win. */
typedef struct {
    Name double_quotes, back_quotes, unicode_atoms, var_tag;
    bool no_escapes;        /* a backslash in quotes is a character */
    char var_prefix;        /* zero for the usual variable syntax */
    bool natural_rationals; /* 1/3 is a fraction */
} PlSyntax;
/* How numbers are written for people. GROUPING has the size of each group of digits, from the
 * right, as a number with a comma behind it. The last size holds for the rest of the digits as
 * well, unless a dash follows it. */
typedef struct PlLocale {
    struct PlLocale *next;
    Name alias, point, separator, grouping;
    uint64_t number; /* of its handle, for one without an alias */
} PlLocale;
/* The types of blobs, in the standard order of terms. */
typedef enum {
    PL_CLAUSE_BLOB, PL_RECORD_BLOB, PL_VIEW_BLOB, PL_THREAD_BLOB, PL_LOCALE_BLOB, PL_TRIE_BLOB,
    PL_QUEUE_BLOB, PL_MUTEX_BLOB, PL_STREAM_BLOB, PL_CLOSURE_BLOB, PL_RESERVED_BLOB, PL_TEXT_BLOB,
    PL_BLOB_TYPES
} PlBlobType;
/* The names that always stand for some stream. */
enum { PL_USER_INPUT, PL_USER_OUTPUT, PL_USER_ERROR, PL_USUAL };
/* A read that finds nothing leaves the stream at its end, and the next one goes
 * past it. */
typedef enum { PL_GOES_ON, PL_AT_END, PL_PAST_END } PlStreamEnd;
struct PlStream {
    Stream *next;
    struct PlHandle *handle; /* what programs have in its place, while it is open */
    FILE *file; /* NULL if a text is read, or output goes nowhere */
    Input input; /* an output has a place and an encoding, too */
    PlBuffer buffer;
    /* The streams of a terminal have one place, which the last one that was
     * used keeps for all. One of them stands for the group. */
    Stream *group, *last_used;
    Name path, mode, eof_action, encoding;
    uint64_t id;
    PlStreamEnd end;
    bool reads; /* it is an input */
    bool binary, reposition, standard, bom;
    bool unplaced; /* its lines and columns are not counted */
    bool tolerant; /* no error if the system does not take the output */
    struct PlSession *pipe_writer;
    bool buffered_output;
    bool remains;  /* it is not to be closed on an abort */
    bool interactive; /* somebody types it, though not at a terminal */
    int failed;    /* an errno: why the output is not complete */
    int last;      /* the last character of the output */
    Name lacking;  /* how to write what the encoding lacks: prolog, xml or unicode */
    /* These are kept for the program, where it has said something about them. */
    Name buffering, tty, unicode_atoms;
    unsigned buffer_size;
    PlLocale locale; /* without a decimal point, the session's one counts */
};
/* The newest name of a stream comes last. */
typedef struct {
    SymbolId name;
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
    UNDO_NEXT,
    LIMIT_RESULT,
    DEPTH_RETURN,
    DEPTH_ANSWER,
    DEPTH_FAILED,
    PROPAGATE,
    MATCH_ATOMS,
    INSPECT_ATOMS,
    BUILD_OUTPUT,
    ENTER_ATOMS,
    RESTORE_ATOMS,
    RETRY_BUILTIN,
    NEXT_ROW,
    FINISH_BAG,
    SAVE_SOLUTION,
    TRY_BAG,
    TABLE_ENTER,
    TABLE_SAVE,
    TABLE_JOIN,
    TABLE_FINISH,
    TABLE_NEXT,
    TABLE_RESUME, /* the rest of a clause behind a read that has got more answers */
    WORK_STEP,
    QUERY_NEXT,
    WAIT_MUTEX,
    WAIT_PROVIDER,
    WAIT_OUTPUT,
    WAIT_INPUT,
    WAIT_PROCESS,
    WAIT_CLOCK,
    DEBUG_PORT,
    DEBUG_RESUME,
    SUCCEED,
    FAIL,
    SOFT_IF,
    PRUNE_ELSE,
    SCOPE_BEGIN,
    SCOPE_FAIL,
    SCOPE_SUCCEED,
    UNFREEZE,
    /* What the laws of the delay service have found out takes effect. */
    SETTLE,
    /* What a variable has become is announced to those who know something about it. */
    ANNOUNCE,
    /* Signals that had to wait are looked at from here on: behind what was done
     * for another one, and at the end of sig_atomic/1. */
    LOOK_AGAIN,
    LEAVE_POST,
    LEAVE_ATOMIC,
    /* The hook of the flag heartbeat has returned: the goal after this has its turn. */
    BEATEN,
    RETIRED_RETRY /* a resumed condition has already committed past this slot */
} Op;
static inline bool pl_binary_term_op(Op op) {
    return op >= UNIFY && op <= COPY_TERM;
}
typedef enum {
    PL_SUPPLY_NONE, PL_SUPPLY_PROCEDURE, PL_SUPPLY_QUALIFIED, PL_SUPPLY_TEST, PL_SUPPLY_STANDARD,
    PL_SUPPLY_ORDER, PL_SUPPLY_FIELD, PL_SUPPLY_FUNCTOR, PL_SUPPLY_PARTS, PL_SUPPLY_LEFT,
    PL_SUPPLY_RIGHT
} PlSupplier;
typedef struct Code {
    Op op : 16;
    bool inline_test : 1; /* no separate call for depth and inference limits */
    bool called_goal : 1; /* operand entered through a meta-call */
    union {
        /* One-based slots proven private on entering a straight-line catch. */
        struct { uint16_t output, pattern; };
        /* Upper bound on transitions of a read-only condition and its commit. */
        uint32_t guard_steps;
        /* What is protected and has no more than one answer runs in place. A term
         * operation can supply a private slot directly. */
        struct {
            uint16_t kind;
            /* CALLED: a procedure that is the argument of call/1 or catch/3. */
            union { uint16_t first, accepted, called; };
        } supply;
    };
    Term *term;
    union {
        struct {
            struct Code *left, *right;
        };
        Pred *declaration;
        const PlSignature *signature; /* of what is protected */
        const struct PpnGuard *entry_guard; /* leading arithmetic of a direct result */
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
/* The upper half of a key names the argument. This bit says that the key is that of its form,
 * several levels deep. */
#define PL_DEEP_KEY (UINT64_C(1) << 63)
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
    Postings index;
    size_t observed;
} PlColumn;
typedef struct {
    Name file, unit;
    unsigned line;
} PlSourceSite;
/* What joins the head and the body of a clause. */
typedef enum {
    PL_UNIFIES, /* Head :- Body, or a fact */
    PL_MATCHES, /* Head => Body: the call has to be an instance of the head */
    PL_GUARDED  /* Head, Guard => Body. It is kept as Head ?=> Guard, !, Body. */
} PlNeck;
extern const Name pl_neck_names[];
/* How such a rule is chosen. */
typedef struct {
    /* What the call has to look like. It is the head, but for the arguments
     * that the guard unifies with a term before it does anything else. */
    Term *match;
    /* What follows the guard, if that consists of tests on the call. */
    Code *chosen;
} PlRule;
struct PlClause {
    Term *head, *body;
    Code *code;
    Pred *owner;
    Name context;
    PlSourceSite *source;
    size_t bytes;
    /* Birth reserves the identity and the position in the order. The
     * committed lifetime can start later, or never start on rollback. */
    uint64_t born, published, died;
    /* The arguments of the pattern that have a form, and those with a form below it. */
    uint32_t forms, parts;
    uint32_t slots, head_slots, computed_from, computed_to;
    uint32_t source_slots; /* repeated names before local equations are simplified */
    bool datalog, distinct_variables, has_reference;
    bool front : 1, initial : 1, local : 1;
    bool after_command : 1;
    bool observed : 1, shared_path : 1, body_key : 1;
    uint8_t neck;
    uint16_t entry_tests; /* initial equations belonging to head unification */
    union {
        /* A clause that unifies can hand its output on to a structural tail
         * call, or begin with a type test on a plain head operand. */
        struct { uint16_t input, child, tested_argument, accepted; };
        PlRule *rule;
    };
};
static inline const struct PpnGuard *pl_entry_guard(const Clause *c) {
    const Code *code = c->code;
    return code->op == BOTH && code->left->op == ARITHMETIC ? code->left->entry_guard : NULL;
}
/* An occurrence with a restricted audience carries its scope with it.
 * Ordinary shared clauses have neither an extra word nor a private index. */
typedef struct {
    Clause row;
    uint64_t scope;
} PlLocalClause;
static inline bool pl_accessible(const Clause *c, uint64_t scope) {
    return !c->local || ((const PlLocalClause *)c)->scope == scope;
}
static inline Term *pl_pattern(const Clause *c) {
    return c->neck == PL_UNIFIES ? c->head : c->rule->match;
}
/* What a program says of a predicate that does not change how it runs. */
enum {
    PL_PUBLIC = 1,
    PL_VOLATILE = 2,
    PL_THREAD_LOCAL = 4,
    PL_DET = 8,
    PL_TRANSPARENT = 16,
    PL_NOPROFILE = 32,
    PL_HIDDEN = 64,      /* from the tracer */
    PL_NOT_UNDONE = 128, /* changes in a transaction */
    PL_LOCKED = 256      /* counts as one of the system */
};
/* What it says of a predicate's tables, or of a dynamic predicate that tables read. The
 * answers of a table that is CURRENT always agree with such facts. */
enum {
    PL_INCREMENTAL = 1,
    PL_MONOTONIC = 2,
    PL_CURRENT = PL_INCREMENTAL | PL_MONOTONIC,
    PL_UNFOLLOWED = 4, /* tables take no notice of its changes */
    PL_LAZY = 8,
    PL_SUBSUMPTIVE = 16,
    PL_SHARED = 32,
    PL_ABSTRACT = 64
};
/* Calls of a predicate that is wrapped run BY in its place. NAMES are the names
 * of its wrappers. */
typedef struct {
    Pred *by;
    Atom *names;
    Arena store;
} PlWrapping;
/* A zero field inherits the session setting. Each local bound is
 * stored one higher so a bound of zero can be requested explicitly. */
typedef struct {
    uint64_t subgoal, answer, count;
} PlTableLimits;
/* Every execution has its own discovery stack. Variant names, proof
 * dependencies and completed answers belong to the session. */
typedef struct {
    CettaProducerDependencies dependencies;
    CettaProducerStack open;
    struct PlTable *pending;
    uint32_t first;
    size_t frontier;
    bool has_edits, produced;
} PlTableRun;
struct PlPredicate {
    Pred *next, *later; /* in the same place of the table, and of all of them */
    Pred *imported;
    Name name, module;
    unsigned arity;
    /* A protected predicate is a built-in that no user file can define.
     * A weak import, made by use_module/1, gives way to a local definition. */
    bool dynamic, defined, multifile, sourced, protected, exported, weak, tabled;
    /* What a call runs while nobody defines the predicate. If that is PLAIN, it asks for
     * no more of the calling module than the name. */
    bool plain;
    const PlSignature *builtin;
    uint64_t missed; /* the session had so many definitions when nobody had this one */
    bool apart; /* the module replaces what the system has, so its goals do not bind that */
    /* A direct call can link the system procedure. Abolishing a local
     * replacement instead leaves a local name without a definition. */
    bool system_link, local_name, system_definition;
    bool movable; /* its clauses are in the store that is built anew from time to time */
    /* A call goes through its wrapper, its table or a check of its answers, or the table
     * that is computed has to know of it. */
    bool enclosed;
    bool promised; /* autoload/2 gives the name to a file */
    bool watched;  /* goals of the program are told of its changes */
    bool nonterminal; /* defined by the rules of a grammar */
    bool reads_classified, single_read; /* stable during this definition */
    bool columns_classified;
    bool matches; /* its clauses are rules with =>, all or none */
    bool discontiguous, clausable, quasi_syntax;
    struct PlDefinitionNote *declarations;
    unsigned short marks;
    unsigned char kept;
    /* A table may follow other predicates without its own clauses being
     * declared as a source of incremental updates. */
    unsigned char source_modes;
    /* Largest number of edges in a complete shape posting. */
    uint32_t deep_bound;
    uint32_t postponed; /* arguments examined on entry, after choosing a clause */
    struct PlTableJoin *join;
    Atom *table_closure;
    PlTableLimits *limits;
    PlWrapping *wrapping;
    size_t spies; /* global and thread-specific observations of calls */
    struct PlReadFamily *readers; /* live incremental observations, across workers */
    Chain all;
    uint64_t revision;
    uint64_t added_at, removed_at; /* visible edits, for waits on a direction */
    /* A column of just variables cannot narrow a selection. Bits
     * may collide or outlive a posting, costing only another probe. */
    uint64_t rigid_columns, deep_columns;
    uint64_t meta_arguments;
    Name uses; /* of every argument one character, as meta_predicate/1 has it */
    Name modes; /* mode/1 declarations are independent of module qualification */
    uint32_t outputs; /* static arguments that cannot discriminate a call */
    size_t rules;
    Postings index;
    PlColumn *columns; /* outer and shape keys materialised together on demand */
    struct PlProjection *projection;
    CettaProjectionRent rent;
    Postings *joint;
    /* Its calls that run as functions, one for each choice of results. A call that
     * did not work out lets the next ones PAUSE, longer from one REFUSAL to the next. */
    struct PlFunction *functions;
    uint32_t warmth;
    uint16_t pause;
    uint8_t refusals, changes;
};
typedef struct {
    Link *exact, *wild;
    uint64_t generation, scope;
    /* The arguments whose outer form fits all these clauses, and the open ones. */
    uint32_t agreed, open;
} Cursor;
/* Arguments share a bit from the 33rd on. So a bit may say that there is nothing to see
 * in an argument, or that it is worth a look, but not that a clause is excluded. */
static inline uint32_t pl_column(unsigned i) {
    return UINT32_C(1) << (i % 32u);
}
/* The two rows are in the order of the clauses. One of them must have a clause left. */
static inline bool pl_precedes(const Clause *a, const Clause *b) {
    return a->front != b->front ? a->front : a->front ? a->born > b->born : a->born < b->born;
}
static inline Link **pl_next_link(Cursor *cur) {
    return !cur->wild || (cur->exact && pl_precedes(cur->exact->clause, cur->wild->clause))
               ? &cur->exact
               : &cur->wild;
}
static inline bool pl_committed(const Clause *c) {
    return c->published != UINT64_MAX && c->died == UINT64_MAX;
}
static inline void pl_refuted_column(Pred *pred, const Cursor *cur, unsigned column) {
    if (column < 32 && !pred->joint && !(cur->open & pred->rent.columns))
        cetta_projection_refuted(&pred->rent, pl_column(column));
}

/* An occurrence has the same birth generation across database rebuilds.
 * A storage epoch identifies the arena a suspended call can still use. */
typedef struct ClauseStore {
    Arena arena;
    Term **paths; /* completed ground subterms of this storage epoch */
    uint64_t epoch;
    struct ClauseStore *older;
    bool read;
} ClauseStore;
typedef struct {
    uint64_t events;
    size_t count;
} WakeMark;
/* What one of the atoms below belongs to. FIRST is the slot in which it was
 * suspended, at EVENT. With VARS it waits for them for good, in every state
 * that the query can return to: a rollback that removes it suspends it again,
 * as the last event of the mark, where a later rollback to that mark leaves
 * it alone. */
typedef struct {
    size_t first;
    uint64_t event;
    uint32_t count;
    bool knows; /* it hears of all that becomes known, and not only of values */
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
/* The dynamically innermost depth observation, and the level there.
 * A limited call also tracks this level to distinguish local failure
 * from a return to a suspended arm. The high water mark belongs to
 * the depth observer and survives retry. */
typedef struct {
    uint32_t observer, level;
    /* How many goals of sig_atomic/1 and setups of cleanups are running, during which
     * signals wait, and how many goals that a signal has called. */
    uint32_t atomic, handling;
} PlNesting;
typedef struct {
    size_t trail;
    PlNesting nesting;
    uint64_t epoch;
    ArenaMark heap;
    struct PlSnapshot *snapshot;
    WakeMark wake;
    size_t assignments;
    struct PlUndo *undos;
    size_t conditions;
} Mark;

/* A saved cursor needs the original first link even if a subsequent
 * asserta or reclaim changes the live index. The rollback mark pins
 * those links and the generation test excludes later append operations. */
typedef struct PlSnapshot {
    Mark boundary;
    struct PlSnapshot *outer;
    int64_t id;
    uint64_t generation, scope, epoch;
    bool transactional;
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
    CLEAN_EXTERNAL,
    CLEAN_UNDO,
    CLEAN_COMPENSATE,
    CHECK_CATCHER
} Termination;
struct PlHandler {
    Mark mark;
    size_t depth;
    uint64_t choice;
    /* The bindings to return to. The catcher and the recovery goal of SCOPE
     * are rooted before that checkpoint, just like rest. */
    Goal *checkpoint, *scope;
    Atom *original;
    Goal *rest;
    Handler *outer;
    Handler *limit; /* nearest protected call with an inference allowance */
    Termination finalizer;
};
/* The variables of an activation. The chain follows allocation order, which
 * is the standard order of the variables. */
typedef struct PlFrame {
    struct PlFrame *parent;
    /* A live clause frame has one origin. A collected inventory
     * combines variables from many frames and can instead carry their
     * individual names when label_base is PL_OWN_LABELS. */
    union {
        const Clause *origin;
        uint64_t *labels;
    };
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
typedef enum {
    PL_DEBUG_NONE, PL_DEBUG_CALL, PL_DEBUG_EXIT, PL_DEBUG_RETURN, PL_DEBUG_FAILURE,
    PL_DEBUG_SKIPPED, PL_DEBUG_SKIP_FAILURE, PL_DEBUG_RETRY, PL_DEBUG_ENTERED,
    PL_DEBUG_INSPECTED, PL_DEBUG_UNIFY, PL_DEBUG_REDO, PL_DEBUG_CUT_CALL,
    PL_DEBUG_CUT_EXIT, PL_DEBUG_EXCEPTION,
    PL_DEBUG_RAISED /* no port: a hook sees the goal that raised an exception */
} PlDebugPort;
/* A pending call can be observed before any clause has been selected.
 * The predicate owns no arguments. The interrupted query owns them. */
typedef struct {
    Pred *predicate;
    Atom *goal;
} PlPendingCall;
struct PlGoal {
    Op op;
    /* A cut in a condition prunes only that condition. */
    bool conditional;
    /* The goals that this one holds in its control constructs were looked at
     * with the body or the call around it. One that is a variable is called. */
    bool fixed;
    /* The program was asked for what this call did not find, or a library was
     * loaded that should have it. */
    bool asked : 1, loaded : 1;
    bool told : 1; /* its unknown options have been reported */
    bool otherwise : 1; /* the end of a condition that has an "else" */
    /* A goal of a body or of a control construct, not the argument of a call. */
    bool inside : 1;
    bool negative : 1; /* Ask whether this table has no answer. */
    bool incomplete : 1; /* A growing table was read above this saved choice. */
    bool returns_context : 1;
    bool explicit_context : 1;
    bool bulk : 1; /* a transaction requests notification at commit */
    bool last_call : 1; /* final position in the clause, before erasing true/0 */
    bool stepping : 1; /* resume tracing after an intercepted failure */
    bool alternatives : 1; /* alternatives of the observed call before entering its hook */
    bool raises : 1; /* the call that raised the error is still in COMPILED */
    bool body_retry : 1; /* a suspended alternative of a limited call */
    bool waited_for_lock : 1; /* the request survives repeated scheduler turns */
    bool skipped : 1; /* the observation ending a skip */
    bool view_prepared : 1; /* private continuation of db_snapshot_call/2 */
    PlDebugPort port : 4;
    /* The image of the call that a built-in reads, or its syntax when
     * a determinism check reports it. Or a MATCH_ATOMS goal is
     * the first call of a clause, and gives this compiled call its outputs. */
    union {
        Term *term;
        const Clause *debug_clause; /* head selected for a debugger port */
    };
    Goal *next;
    Handler *handler;
    size_t cut;
    union {
        Name caller_module; /* at the return of a transparent predicate */
        struct {
            Code *code; /* reads its variables in FRAME */
            union {
                Atom *syntax;
                uint64_t place; /* of a call that is profiled, at its return and its failure */
            };
            union {
                PlFrame *frame;
                PlPendingCall *pending; /* a debugger port without source code */
            };
            union {
                uint64_t call_frame; /* name of a pending call during an observation */
                Name context; /* supplied by @/2 independently of lookup */
            };
            union {
                size_t boundary; /* alternative holding a debugger port's entry */
                uint64_t entered; /* newest choice at entry of the enclosing clause */
                uint64_t returned; /* outstanding debugger retry after a successful exit */
            };
        } compiled;
        struct {
            Atom *result, *remaining;
            union { uint64_t id, bytes; };
            double deadline;
        } work;
        /* A pending engine operation retains the resolved identity even
         * when its alias changes hands before the next turn. */
        struct {
            Atom *name, *message, *reply;
            uint64_t id;
            bool active;
        } query;
        /* What the VARIABLE has become is announced after other goals. The laws
         * about it stay until then, since this goal has their UNKNOWNS. */
        struct {
            Atom *variable, *unknowns;
        } announced;
        struct PlInvocation *invocation;
        /* A saved choice also delimits the successful table reads made
         * on this branch. Their identities belong to the producer. */
        struct {
            struct PlAgePoint *ages;
            struct PlFoldPath *fold_path;
            uint64_t retry_frame; /* a debugger handle, valid for this alternative only */
            bool empty_arm; /* its saved site is an elided true/0 */
        };
        struct PlBuild *build;
        Goal *target;
        /* An exception between two cleanups. Without a BALL it is the error
         * for want of memory. A NOTICE is what the cleanups are told
         * instead. */
        struct {
            Atom *ball, *notice;
            bool explicit_ball, selected, condition_threw;
        } propagation;
        struct {
            Atom *result;
            uint64_t allowance;
            union {
                uint64_t until; /* exclusive bound, zero between answers */
                Goal *inner;   /* only while re-entering suspended scopes */
            };
        } limit;
        struct {
            Goal *outer;
            uint64_t returned; /* latest choice issued by this return */
            size_t earlier, later; /* active return order, by marker slot */
            union {
                struct PlScope *scope;
                Atom *call;
            };
        } cleanup;
        Cursor cursor;
        struct {
            Row *row;
            Atom *const *row_inputs;
        };
        struct {
            union {
                Pred *predicate;
                struct PlTable *source;
            };
            union {
                Atom *call;
                const struct PlReading *reading; /* what is resumed */
            };
            Atom *worker; /* only on a reified table entry */
            union {
                struct { uint32_t position, end; }; /* answer cursor */
                struct { bool refresh, checked_below; }; /* entering a call */
            };
        } table;
        /* What has to succeed exactly once, CALL or one of PREDICATE, and the
         * declaration. Without either it is the rest of a call/1. */
        struct {
            Pred *predicate;
            Atom *call;
            Name declared;
            bool kept; /* The caller had an alternative on first reaching its last call. */
        } once;
        /* A built-in that has further answers. DATA is the call, which the
         * next answer reads again. */
        struct {
            uint64_t pos;
            void *data;
            const PlSignature *signature; /* if it works on the shared store */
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
    uint64_t number; /* no other choice of the session has it */
} Choice;

/* The initial unrolling of the ordered comparison is observable on
 * cycles whose first arguments never differ. */
enum { PL_ORDER_PREFIX = 16, PL_INPUT_LIMIT = 32 };
#define PL_STACK_LIMIT ((size_t)1 << 30)
enum { PL_STACK_LOCAL, PL_STACK_GLOBAL, PL_STACK_TRAIL, PL_STACK_AREAS };
typedef struct {
    size_t spare, min_free, low;
    int factor;
} PlStackParameters;
typedef struct {
    PlStackParameters settings[PL_STACK_AREAS];
    size_t retained[PL_STACK_AREAS];
    unsigned active;
} PlStackPolicy;
/* A term, a call or a predicate has as many arguments as there is memory for. The number is
 * kept in 32 bits, and the clause index needs one of them. A term that wide has 16 gigabytes. */
#define PL_MAX_ARITY 0x7fffffffu
typedef struct PlConversion {
    int from, to;
    struct PlConversion *next;
} Conversion;
/* An area of a run as it was last seen, and how many times it had grown until then. */
typedef struct {
    uint64_t level, events;
} PlGrowth;
/* Search roots move together. The session keeps the reserved query
 * arenas fixed, so paused goals and variable cells retain their addresses. */
typedef struct PlControl {
    Goal *todo;
    /* A selected SWI catcher has an entry transition before the
     * notifications from its final unification are delivered. */
    Goal *after_entry;
    enum { ENTER_RECOVERY, ENTER_TARGET, ENTER_BODY } entry;
    Choice *choices;
    uint64_t root_choice, root_frame;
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
    size_t last_return;
    /* How often in a row its start after an exception was refused memory. */
    unsigned refused;
    size_t finishing;
    bool closing;
    Collector *collecting;
    size_t captured; /* storage of all currently open answer collections */
    struct PlUndo *undos; /* registered rollback actions, newest first */
    struct PlUndoLog *undo_log;
    bool undo_pending;
    struct PlProducer *producer;
    /* The conditions of the current proof, restored at the same boundaries
     * as its bindings. Positive instances can refer to query variables. */
    struct PlCondition *conditions;
    size_t conditioned, condition_room;
    struct PlWork *work; /* innermost group owned by this continuation */
    struct PlMutex *locks; /* owned by this execution, across yields */
    Vars vars;
    Delays delays;
    struct PlScan *scan;
    /* What the current call asks to do before it is made again. */
    Goal *asked;
    /* It waited, and gave up what it had begun because a signal came first. It is
     * to be made again when the program has dealt with that. */
    bool interrupted;
    Stream *interrupted_input; /* consumed when making the retry goal */
    struct PlEmission *emissions;
    size_t emitted, emission_capacity;
    /* The signals that wait for another one to be dealt with. */
    uint64_t postponed, injected;
    double deadline; /* earliest active wall-clock limit, zero if none */
    double wake_at; /* pending request to park this producer */
    /* The session as the first goal of the scan found it. Below lie only the
     * cells that receive an answer. */
    Mark floor;
    uint64_t steps;
    uint64_t others; /* those of them that threads made meanwhile */
    uint64_t inferences; /* predicate calls and redos within protected scopes */
    uint64_t since_beat; /* and since the last call of prolog:heartbeat/0 */
    bool beaten; /* the next goal does not count */
    PlNesting nesting;
    /* A synchronous slice can borrow the suspended caller's grant. The
     * owner handles a refusal, outside the worker's catchers. */
    struct PlControl *lender;
    struct PlJob *worker; /* rank whose turn we borrow, if there is one */
    struct PlTask *self; /* independently retained query, if any */
    bool offered; /* resume after publication without retrying */
    bool notice; /* retry an observation when another worker has run */
    bool refused_credit;
    int64_t lent;  /* what calls that run as functions have cost besides, see functions.c */
    bool counted;  /* whoever runs the query allows it only so many steps */
    bool determined; /* a goal of it had to leave no alternatives */
    bool tracing; /* stop at the next visible source call in this execution */
    /* The ports are only counted. What the program sees of the debugger is below. */
    bool profiled, traced, debugged;
    bool enclosed; /* This run is a part of another one, during which signals wait. */
    bool yielded, finished, failed;
    /* The entry asked for its first answer only. The machine commits
     * when the goal first succeeds, before reporting the answer. */
    bool first;
    /* The activation's variables carry reader names. Only then does an
     * answer publish their values to the reader's cells for display. */
    bool named;
    /* A term that no retry takes back can refer to clauses of this epoch. */
    uint64_t linked;
    PlGrowth growth[3]; /* of terms, goals and bindings */
    /* A hook that sees each exception has been called. While it runs, others pass it by, and
     * the tracer starts only behind it. */
    bool hooked, traces_after;
} PlControl;

/* What a global variable holds. A symbol, the empty list, a small integer or a
 * float is kept here. A closed list of scalar values can wait in blocks
 * until a caller needs its cells. Other terms live in the shared store as the running
 * query has it, with its variables and the places of its arguments, or copied
 * to where no retry reaches it. */
typedef struct {
    enum {
        PL_UNSET,
        PL_HELD_LIVE,
        PL_HELD_BLOCKS,
        PL_HELD_SYMBOL,
        PL_HELD_NIL,
        PL_HELD_INTEGER,
        PL_HELD_REAL
    } kind;
    union {
        struct {
            Atom *term, *moved;
        };
        struct {
            const struct CettaTermBlocks *blocks, *moved_blocks;
        };
        SymbolId symbol;
        int64_t integer;
        double real;
    };
} PlValue;
static inline bool pl_value_in_store(PlValue v) {
    return v.kind == PL_HELD_LIVE || v.kind == PL_HELD_BLOCKS;
}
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
 * clauses and queries. ALL includes closed terms after repeated discovery.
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
    size_t open_from; /* first version with an unknown assignment target */
    unsigned additions;
    bool all, links;
} PlAssigned;

typedef enum { PL_SOURCE, PL_ASSERT, PL_HOST_ASSERT } PlInsertion;
typedef struct {
    Clause *row;
    uint64_t retired; /* local removal time on the first change of this identity */
    uint32_t first, previous;
    enum { PL_CHANGE_UNDONE, PL_CHANGE_ADDED, PL_CHANGE_ERASED } kind;
    bool matched; /* the predicate had rules with => before this one came */
    bool watched; /* its channel was active when the change was made */
} PlChange;
typedef struct {
    PlChange *items;
    size_t count, capacity, depth;
    uint32_t top, start; /* chain of live changes and current savepoint */
    bool deferred; /* the outermost bulk scope owns the pending events */
    uint64_t base; /* public generation pinned by the outermost transaction */
    size_t seen; /* public source edits up to that revision */
    CettaU64Index touched;
} PlJournal;

typedef enum {
    PL_DIRECT_EDIT, PL_PRIVATE_EDIT, PL_PUBLISHED_EDIT, PL_PRIVATE_RETRACT,
    PL_UNDO_ADDITION, PL_UNDO_RETRACTION
} PlEditScope;
typedef struct {
    const Clause **items;
    size_t count, capacity;
    bool scan;
} PlPublicEdits;

/* Stable occurrence identities for release when a query owner leaves. */
typedef struct {
    uint64_t scope, *births;
    size_t count, capacity;
} PlOwnedRows;

/* Flags that a text sets for itself. They come back at its end. */
typedef struct {
    bool optimise, no_debug_info, xref, sandboxed;
} PlTextFlags;
/* Many times as many as there are built-ins. */
enum { PL_BUILTIN_PLACES = 1 << 11 };
typedef struct {
    struct PlPosted *first, *last, *blocked;
} PlSignalQueue;
/* Which ports to show and at which of them to wait for an action.
 * The distinguished skip modes do not consume integer levels. */
typedef struct {
    int visible, leash;
    enum { PL_SKIP_BELOW, PL_SKIP_NONE, PL_SKIP_REDO } skip;
    size_t level;
} PlTraceSettings;
enum {
    PL_CHECK_CONTROL = 1u, PL_LOG_ATOMS = 2u, PL_LOG_THREADS = 4u, PL_LOG_TRACE = 8u
};
bool pl_check_control(Pl *);
static inline void pl_debug_mode(bool *debug, PlTraceSettings *trace, bool on) {
    if (on && !*debug)
        trace->skip = PL_SKIP_NONE;
    *debug = on;
}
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
    size_t live_movable, retired_clauses, retired_bytes;
    Clause *added;        /* by the last call of pl_add */
    bool watches_records; /* the program is told of records that are erased */
    uint64_t serial, generation, borrowed_epoch;
    /* Raised when a predicate gets defined or promised, and when a module gets other
     * bases: a name that was sought in vain can be found now. */
    uint64_t definitions;
    int64_t next_snapshot;
    struct PlSavedView *views;
    /* The predicates in the order in which they came, and the table that finds them. */
    struct {
        Pred *first, *last, **table;
        size_t count, room;
    } predicates;
    Operator *ops;
    CettaTermConstructors lists;
    Name list_cons, list_nil;
    Name type_check; /* of bytes on text streams and characters on binary ones */
    Name write_attributes; /* how a variable is written by default, NULL without them */
    Name unknown_option;   /* what an option that a built-in does not know gives */
    bool dotted_atoms, variable_functors; /* read a.b and F(x) as names */
    unsigned char table_defaults; /* what a declaration of tables leaves open */
    bool needs_order; /* comparing two terms that have no order is an error */
    bool large_ratios_float; /* or else they are errors */
    bool pairs_refused; /* where one stream is meant, or else its input after a warning */
    bool prompts_here; /* this thread reads queries at a prompt */
    size_t ratio_room; /* one byte more than a computed fraction can have, 0 without a limit */
    uint64_t heartbeat; /* so many inferences lie between two calls of prolog:heartbeat/0 */
    struct PlEscapedName *escaped;
    CettaProfileId profile;
    bool conversion, strict;
    SymbolId dict; /* the name of dicts, if there are any */
    Conversion *conversions;
    Stream *streams, *free_streams, *in, *out;
    Stream *user[PL_USUAL];  /* that these names stand for */
    Stream *usual[PL_USUAL]; /* that the host gave */
    Stream *protocol;        /* that gets a copy of what the user reads and types */
    struct PlKeys *keys;     /* how its terminal gives what is typed */
    PlAlias *aliases;
    Name prompt, next_prompt; /* shown before a line is read from a terminal */
    size_t n_aliases, alias_cap;
    uint64_t stream_id;
    struct PlProcess *processes;
    uint64_t last_process;
    uint64_t heeded; /* the signals that the program wants to know of */
    struct PlReactions *reactions;
    /* The output operation just called has to run goals, which a library
     * predicate does. This is 1 more than the column where it stopped. */
    uint64_t handed_on;
    uint64_t choices_made;
    Goal dead_end; /* of alternatives that others have decided about */
    bool looks_ahead;
    bool names_stay; /* a new term has the variables of its frame itself, and no places */
    uint32_t *directives; /* the characters after ~ that programs define for format/2 */
    size_t n_directives, directive_cap;
    FILE *err, *opening;
    FILE *nowhere; /* where errors go when user_error is a stream without a file */
    int exit_code;
    bool halt, active;
    bool ends; /* and what is protected is not cleaned up */
    Term *error, *memory_error;
    ClauseStore *building;
    CettaU64Index reader_names;
    uint32_t builtins[PL_BUILTIN_PLACES]; /* the same by the spelling of a name */
    CettaU64Index kinds;     /* what the profile has under a name, by its address */
    CettaU64Index functions; /* what a name means in arithmetic */
    /* The symbol of each name converted so far, by its address. */
    struct PlNameSymbol *name_symbols;
    Term *empty_list;
    struct PlIntegerPages *integer_pages;
    unsigned integer_uses;
    Atom *characters[128]; /* the atoms of the ASCII characters, once used */
    size_t name_count, name_capacity;
    /* current_atom/1 shows each name that is new since the last sweep, and of
     * the others those that had a holder when a collection last looked. */
    struct {
        SymbolId since, first; /* FIRST is the end of those that were there before the session */
        SymbolId swept; /* the next one gives up what nobody holds, up to here */
        size_t candidates; /* new text atoms since the last name sweep */
        uint64_t sweeps;
        uint64_t *held; /* a bit for each name before SINCE */
        bool wanted;
        /* The functors that a collection which was asked for has met, and that
         * the program has: the symbol of the name and the arity. */
        uint64_t *functors;
        size_t functor_count, functor_room;
        CettaU64Index functors_seen;
    } names;
    Mark load_mark;
    size_t collect_after;
    size_t stack_limit; /* effective ceiling, including all parked callers */
    size_t requested_stack; /* this execution's stack_limit */
    PlStackPolicy stacks;
    size_t max_integer_size; /* per magnitude in bytes, zero when unset */
    size_t agc_margin;
    /* How much of a type of blob may come into being before the collector is asked,
     * and how much has: bytes of text, or otherwise objects. */
    struct {
        size_t margin, made;
    } blobs[PL_BLOB_TYPES];
    Name context;
    unsigned context_arity;
    Collector *collections;
    struct PlTables *tables;
    PlTableRun table_run;
    CettaAnswerStorageAccount *records;
    int64_t last_record;
    int64_t next_table; /* Stable across repacking and clearing a table family. */
    bool table_declarations_changed;
    bool table_limits_set;
    struct PlWork *groups; /* all groups retaining session resources */
    size_t parked;        /* stack space owned by suspended calls and their groups */
    struct PlTask *tasks;
    struct PlCpuThread *cpu_thread; /* logical owner of this scheduler turn */
    struct PlSpyPoint *spies;
    Name main_class;
    bool main_no_debug;
    PlSignalQueue main_signals;
    size_t posted;
    struct PlIOWait *io_waits, *main_io;
    struct PlMutexSet *mutexes;
    /* The embedding owns its host threads. A standalone session
     * admits background work and may disable it while quiescent. */
    enum { PL_THREAD_HOST, PL_THREAD_ENABLED, PL_THREAD_DISABLED } threading;
    struct PlTeam *team;
    struct PlHandoff *handoff;
    size_t workers;
    uint64_t next_turn;
    uint64_t last_task, last_request;
    size_t resource_credit;
    bool collecting_resources;
    struct PlMailbox *mailboxes;
    uint64_t last_mailbox;
    struct PlJob *caller;
    Arena *local;
    int64_t budget;
    struct PlSource *files;
    struct PlReload *reload;
    Name source_directory, library_root;
    int argc, first_arg; /* of the program */
    char *const *argv;
    bool prompts; /* after the program */
    Name program_file;
    struct PlInit *inits, *last_init; /* the goals of initialization/1,2 */
    Term *main_goal;
    PlTextFlags text_flags;
    uint8_t autoloads; /* PL_DECLARED_FILES and the others */
    bool catalog_read;
    int style; /* what a text is warned of, as the bits of '$style'/2 */
    /* A published session may acquire new executable clauses between
     * any two transitions, including while its continuation is held. */
    bool exclusive_writer;
    Name source_origin, source_unit;
    unsigned source_line;
    /* The declarations of the program, the system's list of its libraries, and
     * the libraries that the indexes of other directories name. */
    struct PlAutoload *autoload, *catalog, *indexed;
    Arena index;
    bool index_read;
    struct PlModule *modules, *user_module;
    Name system; /* the module of the built-ins, which every other one sees */
    bool user_inherits; /* maybe a definition: from system or a base it was given */
    bool limits_programs;
    Name typein, source_module; /* of the queries, and of what no text says */
    struct PlInit *waiting, *last_waiting; /* for the end of the next text */
    /* What is being loaded, the count of goals that asked for loads, the
     * worst that happened (as cetta_prolog_load returns it), and the
     * predicates of user and of system that rewrite what is read. */
    struct PlLoad *loading;
    uint64_t load_requests, typed_texts; /* so many have been loaded from user */
    int load_status;
    bool load_ended; /* by a ball that is no error */
    bool drives_loads; /* the clauses that run the goals of a load are there */
    Pred *hooks[8];
    /* file_search_path/2 and library_directory/1 of user, and which clause of
     * the first one has come first since the start. */
    Pred *search_path, *library_places;
    uint64_t first_place;
    Globals *globals;
    PlAssigned assigned;
    bool read_text; /* the running built-in has read a term */
    struct PlCounter *flags; /* flag/3 counters belong to the program */
    struct CettaPettaRuntimeState *random_state;
    struct PlTemporaryFile *temporary;
    unsigned temporaries;
    /* Flags of arithmetic: which special floats are answers (but whether an
     * underflow is an error), a rounding direction, whether / on integers
     * gives a fraction, and whether 1/3 is written for one. */
    unsigned char special_floats, rounding;
    bool prefer_rationals, iso, debug, protect_static_code, gc_thread;
    unsigned runtime_topics;
    PlTraceSettings trace;
    CettaCyclePolicy cycles; /* what unification makes of a cycle */
    bool redefines; /* a built-in that is otherwise protected */
    bool short_escapes; /* write control characters as \x1\, not \u0001 */
    bool normalize_hook, loading_normalizer, no_quasi_quotations;
    Name normalizer_module; /* the registered service is part of the program */
    PlSyntax user_syntax;
    Name unicode_atoms;
    struct PlFlag *flags_of_program;
    struct PlFlag *local_flags;
    uint64_t private_settings; /* scope of the built-in options on enumeration */
    struct PlFunction *compiled_calls; /* the functions of all predicates */
    /* What statistics/2 reports: the session's start, its collections with the
     * bytes that they freed and that the last one left, and the readings each
     * "since last" value is measured from. */
    struct {
        double started, collecting, coordinator_cpu;
        uint64_t collections, freed, left;
        int64_t last_runtime, last_system, last_real, last_wall;
        /* Messages that were printed, and the steps of the queries before. */
        uint64_t errors, warnings, steps, last_steps;
        /* Clause stores that were built again and names that left the program's view, with
         * the time that took. */
        double clearing, sweeping;
        uint64_t clause_sweeps, clauses_freed, names_freed, indexes_dropped;
        /* The threads and engines so far, the most threads at one time besides the main one,
         * the CPU time of those that ended, and what the ones that were joined have used. */
        uint64_t threads, engines, most_threads, joined_steps;
        double finished_cpu, joined_cpu;
    } statistics;
    struct PlHostLocale *host_locale; /* the C library's, made when first used */
    PlLocale locale, *locales; /* for new streams, and all there are */
    struct PlHandles *handles;
    struct PlProfile *profiler;
    bool ending; /* halt/1 is on its way through the other threads */
    bool guest; /* in a process whose owner has not let us change it */
    struct CettaForeignRuntime *python;
    Atom *python_form; /* what tells the form that an object has in Prolog */
    PlJournal journal;
    PlPublicEdits public_edits;
    size_t transactions; /* open writers or snapshots, including suspended ones */
    uint64_t last_scope;
    PlOwnedRows owned;
    PlControl run;
    struct PlSuspension *suspended;
    bool (*extension)(Pl *, Goal *, bool *);
    void *host;
};

/* A temporary map is owned by its enclosing recovery scope. Release it
 * before a jump, while its stack address is still valid. */
typedef struct PlVarScope {
    struct PlVarScope *outer;
    struct CettaVarMap *map;
} PlVarScope;
void pl_guard_vars(PlVarScope *, struct CettaVarMap *);
void pl_close_vars(PlVarScope *);

/* Only allocation failure unwinds the C stack. Ordinary throw/1 and
 * backtracking are transitions of the Prolog machine. */
typedef struct PlGuard {
    struct PlGuard *outer;
    struct PlBuffer *base;
    PlVarScope *variables;
    CettaNativeMemoryScope memory;
    int rounding;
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
/* A failed child construction must never reach an enclosing term. */
static inline Atom *pl_require_atom(Atom *a) {
    if (!a)
        pl_exhausted();
    return a;
}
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
bool pl_session_integer(const Pl *, const Term *);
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
Term *pl_open_answer(Pl *, bool printing);
void pl_publish_variables(Pl *, Atom *);
void pl_idle_scan(Pl *);
void pl_close_scan(Pl *);
size_t pl_terms_held(const Pl *);
size_t pl_stack_bytes(const Pl *);
bool pl_stack_exhausted(Pl *);
/* Check a lower bound on one result before constructing it. Any other
 * live data is charged by collection, where liveness is known. */
static inline bool pl_result_fits(Pl *p, size_t base, uint64_t count, size_t width) {
    return (base <= p->stack_limit && count <= (p->stack_limit - base) / width) ||
           pl_stack_exhausted(p);
}
void pl_renew_clauses(Pl *);
/* garbage_collect/0. The next goal that is entered collects. */
bool pl_ask_collection(Pl *);
bool pl_ask_sweep(Pl *);
void pl_rewind_scan(Pl *);
void pl_recall(Pl *);
size_t pl_scan_bytes(const struct PlScan *);
size_t pl_collected_bytes(const Collector *);
void pl_free_index(Pl *);
bool pl_term_operation(Name, unsigned, Op);
bool pl_scan_enter(Pl *);
bool pl_scan_step(Pl *, Goal *);
Clause *pl_choice_clause(const Pl *, const Goal *);
const Pred *pl_choice_owner(const Goal *);
Atom *pl_choice_call(Pl *, const Goal *);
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
Goal *pl_trace_cut(Pl *, Goal *);
void pl_trace_clause(Pl *, Goal *, const Clause *);
Goal *pl_call_term(Pl *, Term *, Goal *, Handler *);
Atom *pl_scan_resolve(Pl *, const Atom *);
const Atom *pl_read_variable(void *, const Atom *);
Atom *pl_scan_image(Pl *, VarId);
Atom *pl_scan_answer(Pl *, Arena *);
Atom *pl_transport_graph(Pl *, Atom *, Arena *);
struct PlClauseRef;
bool pl_is_reference(const Atom *);
Term *pl_reference(Pl *, const Clause *);
Atom *pl_reference_atom(Pl *, Arena *, const Clause *);
void pl_reference_published(Pl *, Atom *);
bool pl_saved_syntax(const Pl *);
void pl_copy_references(Pl *, Arena *, PlMap *);
void pl_move_references(Pl *, PlMap *);
Clause *pl_reference_syntax(Pl *, Atom *);
Clause *pl_dereference(Pl *, Term *);
Clause *pl_referenced(Pl *, const Atom *reference);
bool pl_petta_assert(Pl *, Atom *, bool, struct PlClauseRef *);
typedef struct {
    Atom **names;
    size_t count;
    Atom *carried;
} PlArguments;
bool pl_petta_open(Pl *, Arena *, Atom *, bool, PlArguments *);
Atom **pl_petta_images(Pl *, Arena *, const PlArguments *, Atom **, bool *detached);
bool pl_petta_conditions(Pl *, Arena *, const PlArguments *, Atom **goals, Atom **condition);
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

/* A depth observation ends whose choice has the number DEPTH. */
static inline void pl_leave_observer(Pl *p, size_t depth) {
    const PlNesting *outer = &p->run.choices[depth - 1].mark.nesting;
    p->run.nesting.observer = outer->observer;
    p->run.nesting.level = outer->level;
}

static inline Mark mark(Pl *p) {
    return (Mark){p->run.trailed,      p->run.nesting,  p->borrowed_epoch,
                  arena_mark(p->heap), p->run.snapshot, p->run.delays.mark,
                  p->globals ? p->globals->assignments : 0, p->run.undos, p->run.conditioned};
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
Term *pl_copy_fact_path(Pl *, ClauseStore *, Term *);
void pl_visit_slots(Pl *, Term *, void (*)(void *, uint32_t), void *);
Term *pl_list(Pl *, Term *const *, size_t);
bool pl_fault(Pl *, Term *);
bool pl_error(Pl *, const char *, const char *, Term *);
static inline bool pl_too_wide(Pl *p) {
    return pl_error(p, "resource_error", "memory", NULL);
}
/* The next argument of PRED from I on that belongs to a module, or the arity. The last bit of the
 * set stands for all arguments from there on, and USES tells which. */
static inline unsigned pl_next_meta_argument(const Pred *pred, unsigned i) {
    for (; i < 63; ++i) {
        uint64_t rest = pred->meta_arguments >> i;
        if (!rest)
            return pred->arity;
        if (rest & 1)
            return i;
    }
    if (!(pred->meta_arguments >> 63))
        return pred->arity;
    while (i < pred->arity && !strchr("0123456789:^/", pred->uses[i]))
        ++i;
    return i;
}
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
    return c > 0 && c < 128 && strchr("#$&*+-./:<=>?@^~\\", c);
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
unsigned pl_character_width(uint32_t);
bool pl_unicode_policy(Pl *, Name);
void pl_normalizer_installed(Pl *);
Name pl_nfc(Pl *, Name);
/* The functor of a dict. Its arguments are the tag and, in the standard order
 * of the keys, every value followed by its key. Keys are atoms and small
 * integers. */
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
void pl_op(Pl *, Name module, int priority, Name spec, Name);
/* Where the operators of that name begin, or NULL if it has never been one. */
Operator **pl_operators_of(const Pl *, Name);
struct PlModule **pl_module_of(const Pl *, Name);
/* What a name is in a module, which inherits operators as it does predicates. */
const Operator *pl_operator(const Pl *, Name module, Name, int kind);
bool pl_is_operator(const Pl *, Name module, Name);
bool pl_spec(Name);
/* What read_term/2 asks for beyond a term and its variables. */
typedef struct {
    PlSyntax syntax;
    Name module; /* whose operators the text has */
    bool places, comments, collect_quotes;
    Stream *stream;      /* that the text comes from, if it is one */
    Term *place, *found; /* where each part of the term stands, and the comments */
    uint64_t at[4];      /* characters, line, column and bytes before the term */
} PlReading;
/* The error is one of syntax. */
bool pl_malformed(const Pl *);
/* The syntax that a module starts with. */
PlSyntax pl_plain_syntax(Pl *);
PlSyntax *pl_module_syntax(Pl *, Name);
PlSyntax pl_read_syntax(Pl *, Name);
bool pl_var_prefix(Pl *, Atom *, char *);
Term *pl_read(Pl *, Input *, Vars *);
Term *pl_read_with(Pl *, Input *, Vars *, PlReading *);
Term *pl_variable_names(Pl *, const Vars *, bool all);
Term *pl_position(Pl *, const uint64_t[4]);
int pl_get(Input *);
int pl_peek(Input *, unsigned);
/* Get more bytes of the file into the buffer. FALSE if there are none. */
bool pl_refill(Input *);
void pl_note_start(Pl *, Input *);
void pl_give_back(Input *);
/* From now on the bytes have another meaning, those of the lookahead too. */
void pl_reread(Input *, PlEncoding, PlNewline);
/* What is wrong with the bytes that the code stands for, in SWI-Prolog's words. */
Name pl_wrong_bytes(int code);
/* The system gave no more bytes, and this was not their end. */
static inline bool pl_input_failed(const Input *in) {
    return in->buffer ? in->buffer->failed : in->file && ferror(in->file);
}
/* Text under construction, freed with pl_drop. */
typedef struct {
    char *bytes;
    size_t len, cap;
} PlText;
char *pl_extend_text(PlText *, size_t);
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
    Name module;   /* whose operators to write */
    int64_t depth; /* the deepest level to write, 0 for all */
    size_t longest; /* shorten names and strings, to one character less than this */
    Term *truncated; /* is unified with whether anything has been left out */
    Name float_format;
    const Vars *names;
    Name attributes;  /* write those of a variable as dots, write or portray says */
    Term *attributed; /* a list of Variable-Attributes, which the library has made */
} PlStyle;
/* The library first has to find the attributes that this style writes. */
bool pl_wants_attributes(const Pl *, const PlStyle *);
extern const PlStyle pl_canonical_style;
/* The style with what the flags say about escapes. */
PlStyle pl_flagged(Pl *, PlStyle);
/* Long text goes to the stream piece by piece, the rest stays in the text. */
bool pl_write(Pl *, PlText *, Stream *, Term *, const PlStyle *);
void pl_send(Stream *, PlText *);
/* How many bytes of the text have gone out: all up to the first character that
 * the encoding lacks. */
size_t pl_transmit(Stream *, const char *, size_t);
void pl_set_buffering(const Stream *);
/* Can the stream's encoding represent the character? */
bool pl_writable(const Stream *, uint32_t);
bool pl_contains_code(Name, int);
void pl_advance(PlPosition *, const char *, size_t);
uint64_t pl_next_column(uint64_t column, uint8_t *escape, uint32_t c);
void pl_count_character(PlPosition *, uint32_t);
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
bool pl_read_locale(Pl *, Atom *, PlLocale *);
Atom *pl_locale_atom(Pl *, const PlLocale *);
void pl_free_host_locale(Pl *);
bool pl_hand_over(Pl *, Atom *dest, PlText *, bool);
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
Term *pl_map_goals(Pl *, Term *, PlGoalMap *, void *, bool flat);
Term *pl_goal_term(Pl *, Term *);
void pl_prepare(Pl *);
Pred *pl_by_indicator(Pl *, Term *, bool);
/* What an entry stands for. Only a predicate that imports nothing itself gets imported,
 * so this ends. */
static inline Pred *pl_effective_pred(Pred *entry) {
    while (entry && entry->imported)
        entry = entry->imported;
    return entry;
}
/* Does this entry say what a call runs, whatever other modules have? */
static inline void pl_define(Pl *p, Pred *pred) {
    p->definitions += !pred->defined;
    pred->local_name = false;
    pred->defined = true;
}
static inline void pl_drop_import(Pl *p, Pred *pred) {
    pred->imported = NULL;
    pred->defined = pred->weak = false;
    ++p->generation; /* goals mean something else now */
}
static inline bool pl_settles(const Pred *entry) {
    return entry && (entry->defined || entry->promised);
}
Pred *pl_pred(Pl *, Name, unsigned, bool);
bool pl_add(Pl *, Term *, bool, PlInsertion);
/* A clause as it is written: BODY is NULL for a fact, and GUARD for whatever
 * is not Head, Guard => Body. */
typedef struct {
    PlNeck neck;
    Term *head, *guard, *body;
} PlSplit;
PlSplit pl_split(const Pl *, Term *);
static inline bool pl_assertion(const Pl *p, Name name, unsigned arity) {
    if (*name != 'a' || (arity != 1 && (arity != 2 || !pl_swi(p))))
        return false;
    return !strcmp(name, "asserta") || !strcmp(name, "assertz") ||
           (pl_swi(p) && !strcmp(name, "assert"));
}
/* The first argument designates a predicate in the caller's module.
 * The reference consumed by erase/1 already identifies its store. */
/* A dict is a compound with a name of its own, which nothing can call. */
static inline bool pl_is_dict(const Pl *p, const Atom *v) {
    return v->kind == ATOM_EXPR && v->expr.len > 1 && p->dict &&
           v->expr.elems[0]->kind == ATOM_SYMBOL && atom_symbol_current_id(v->expr.elems[0]) == p->dict;
}
static inline bool pl_clause_operation(const Pl *p, Name name, unsigned arity) {
    switch (*name) {
    case '$': return arity == 4 && pl_swi(p) && !strcmp(name, "$clause");
    case 'a': return pl_assertion(p, name, arity) || (arity == 1 && !strcmp(name, "abolish"));
    case 'c': return (arity == 2 || (arity == 3 && pl_swi(p))) && !strcmp(name, "clause");
    case 'r': return arity == 1 && (!strcmp(name, "retract") || !strcmp(name, "retractall"));
    default: return false;
    }
}
void pl_begin_reload(Pl *, Name);
void pl_finish_reload(Pl *);
void pl_release_reload(Pl *);
bool pl_reload_visible(const struct PlReload *, const Clause *, uint64_t, bool);
bool pl_reload_declared(const Pl *, const Pred *);
static inline bool pl_defined_in(const Pl *p, const Pred *pred) {
    return pred && pred->defined && (!p->reload || pl_reload_declared(p, pred));
}
void pl_unload_clauses(Pl *, Name unit);
void pl_unload_source(Pl *, struct PlSource *);
void pl_publish_retirement(Pl *, Clause *);
void pl_flush_retired(Pl *);
void pl_host_retire(Pl *, Clause *);
void pl_end_transaction(Pl *, size_t, bool);
bool pl_check_transaction_options(Pl *, Atom *, bool *bulk);
Atom *pl_mutex_call(Pl *, Atom *, unsigned index);
bool pl_enter_scope(Pl *, Goal *, Goal *request);
Atom *pl_scope_compensation(Pl *, const Goal *, bool success);
bool pl_commit_check(Pl *, Goal *, Atom **);
/* What a marker in the chain of cleanups protects. */
typedef enum { PL_CLEANUP, PL_TRANSACTION, PL_MUTEX, PL_OUTPUT, PL_TIMER, PL_ENGINE } PlProtected;
void pl_hold_pull(Pl *, Goal *);
void pl_close_scope(Pl *, Goal *, bool);
Atom *pl_expired_alarm(Pl *);
PlProtected pl_protected_by(const Goal *marker, Atom **call);
bool pl_deliver_output(Pl *, Goal *);
void pl_leave_scope(Pl *, Goal *, bool);
Atom **pl_move_scope(Goal *marker, Arena *, bool *whole);
bool pl_is_mutex(const Atom *);
bool pl_is_library_handle(const Atom *);
void pl_collect_mutexes(Pl *);
void pl_free_mutexes(Pl *);
void pl_free_counters(Pl *);
void pl_unlock_all(Pl *);
bool pl_mutex_step(Pl *, Goal *, int64_t *);
struct PlOutput;
bool pl_begin_output(Pl *, Atom *dest, Goal *, struct PlOutput **);
bool pl_collected(Pl *, struct PlOutput *, Atom *dest);
void pl_end_output(Pl *, struct PlOutput *);
void pl_free_delays(Pl *);
void pl_release_delays(Delays *);
void pl_host_free(Pl *);
bool pl_process_step(Pl *, Goal *);
bool pl_input_step(Pl *, Goal *);
bool pl_output_step(Pl *, Goal *);
bool pl_python_step(Pl *, Goal *);
void pl_schedule_writes(Pl *, Handler *, bool);
void pl_defer_io(Pl *);
Goal *pl_resume_read(Pl *, const Goal *, Goal *);
void pl_io_closed(Pl *, int fd);
void pl_drop_io_wait(Pl *);
void pl_reset_delays(Pl *, WakeMark);
void pl_wake(Pl *);
bool pl_unfreeze(Pl *, Goal *);
bool pl_settle_integers(Pl *, Goal *);
bool pl_announce(Pl *, Goal *);
bool pl_delays_idle(const Pl *);
bool pl_flag_overflow(Pl *, Term *);
void pl_retire(Pl *, Clause *, uint64_t);
/* Removed clauses are freed once they are as many as those that are left, or
 * hold half of the store. */
static inline bool pl_reclaim_due(const Pl *p) {
    bool many = p->retired_clauses >= 256 && p->retired_clauses >= p->live_movable;
    bool large = p->retired_bytes >= (1u << 20) &&
                 p->retired_bytes >= p->clauses->arena.live_bytes / 2;
    return (many || large) && !p->transactions;
}
void pl_dynamic(Pl *, Pred *);
void pl_abolish(Pl *, Pred *);
void pl_release_older(Pl *, uint64_t);
void pl_collect_clauses(Pl *, uint64_t);
uint64_t pl_clause_epoch(Pl *, const void *);
void pl_release_unread(Pl *);
Pred *pl_clause_access(Pl *, Name, Name, unsigned, bool);
Pred *pl_writable_predicate(Pl *, Name, Name, unsigned);
Term *pl_owner_indicator(Pl *, const Pred *);
bool pl_inspect_step(Pl *, Goal *);
size_t pl_clause_slots(Pl *, const Clause *, uint32_t **);
void pl_trim_retired(const Pl *, Chain *);
bool pl_transaction_visible(const PlJournal *, const Clause *, uint64_t);
static inline bool pl_visible_at(const Pl *p, const Clause *c, uint64_t time) {
    bool private_view = p->journal.depth && time >= p->journal.base && c->owner->dynamic &&
                        !(c->owner->marks & PL_NOT_UNDONE);
    bool visible = private_view ? pl_transaction_visible(&p->journal, c, time)
                                : c->published <= time && time < c->died;
    return p->reload && c->source ? pl_reload_visible(p->reload, c, time, visible) : visible;
}
static inline bool pl_in_view(const Pl *p, const Cursor *cur, const Clause *c) {
    return pl_visible_at(p, c, cur->generation) && pl_accessible(c, cur->scope);
}
static inline bool pl_present(const Pl *p, const Clause *c) {
    return pl_visible_at(p, c, p->generation) && pl_accessible(c, p->owned.scope);
}
/* The clauses at the current revision, in order. */
static inline Cursor pl_open_rows(Pl *p, Pred *pred) {
    if (pred->movable)
        p->borrowed_epoch = p->clauses->epoch;
    if (p->retired_clauses)
        pl_trim_retired(p, &pred->all);
    return (Cursor){.exact = pred->all.first, .generation = p->generation, .scope = p->owned.scope};
}
/* Those among them that the index does not exclude for these arguments. */
bool pl_refine_inputs(Pl *, Pred *, Atom *const *, Cursor *);
uint32_t pl_postponed_columns(Pl *, Pred *);
static inline bool pl_short_dynamic_scan(const Pl *p, const Pred *pred) {
    return pl_swi(p) && pred->dynamic && pred->arity > 1 && pred->arity <= 32 &&
           pred->all.count <= 10;
}
const Postings *pl_part_index(const Pred *, const CettaExprIndex **ports, size_t *depth);
static inline bool pl_atom_inputs(Pl *p, Pred *pred, Atom *const *inputs, Cursor *out) {
    p->context = pred->name;
    p->context_arity = pred->arity;
    *out = pl_open_rows(p, pred);
    return pred->all.count > 1 && pred->rigid_columns && pl_refine_inputs(p, pred, inputs, out);
}
static inline bool pl_atom_cursor(Pl *p, Pred *pred, const Atom *goal, Cursor *cursor) {
    return pl_atom_inputs(p, pred, pred->arity ? goal->expr.elems + 1 : NULL, cursor);
}
Atom *pl_closed_atom(Pl *, Arena *, Term *);
void pl_keep_closed(Pl *, Arena *, Term *);
Atom *pl_clause_head(Pl *, Clause *, Arena *);
Clause *pl_take(const Pl *, Cursor *);
bool pl_unique_constructor(Clause *);
static inline Goal *pl_goal(Pl *p, Op op, Goal *rest, Handler *handler, size_t cut) {
    Goal *g = pl_raw(p->heap, sizeof(*g));
    g->op = op;
    g->port = PL_DEBUG_NONE;
    g->last_call = g->stepping = g->alternatives = g->skipped = g->view_prepared =
        g->body_retry = g->waited_for_lock = false;
    g->conditional = g->fixed = g->asked = g->told = g->loaded = g->inside = g->otherwise =
        g->negative = g->incomplete = g->returns_context = g->explicit_context = g->bulk = false;
    g->term = NULL;
    if (op == TABLE_ENTER)
        g->table.worker = NULL;
    g->next = rest;
    g->handler = handler;
    g->cut = cut;
    return g;
}
/* VALUE is a part of the goal G. */
static inline Goal *pl_goal_inside(Pl *p, const Goal *g, Atom *value, Goal *rest, size_t cut) {
    Goal *inner = pl_syntax_goal(p, value, rest, cut);
    inner->fixed = g->fixed;
    inner->inside = true;
    return inner;
}
void pl_choice(Pl *, Goal *);
void pl_add_row(Pl *, Rows *, Term *, Term *, Term *);
bool pl_rows(Goal *, Rows);
void pl_retry(Goal *, uint64_t);
Term *pl_list_tail(Term *, size_t *, bool);
bool pl_items(Pl *, Term *, bool, Term ***, size_t *);
void pl_free_flags(Pl *);
void pl_set_stack_limit(Pl *, size_t);
size_t pl_stack_grant(const Pl *, size_t requested);
void pl_note_stack_use(Pl *);
void pl_note_growth(Pl *);
bool pl_within_exception_hook(Pl *);
bool pl_stack_pressure(Pl *);
void pl_retain_flags(struct PlFlag *);
void pl_drop_flags(struct PlFlag **);
void pl_flag_owners(const struct PlFlag *, ArenaOwnerVisit, void *);
void pl_free_functions(Pl *);
void pl_free_sources(Pl *);
int pl_type_test(Name, Tag, bool);
bool pl_type_test_name(Name);
uint16_t pl_type_test_mask(Name);
bool pl_builtin(Pl *, Goal *, bool *);
/* A command reads the cells of its call and binds them, so any store can
 * run it on an image of the call. Some commands have several answers. */
typedef enum {
    PL_NO_COMMAND,
    PL_COMMAND,
    PL_ANSWERS,
    /* The machine has something to do after it, before the next goal. */
    PL_PAUSES,
    /* It replaces an argument of a term. */
    PL_ASSIGNS,
    /* It reads or changes what waits for a variable. */
    PL_ATTRIBUTES,
    PL_SUSPENDS
} PlCommand;
typedef bool (*PlOperation)(Pl *, Goal *, Term *);
/* A call of a built-in that works on the shared store. */
typedef struct {
    const PlSignature *signature;
    Atom *const *args;
    uint64_t position; /* 0, or where the answer before said to go on */
    Atom *atom;        /* the whole call, if it is there as a term */
    Goal *goal;        /* that calls or runs again; NULL if it has one answer at most */
    Name module;       /* that calls, if the signature asks for its CALLER */
} PlCall;
/* Whether the call holds. If there can be another answer it says where to go on
 * with pl_further, before it builds or binds anything. */
typedef bool (*PlHolds)(Pl *, const PlCall *);
enum { PL_CALL_ARITY = 8 };
struct PlSignature {
    Name name;
    uint16_t arity, kind;
    PlOperation run; /* on an image, if this alone decides what it does */
    PlHolds holds;
    unsigned variant; /* which of the predicates that HOLDS stands for */
    uint8_t named; /* a bit for each argument that belongs to a module */
    bool caller;   /* what it does depends on the module that calls */
};
bool pl_holds(Pl *, const PlCall *);
void pl_further(Pl *, const PlCall *, uint64_t position);
bool pl_between(Pl *, const PlCall *);
bool pl_plus(Pl *, const PlCall *);
bool pl_succ(Pl *, const PlCall *);
bool pl_flag(Pl *, const PlCall *);
bool pl_is_flag_true(Pl *, const char *); /* a flag of the program or a library */
bool pl_flag_keys(Pl *, const PlCall *);
bool pl_transaction_updates(Pl *, const PlCall *);
bool pl_remove_flag(Pl *, const PlCall *);
bool pl_length(Pl *, const PlCall *);
bool pl_memberchk(Pl *, const PlCall *);
bool pl_end(Pl *, const PlCall *);
bool pl_ending(Pl *, const PlCall *);
bool pl_inherits(const Pl *, Name module, Name from);
size_t pl_bases(const Pl *, Name module, const Name **);
bool pl_compound_arguments(Pl *, const PlCall *);
bool pl_compound_arity(Pl *, const PlCall *);
bool pl_number_variables(Pl *, const PlCall *);
bool pl_term_hash(Pl *, const PlCall *);
bool pl_term_cells(Pl *, const PlCall *);
bool pl_oversized(Pl *, Atom *, uint64_t most);
bool pl_abstract_term(Pl *, const PlCall *);
bool pl_term_digest(Pl *, const PlCall *);
bool pl_term_graph(Pl *, const PlCall *);
bool pl_term_singletons(Pl *, const PlCall *);
bool pl_copy_selected(Pl *, const PlCall *);
bool pl_character_type(Pl *, const PlCall *);
bool pl_arithmetic_functions(Pl *, const PlCall *);
bool pl_current_atom(Pl *, const PlCall *);
bool pl_current_functor(Pl *, const PlCall *);
size_t pl_names_in_view(const Pl *);
size_t pl_functor_count(Pl *);
size_t pl_table_space(const Pl *, bool shared);
size_t pl_clause_indexes(const Pl *);
void pl_functor_in_use(Pl *, SymbolId name, uint32_t arity);
bool pl_global_names(Pl *, const PlCall *);
bool pl_clause_neck(Pl *, const PlCall *);
bool pl_clause_property(Pl *, const PlCall *);
bool pl_set_flag(Pl *, const PlCall *);
bool pl_push_flag(Pl *, const PlCall *);
bool pl_create_flag(Pl *, const PlCall *);
bool pl_register_undo(Pl *, const PlCall *);
bool pl_inference_limit(Pl *, const PlCall *);
bool pl_depth_limit(Pl *, const PlCall *);
bool pl_choice_operation(Pl *, const PlCall *);
bool pl_frame_operation(Pl *, const PlCall *);
bool pl_time_limit(Pl *, const PlCall *);
void pl_drop_undos(Pl *);
size_t pl_undo_bytes(const PlControl *);
bool pl_current_flags(Pl *, const PlCall *);
bool pl_current_predicates(Pl *, const PlCall *);
bool pl_current_operators(Pl *, const PlCall *);
bool pl_convert_character(Pl *, const PlCall *);
bool pl_current_conversions(Pl *, const PlCall *);
/* The variants of the text built-ins. */
enum {
    PL_CODES = 1,    /* a list of codes, not of characters */
    PL_NUMBERS = 2,  /* the text of a number, not of an atom */
    PL_STRINGS = 4,  /* a string, not an atom */
    PL_CAPITALS = 8,
    PL_REVERSED = 16, /* the string comes first */
    PL_JOINS = 32,    /* both parts are given */
    PL_INSIDE = 64    /* an index outside the text is an error */
};
bool pl_text_length(Pl *, const PlCall *);
bool pl_text_items(Pl *, const PlCall *);
bool pl_text_concat(Pl *, const PlCall *);
bool pl_text_slice(Pl *, const PlCall *);
bool pl_text_join(Pl *, const PlCall *);
bool pl_text_case(Pl *, const PlCall *);
bool pl_text_place(Pl *, const PlCall *);
bool pl_text_argument(Pl *, const PlCall *);
bool pl_code_prefix(Pl *, const PlCall *);
bool pl_text_to_string(Pl *, const PlCall *);
bool pl_split_string(Pl *, const PlCall *);
bool pl_same_text(Pl *, const PlCall *);
bool pl_char_code(Pl *, const PlCall *);
bool pl_name_codes(Pl *, const PlCall *);
bool pl_atom_number(Pl *, const PlCall *);
bool pl_string_number(Pl *, const PlCall *);
bool pl_string_code(Pl *, const PlCall *);
const PlSignature *pl_signature(Pl *, Name, unsigned);
PlCommand pl_command(Pl *, Name, unsigned);
PlOperation pl_operation(Pl *, Name, unsigned);
extern const PlSignature pl_file_operations[], pl_time_operations[], pl_host_operations[],
    pl_locale_operations[], pl_python_operations[], pl_source_operations[], pl_stream_operations[],
    pl_text_stream_operations[], pl_reading_operations[], pl_terminal_operations[],
    pl_signal_operations[], pl_queue_operations[], pl_task_operations[], pl_mutex_operations[],
    pl_watch_operations[], pl_handle_operations[], pl_profile_operations[];
const PlSignature *pl_swi_signature(uint32_t number);
const PlSignature *pl_swi_next(uint32_t *number);
const PlSignature *pl_swi_flagged(uint32_t *number);
void pl_enter_builtins(Pl *);
bool pl_iso_text_relation(const char *, size_t);
bool pl_known(Pl *, Name, unsigned);
bool pl_next_builtin(Pl *, uint32_t *at, Name *, unsigned *arity);
bool pl_load_next(Pl *, Term *, Term *);
bool pl_load_outcome(Pl *, Term *, Term *);
bool pl_load_terms(Pl *, Term *, Term *, Term *);
void pl_weak_import(Pl *, Name into, Name, unsigned arity, Name from);
/* Say so in the messages of the text that is being loaded, if one is. */
bool pl_tell(Pl *, Name kind, Term *message);
Term *pl_single_names(Pl *, const Vars *);
Term *pl_clause_warnings(Pl *, Term *clause, const Vars *, int style);
bool pl_load_end(Pl *, Term *);
bool pl_load_from(Pl *, const PlCall *);
bool pl_quick_from(Pl *, const PlCall *);
bool pl_compiling(Pl *, const PlCall *);
bool pl_load_context(Pl *, Term *, Term *);
bool pl_load_clauses(Pl *, Term *);
bool pl_load_defines(Pl *, Term *, Term *, Term *);
bool pl_load_hooks(Pl *, Term *, Term *, Term *);
bool pl_begin_load(Pl *, Term *, Term ***, size_t *, ArenaMark *);
/* What loads when a call needs it: the files that autoload/1,2 has named, and the
 * libraries, for a call in user or in another module. */
enum { PL_DECLARED_FILES = 1, PL_USER_LIBRARIES = 2, PL_LIBRARIES = 4 };
/* Whether a missing predicate may load the library that provides it. */
static inline bool pl_autoloads(const Pl *p) {
    return p->autoload || p->library_root;
}
int pl_begin_autoload(Pl *, Name, Name, unsigned, Term ***, size_t *, ArenaMark *);
bool pl_auto_clauses(Pl *, Name, Name, unsigned);
Name pl_autoload_file(Pl *, Name, Name, unsigned);
Name pl_autoload_module(Pl *, Name, Name, unsigned);
/* Is it time to read the indexes of the directories that have libraries? */
bool pl_looks_for_indexes(Pl *);
bool pl_index_library(Pl *, const PlCall *);
bool pl_forget_index(Pl *, const PlCall *);
bool pl_declares_files(const Pl *);
bool pl_declared_files(Pl *, const PlCall *);
bool pl_in_library(Pl *, const PlCall *);
bool pl_find_library(Pl *, const PlCall *);
bool pl_library_builtin(Pl *, Name, unsigned);
void pl_each_library_predicate(Pl *, bool every, void (*)(void *, Name, unsigned), void *);
void pl_end_load(Pl *, ArenaMark);
void pl_forget_declared(Pl *, Name file);
static inline bool pl_reserved(Pl *p, Name name, unsigned arity) {
    return pl_signature(p, name, arity);
}
bool pl_fixed_name(Pl *, Name, unsigned);
bool pl_redefined(Pl *, Name, unsigned);
/* The built-ins that no user file can define. In the ISO profiles every
 * built-in predicate and control construct is a static procedure
 * (ISO/IEC 13211-1 7.5.2), so a clause for one is a permission error
 * (8.9.1.3, 8.9.2.3). SWI-Prolog protects only the predicates it marks
 * as ISO. Another of its built-ins can be defined, and that definition
 * then answers calls from user code. */
static inline bool pl_protected(Pl *p, Name name, unsigned arity) {
    return pl_fixed_name(p, name, arity) && !(p->redefines && pl_redefined(p, name, arity));
}
/* The predicate that MODULE is about to define, or NULL after an error. */
Pred *pl_definition(Pl *, Name module, Name, unsigned);
typedef struct PlModule PlModule;
bool pl_module_exists(const Pl *, Name);
size_t pl_module_count(const Pl *);
PlModule *pl_module(Pl *, Name);
void pl_module_text(Pl *, Name, Name, unsigned, bool);
void pl_module_unloaded(Pl *, Name module);
bool pl_empty_module(Pl *, const PlCall *);
void pl_export_operator(Pl *, Name module, Atom *);
void pl_module_class(Pl *, Name, Name);
/* A library module resolves built-ins in the system, never in user. */
bool pl_library_module(const Pl *, Name);
bool pl_system_module(const Pl *, Name);
bool pl_is_system(const Pl *, Name);
bool pl_share_operators(Pl *, Name into, Name module, Atom *selection, bool except, bool again);
typedef struct {
    Name *items;
    size_t count, room;
} PlModules;
void pl_modules_in_view(Pl *, Name module, PlModules *);
bool pl_among(const PlModules *, Name module);
bool pl_program_space(Pl *, const Pred *, size_t);
Name pl_source_module(Pl *);
/* Whose operators op/3 defines and a term is read with, if no module is named:
 * those of the text that is being loaded, or else of the prompt. */
Name pl_syntax_module(Pl *);
void pl_set_source_module(Pl *, Name);
bool pl_import_predicate(Pl *, Name, Name, Pred *, Name, bool);
bool pl_declare(Pl *, const PlCall *);
bool pl_declare_meta(Pl *, const PlCall *);
bool pl_declare_mode(Pl *, const PlCall *);
bool pl_initialization(Pl *, Goal *, Term *);
bool pl_current_module(Pl *, const PlCall *);
bool pl_module_property(Pl *, const PlCall *);
bool pl_set_module(Pl *, const PlCall *);
bool pl_import_modules(Pl *, const PlCall *);
bool pl_add_import_module(Pl *, const PlCall *);
bool pl_delete_import_module(Pl *, const PlCall *);
bool pl_export_predicate(Pl *, Name module, Atom *indicator);
bool pl_export(Pl *, const PlCall *);
bool pl_import(Pl *, const PlCall *);
bool pl_context_module(Pl *, const PlCall *);
/* The module of the text or that of the prompt, and whether it changes. */
enum { PL_TYPEIN = 1, PL_NEW_MODULE = 2 };
bool pl_source_modules(Pl *, const PlCall *);
/* Call a built-in directly, never a user definition of its name. */
bool pl_builtin_call(Pl *, Goal *, bool *found);
bool pl_define_operators(Pl *, Name module, Atom *const *args);
bool pl_specifier(Pl *, Atom *type, Name *);
Op pl_name_opcode(const Pl *, Name, unsigned);
bool pl_swi_builtin(Pl *, Goal *, bool *);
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
bool pl_assigned_before(const Pl *, size_t known, Name, uint64_t arity, bool open);
void pl_note_assignments(Pl *, Term *);
void pl_note_assigned(Pl *, Name, unsigned arity);
void pl_note_linking(Pl *);
/* The operations that change terms in place have such names. */
bool pl_assigning(Name);
bool pl_mentions_assignment(Pl *, Term *);
typedef enum {
    PL_VALUE_FAILS,
    PL_VALUE_HOLDS,
    PL_VALUE_NAMES,
    PL_VALUE_AGAIN,
    PL_VALUE_MISSING
} PlValueUse;
PlValueUse pl_global_operation(Pl *, Name, unsigned arity, Atom *const *args);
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
void pl_release_local_rows(Pl *);
/* Rows of the clause database as a scope found them on entry. */
Snapshot *pl_take_snapshot(Pl *);
void pl_enter_snapshot(Pl *, Snapshot *);
Snapshot *pl_snapshot(Pl *, Atom *id, Pred *, Name, unsigned arity, bool clauses);
Cursor pl_snapshot_cursor(Pl *, const Snapshot *, Pred *, Atom *const *);
uint64_t pl_view_epoch(const Pl *);
void pl_sweep_views(Pl *, bool all);
void pl_finish_views(Pl *, size_t depth, bool promote);
bool pl_open_view(Pl *, const PlCall *);
bool pl_close_view(Pl *, const PlCall *);
bool pl_view_handle(Pl *, const PlCall *);
bool pl_view_handles(Pl *, const PlCall *);
bool pl_unscoped_view(Pl *, const PlCall *);
bool pl_prepare_view(Pl *, const PlCall *);
/* The goal that runs next. */
Goal *pl_work_goal(Pl *, Goal *, Atom *call);
bool pl_work_step(Pl *, Goal *, int64_t *);
bool pl_work_sleep(Pl *, double);
typedef struct {
    struct PlJob *head;
    size_t count;
} PlWaiters;
typedef struct {
    PlWaiters readers;
    Atom *lock;
    Name module;
    uint64_t changed, broadcasts, signals, claimed;
} PlModuleWatch;
PlModuleWatch *pl_module_watch(Pl *, Name, bool create);
Atom *pl_monitor_lock(Pl *, PlModuleWatch *, bool *owned);
void pl_module_changed(Pl *, Pred *, uint64_t generation, bool added);
bool pl_work_wait(Pl *, const PlCall *, PlWaiters *, double);
void pl_await_notice(Pl *, PlWaiters *, double);
void pl_work_notify(PlWaiters *);
void pl_free_mailboxes(Pl *);
void pl_collect_resources(Pl *, bool cleanup);
void pl_visit_packets(Pl *, void (*)(void *, Atom *), void *);
void pl_resource_creation(Pl *, PlBlobType);
void pl_count_blob(Pl *, PlBlobType, size_t units);
void pl_collect_handles(Pl *);
void pl_free_profile(Pl *);
void pl_free_handles(Pl *);
Atom *pl_table_atom(Pl *, uint64_t id);
Atom *pl_locale_handle(Pl *, uint64_t number);
bool pl_locale_number(Pl *, const Atom *, uint64_t *number);
bool pl_is_mailbox(const Atom *);
bool pl_queue_name(Pl *, Atom *);
void pl_detach_mailbox(Pl *, struct PlMailbox *);
bool pl_is_task(const Atom *);
Atom *pl_thread_self(Pl *);
void pl_free_tasks(Pl *);
void pl_drop_spies(Pl *, Pred *, uint64_t);
bool pl_spied(const Pl *, const Pred *);
Pred *pl_spied_builtin(Pl *, Name, unsigned arity);
bool pl_task_step(Pl *, Goal *, int64_t *);
void pl_worker_turn(Pl *, int64_t *);
void pl_alert_worker(Pl *, struct PlTask *);
void pl_workers_stop(Pl *);
typedef void (*PlCollector)(Pl *, void *);
void pl_collection_turn(Pl *, PlCollector, void *);
void pl_stop_collector(Pl *);
void pl_workers_free(Pl *);
int64_t pl_coordinator_id(const Pl *);
void pl_work_park(Pl *);
void pl_compact_turn(Pl *);
void pl_work_prune(Pl *, size_t depth);
uint64_t pl_work_epoch(const Pl *, uint64_t);
ArenaMark pl_scratch_floor(const Pl *);
bool pl_nested_query(Pl *, bool (*run)(void *), void *);
struct ResultSet;
typedef bool (*PlHostOperation)(Arena *, Name, Atom *, struct ResultSet *);
bool pl_host_answers(Pl *, Goal *, Arena *, PlHostOperation);
Pred *pl_pred_in(Pl *, Name, Name, unsigned, bool);
Pred *pl_own_pred(Pl *, Name module, Name, unsigned arity);
Pred *pl_lookup_procedure(Pl *, Name, Name, unsigned);
Pred *pl_bound_procedure(Pl *, Name module, Name, unsigned arity);
Pred *pl_sought_procedure(Pl *, Pred *entry, bool binds);
Term *pl_strip_module(Pl *, Term *, Name *);
Term *pl_strip_module_as(Pl *, Term *, Name *, const char *);
Term *pl_module_body(Pl *, Name, Term *);
/* What a call of a built-in from a module hands on, one bit per argument:
 * GOALS are control expressions, resolved leaf by leaf, and a NAMED
 * argument takes the module as its qualifier, unless it has one. What needs its
 * CALLER keeps the module before it until it runs. */
typedef struct {
    unsigned goals, named;
    bool caller;
} PlModuleUse;
static inline bool pl_uses_module(PlModuleUse use) {
    return use.goals || use.named || use.caller;
}
PlModuleUse pl_module_use(Pl *, Name, unsigned);
Name pl_argument_uses(Pl *, const Pred *, Name, unsigned);
bool pl_unknown(Pl *, Name module, Term *name, unsigned);
Name pl_unknown_flag(const Pl *, Name module);
void pl_set_unknown_flag(Pl *, Name module, Name);
Term *pl_expand_dcg(Pl *, Term *);
Term *pl_phrase_goal(Pl *, Term *);
bool pl_nonterminal(Pl *, Name, unsigned);
bool pl_expand_phrase(Pl *, Term *, Term *);
void pl_drop_conditions(Pl *, size_t keep);
bool pl_read_conditions(Pl *, const PlCall *);
bool pl_answer_condition(Pl *, const PlCall *);
bool pl_table_details(Pl *, const PlCall *);
bool pl_table_call(Pl *, Goal *, Pred *);
bool pl_table_descriptor(Pl *, const PlCall *);
bool pl_table_calls(Pl *, const PlCall *);
bool pl_table_entry(Pl *, const PlCall *);
bool pl_table_handle(Pl *, const PlCall *);
bool pl_is_table_handle(const Atom *);
bool pl_table_step(Pl *, Goal *);
bool pl_table_declare(Pl *, Atom *, Name module, bool);
bool pl_table(Pl *, const PlCall *);
bool pl_table_list(Pl *, const PlCall *);
bool pl_cut_unfinished(Pl *, const PlCall *);
bool pl_change_waits(Pl *, const PlCall *);
bool pl_ask_set(Pl *, const PlCall *);
bool pl_ask_known(Pl *, const PlCall *);
bool pl_ask_verdict(Pl *, const PlCall *);
bool pl_ask_degree(Pl *, const PlCall *);
bool pl_ask_selected(Pl *, const PlCall *);
bool pl_ask_queued(Pl *, const PlCall *);
bool pl_collect_tables(Pl *, const PlCall *);
bool pl_table_inputs(Pl *, const PlCall *);
bool pl_table_readers(Pl *, const PlCall *);
bool pl_table_invalidate(Pl *, const PlCall *);
bool pl_table_variant(Pl *, const PlCall *);
bool pl_look_ahead(Pl *, const PlCall *);
bool pl_table_abolish(Pl *, const PlCall *);
bool pl_tables_clear(Pl *);
void pl_leave_tables(Pl *);
size_t pl_table_run_bytes(const PlTableRun *);
size_t pl_tables_bytes(const struct PlTables *);
void pl_tables_prune(Pl *, size_t);
bool pl_table_cut(Pl *, size_t);
bool pl_table_allows_sample(Pl *);
void pl_table_forget(Pl *, Pred *);
static inline void pl_enclose(Pred *pred) {
    pred->enclosed = pred->wrapping || pred->tabled || pred->spies ||
                     (pred->marks & (PL_DET | PL_TRANSPARENT)) ||
                     (pred->dynamic && pred->kept & PL_CURRENT);
}
void pl_table_reads(Pl *, Pred *, Atom *goal, Goal *after);
typedef struct {
    Atom *output, *goal; /* the goal gives values to the output */
    Atom *waits;         /* what it lets wait for new names of variables, or NULL */
    PlMap replaced;
    bool scoped;         /* a catcher or a limit is around the read */
} PlRest;
bool pl_table_continuation(Pl *, Atom *call, Goal *after, PlRest *);
Atom *pl_replace_parts(Pl *, const PlRest *, Atom *term);
size_t pl_producer_depth(const Pl *);
void pl_table_source_changed(Pl *, Pred *, const Clause *, PlEditScope);
void pl_reserve_table_additions(Pl *, Pred *, const Clause *, PlEditScope);
Atom *pl_added_instance(Pl *, Clause *, Atom **body);
void pl_pin_sources(Pl *);
void pl_refresh_sources(Pl *, bool keep);
void pl_settle_table_edits(Pl *, size_t start, bool commit);
uint32_t pl_value_key(Pl *, const Atom *);
uint32_t pl_first_key(const Clause *);
uint32_t pl_read_key(Pl *, const Atom *, unsigned column);
uint32_t pl_edit_key(const Clause *, unsigned column);
bool pl_disjoint_head(Pl *, const Atom *, const Clause *);
bool pl_redirect(Pl *, const PlCall *);
bool pl_make_static(Pl *, const PlCall *);
void pl_unwrap(Pred *);
bool pl_watch(Pl *, const PlCall *);
bool pl_own_clauses(Pl *, const PlCall *);
bool pl_take_out(Pl *, const PlCall *);
Name pl_flag_atom(Pl *, const char *);
uint64_t pl_table_limit(Pl *, const char *);
Term *pl_toplevel_goal(Pl *);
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
Name pl_exact_text(Pl *, const Atom *, Arena *);
Name pl_rounding_name(int);
int pl_number_order(Pl *, Term *, Term *);
int pl_number_image_order(Pl *, Atom *, Atom *);
bool pl_frame_arithmetic(Pl *, Term *, PlFrame *);
const struct PpnGuard *pl_compile_entry_guard(Arena *, Term *);
/* The stream that X stands for, or without it the current one, if it has the
 * direction and, unless BINARY is negative, the type. */
Stream *pl_select_stream(Pl *, Atom *x, bool input, int binary);
bool pl_is_stream(const Atom *);
Atom *pl_stream_atom(Pl *, Arena *, Stream *);
Term *pl_stream_term(Pl *, Stream *);
/* Its first name, or without one its handle. */
Term *pl_stream_label(Pl *, Stream *);
Stream *pl_standard_stream(Pl *, FILE *, Name alias, Name mode);
/* A program from FILE, or from TEXT if there is no file. */
Stream *pl_source_stream(Pl *, FILE *, Name text, Name path);
bool pl_stream_encoding(Pl *, Stream *, Atom *);
/* The next line has to be typed. IN reads for the stream, or is a copy that only
 * looks ahead. */
void pl_ask(Pl *, Input *in);
/* Nobody types keys any more. */
void pl_lay_keys_aside(Pl *);
/* The descriptor of its file, or -1. */
int pl_descriptor(const Stream *);
int pl_close_stream(Pl *, Stream *);
void pl_end_text(Stream *);
void pl_free_streams(Pl *);
void pl_free_reactions(Pl *);
void pl_cli_signals(Pl *);
/* The variants of the operations on single characters. */
enum { PL_CHARACTER, PL_CODE, PL_BYTE, PL_LOOKS = 4 };
bool pl_take_character(Pl *, const PlCall *);
bool pl_give_character(Pl *, const PlCall *);
bool pl_read_term(Pl *, const PlCall *);
bool pl_open_file(Pl *, const PlCall *);
bool pl_close_file(Pl *, const PlCall *);
bool pl_stream_property(Pl *, const PlCall *);
bool pl_set_stream_position(Pl *, const PlCall *);
/* With a variant, this is about the current input, else about the output. */
bool pl_current_stream(Pl *, const PlCall *);
bool pl_set_current_stream(Pl *, const PlCall *);
bool pl_new_line(Pl *, const PlCall *);
/* These bytes go to the file as they are. */
bool pl_put_raw(Pl *, Stream *, const unsigned char *, size_t);
bool pl_flush_output(Pl *, const PlCall *);
bool pl_at_end_of_stream(Pl *, const PlCall *);
bool pl_io(Pl *, Goal *, bool *);
bool pl_record(Pl *, Term *, Term *, Stream *, bool);
bool pl_fast_record(Pl *, const PlCall *);
/* The caller owns the pointer vector. Cells remain in the term graph. */
Term **pl_vars(Pl *, Term *, size_t *);
Term **pl_singletons(Pl *, Term *, size_t *, size_t *repeated);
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
void pl_number_string(Term *, char *);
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
Name pl_atomic_text(Pl *, Term *);
Name pl_temporary_directory(Pl *);
void pl_free_temporary(Pl *);
/* In the scratch space. */
Name pl_absolute_path(Pl *, Name, Name);
int pl_swi_libraries(Pl *, const char *);
/* Is there a library for regular expressions? */
bool pl_has_regex(void);
bool pl_has_unicode(void);
/* CPU seconds used by the calling thread. */
double pl_thread_cputime(void);
int64_t pl_random_between(Pl *, int64_t, int64_t);
Term *pl_string_text(Pl *, Name);
Name pl_string_spelling(Pl *, Term *);
bool pl_utf8(char *, uint32_t);
int pl_code(const char **);
Term *pl_chars(Pl *, const char *, bool);
#endif
