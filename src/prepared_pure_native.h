#ifndef CETTA_PREPARED_PURE_NATIVE_H
#define CETTA_PREPARED_PURE_NATIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A prepared pure program's register code as native code (t-ISA emitted
 * by the in-house x86 emitter), for the programs over exact integers, truth
 * values, symbols and expressions built from them, whose calls select their
 * equation by patterns and scalar guards.
 *
 * The prepared machine (prepared_pure_machine.c) describes a program in the
 * view below, or refuses; this module lowers the view and runs it.  A run
 * answers what the register code answers, gives no answer where it gives
 * none, and declines wherever the register code would decline or a value
 * leaves the fragment (an integer result that is not a 64-bit word, a
 * comparison of two distinct expressions): the register code then runs. */

/* Shared policy only. The caller determines whether stepping, branch
 * order or other observations exclude whole-call native execution. */
typedef enum { PPN_AUTO_OFF, PPN_AUTO_WORK, PPN_AUTO_EAGER } PpnAutoMode;
PpnAutoMode ppn_auto_mode(void);
bool ppn_debug_enabled(void);

typedef enum {
    PPN_TYPE_UNKNOWN = 0,
    PPN_TYPE_INT,     /* a 64-bit word */
    PPN_TYPE_BOOL,    /* 0 or 1 */
    PPN_TYPE_TERM,    /* a term word, below */
} PpnType;

/* A term word: an integer of 63 bits (v << 1), a symbol (id << 3 | 1), a
 * truth value (b << 3 | 5), or an expression, the byte offset of its record
 * in the heap (a multiple of 8) | 3.  A record is its length n, then its n
 * elements' words.  A floating-point number is a record as well, whose header is
 * the length that no expression has, PPN_RECORD_FLOAT: so no pattern of an
 * expression or an atom takes it for one of these.  An image that only carries expressions may also return
 * a borrowed argument (its invocation-local index << 3 | 7).  Where the view
 * can open loans, the tag 7 marks a loan, the byte offset of its record | 7:
 * a term that the host keeps, see ppn_heap_loan. */
enum {
    PPN_WORD_SYMBOL = 1u, PPN_WORD_EXPRESSION = 3u, PPN_WORD_BOOL = 5u,
    PPN_WORD_BORROWED_ARGUMENT = 7u, PPN_WORD_LOAN = 7u,
};
#define PPN_RECORD_FLOAT (UINT64_C(1) << 62)
#define PPN_INT_WORD_MIN (-(INT64_C(1) << 62))
#define PPN_INT_WORD_MAX ((INT64_C(1) << 62) - 1)

static inline bool ppn_word_from_int(int64_t value, uint64_t *word) {
    if (value < PPN_INT_WORD_MIN || value > PPN_INT_WORD_MAX)
        return false;
    *word = (uint64_t)value << 1;
    return true;
}
static inline uint64_t ppn_word_from_symbol(uint32_t id) {
    return (uint64_t)id << 3 | PPN_WORD_SYMBOL;
}
static inline uint64_t ppn_word_from_bool(bool value) {
    return (uint64_t)value << 3 | PPN_WORD_BOOL;
}
static inline bool ppn_word_is_int(uint64_t word) { return (word & 1u) == 0u; }
static inline bool ppn_word_is_symbol(uint64_t word) { return (word & 7u) == PPN_WORD_SYMBOL; }
static inline bool ppn_word_is_bool(uint64_t word) { return (word & 7u) == PPN_WORD_BOOL; }
static inline bool ppn_word_is_expression(uint64_t word) {
    return (word & 7u) == PPN_WORD_EXPRESSION;
}
#ifdef CETTA_PREPARED_TERM_LOANS
static inline bool ppn_word_is_borrowed_argument(uint64_t word) {
    return (word & 7u) == PPN_WORD_BORROWED_ARGUMENT;
}
static inline uint64_t ppn_word_argument_index(uint64_t word) { return word >> 3u; }
#endif
static inline bool ppn_word_is_loan(uint64_t word) { return (word & 7u) == PPN_WORD_LOAN; }
static inline int64_t ppn_word_int(uint64_t word) { return (int64_t)word >> 1; }
static inline uint32_t ppn_word_symbol(uint64_t word) { return (uint32_t)(word >> 3); }
static inline bool ppn_word_bool(uint64_t word) { return (word >> 3) != 0u; }

/* A register of the current activation, or a literal: an integer or truth
 * value as such, or a term word (a symbol). */
typedef struct {
    bool literal;
    PpnType literal_type;
    uint32_t reg;
    int64_t value;
} PpnOperand;

typedef enum {
    PPN_MOVE = 0,     /* dst := a */
    PPN_BINARY,       /* dst := a op b */
    PPN_BUILD,        /* dst := the expression of args[first_arg, +argc) */
    PPN_MATCH,        /* a against match ops [first_op, +op_count), binding
                         locals; a mismatch continues at target, or gives no
                         answer where target is PPN_NO_TARGET */
    PPN_BRANCH,       /* a false: continue at target */
    PPN_BRANCH_BINARY,/* (a op b) false: continue at target */
    PPN_JUMP,         /* continue at target */
    PPN_CALL,         /* dst := callee(args) */
    PPN_TAIL_CALL,    /* answer callee(args) */
    PPN_RETURN,       /* answer a */
    PPN_FAIL,         /* no answer */
    PPN_DECLINE,      /* the register code declines */
    PPN_MARK,         /* record an independent observation at position */
    PPN_EXTEND,       /* build at one open result position, leaving field dst
                         for a root tail call after this group of extensions */
    PPN_PROTECT,      /* up to the matching RELEASE no answer continues at
                         target in this activation, whatever calls it comes
                         from; target is the code behind the RELEASE */
    PPN_RELEASE,      /* the value is there: the protection ends, and it
                         continues at target */
    PPN_OF_CLASS,     /* a value of the PpnClass op, or the run declines */
    PPN_ASK,          /* the host answers question `callee` about args: match
                         ops [first_op, +op_count) bind the words of its answer,
                         register i being word i; without an answer it continues
                         at target, or the run declines where target is
                         PPN_NO_TARGET */
} PpnKind;
enum { PPN_MARK_SLOTS = 2 };
#define PPN_NO_TARGET UINT32_MAX

/* Arithmetic, then comparisons.  REM is the truncating remainder (sign of
 * the dividend), FMOD the floor modulo (sign of the divisor), QUOT the quotient
 * rounded towards zero, DIV the quotient where it is an integer, and elsewhere it
 * declines; a zero divisor declines.  MIN and MAX give one of a and b, ABS the
 * absolute value of a.  EQ and the orders compare integers; SAME compares any two
 * values as atoms (two distinct expressions decline); SAME_TYPED is HE's
 * equality, which also checks that both values have one type: it is lowered
 * only over two integers or two truth values, or where the host computes it.  AND,
 * OR and XOR take two truth values, and NOT one, a.  KIND asks whether a is of one
 * of the kinds in b, an integer literal. */
typedef enum {
    PPN_ADD = 0, PPN_SUB, PPN_MUL, PPN_REM, PPN_FMOD, PPN_QUOT, PPN_DIV,
    PPN_MIN, PPN_MAX, PPN_ABS,
    PPN_EQ, PPN_SAME, PPN_SAME_TYPED, PPN_LT, PPN_GT, PPN_LE, PPN_GE,
    PPN_AND, PPN_OR, PPN_XOR, PPN_NOT,
    PPN_KIND_IN,
} PpnOp;
enum { PPN_KIND_INT = 1, PPN_KIND_SYMBOL = 2, PPN_KIND_EXPRESSION = 4, PPN_KIND_BOOL = 8 };

/* Scalar guards are shared by the entry interpreter and native code.
 * Both compare signed operands directly, including at the word limits. */
typedef struct PpnGuard {
    uint8_t op;
    bool truth;
    PpnOperand a, b;
} PpnGuard;

typedef enum {
    PPN_ORDER_INVALID, PPN_ORDER_EQ, PPN_ORDER_NE, PPN_ORDER_LT, PPN_ORDER_LE
} PpnOrder;
typedef struct {
    PpnOrder order;
    bool swap;
} PpnComparison;

static inline PpnComparison ppn_comparison(uint8_t op, bool truth) {
    switch (op) {
    case PPN_EQ: return (PpnComparison){truth ? PPN_ORDER_EQ : PPN_ORDER_NE, false};
    case PPN_LT: return (PpnComparison){truth ? PPN_ORDER_LT : PPN_ORDER_LE, !truth};
    case PPN_LE: return (PpnComparison){truth ? PPN_ORDER_LE : PPN_ORDER_LT, !truth};
    case PPN_GT: return (PpnComparison){truth ? PPN_ORDER_LT : PPN_ORDER_LE, truth};
    case PPN_GE: return (PpnComparison){truth ? PPN_ORDER_LE : PPN_ORDER_LT, truth};
    default: return (PpnComparison){0};
    }
}

static inline bool ppn_compare_integers(PpnComparison test, int64_t a, int64_t b) {
    switch (test.order) {
    case PPN_ORDER_EQ: return a == b;
    case PPN_ORDER_NE: return a != b;
    case PPN_ORDER_LT: return test.swap ? b < a : a < b;
    case PPN_ORDER_LE: return test.swap ? b <= a : a <= b;
    default: return false;
    }
}

typedef struct {
    uint8_t kind;   /* PpnKind */
    uint8_t op;     /* PpnOp, for BINARY and BRANCH_BINARY */
    bool returns;   /* a value instruction that answers for its body */
    /* BINARY, BRANCH_BINARY: where the code would decline at the operands or at
     * their result, the host answers question `callee` about a and b instead: the
     * value, or for a branch whether it is true (an answer). */
    bool hosted;
    uint8_t position; /* zero-based result of EXTEND or slot of MARK */
    uint32_t dst;
    uint32_t target;
    uint32_t callee;     /* a head */
    uint32_t first_arg;  /* args[first_arg, +argc), for calls and BUILD */
    uint32_t argc;
    uint32_t first_op;   /* match ops, for MATCH */
    uint32_t op_count;
    PpnOperand a, b;
} PpnCode;

/* A pattern as a program over match registers: an equation's arguments are
 * registers 0..arity-1, a MATCH's value register 0. */
typedef enum {
    PPN_MATCH_BIND = 0, /* local `operand` := register `source` */
    PPN_MATCH_ATOM,     /* register `source` equals `literal` */
    PPN_MATCH_EXPR,     /* register `source` is an expression of `length`
                           elements, which load into registers `operand`
                           onward */
    PPN_MATCH_SAME,     /* register `source` equals local `operand` */
} PpnMatchKind;

typedef struct {
    uint8_t kind;   /* PpnMatchKind */
    uint32_t source;
    uint32_t operand;
    uint32_t length;
    PpnOperand literal;
} PpnMatchOp;

#define PPN_MATCH_REGISTERS 64u
/* The most arguments a head of the fragment takes. */
#define PPN_MAX_ARITY 16u

/* A specialization records the symbol arguments that it uses as constants.
 * A zero position carries no symbol. All incoming calls to a specialized
 * body, including recursive calls, must agree on this projection. */
typedef struct {
    uint32_t arity;
    uint32_t id[PPN_MAX_ARITY];
} PpnSymbols;

static inline bool ppn_symbols_agree(const PpnSymbols *a, const PpnSymbols *b) {
    if (a->arity != b->arity) return false;
    for (uint32_t i = 0; i < a->arity; ++i)
        if (a->id[i] != b->id[i]) return false;
    return true;
}

typedef struct {
    uint32_t arity;
    uint32_t first_op;   /* match_ops[first_op, +op_count) over the arguments */
    uint32_t op_count;
    uint32_t first_code;
    uint32_t end_code;   /* exclusive body end */
    uint32_t registers;
    /* A scalar guard over the matched locals, when present. */
    bool guarded;
    PpnGuard guard;
    /* A failure-only body can still have typed callers. Join this
     * contribution with ordinary returns, never manufacture a return. */
    PpnType result_type;
} PpnEquation;

/* The value class a typed head asks of an argument, or owes for its answer,
 * as HE's cast decides it by kind: an integer is a Number, a truth value a
 * Bool; KNOWN is a value of some class (a parameter written as a type
 * variable).  A value outside the class declines, as the register code
 * does. */
typedef enum {
    PPN_CLASS_ANY = 0,
    PPN_CLASS_NUMBER,
    PPN_CLASS_BOOL,
    PPN_CLASS_KNOWN,
} PpnClass;

/* What a call answers that no equation takes. */
typedef enum {
    PPN_UNMATCHED_DECLINES = 0,
    PPN_UNMATCHED_FAILS,    /* it has no answer */
    PPN_UNMATCHED_ENTERS,   /* what the equation `unmatched_equation` does,
                               whose patterns bind the arguments; declines
                               where the head's other answers are no terms */
} PpnUnmatched;

typedef struct {
    uint32_t arity;
    uint32_t first_equation;
    uint32_t equation_count;
    /* A typed head: the class each argument must have on entry, and the
     * class its activation owes at return: `range`, or with
     * range_from_parameter the class of argument range_parameter.  A tail
     * call keeps the obligation of the activation it replaces. */
    uint8_t classes[PPN_MAX_ARITY];
    uint8_t range;
    bool range_from_parameter;
    uint32_t range_parameter;
    uint8_t unmatched;            /* PpnUnmatched */
    uint32_t unmatched_equation;  /* outside of every head's equations */
} PpnHead;

/* A heap of expression records, word by word. */
typedef struct {
    uint64_t *words;
    size_t len, cap;
} PpnHeap;

/* An expression record of `length` elements at the heap's end; its word. */
bool ppn_heap_expression(PpnHeap *heap, uint32_t length,
                         const uint64_t *elements, uint64_t *word_out);
/* An expression word's length and elements, or false. */
bool ppn_heap_read(const PpnHeap *heap, uint64_t word, uint32_t *length_out,
                   const uint64_t **elements_out);
/* A floating-point number's record, and the number of one, or false. */
bool ppn_heap_float(PpnHeap *heap, double value, uint64_t *word_out);
bool ppn_heap_floating(const PpnHeap *heap, uint64_t word, double *value_out);
void ppn_heap_free(PpnHeap *heap);

/* A term of the host by its NUMBER there, instead of a copy; its word.  The
 * record has two elements: the word of the opened term, 0 at first, and the
 * number as an integer. */
bool ppn_heap_loan(PpnHeap *heap, uint64_t number, uint64_t *word_out);
uint64_t ppn_heap_lent(const PpnHeap *heap, uint64_t word);
void ppn_heap_open(PpnHeap *heap, uint64_t loan, uint64_t expression);
/* The code looks at the loan NUMBER for the first time: its expression, whose
 * elements can be loans again.  False if the code must not see what it is:
 * then the run declines.  CONTEXT is that of the run's poll. */
typedef bool PpnOpen(void *context, PpnHeap *heap, uint64_t number, uint64_t *word_out);

/* The answer of the host to question NUMBER about OPERANDS, which are terms.  It
 * gives RESULTS a word for each that the code binds, and HEAP their expressions.
 * A run that has asked can still decline and then be made again in another way: a
 * question changes nothing that somebody could tell. */
typedef enum { PPN_ASKED_NONE = 0, PPN_ASKED_FOUND, PPN_ASKED_DECLINED } PpnAsked;
typedef PpnAsked PpnAsk(void *asker, PpnHeap *heap, uint32_t number,
                        const uint64_t *operands, uint64_t *results);

/* At collection, a private result has one missing field. The host can
 * retain the path from FIRST up to that field in a separate buffer.
 * The position is a word index in HEAP. Returning false leaves the
 * records in charge. A retained prefix belongs to this run alone and
 * must be discarded on failure, interruption or decline. */
typedef bool PpnCapturePrefix(void *context, const PpnHeap *heap,
                              uint64_t first, size_t field);

typedef struct {
    PpnCode *code;
    size_t code_len;
    PpnOperand *args;
    size_t arg_len;
    PpnMatchOp *match_ops;
    size_t match_op_len;
    PpnEquation *equations;
    size_t equation_len;
    PpnHead *heads;
    size_t head_len;
    uint32_t root_code;
    uint32_t root_end;
    uint32_t root_registers;
    uint32_t root_argument_base; /* entry argument i is root register base + i */
    uint32_t root_arguments;
    /* The entry arguments' types, as the host can supply them (INT where
     * every one is an integer, TERM where some are not). */
    PpnType root_argument_types[16];
    /* The records of the program's literal expressions, whose words its
     * operands hold: every run's heap begins with them. */
    PpnHeap constants;
    /* If the entry arguments can have loans.  The run carries them along and
     * opens one when it first looks at it.  Then the block that looks begins
     * again, so none may read a register that it has written over.  Each head
     * has one equation, which binds its arguments. */
    PpnOpen *open;
    /* What answers the questions of the code, if it has some, for ASKER. */
    PpnAsk *ask;
    void *asker;
    /* Some term can be a floating-point number.  Then SAME, which compares two numbers by
     * their values, is hosted. */
    bool floats;
    /* The most that the frames of a run may take, and its heap: with more it
     * declines.  0: a limit of this module. */
    size_t most_bytes;
    /* With a nonzero bound the host can resume between tail calls with
     * a prefix and new arguments. Zero keeps the result private until
     * the final call returns. Both modes observe most_bytes. */
    size_t piece_bytes;
    uint32_t piece_results; /* independently extensible components of the answer */
    /* A run without an answer declines: only the register code's host can tell
     * whether it is one. */
    bool none_declines;
    PpnCapturePrefix *capture_prefix; /* one private result, with no piece delivery */
} PpnView;

typedef struct PpnImage PpnImage;
#define PPN_ROOT_ENTRY UINT32_MAX

/* Lowers the view, or NULL with a reason. */
PpnImage *ppn_compile(const PpnView *view, char *why, size_t why_size);
void ppn_free(PpnImage *image);

/* The type the root's entry argument i takes, and the root's answer's. */
PpnType ppn_argument_type(const PpnImage *image, uint32_t i);

#ifdef CETTA_PREPARED_TERM_LOANS
/* Encode a reference to an expression the caller holds for this invocation.
 * The typed image must only transport that expression. The caller retains
 * the original value and resolves the index if it is returned. */
bool ppn_borrow_argument(const PpnImage *image, uint32_t head, uint32_t i, uint64_t *word_out);
#endif

/* A run: ppn_begin empties the image's heap but for the program's
 * constants and returns it; the host places the entry arguments'
 * expressions there; ppn_run runs the root; the answer's expressions are
 * read from the heap until the next ppn_begin. */
PpnHeap *ppn_begin(PpnImage *image);

/* The most bytes that the heap and the frames of the run just begun may take,
 * where that is less than what the view allows: with more it declines.  0: no
 * limit but the view's. */
void ppn_limit(PpnImage *image, size_t heap, size_t frames);

/* An image keeps the memory of a run for the next one, but after this no more
 * than most runs need. */
void ppn_rest(PpnImage *image);

/* How many calls and jumps the image's last run made, so that a host can weigh a
 * run that declined against the work of its own engine. */
uint64_t ppn_turns(const PpnImage *image);

/* Whether the image's last run reached a MARK for this observation. */
bool ppn_marked(const PpnImage *image, unsigned position);

/* Whether the image's last run declined because an integer left its 64 bits: the next
 * arguments may do. */
bool ppn_overflowed(const PpnImage *image);

/* Why the image's last run declined, for debugging. */
const char *ppn_declined(const PpnImage *image);

typedef enum {
    PPN_RUN_ANSWER = 0,
    PPN_RUN_EMPTY,
    PPN_RUN_DECLINED,
    PPN_RUN_INTERRUPTED,
    PPN_RUN_PIECE,
} PpnRunResult;

/* After PPN_RUN_PIECE, fill each open position with the corresponding
 * word. On return RESULTS holds the prefixes, with unchanged words for
 * positions passed through. The returned arguments share their heap. */
const uint64_t *ppn_finish_piece(PpnImage *image, uint64_t *results, uint32_t count);

/* Runs the root on its entry arguments, each in its type's representation
 * (an integer, 0 or 1, or a term word).  An answer is in the representation
 * of the root's type (*type_out).  poll, when not NULL, is called between
 * bounded slices of the run; its true interrupts it. */
PpnRunResult ppn_run(PpnImage *image, const uint64_t *arguments,
                     uint32_t argument_count, bool (*poll)(void *),
                     void *poll_context, uint64_t *value_out,
                     PpnType *type_out);

#ifdef CETTA_PREPARED_SCALAR_SLOTS
/* An entered tail call has the same typed arguments as a native head.
 * It owes its result directly to the host. A caller with another waiting
 * frame or an inherited return contract must continue in its own engine. */
PpnType ppn_head_argument_type(const PpnImage *image, uint32_t head, uint32_t i);
PpnRunResult ppn_run_tail(PpnImage *image, uint32_t head, const uint64_t *arguments,
                          uint32_t argument_count, bool (*poll)(void *),
                          void *poll_context, uint64_t *value_out, PpnType *type_out);
#endif

#endif
