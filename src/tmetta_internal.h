#ifndef CETTA_TMETTA_INTERNAL_H
#define CETTA_TMETTA_INTERNAL_H

#include "tmetta.h"
#include "abt.h"
#include "answer_storage.h"
#include "binding/frame_schema.h"
#include "call_outcome.h"
#include "library.h"
#include "native_handle.h"
#include "native_memory.h"
#include "u64_index.h"
#include <stdatomic.h>

typedef enum {
    TM_DATA, TM_CALL, TM_HOLD, TM_COPY_TERM, TM_RUN, TM_LET, TM_CHOICE, TM_FAIL,
    TM_COLLECT, TM_REFLECT, TM_SERIALIZE, TM_COUNT, TM_EMPTY, TM_MATCH,
    TM_LET_STAR, TM_CASE, TM_EQUAL, TM_TYPE, TM_MAP, TM_FILTER, TM_FOLDL, TM_IF, TM_CHECK, TM_UNIFY, TM_EFFECT, TM_FOLD, TM_DELAY, TM_FORCE, TM_NEW,
    TM_IN, TM_FIRST
} TmOpcode;

typedef enum { TM_ORDER_CANONICAL, TM_ORDER_ANY, TM_ORDER_INVALID } TmOrder;
typedef enum { TM_RESULT_VALUES, TM_HELD_TUPLE, TM_ALTERNATIVES } TmScatter;
typedef enum { TM_DEMAND_DEFAULT, TM_DEMAND_HELD, TM_DEMAND_VALUE } TmDemand;

static inline bool tm_capacity_failed(void) {
    return cetta_native_memory_failed && cetta_native_memory_failed();
}

typedef struct TmCode TmCode;
struct TmCode {
    TmOpcode op;
    bool compiled;
    bool lexical;
    bool contextual;
    bool authored;  /* a local equation selected before demanding the operands */
    TmScatter scatter;
    /* Authored operand positions, starting at one. Zero means no binder. */
    uint8_t binding;
    TmOrder order;
    Atom *source;
    TmCode *head;
    TmCode **children;
    uint32_t arity;
    /* Each let* binding or case arm has the same lexical schema as let. */
    TmCode **clauses;
    uint32_t clause_count;
    BindingsFrameSchema *schema;
    Atom *pattern;
    bool local;  /* tm_local_pattern holds of the pattern */
    VarId *bound_names;
    Atom **quote_slots;
    TmCode *allocated_next;
    /* The space of the module whose text this is, NULL for a program's.
     * SHARED: the word called is no module's name.  It is data in that
     * text, whatever the program defines. */
    const Space *home;
    bool shared;
    bool names_module;  /* a lambda whose text calls such a word */
    /* The names in the pattern of a match, all of a collection, that are
     * written in that collection only: nobody can ask an answer for them.
     * Where the same match stands in another place too, it has none. */
    VarId *own_names;
    uint32_t own_count;
    bool names_read;   /* own_names is that of at least one place */
    bool names_asked;
    uint32_t marked;
};

typedef struct {
    SymbolId head;
    Atom *type;
    BindingsFrameSchema *schema;
    TmDemand *parameters;
    uint32_t count;
    bool dependent;
    uint32_t next;  /* a program's next declaration of the same head, or UINT32_MAX */
} TmDeclaration;

typedef struct {
    SymbolId head;  /* tm_equation_head of the left side */
    uint64_t publication;
    Atom *left;
    TmCode *body;
    BindingsFrameSchema *schema;
    bool scalar_pattern;
    /* The left side is well scoped and all its names are its own. */
    bool local;
    const Space *home;  /* the space of the module it is written in, or NULL */
    bool names_head;  /* its head is a name, applied to one or more lists */
    /* A bijection from lexical slots to operands for a linear variable
     * head. Constants, repeated variables and hidden slots need matching. */
    uint32_t *projection;
} TmEquation;

/* Leaves whose whole value is available to the first-order matcher.
 * Opaque resources and structured terms use the general path. */
static inline bool tm_scalar_leaf(const Atom *atom) {
    if (atom->kind == ATOM_SYMBOL) return true;
    if (atom->kind != ATOM_GROUNDED) return false;
    return atom->ground.gkind == GV_INT || atom->ground.gkind == GV_BOOL ||
        atom->ground.gkind == GV_FLOAT || atom->ground.gkind == GV_STRING;
}

typedef struct {
    SymbolId head;
    size_t ordinal;
} TmEquationKey;

typedef struct TmStrategy {
    SymbolId head;
    Atom *declaration;
    uint32_t arity, demanded;
    bool capture;  /* close the other operands as computations */
    uint32_t *order;
    Atom *error;
    struct TmStrategy *next;
} TmStrategy;

/* Declarations or equations as written, in the order written. */
typedef struct TmStatement {
    Atom *atom;
    uint64_t publication;
    struct TmStatement *next;
} TmStatement;

typedef struct {
    TmStatement *first, *last;
    size_t len;
} TmStatements;

/* The built-in binders and those that the texts of a program declare. They
 * decide how each of its texts is read. */
typedef struct TmSignature {
    Arena arena;
    TmStatements declared;
    struct TmFields *fields;
    AbtSignature binders;
    /* When present, the complete mixed declaration. Indexed operations
     * use its fixed fields and named scopes retain their own binders. */
    AbtSignature mixed;
    Atom *error;
    _Atomic size_t refs;
} TmSignature;

/* What a space says in its atoms FIRST to END. It is read once under one
 * signature, and every program with that text shares it. The text of a
 * single evaluation has no space, nor has the built-in one. */
typedef struct TmText {
    bool relay;
    SpaceTheoryToken token;
    CettaIndex first, end;
    const Space *home;  /* the space of the module it is written in, or NULL */
    TmSignature *signature;
    Arena arena;
    TmStatements arrows, families, binders, strategies, rules;  /* as written */
    TmCode *allocated;
    TmCode **code_by_source;
    size_t code_count, code_capacity;
    uint32_t marking;  /* the last walk of tm_mark_collections */
    struct RelayDeclaration *math_declarations;
    /* What they were last admitted as, after the texts before this one. */
    struct RelayAdmission *admission;
    TmDeclaration *declarations;
    uint32_t declaration_count;
    TmEquation *equations;
    size_t len;
    Atom *error;
    _Atomic size_t refs;
} TmText;

typedef struct TmProgram {
    SpaceTheoryToken token;
    bool relay;
    /* In the order in which declarations hold: the built-in text, that of
     * each module the space links, and from OWN on what the space says
     * itself, as far as it did at READ. */
    TmText **texts;
    uint32_t text_count, own;
    SpaceReadToken read;
    /* One adaptive entry per theory. Access is serialized by the
     * evaluation runtime, like the mutable register image it owns. */
    struct RelayImage *auto_method;
    struct RelayPureCache *pure_cache;
    struct RelayAdmission *admission;
    Arena arena;
    TmSignature *signature;
    AbtSignature binders, mixed;  /* the signature's */
    Atom *error;
    /* The space's equations, then those of each module. */
    const TmEquation **equations;
    uint32_t *visits;
    TmEquationKey *by_head;
    size_t len;
    CettaU64Index overrides;  /* default Relay operations defined in this space */
    CettaU64Index declaration_index;
    TmDeclaration *declarations;
    uint32_t declaration_count;
    /* Some function has an operand or a result that is held against its type.
     * Only such a one can wait for the declaration of another. */
    bool checks_values;
    TmStrategy *strategies;
    _Atomic size_t refs;
} TmProgram;

static inline bool tm_program_matches(const TmProgram *program, bool relay,
                                      SpaceTheoryToken token) {
    return program && program->relay == relay && space_theory_token_cacheable(token) &&
           space_theory_token_eq(program->token, token);
}

struct CettaTmettaRuntime {
    TmProgram *cached_program;
    TmProgram *previous_program;
    TmProgram *bare_program;
    /* The text last read of each linked module, and the built-in one. */
    TmText **texts;
    uint32_t text_count, text_cap;
    pthread_mutex_t mutex;
    /* The capture world: identities that stored occurrences keep, in their own
     * namespace, and the knowledge committed about them. */
    CettaFrameIdentityScope capture_scope;
    CettaFrameIdentity capture_epoch;
    bool captured;  /* Some identity was captured. */
    Arena knowledge;
    Bindings captures;
    /* The complete schema of an opened frame of k slots, indexed by k. */
    BindingsFrameSchema **slot_schemas;
    uint32_t slot_schema_cap;
};

typedef struct TmScope {
    BindingsFrameSchema *schema;
    const VarId *keys;
    Atom **slots;
    CettaFrameIdentity identity;
    struct TmCollector *collector;
    /* Text entered at run time. It can name variables of other frames. */
    Atom *entered;
    struct TmScope *parent;
    struct TmScope *allocated_next;
} TmScope;

typedef struct TmAnswers {
    AnswerBank bank;
    CettaAnswerStorage *storage;
    CettaAnswerStorageAccount *account;
    CettaFrameIdentity *local_frames;
    size_t local_frame_count;
    struct TmAnswers *backing;
    _Atomic size_t references;
    bool ordered;
} TmAnswers;

/* Inlined, so that the length of the literal is a constant. */
static inline __attribute__((always_inline)) bool tm_named(const Atom *atom, const char *name) {
    return atom && atom->kind == ATOM_SYMBOL &&
        symbol_eq_cstr(g_symbols, atom_symbol_current_id(atom), name);
}
TmDemand tm_type_demand(const Atom *type);
const TmDeclaration *tm_declaration(const TmProgram *program, const Atom *head);
bool tm_same_typing_context(const TmProgram *before, const TmProgram *after);
SymbolId tm_equation_head(const Atom *term);
void tm_note_open_equation_heads(SpaceTheoryReads *reads);
void tm_equation_range(const TmProgram *program, SymbolId head,
    size_t *begin, size_t *end);
/* Narrow a single head range in AFTER to the inserted occurrences
 * when all earlier equations and their relative order are preserved. */
bool tm_equation_insertion(const void *before, const void *after,
    size_t *begin, size_t *end);
TmOpcode tm_expression_opcode(const Atom *source, bool relay);
bool tm_relay_default(TmOpcode op, const Atom *head);
static inline uint64_t tm_call_key(SymbolId head, uint32_t arity) {
    return ((uint64_t)arity << 32) | head;
}
bool tm_local_pattern(const Atom *pattern);
TmCode *tm_compile_in(TmText *text, const Space *home, Atom *source);
bool tm_mark_collections(TmText *text, TmCode *root, const Atom *left, const Atom *source);
/* Whether TEXT calls a word that is no module's name and no operation. */
bool tm_calls_shared_word(const Atom *text);
TmCode *tm_compile(TmText *text, Atom *source);
bool tm_lexical_inputs(Atom *term, VarId *variables, uint32_t *count);
void tm_text_dispose(TmText *text);
TmProgram *tm_program(CettaLibraryContext *context, Space *space);
TmProgram *tm_bare_program(CettaLibraryContext *context);
void tm_program_retain(TmProgram *program);
void tm_program_release(TmProgram *program);
struct CettaTmettaRuntime *tm_runtime(CettaLibraryContext *context);
BindingsFrameSchema *tm_schema(Atom *source);
void tm_relay_image_drop(struct RelayImage *entry);
void tm_relay_pure_drop(struct RelayPureCache *cache);
bool tm_handle_value(const Atom *value);
TmAnswers *tm_answers_get(CettaLibraryContext *context, Atom *value);
Atom *tm_answers_publish(CettaLibraryContext *context, Arena *output,
    const AnswerBank *bank, const CettaIndex *order, bool ordered,
    const CettaFrameIdentity *local_frames, size_t local_frame_count);
int tm_answers_canonical_order(CettaLibraryContext *context, Arena *arena,
    const TmAnswers *answers, CettaIndex *order);
int tm_answers_closed_values(Arena *arena, const TmAnswers *answers, Bindings *caller,
                            Atom **values);
int tm_answers_equal(CettaLibraryContext *context, Arena *arena, Bindings *caller,
    Atom *left, Atom *right, bool *equal);
int tm_answer_open(Arena *arena, const AnswerRecord *record, Bindings *caller,
    Atom **value);
bool tm_is_sequence_operation(SymbolId head, uint32_t arity);
bool tm_answers_project(CettaLibraryContext *context, Arena *arena, SymbolId head,
    Atom *const *arguments, uint32_t arity, Atom *source, Bindings *caller,
    CettaCallOutcome *outcome);

#endif
