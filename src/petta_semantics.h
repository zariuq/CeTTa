#ifndef CETTA_PETTA_SEMANTICS_H
#define CETTA_PETTA_SEMANTICS_H

#include <stdatomic.h>

#include "atom.h"
#include "grounded.h"
#include "match.h"
#include "search_machine.h"
#include "generated/cetta_execution_contracts.generated.h"

struct Space;

typedef enum {
    PETTA_FORM_NONE = 0,
    PETTA_FORM_TEST,
    PETTA_FORM_IF,
    PETTA_FORM_PROGN,
    PETTA_FORM_PROG1,
    PETTA_FORM_FOLDALL,
    PETTA_FORM_FORALL,
    PETTA_FORM_MAPLIST,
    PETTA_FORM_MAP_ATOM,
    PETTA_FORM_FOLDL,
    PETTA_FORM_ID,
    PETTA_FORM_APPEND,
    PETTA_FORM_CONS,
    /* PeTTa's CLP(FD) functions and reified comparisons (petta_clpfd.h). */
    PETTA_FORM_INTEGER_CONSTRAINT,
    PETTA_FORM_STREAM_UNIQUE,
    PETTA_FORM_STREAM_ALPHA_UNIQUE,
    PETTA_FORM_STREAM_UNION,
    PETTA_FORM_STREAM_INTERSECTION,
    PETTA_FORM_STREAM_SUBTRACTION,
    PETTA_FORM_LENGTH,
    PETTA_FORM_MSORT,
    PETTA_FORM_FIRST_FROM_PAIR,
    PETTA_FORM_SECOND_FROM_PAIR,
    PETTA_FORM_IS_VAR,
    PETTA_FORM_IS_GROUND,
    PETTA_FORM_IS_EXPR,
    PETTA_FORM_IS_SPACE,
    PETTA_FORM_IS_MEMBER,
    PETTA_FORM_IS_ALPHA_MEMBER,
    PETTA_FORM_ALPHA_UNIQUE,
    PETTA_FORM_LIST_TO_SET,
    PETTA_FORM_EXCLUDE_ITEM,
    PETTA_FORM_REPRA,
    PETTA_FORM_SREAD,
    PETTA_FORM_BIND_STATE,
    PETTA_FORM_GET_STATE,
    PETTA_FORM_CHANGE_STATE,
    PETTA_FORM_NEW_STATE,
    PETTA_FORM_CALL,
    PETTA_FORM_EVAL,
    PETTA_FORM_REDUCE,
    PETTA_FORM_PREDICATE,
    PETTA_FORM_TRANSLATE_PREDICATE,
    PETTA_FORM_IMPORT_PROLOG_FUNCTION,
    PETTA_FORM_PROCESS_METTA_STRING,
    PETTA_FORM_CALL_PREDICATE,
    PETTA_FORM_ASSERTA_PREDICATE,
    PETTA_FORM_ASSERTZ_PREDICATE,
    PETTA_FORM_RETRACT_PREDICATE,
    PETTA_FORM_TABLED,
    PETTA_FORM_TABLED_LATTICE,
    PETTA_FORM_ADD_TRANSLATOR_RULE,
    PETTA_FORM_REMOVE_TRANSLATOR_RULE,
    PETTA_FORM_CUT,
    PETTA_FORM_CATCH,
    PETTA_FORM_LAMBDA,
    PETTA_FORM_LET,
    PETTA_FORM_CHAIN,
    PETTA_FORM_TRACE,
    PETTA_FORM_VALUE_LET,
    /* PeTTa's short-circuit operators, lowered to if. */
    PETTA_FORM_AND_THEN,
    PETTA_FORM_OR_ELSE,
} PeTTaForm;

/* Elaborate an already classified authored control occurrence. PeTTa's
 * value-binding spelling has the same operand layout; its matching demand
 * remains the caller's policy. No evaluation or source authority is inferred. */
CettaControlOperationPlan petta_semantics_elaborate_control(
        SymbolId head, PeTTaForm form, CettaExprLen arity);

/* Native source admission precedes this layout. Live declarations may still
 * hold arguments; neither the body tag nor the range grants demand authority. */
CettaInvocationPlan petta_semantics_elaborate_invocation(
        SymbolId head, PeTTaForm form, CettaExprLen arity);

CettaComputationPlan petta_semantics_elaborate_computation(
        SymbolId head, PeTTaForm form, CettaExprLen arity);


typedef struct {
    bool known;
    bool exact;
    bool larger;
    bool smaller;
} PeTTaNamedArity;

static inline PeTTaNamedArity petta_named_arity_join(
    PeTTaNamedArity a, PeTTaNamedArity b) {
    return (PeTTaNamedArity){
        .known = a.known || b.known, .exact = a.exact || b.exact,
        .larger = a.larger || b.larger, .smaller = a.smaller || b.smaller,
    };
}

/* Whether the application is a value that waits for more inputs. */
static inline bool petta_named_arity_waits(PeTTaNamedArity arity) {
    return arity.known && !arity.exact && (arity.larger || !arity.smaller);
}

/* PeTTa has two distinct library-reference constructors.  Standard members
 * are resolved only through the language library overlay; rooted members are
 * resolved only through the named registered package root. */
typedef enum {
    PETTA_LIBRARY_REFERENCE_NONE = 0,
    PETTA_LIBRARY_REFERENCE_STANDARD,
    PETTA_LIBRARY_REFERENCE_ROOTED,
} PeTTaLibraryReferenceKind;

typedef struct {
    PeTTaLibraryReferenceKind kind;
    const char *root;
    const char *member;
} PeTTaLibraryReference;

/* PeTTa exposes SWI's ordered dynamic library_path/1 relation through the
 * Predicate boundary.  These are sequence edits, not map updates: duplicate
 * path occurrences and their authored order remain observable to library/3. */
typedef enum {
    PETTA_LIBRARY_PATH_EFFECT_NONE = 0,
    PETTA_LIBRARY_PATH_EFFECT_PREPEND,
    PETTA_LIBRARY_PATH_EFFECT_APPEND,
    PETTA_LIBRARY_PATH_EFFECT_RETRACT_FIRST,
} PeTTaLibraryPathEffectKind;

typedef struct {
    PeTTaLibraryPathEffectKind kind;
    const char *path;
} PeTTaLibraryPathEffect;

/* A table-incarnation-identified snapshot of PeTTa's authored cons head.
 * Classifications are exact only while `petta_semantics_cons_shape_facts_current`
 * holds.  Conservative discriminators must treat a stale snapshot as unknown. */
typedef struct {
    const SymbolTable *symbol_table;
    uint64_t symbol_table_instance_id;
    SymbolId cons;
} PeTTaConsShapeFacts;

bool petta_semantics_cons_shape_facts(PeTTaConsShapeFacts *facts);
bool petta_semantics_cons_shape_facts_current(
    const PeTTaConsShapeFacts *facts);

static inline bool petta_semantics_facts_is_open_cons_value(
    const PeTTaConsShapeFacts *facts, const Atom *atom) {
    return facts && atom &&
           atom->kind == ATOM_EXPR && atom->expr.len == 3u &&
           atom->expr.elems[0] &&
           atom_is_internal_tag(
               atom->expr.elems[0],
               CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
}

static inline bool petta_semantics_facts_is_cons_constraint(
    const PeTTaConsShapeFacts *facts, const Atom *atom) {
    return petta_semantics_facts_is_open_cons_value(facts, atom) ||
           (facts && facts->cons != SYMBOL_ID_NONE && atom &&
            atom->kind == ATOM_EXPR && atom->expr.len == 3u &&
            atom->expr.elems[0] &&
            atom->expr.elems[0]->kind == ATOM_SYMBOL &&
            atom_symbol_current_id(atom->expr.elems[0]) == facts->cons);
}

/* The form of a word of PeTTa, whatever language runs. */
PeTTaForm petta_semantics_table_form(SymbolId head);
/* The form of a word in the running language: in HE a word of PeTTa's that HE
 * does not have is the program's own and has none. */
PeTTaForm petta_semantics_form(SymbolId head);
/* The argument of FORM that is evaluated as a body of its own, 0 for none:
 * a cut in there commits nothing outside.  What once, collapse, catch and
 * eval evaluate is one, and so is a transaction, what holds a mutex, the
 * branches of hyperpose, what forall tries, the conditions of a transform,
 * the body of a lambda and the body written for the items of a list. */
CettaExprIndex petta_semantics_own_body(const Atom *form);
/* Whether a cut that commits the body CODE stands in may be written in it,
 * or it has more than LIMIT expressions to look through. */
bool petta_semantics_may_cut(const Atom *code, uint32_t limit);
/* Whether an application of head to nargs arguments is read as its special
 * form: a special form is syntax only at the arities SWI-PeTTa's translator
 * reads (translate_expr), and at any other it is an ordinary application of
 * its name.  True for every other head. */
bool petta_semantics_special_form_reads(SymbolId head, CettaExprLen nargs);

/* A special form of PeTTa is syntax only where it is written.  Reached at
 * run time -- as the value of a variable or expression head, or as the head
 * of the application a `reduce` dispatches -- it is a value: the arguments
 * are evaluated first, and the application is data, unless PeTTa also
 * defines a function of that name, which is called on the values.  Any other
 * head is ordinary: its written call already evaluates its arguments and
 * calls it, so where it is written and where it is reached agree. */
typedef enum {
    PETTA_RUNTIME_HEAD_ORDINARY = 0,
    PETTA_RUNTIME_HEAD_DATA,
    PETTA_RUNTIME_HEAD_FUNCTION,
} PeTTaRuntimeHead;

PeTTaRuntimeHead petta_semantics_runtime_head(SymbolId head);
/* Internal host-dispatch classification; it does not change the public
 * ordinary/data/function meaning of a name when a library is unavailable. */
bool petta_semantics_native_library_head(SymbolId head);
PeTTaForm petta_semantics_form_and_native_library(
    SymbolId head, bool *native_library_out);
PeTTaNamedArity petta_semantics_named_arity(
    struct Space *space, Arena *scratch, Atom *head,
    CettaExprLen supplied, unsigned admitted_forms);
Atom *petta_semantics_function_overapplication_error(
    Arena *arena, Atom *head,
    const CettaExprLen *known_input_arities,
    size_t known_arity_count, CettaExprLen actual_input_arity);
bool petta_semantics_boolean_relation_arity(
    SymbolId head, uint32_t *arity);

/* Operations that read only the size of their one argument, so that a
 * collection only they consume may be represented by its count: PeTTa's
 * `length`, which is a form, and `size-atom` and `size`, which are grounded
 * operations the language profile may withhold. */
typedef enum {
    PETTA_COUNT_CONSUMER_NONE = 0,
    PETTA_COUNT_CONSUMER_FORM,
    PETTA_COUNT_CONSUMER_BUILTIN,
} PeTTaCountConsumer;
PeTTaCountConsumer petta_semantics_count_consumer(SymbolId head);
/* What CALL does with its element ARGUMENT in SPACE's program: held, unless it
 * certainly runs.  A counting operation that is held shows its reader the
 * collection itself. */
CettaArgumentUse petta_semantics_argument_use(
    struct Space *space, const Atom *call, CettaExprIndex argument);
/* The same in HE, where the types a head declares say which arguments run. */
CettaArgumentUse petta_semantics_typed_argument_use(
    struct Space *space, const Atom *call, CettaExprIndex argument);
/* `(== () (R (once (match S P T))))`, in either order, where `R` is
 * `reify`, `collapse` or `primary_reify`: the equality observes only whether
 * the match has an atom, which the search machine may answer by membership.
 * The shape is syntactic; the machine decides the rest when it runs. */
bool petta_semantics_match_existence_observer_shape(
    const Atom *expression, SymbolId primary_reify);
/* An existence observer in any of its spellings: `(== () R)` or
 * `(== R ())`, R `(reify (once M))` or `(reify M)`; `(== (size-atom R) 0)`
 * or `(== 0 (size-atom R))`; and each with `!=`, which observes the
 * negation.  M is `(match S P T)`; a collection of M's answers is empty
 * exactly when M has no atom, whatever its template answers. */
typedef struct {
    CettaExprIndex observed;   /* the side holding the reification */
    bool counted;              /* the side is (size-atom R), the other 0 */
    bool once;                 /* R reifies (once M) */
    bool negated;              /* the comparison is `!=` */
    const Atom *match;
} PeTTaExistenceView;
bool petta_semantics_existence_view(const Atom *expression,
                                    SymbolId primary_reify,
                                    PeTTaExistenceView *view);
bool petta_semantics_intrinsic_partial_arity(
    SymbolId head, CettaExprLen *arity);

/*
 * PeTTa follows SWI's truth atoms.  The generated reader intentionally keeps
 * lower-case `true` and `false` as symbols, so truth interpretation belongs
 * to the language policy rather than to the syntax projection.
 */
bool petta_semantics_truth_value(const Atom *atom, bool *value);
Atom *petta_semantics_boolean_value(Arena *arena, bool value);
/* PeTTa's metatype of a symbol, as SWI-PeTTa's get-metatype/2 gives it:
 * Grounded for a truth value and for a registered function (fun/1), which
 * is one of SWI-PeTTa's registered builtins or, when `registered`, a
 * function the program defines; Symbol for any other symbol, a token
 * included. */
Atom *petta_semantics_symbol_metatype(Arena *arena, SymbolId symbol,
                                      bool registered);
/* Whether SWI-PeTTa registers `symbol` as a builtin function (fun/1) when
 * it loads. */
bool petta_semantics_registered_builtin(SymbolId symbol);
/* The registered builtins' names, in registration order. */
size_t petta_semantics_registered_builtin_count(void);
const char *petta_semantics_registered_builtin_name(size_t index);

/* PeTTa's function table, fun/1, as the program has edited it through the
 * embedded Prolog (translatePredicate's retractall(fun(F)), assertz(fun(F))):
 * the names CeTTa treats as functions that the program has taken out of it,
 * sorted.  Each is plain data from then on, its arguments evaluated as a
 * data head's are, until the program puts it back; a name PeTTa's
 * translator reads as its own syntax (let, match, superpose, ...) keeps its
 * form, as the translator reads those before it consults fun/1. */
typedef struct {
    size_t count;
    SymbolId heads[];
} PeTTaWithdrawnFunctions;
typedef _Atomic(PeTTaWithdrawnFunctions *) PeTTaFunctionTable;
/* The table this thread reads: its language context's (NULL: none). */
void petta_semantics_select_function_table(PeTTaFunctionTable *table);
extern __thread PeTTaFunctionTable *g_petta_function_table
    __attribute__((visibility("hidden")));

static inline PeTTaWithdrawnFunctions *petta_semantics_withdrawn_functions(void) {
    return g_petta_function_table
        ? atomic_load_explicit(g_petta_function_table, memory_order_acquire) : NULL;
}

bool petta_semantics_withdrawn_function_search(
    const PeTTaWithdrawnFunctions *withdrawn, SymbolId head);
bool petta_semantics_translator_syntax_head(SymbolId head);

static inline bool petta_semantics_function_withdrawn(SymbolId head) {
    const PeTTaWithdrawnFunctions *withdrawn = petta_semantics_withdrawn_functions();
    return __builtin_expect(withdrawn != NULL, 0) && head != SYMBOL_ID_NONE &&
        petta_semantics_withdrawn_function_search(withdrawn, head);
}

static inline bool petta_semantics_call_withdrawn(SymbolId head) {
    return petta_semantics_function_withdrawn(head) &&
        !petta_semantics_translator_syntax_head(head);
}

bool petta_semantics_withdraws_read_head_slow(
    const PeTTaWithdrawnFunctions *withdrawn, const SymbolId *heads,
    uint32_t count, bool complete);

static inline bool petta_semantics_withdraws_read_head(
        const SymbolId *heads, uint32_t count, bool complete) {
    const PeTTaWithdrawnFunctions *withdrawn = petta_semantics_withdrawn_functions();
    return __builtin_expect(withdrawn != NULL, 0) &&
        petta_semantics_withdraws_read_head_slow(withdrawn, heads, count, complete);
}
/* A definition at this exact input arity collides with a static predicate
 * in the reference prelude. Dynamic classifiers remain extensible. */
bool petta_semantics_static_builtin_definition(
    SymbolId symbol, CettaExprLen input_arity);
/* A definition at this exact input arity takes the place of the builtin:
 * a merge sort may be called msort. */
bool petta_semantics_definition_replaces_builtin(
    SymbolId symbol, CettaExprLen input_arity);

/* The builtins that a definition replaces, one name and arity after the
 * other; false behind the last. */
bool petta_semantics_replaceable_builtin(
    uint32_t index, SymbolId *symbol, CettaExprLen *input_arity);
Atom *petta_semantics_builtin_definition_error(
    Arena *arena, SymbolId symbol, CettaExprLen input_arity);

/* Whether SWI-PeTTa registers `symbol` as a builtin function, and if so the
 * input arities its registration records for it (arity/2), as a bit mask:
 * bit n for n arguments.  A registered name may have none. */
bool petta_semantics_registered_builtin_arities(SymbolId symbol,
                                                uint16_t *arities);
/* The answer of the rewrites of HEAD that carry a weight. */
PeTTaNamedArity petta_semantics_weighted_named_arity(
    Space *space, SymbolId head, CettaExprLen supplied);
/* A registered name's answer about an application to `supplied` arguments:
 * known, and exact, larger or smaller by its recorded arities. */
PeTTaNamedArity petta_semantics_registered_named_arity(
    uint16_t arities, CettaExprLen supplied);
Atom *petta_semantics_success_value(Arena *arena);
bool petta_semantics_library_reference(
    const Atom *atom, PeTTaLibraryReference *reference);
/* (str json) is a batch of literal import specifications; (library str)
 * remains one descriptor. No member is evaluated to discover an import. */
bool petta_semantics_import_batch(const Atom *atom,
    Atom *const **members, CettaExprLen *count);
bool petta_semantics_library_path_effect(
    const Atom *atom, PeTTaLibraryPathEffect *effect);

/*
 * PeTTa list patterns use `(cons Head Tail)` relationally.  A native
 * expression is the list carrier: its first element is Head and the
 * remaining expression is Tail.  Matching is iterative, bidirectional, and
 * rolls the supplied builder back to its entry mark on failure.
 */
bool petta_semantics_is_cons_constraint(const Atom *atom);
bool petta_semantics_is_open_cons_value(const Atom *atom);
Atom *petta_semantics_open_cons_value(
    Arena *arena, Atom *head, Atom *tail);
/* Whether Tail is a complete flat list, so that [Head|Tail] is the flat
 * expression with Head before Tail's elements. */
bool petta_semantics_cons_tail_is_flat_list(const Atom *tail);
/* [Head|Tail] as a value: onto a complete flat list it is that list with
 * Head prepended, in amortized constant time; onto anything else, an open
 * tail included, it is a cell. */
Atom *petta_semantics_cons_value(Arena *arena, Atom *head, Atom *tail);
/* The same onto a tail that may be a chain of cells: once the chain ends in
 * a complete list, the result is flat, at the cost of the chain's cells. */
Atom *petta_semantics_cons_onto_list(Arena *arena, Atom *head, Atom *tail);
/* CeTTa's term-language natives write a sequence (cons Head Tail) ... nil
 * with one constructor, and PeTTa has two values that print so.  Export
 * spells the cells of a value as such terms (a complete list as its flat
 * expression); import gives each (cons Head Tail) of a term back as the
 * value PeTTa's cons builds from its parts.  Each shares what it leaves
 * unchanged, and returns NULL only when allocation fails. */
Atom *petta_semantics_term_export(Arena *arena, Atom *atom);
Atom *petta_semantics_term_import(Arena *arena, Atom *atom);
/* A list value or a list pattern with a rest as its chain of cells. */
Atom *petta_semantics_flat_list_spine(
    Arena *arena, Atom *flat_list);
/* Whether any open-cons carrier has been built in this process: until one
 * has, no value holds one.  Read on every unification, so inline. */
extern atomic_bool g_petta_open_cons_built;
static inline bool petta_semantics_open_cons_built(void) {
    return atomic_load_explicit(&g_petta_open_cons_built,
                                memory_order_relaxed);
}

/*
 * Iterate the logical elements of either a flat expression or a closed
 * internal open-cons chain.  The cursor never exposes the open-cons carrier
 * fields themselves.  An unbound or non-expression tail is INVALID rather
 * than a truncated list.
 *
 * Positive: `(open-cons a (open-cons b (c)))` yields a, b, c, END.
 * Negative: `(open-cons a $tail)` yields a, INVALID.
 */
typedef enum {
    PETTA_LOGICAL_LIST_ITEM = 0,
    PETTA_LOGICAL_LIST_END,
    PETTA_LOGICAL_LIST_INVALID,
} PeTTaLogicalListStep;

typedef struct {
    Atom *rest;
    CettaExprIndex flat_index;
    /* One past the last element of the flat tail: its length, or for a list
     * pattern [x... | r] the index of r, which the walk continues into. */
    CettaExprIndex flat_end;
    bool in_flat_tail;
    bool invalid;
    /* At END: the list ended in a list value (the list kind), not in an
     * expression. */
    bool end_list_kind;
} PeTTaLogicalListCursor;

void petta_semantics_logical_list_cursor_init(
    PeTTaLogicalListCursor *cursor, Atom *list);
PeTTaLogicalListStep petta_semantics_logical_list_cursor_next(
    PeTTaLogicalListCursor *cursor, Atom **item);
/* PeTTa's is_list/1: a flat expression, or cells ending in one or in a
 * list value, read through the list patterns they pass. */
bool petta_semantics_is_closed_list(Atom *atom);
/* Whether PeTTa runs `head` as the language's type-pure grounded operation.
 * A PeTTa form whose spelling such an operation shares, as `sort-atom`
 * shares HE's, takes the dialect's own evaluation instead. */
static inline bool petta_semantics_grounded_type_pure(SymbolId head) {
    return grounded_op_is_type_pure(head) &&
        petta_semantics_form(head) == PETTA_FORM_NONE;
}
/* Grounded spellings whose arithmetic meaning PeTTa does not define. An
 * unregistered occurrence remains data; an authored function still runs. */
static inline bool petta_semantics_grounded_undefined(SymbolId head) {
    return head == g_builtin_syms.op_floor_div ||
        head == g_builtin_syms.numeric_eq;
}
/* PeTTa's `=alpha` and `==`: tests whose answer is fixed by their
 * arguments' structure up to a consistent renaming of the variables in
 * them, which they neither bind nor show. */
static inline bool petta_semantics_structural_test(SymbolId head) {
    return head == g_builtin_syms.alpha_eq || head == g_builtin_syms.op_eq;
}
/* The search machine owns both numeric extrema, including their nested
 * occurrences. Their arithmetic bodies remain in the machine. */
static inline bool petta_semantics_numeric_extremum(SymbolId head) {
    return head == g_builtin_syms.petta_min ||
           head == g_builtin_syms.petta_max;
}
/* The elements of a closed list as one flat expression, or as a list value
 * when its cells end in one: `list` itself when it is flat, NULL when its
 * cells end in a non-list or an unbound tail. */
Atom *petta_semantics_closed_list(Arena *arena, Atom *list);
/* The elements of the list `value` spells, in order, whatever its form: a
 * list value, an expression, cons cells, or a list pattern with a rest, each
 * ending in the next.  `end` is where the walk stopped when the list is not
 * proper: a variable (a partial list, a variable alone among them), another
 * atom (an improper one), or VALUE itself, which is no list. */
typedef enum {
    PETTA_LIST_WALK_PROPER = 0,
    PETTA_LIST_WALK_PARTIAL,
    PETTA_LIST_WALK_IMPROPER,
    PETTA_LIST_WALK_NONE,
    PETTA_LIST_WALK_CAPACITY,
} PeTTaListWalk;
PeTTaListWalk petta_semantics_list_walk(Arena *arena, Atom *value,
                                        Atom ***items, size_t *count,
                                        Atom **end);
/* PeTTa's `sort-atom` (`total`) and `msort` of a value: a list sorts in
 * SWI's standard order; `sort-atom` gives () for a non-list, as its first
 * clause does.  Anything else, an improper list included, is SWI's
 * type_error(list, Value): NULL with `*type_error` set. */
Atom *petta_semantics_sort_value(Arena *arena, Atom *value, bool total,
                                 bool *type_error);
/* PeTTa's `sort` of one value, SWI's sort/2: as msort, with each run of
 * elements the standard order calls equal, which are == terms, kept once.
 * Errors as petta_semantics_sort_value's. */
Atom *petta_semantics_sort_unique_value(Arena *arena, Atom *value,
                                        bool *type_error);
/* Whether `head` is `sort`, whose one-argument call is SWI's sort/2 and whose
 * three-argument call `(sort Key Order List)` is SWI's sort/4. */
bool petta_semantics_is_sort(SymbolId head);
Atom *petta_semantics_sort_keyed_value(Arena *arena, Atom *key_atom,
                                       Atom *order_atom, Atom *list_atom,
                                       Atom **error_out);
/* PeTTa's `atom_concat/2` (SWI atom_concat/3) and `atom_chars/1` (SWI
 * atom_chars/2): atomic operands render to UTF-8 text, producing an interned
 * symbol (including the empty symbol) or a list of single-codepoint symbols.
 * On invalid or unbound operands, returns NULL and sets `*error_out` to the
 * matching SWI Error term. */
bool petta_semantics_is_atom_concat(SymbolId head);
bool petta_semantics_is_atom_chars(SymbolId head);
bool petta_semantics_is_copy_term(SymbolId head);
bool petta_semantics_is_term_hash(SymbolId head);
/* Whether `(head a1 ... a_arity)` is a PeTTa stdlib predicate owned natively
 * at this exact arity (independent of libswipl). */
bool petta_semantics_is_native_stdlib_call(SymbolId head, CettaExprLen arity);
Atom *petta_semantics_atom_concat(Arena *arena, Atom *left, Atom *right,
                                  Atom **error_out);
Atom *petta_semantics_atom_chars(Arena *arena, Atom *value, Atom **error_out);
/* PeTTa's `copy_term/1` (SWI copy_term/2): deep-copy `value`, replacing every
 * distinct unbound variable with a fresh variable while preserving internal
 * sharing; ground terms return unchanged. */
Atom *petta_semantics_copy_term(Arena *arena, Atom *value);
/* PeTTa's `term_hash/1` (SWI term_hash/2) and `term_hash/3` (SWI term_hash/4)
 * with SWI's values, which depend on nothing but the term.  Returns an
 * integer in [0, 2^32 - 1] (when depth_atom and range_atom are NULL) or
 * [0, Range - 1], a fresh unbound variable when `term` contains a variable
 * within the inspected depth, or NULL with `*error_out` set on invalid
 * depth/range arguments.  Depth counts as in Prolog, where each element of a
 * list stands one level below the one before it. */
Atom *petta_semantics_term_hash(Arena *arena, Atom *term, Atom *depth_atom,
                                Atom *range_atom, Atom **error_out);
/* PeTTa's `sort` of three values, SWI's sort/4: (sort Key Order List).
 * Key 0 sorts the elements themselves; a positive Key N, or a list of
 * them, sorts by argument N of each element as SWI sees PeTTa's terms (an
 * expression (h t...) is the list cell '[|]'(h, (t...)), so argument 1 is
 * h and argument 2 the rest).  Order @< and @> keep the first of the
 * elements with equal keys, @=< and @>= keep them all; each sort is
 * stable, by the standard order of terms.  The sorted list, or NULL with
 * *raised set to SWI's error in context system:sort/4; NULL with *raised
 * NULL where SWI fails (a key too large for a tagged integer, or a key
 * list holding a non-key) or memory runs out. */
Atom *petta_semantics_sort_keyed(Arena *arena, Atom *key, Atom *order,
                                 Atom *list, Atom **raised);
/* The errors the reference raises, as its catch gives them: Prolog's
 * error(Formal, Context) reads (Error Formal Context), and an unbound
 * context is a fresh variable.
 *
 * `list_error`: what the list builtin `operation` raises for an argument
 * that is no proper list -- instantiation_error for an unbound variable or
 * a list with an unbound tail, type_error(list, Culprit) for anything else
 * -- in the context of the reference's predicate: context(length/2, _) for
 * length and size-atom (which counts with length), context(system:msort/2,
 * _) for msort and sort-atom (which sorts with msort), and unbound for
 * list_to_set and unique-atom.  NULL for another operation.
 * `list_fold_error`: what max_list and min_list (FOLD) raise where a list
 * has no proper end: none of their rules reads END.  ACCUMULATOR is the
 * greatest or least of the elements before it, NULL where there is none.
 * `syntax_error`: syntax_error('Parse error in form: Text') in context
 * none, as sread and parse raise for text they cannot read. */
Atom *petta_semantics_list_error(Arena *arena, SymbolId operation,
                                 Atom *culprit);
Atom *petta_semantics_list_fold_error(Arena *arena, const char *fold,
                                      Atom *end, Atom *accumulator);
Atom *petta_semantics_syntax_error(Arena *arena, const char *text);
/* PeTTa 1.1 raises this on car-atom of the empty expression. */
Atom *petta_semantics_empty_head_error(Arena *arena);
/* The type error the reference's guards throw at run time, in context
 * typecheck: literal_type_mismatch(Value, Type) where a value does not have
 * the type a declaration requires. */
Atom *petta_semantics_type_mismatch_error(Arena *arena, Atom *value,
                                          Atom *type);
/* Whether `error` is a call contract's: literal_type_mismatch(Value, Type)
 * in context typecheck. */
bool petta_semantics_contract_error(Atom *error);
/* PeTTa 1.1's error for an import no file answers:
 * existence_error(source_sink, File) in context(import!, File). */
Atom *petta_semantics_missing_import_error(Arena *arena, Atom *file);
/* Whether one form of a document reads as sread reads it. */
typedef bool (*PettaDocumentFormReads)(void *context, const char *form,
                                       size_t length);
/* What import! raises for a document it cannot read, as the reference's
 * loader reads one (src/filereader.pl): comments stripped (outside a string,
 * a comment goes with its line end), then each form taken from "(" or "!("
 * to the ")" that balances it outside strings, on the line counted through
 * the blanks before it; the first form it cannot take gives
 * syntax_error("expected '(' or '!(', line N:\nRest") or
 * syntax_error("missing ')', starting at line N:\nRest"), Rest the rest of
 * that line; then every form is read in order (READS) and the first that does
 * not read gives syntax_error("Parse error in form: Form").  The context
 * names the file: context(PATH, 'while loading MeTTa file').  NULL when every
 * form reads. */
Atom *petta_semantics_document_syntax_error(
    Arena *arena, const char *bytes, size_t length, const char *path,
    PettaDocumentFormReads reads, void *context);
Atom *petta_semantics_arithmetic_operand_error(Arena *arena, Atom *value);
/* The message the reference prints for an uncaught error of its typecheck
 * vocabulary ("Type mismatch: got V but expected T", "No matching typed
 * overload for F"), written into `out`; false for any other error. */
bool petta_semantics_error_message(Arena *arena, Atom *error, char *out,
                                   size_t capacity);
/* PeTTa's error for a term that is not a finite tree where only a finite
 * one can go: representation_error(cyclic_term), in the context of the
 * predicate `module:name/arity`, or an unbound context when `name` is NULL. */
Atom *petta_semantics_cyclic_term_error(
    Arena *arena, const char *module, const char *name, int64_t arity);
/* permission_error(modify, static_procedure, Name/Arity) in
 * context(system:Predicate/1, _): Predicate (assertz for an addition,
 * retract, which the reference's removal calls first, for a removal) met the
 * static predicate that static-import! made of a space's atoms. */
Atom *petta_semantics_static_procedure_error(
    Arena *arena, SymbolId name, int64_t arity, const char *predicate);
/* permission_error(modify, static_procedure, Name/Arity) alone: a write to a
 * space that import-as! gave a module's names would spell one of them
 * (cetta_library_import_as_collision), the module's procedure, which the
 * write may not modify. */
Atom *petta_semantics_static_procedure_formal(
    Arena *arena, SymbolId name, int64_t arity);
/* permission_error(import_into(Destination), procedure, Name/Arity), and
 * that term in context(system:import/1, _): import-as! would give a
 * module's name the spelling Name, which the destination holds already as
 * its own (cetta_library_import_as_collision). */
Atom *petta_semantics_import_into_formal(
    Arena *arena, Atom *destination, SymbolId name, int64_t arity);
Atom *petta_semantics_import_into_error(
    Arena *arena, Atom *destination, SymbolId name, int64_t arity);
/* permission_error(modify, private_procedure, Name/Arity), and that term in
 * context(system:Predicate/1, _): a write addressed to a name import-as!
 * gave a module instance spells a definition of the module by the module's
 * own name, which that name keeps private under the name the prefix gives
 * it (cetta_library_import_as_private_name). */
Atom *petta_semantics_private_procedure_formal(
    Arena *arena, SymbolId name, int64_t arity);
Atom *petta_semantics_private_procedure_error(
    Arena *arena, SymbolId name, int64_t arity, const char *predicate);
Atom *petta_semantics_predicate_context(
    Arena *, const char *module, const char *name, int64_t arity);
/* A read of a state name that was never set: the reference's nb_getval/2
 * raises existence_error(variable, Name). */
Atom *petta_semantics_state_existence_error(Arena *arena, Atom *name);
/* Whether NAME names a state: the reference keeps states in SWI's global
 * variables, whose keys are atoms. */
bool petta_semantics_state_name(const Atom *name);
/* The reference's term for a state operation whose name is no atom, raised
 * once its arguments are values: nb_getval/2's for get-state, nb_setval/2's
 * for change-state! and bind! of (new-state V); an instantiation error for
 * an unbound name, a type error otherwise (P-ERR-5). */
Atom *petta_semantics_state_name_error(Arena *arena, Atom *name, bool write);
/* An unbound argument where the predicate needed a bound one. */
Atom *petta_semantics_instantiation_error(
    Arena *arena, const char *module, const char *name, int64_t arity);
/* Public removal needs a bound atom and, for an equation, a bound function
 * name. Other variables in a removal pattern remain valid selectors. */
Atom *petta_semantics_remove_pattern_error(Arena *arena, Atom *pattern);
/* instantiation_error with no context: the reference's refusal of an
 * unbound atom to add or remove, before it reads the space (add_sexp/2,
 * remove_sexp/3). */
Atom *petta_semantics_unbound_atom_error(Arena *arena);
/* A plain term cannot convey a suspended restriction. */
Atom *petta_semantics_constrained_term_error(Arena *arena, const char *operation, int64_t arity);
/* must_be(integer, VALUE)'s refusal, with no context: instantiation_error
 * for an unbound VALUE, (type_error integer VALUE) otherwise.  The
 * reference's random-int raises it for a bound that is no integer
 * (random_between/3). */
Atom *petta_semantics_must_be_integer_error(Arena *arena, Atom *value);
/* What a space operation raises when its operand LOCATION is no space, for
 * the atom ATOM it stores, removes or matches: (type_error atom LOCATION),
 * or instantiation_error when LOCATION is unbound, in =../2's context when
 * ATOM is a nonempty expression, which the reference keeps under a predicate
 * named after the space and the expression's head symbol, and in none
 * otherwise, where must_be/2 checks the space's name (src/spaces.pl). */
Atom *petta_semantics_space_atom_error(Arena *arena, Atom *location,
                                       const Atom *atom);
/* The same term for an atom known only by whether it is a nonempty
 * expression, as every atom of a document import! reads is. */
Atom *petta_semantics_space_name_error(Arena *arena, Atom *location,
                                       bool nonempty_expression);
/* A write's: an unbound atom, and for a removal an unbound atom or an
 * equation whose function name is unbound, is refused before the operand is
 * read (petta_semantics_unbound_atom_error,
 * petta_semantics_remove_pattern_error); any other atom raises its
 * petta_semantics_space_atom_error. */
Atom *petta_semantics_space_write_error(Arena *arena, Atom *location,
                                        Atom *atom, bool removal);
/* get-atoms': the reference finds a space's predicates with
 * current_predicate/1, which refuses LOCATION/Arity as a predicate
 * indicator: (type_error predicate_indicator (/ LOCATION _)) in its context.
 * An unbound LOCATION, where the reference reads every predicate it has,
 * raises instantiation_error with no context. */
Atom *petta_semantics_space_atoms_error(Arena *arena, Atom *location);
/* match's, by its pattern: a conjunction's is its first pattern's, which is
 * read first; an unbound pattern's is get-atoms'; any other pattern's is the
 * atom's (petta_semantics_space_atom_error).  An empty conjunction reads no
 * space and raises nothing. */
Atom *petta_semantics_space_read_error(Arena *arena, Atom *location,
                                       Atom *pattern);
/* What (Predicate V) gives for the value V of its argument, the reference's
 * 'Predicate'([F|Args], T) :- T =.. [F|Args]: a list whose first element is
 * a symbol names that compound, and a list of one element names the element.
 * =../2's errors are the answer's: an unbound first element or tail is an
 * instantiation error, and a first element that is no symbol, with
 * arguments after it, a type error, in context(system:(=..)/2, _).  A value
 * that is no nonempty list has no answer. */
typedef enum {
    PETTA_PREDICATE_TERM_NONE = 0,
    PETTA_PREDICATE_TERM_VALUE,
    PETTA_PREDICATE_TERM_ERROR,
    PETTA_PREDICATE_TERM_CAPACITY,
} PeTTaPredicateTerm;
PeTTaPredicateTerm petta_semantics_predicate_term(
    Arena *arena, Atom *value, Atom **term);
/* Whether a declared type of `head` at `arity` gives parameter `index`
 * (0-based) the type Atom, itself or as the dependent domain (: $v Atom):
 * the argument is then passed as written, for any function
 * (translator.pl:707-710). */
bool petta_semantics_parameter_declared_atom(
    Space *space, Arena *arena, Atom *head, CettaExprLen arity,
    CettaExprIndex index);
/* A list read against an expression pattern of `length` elements: exactly
 * that many elements, copied to `elements` when it is given; a proper list
 * of another length; or a tail that is not a list, a partial or an improper
 * list's, which a structural reader leaves undecided. */
typedef enum {
    PETTA_LIST_READ_EXACT = 0,
    PETTA_LIST_READ_OTHER_LENGTH,
    PETTA_LIST_READ_UNDECIDED,
} PeTTaListRead;
PeTTaListRead petta_semantics_read_list(
    Atom *list, CettaExprLen length, Atom **elements);

bool petta_semantics_logical_list_length(
    Atom *list, CettaExprLen *length);
Atom *petta_semantics_materialize_closed_logical_list(
    Arena *arena, Atom *list);
/* Reify the complete logical-list carrier for observation.  Closed spines
 * become the kind they end in: PeTTa's flat expression carrier, or a list
 * value for cells ending in one; an unresolved or improper tail remains
 * a cell value, distinct from authored `(cons Head Tail)` data. */
Atom *petta_semantics_materialize_logical_list(
    Arena *arena, Atom *list);

/* One graph observation can encounter many shared spine suffixes. Its
 * cached views borrow unchanged input nodes until the observation ends. */
typedef struct PeTTaTermBoundarySlot PeTTaTermBoundarySlot;
typedef struct {
    PeTTaTermBoundarySlot *slots;
    size_t cap;
    size_t used;
} PeTTaTermBoundaryMemo;
Atom *petta_semantics_materialize_spine_view(
    Arena *arena, Atom *source, PeTTaTermBoundaryMemo *memo);

/* Constructor and observation policies used by generated machines.  An
 * evaluated `(cons Head Tail)` becomes the internal O(1) list carrier;
 * unrelated constructors remain ordinary expressions.  Observation copies
 * a carrier graph to an arena-owned PeTTa value, preserving unresolved
 * tails as cell values. */
Atom *petta_semantics_construct_value(
    Arena *arena, Atom **elements, CettaExprLen length);
/* Whether petta_semantics_construct_value builds an ordinary expression,
 * as atom_expr does, for every value of `length` elements headed by
 * `head`. */
bool petta_semantics_construct_value_is_expression(
    const Atom *head, CettaExprLen length);
bool petta_semantics_construct_value_allocation_bound(
    CettaExprLen length, size_t *bytes_out);
Atom *petta_semantics_materialize_value(
    Arena *arena, Atom *value);
/* The same image, sharing the parts of VALUE that hold no cell: VALUE's
 * storage outlives the image. */
Atom *petta_semantics_materialize_shared(Arena *arena, Atom *value);
/* Observe native operand values without mutating the borrowed vector.
 * Ordinary operands reuse that vector; observable private list carriers
 * require one arena-owned vector and the same quote/closure-preserving value
 * materialization as the ordinary evaluator. A successful empty view is
 * non-NULL even when the input vector is NULL. */
Atom *const *petta_semantics_materialize_arguments(
    Arena *arena, Atom *const *arguments, CettaExprLen arity);
/* Whether the materialized values of `left` and `right` are atom_value_eq,
 * decided without building either, reading of two lists what they have in
 * common.  UNDECIDED where materializing is the only exact answer: a list
 * pattern, a rational term, a resource with identity, or a value whose
 * structural facts are unknown. */
typedef enum {
    PETTA_OBSERVED_EQUAL,
    PETTA_OBSERVED_DIFFERENT,
    PETTA_OBSERVED_UNDECIDED,
} PeTTaObservedEquality;
PeTTaObservedEquality petta_semantics_observed_equal(const Atom *left,
                                                     const Atom *right);
/* PeTTa's `==` of two values, of two lists as the lists they are, whichever
 * cells hold them.  False only when memory runs out. */
bool petta_semantics_values_equal(Arena *arena, Atom *left, Atom *right,
                                  bool *equal);
/* True exactly when materialize_value has an observable open-cons carrier
 * to erase.  Opaque closures and quoted syntax are not observation
 * boundaries, so carriers below them deliberately do not count.  Allocation
 * failure is conservative: callers must not expose a carrier through an
 * optimization merely because the inspection could not finish. */
bool petta_semantics_value_contains_observable_open_cons(
    const Atom *value);
bool petta_semantics_contains_cons_constraint(const Atom *atom);
/* The index's reading of a resolved match pattern, in either dialect: the
 * selector the space's indexes see, never a unification pattern. Closed
 * spines of cells, at any depth, become the flat expressions they spell, so
 * a key built as cons cells selects the atoms the same flat key selects. A
 * spine that is not closed is a private wildcard at its own place, and the
 * rest of the pattern still selects. A pattern holding no cell, as every HE
 * pattern does, is its own selector: numbers keep their kinds, and the
 * indexes key them so that numbers HE compares equal by value share a key.
 * `exact` distinguishes equivalent queries from complete approximations. */
Atom *match_index_selector(
    Arena *arena, Atom *pattern, bool *exact);
/*
 * Conservative equation-index discriminator for PeTTa list patterns.
 *
 * `false` is a proof that `pattern` cannot match `value`: an aligned
 * `(cons Head Tail)` constraint faces a rigid empty or non-expression value,
 * a literal element of a cons spine differs from the element it meets, or a
 * spine closed by () has another length than the expression.  `true` means
 * possible or unknown; in particular, variables and structurally ambiguous
 * applications are never rejected.
 *
 * Positive examples: `(f (cons $x $xs))` may match `(f (a b))`, and
 * `(f (cons C (cons $x ())))` may match `(f (C a))`.
 * Negative examples: `(f (cons $x $xs))` cannot match `(f ())`, and
 * `(f (cons C (cons $x ())))` cannot match `(f (D a))` or `(f (C a b))`.
 */
bool petta_semantics_cons_pattern_may_match(
    const Atom *pattern, const Atom *value);
bool petta_semantics_match_cons_constraint(
    Arena *arena, Atom *constraint, Atom *value,
    BindingsBuilder *builder);
bool petta_semantics_match_cons_constraint_value(
    Arena *arena, Atom *constraint, BindingValue value,
    BindingsBuilder *builder);
bool petta_semantics_match_cons_constraint_values(
    Arena *arena, BindingValue constraint, BindingValue value,
    BindingsBuilder *builder);
/* A lowered head has already classified authored constructors and replaced
 * logical cons patterns with private list carriers. Interpret only those
 * carriers here: retained `cons` syntax in quoted or structural data must
 * not acquire list-pattern meaning during matching. */
bool petta_semantics_match_lowered_head(
    Arena *arena, Atom *head, Atom *value, BindingsBuilder *builder);
/* Match two values with their own lexical coordinates. Neither operand's
 * public spelling is a pattern constructor. */
bool petta_semantics_match_list_values(
    Arena *arena, BindingValue left, BindingValue right,
    BindingsBuilder *builder);
/* Same match as freshening the head with this epoch first. Observed
 * structure stays borrowed; retaining source syntax uses the eager match. */
bool petta_semantics_match_lowered_head_epoch(
    Arena *arena, Atom *head, Atom *value,
    BindingsBuilder *builder, CettaFrameIdentity epoch);

/*
 * HE stdlib equations reused by PeTTa are lowered to private value-binding
 * control heads.  This keeps their implementation-level sequencing distinct
 * from PeTTa's relational syntax `let` and `chain`.
 */
Atom *petta_semantics_lower_shared_atom(Arena *arena, Atom *atom);
bool petta_semantics_is_value_let(SymbolId head);
/* The head of a let that evaluates its value before the pattern meets it. */
Atom *petta_semantics_value_let_symbol(Arena *arena);
bool petta_semantics_is_value_chain(SymbolId head);

/* The generator that (forall GENERATOR TEST) runs. */
Atom *petta_semantics_forall_generator(Arena *a, Atom *generator);

/*
 * Lower syntax-local PeTTa control forms into the shared CeTTa evaluator
 * vocabulary.  A NULL result means that the form is not a syntax-local
 * lowering (or has the wrong arity), not that evaluation failed.
 */
Atom *petta_semantics_forall_generator(Arena *a, Atom *generator);
Atom *petta_semantics_lower(
    Arena *arena, Atom *form, PeTTaForm kind, SymbolId reify_head);

/*
 * PeTTa's msort follows SWI-Prolog's standard term order and preserves
 * duplicate occurrences.  Empty and non-empty CeTTa expressions correspond
 * to Prolog's [] and list cells, respectively.
 * Comparison visits shared immutable expression pairs once after proving
 * them equal and uses an explicit frontier for deep terms. A raw cyclic
 * expression with an unresolved active pair returns false; this API does
 * not supply a total lexicographic order on rational trees.
 */
bool petta_semantics_term_compare(
    const Atom *left, const Atom *right, int *ordering);
/* The standard order of two unbound variables: the one made first comes
 * first, whatever was collected since.  Negative, zero or positive. */
int petta_variable_order(VarId left, VarId right);
typedef enum {
    PETTA_ORDER_ITEM = 0,
    PETTA_ORDER_END,
    PETTA_ORDER_END_LIST,
    PETTA_ORDER_END_TERM,
    PETTA_ORDER_UNREAD,
} PeTTaOrderStep;

typedef struct {
    const Atom *atom;
    PeTTaLogicalListCursor cursor;
    CettaExprIndex next;
    bool logical;
} PeTTaOrderSide;

bool petta_semantics_order_list_form(const Atom *atom);
void petta_semantics_order_side_init(PeTTaOrderSide *side, const Atom *atom);
/* The next element, or how the list ends: END and END_LIST for a proper
 * list of the expression and the list kind, END_TERM with the term an open
 * or improper list ends in, UNREAD when the walk cannot go on. */
PeTTaOrderStep petta_semantics_order_side_next(PeTTaOrderSide *side,
                                              const Atom **item);
/* Two ends where two lists that agree so far both end, neither a further
 * element and not both END_TERM: negative, zero or positive. */
int petta_semantics_order_ends(PeTTaOrderStep left, const Atom *left_end,
                               PeTTaOrderStep right,
                               const Atom *right_end);


/* Compare the empty/nonempty expression class against a non-expression
 * leaf without manufacturing an expression or inspecting child storage. */
bool petta_semantics_term_compare_expression_boundary(
    bool nonempty, const Atom *leaf, int *ordering);
Atom *petta_semantics_msort(Arena *arena, Atom *list);

/* Stable sort of structural keys made from scalar leaves, variables and
 * finite expressions. Compare node kinds before their contents. */
bool cetta_term_compare_structural(const Atom *left, const Atom *right,
                                   int *ordering);
Atom *cetta_term_msort_structural(Arena *arena, Atom *keys);

/*
 * Stable first-occurrence deduplication modulo alpha equivalence.  Keys use
 * first-occurrence variable ordinals and collision-safe structural equality;
 * the returned list retains the original atoms and variable identities.
 */
Atom *petta_semantics_alpha_unique(Arena *arena, Atom *list);

/*
 * SWI-compatible list operations use exact term/variable identity rather
 * than alpha equivalence.  Both preserve the order of retained elements;
 * exclude-item removes every occurrence exactly identical to `item`.
 */
Atom *petta_semantics_list_to_set(Arena *arena, Atom *list);
Atom *petta_semantics_exclude_item(
    Arena *arena, Atom *item, Atom *list);

/* Apply one argument to a symbolic or expression-shaped PeTTa callable. */
Atom *petta_semantics_apply(Arena *arena, Atom *callable, Atom *argument);

/*
 * PeTTa lexical functions use CeTTa's neutral ABT `Lam` constructor, tagged
 * by a dialect marker and a nominal source-occurrence identity. The identity
 * is minted at translation, preserved by copying/capture/substitution, and
 * does not change the neutral constructor's binding structure. The body is
 * canonical locally-nameless syntax.
 *
 * The identity of a lambda that drew NAME from the name supply: a positive
 * Number when the name's numeral fits int64, else a String holding it.
 * NULL, with *TAKEN set, when its spelling lambda_N is already a symbol, so
 * the caller draws again; a callable never takes an authored name.
 */
Atom *petta_semantics_callable_identity(
    Arena *arena, CettaGeneratedName name, bool *taken);
Atom *petta_semantics_lambda_value(
    Arena *arena, Atom *identity, Atom *canonical_body);
bool petta_semantics_is_canonical_lambda_head(const Atom *head);
bool petta_semantics_lambda_body(const Atom *atom, Atom **canonical_body);
/* The number of nested one-place lambdas belonging to the same nominal
 * source occurrence. False for every other value. */
bool petta_semantics_lambda_arity(
    const Atom *atom, CettaExprLen *arity);
/* Whether ATOM, a part of a program's text, is a lambda, as the text writes it
 * (`|->`) or as the callable made of it, with or without captured variables;
 * with the number of the operands that it takes. */
bool petta_semantics_written_lambda_arity(
    const Atom *atom, CettaExprLen *arity);
/* A value PeTTa applies when it heads an application: a lambda, a nullary
 * lambda or a partial application.  Each is recognized by its top level
 * alone. */
bool petta_semantics_runtime_callable_value(const Atom *atom);
Atom *petta_semantics_nullary_lambda_value(
    Arena *arena, Atom *identity, Atom *body);
bool petta_semantics_nullary_lambda_body(const Atom *atom, Atom **body);

/*
 * A named under-application prints as `(partial f (args ...))` but has a
 * private compound carrier. An authored list with that spelling is data.
 * These helpers are the sole recognizer/constructor for the retained value.
 */
Atom *petta_semantics_partial_value(
    Arena *arena, Atom *base, Atom *const *arguments, CettaExprLen nargs);
/* The partial value of a typed call, carrying the type evidence of the
 * arguments it has taken: EVIDENCE, the declaration instances the call left
 * standing for them, which must live in ARENA or outlive it.  No observation
 * of the value sees the evidence (ATOM_STRUCTURAL_PETTA_PARTIAL_EVIDENCE);
 * the call that completes the value checks its later arguments against it
 * and never checks the taken ones again. */
Atom *petta_semantics_partial_value_with_evidence(
    Arena *arena, Atom *base, Atom *const *arguments, CettaExprLen nargs,
    Atom *evidence);
/* The type evidence a partial value carries, or NULL. */
Atom *petta_semantics_partial_evidence(const Atom *partial);
/* A returned function carries the remaining arrows of the declarations
 * selected by its creator. A named partial carries full declaration instances. */
Atom *petta_semantics_result_arrows(const Atom *value);
/* Whether VALUE is a partial value carrying type evidence, or holds one
 * among the arguments of the partial values it is made of. */
bool petta_semantics_value_carries_partial_evidence(const Atom *value);
bool petta_semantics_partial_view(
    const Atom *atom, Atom **base, Atom **arguments);
bool petta_semantics_partial_head(const Atom *head);

/* The representation exposed to PeTTa value observers, independently of the
 * expression-shaped implementation of a callable. A translated closed
 * callable is a registered name; a partial or captured callable is a compound.
 * Neither is a sequence. Ordinary authored expressions keep their list role. */
PeTTaValueRepresentation petta_semantics_value_representation(const Atom *value);
bool petta_semantics_is_nonlist_carrier(const Atom *value);
bool petta_semantics_sequence_view(
    const Atom *value, Atom *const **elements, CettaExprLen *length);

/* A logical sequence read through one stable binding image. Elements borrow
 * the resolved parent's lexical context; no substituted tuple is built.
 * Unbound roots, rational nodes, relational cons spines, counted collections, list patterns and
 * unavailable substitution evidence defer to their existing interpreters. */
typedef struct {
    BindingValue value;
    Atom *const *elements;
    CettaExprLen length;
    bool sequence;
    bool list;
} PettaSequenceValueView;

/* The reader follows root aliases in its own authoritative binding store.
 * Every returned value retains the context needed by its children. The store
 * and borrowed syntax must remain stable throughout the read; the observer
 * neither owns values nor licenses their evaluation. */
typedef struct {
    bool (*root)(const void *context, BindingValue source, BindingValue *out);
    const void *context;
} PettaSequenceValueReader;

bool petta_semantics_sequence_value_read(
    PettaSequenceValueReader reader, BindingValue source, PettaSequenceValueView *out);

bool petta_semantics_sequence_value_view(
    const Bindings *bindings, BindingValue source, PettaSequenceValueView *out);


/* A projection interprets one already-prepared argument. Dispatch authority,
 * argument effects, type guards and HE completion stay with the enclosing
 * call protocol. Its structural payload is at most one value; evaluating
 * that value under HE can produce additional answers or effects. */
typedef enum {
    CETTA_SEQUENCE_PROJECTION_NONE = 0,
    CETTA_SEQUENCE_PROJECTION_HEAD,
    CETTA_SEQUENCE_PROJECTION_TAIL,
} CettaSequenceProjection;

typedef enum {
    CETTA_SEQUENCE_PETTA_VALUE = 0,
    CETTA_SEQUENCE_PETTA_RAISE_EMPTY_HEAD,
    CETTA_SEQUENCE_HE_LIBRARY_VALUE,
    CETTA_SEQUENCE_STRICT_VALUE,
} CettaSequenceProjectionPolicy;

typedef struct {
    CettaSequenceProjection projection;
    CettaSequenceProjectionPolicy policy;
} CettaSequenceProjectionCall;

static inline CettaSequenceProjectionCall cetta_sequence_projection_call(
    SymbolId head, CettaExprLen nargs, CettaSequenceProjectionPolicy policy) {
    return (CettaSequenceProjectionCall){
        .projection = nargs != 1u ? CETTA_SEQUENCE_PROJECTION_NONE
            : head == g_builtin_syms.car_atom ? CETTA_SEQUENCE_PROJECTION_HEAD
            : head == g_builtin_syms.cdr_atom ? CETTA_SEQUENCE_PROJECTION_TAIL
            : CETTA_SEQUENCE_PROJECTION_NONE,
        .policy = policy,
    };
}

typedef enum {
    CETTA_SEQUENCE_PROJECT_DEFER = 0,
    CETTA_SEQUENCE_PROJECT_ELEMENT,
    CETTA_SEQUENCE_PROJECT_SUFFIX,
    CETTA_SEQUENCE_PROJECT_UNIT,
    CETTA_SEQUENCE_PROJECT_RAISE,
    CETTA_SEQUENCE_PROJECT_ARGUMENT_ERROR,
} CettaSequenceProjectionResult;

typedef enum {
    CETTA_SEQUENCE_KEEP_SOURCE_REPRESENTATION = 0,
    CETTA_SEQUENCE_ORDINARY_EXPRESSION,
} CettaSequenceProjectionRepresentation;

/* Source and elements are borrowed from the caller's decoded value. They
 * confer neither ownership nor permission to execute a returned expression.
 * The caller pins their owners for the view and for materialized results
 * that still reference their atoms. Materialization acquires no owner. */
typedef struct {
    CettaSequenceProjectionResult result;
    CettaSequenceProjectionRepresentation representation;
    Atom *source;
    Atom *const *elements;
    CettaExprLen length;
} CettaSequenceProjectionView;

static inline CettaSequenceProjectionView cetta_sequence_projection_view(
    CettaSequenceProjectionCall call, Atom *source, bool sequence,
    Atom *const *elements, CettaExprLen length) {
    CettaSequenceProjectionView view = {
        .result = CETTA_SEQUENCE_PROJECT_DEFER,
        .representation = CETTA_SEQUENCE_KEEP_SOURCE_REPRESENTATION,
        .source = source, .elements = elements, .length = length,
    };
    if (!source || call.projection == CETTA_SEQUENCE_PROJECTION_NONE)
        return view;
    if (sequence && length > 0u) {
        view.result = call.projection == CETTA_SEQUENCE_PROJECTION_HEAD
            ? CETTA_SEQUENCE_PROJECT_ELEMENT : CETTA_SEQUENCE_PROJECT_SUFFIX;
        return view;
    }
    bool petta = call.policy == CETTA_SEQUENCE_PETTA_VALUE ||
        call.policy == CETTA_SEQUENCE_PETTA_RAISE_EMPTY_HEAD;
    view.result = !petta ? CETTA_SEQUENCE_PROJECT_ARGUMENT_ERROR
        : sequence && call.projection == CETTA_SEQUENCE_PROJECTION_HEAD &&
          call.policy == CETTA_SEQUENCE_PETTA_RAISE_EMPTY_HEAD
            ? CETTA_SEQUENCE_PROJECT_RAISE : CETTA_SEQUENCE_PROJECT_UNIT;
    return view;
}

/* A selected element keeps its source context. A new suffix node has the
 * execution lifetime of derived syntax, independently of that source's
 * persistence. The caller interprets the result under its language policy. */
static inline BindingValue cetta_sequence_projection_materialize_value(
        Arena *arena, const CettaSequenceProjectionView *view,
        BindingValue source, bool source_is_list) {
    if (!arena || !view)
        return binding_value_from_atom(NULL);
    if (view->result == CETTA_SEQUENCE_PROJECT_ELEMENT)
        return binding_value_with_skeleton(source, view->elements[0]);
    if (view->result == CETTA_SEQUENCE_PROJECT_UNIT)
        return binding_value_from_atom(atom_unit(arena));
    if (view->result != CETTA_SEQUENCE_PROJECT_SUFFIX)
        return binding_value_from_atom(NULL);
    Atom *tail = view->representation == CETTA_SEQUENCE_KEEP_SOURCE_REPRESENTATION &&
           source_is_list
        ? atom_list(arena, view->elements + 1u, view->length - 1u)
        : atom_expr_suffix(arena, view->source, 1u);
    return tail ? binding_value_with_derived_skeleton(source, tail)
                : binding_value_from_atom(NULL);
}

/* Materialization is distinct from result interpretation. HE's library
 * answer protocol may evaluate the returned value; PeTTa keeps it as data. */
static inline Atom *cetta_sequence_projection_materialize(
        Arena *arena, const CettaSequenceProjectionView *view) {
    return view ? cetta_sequence_projection_materialize_value(arena, view,
        binding_value_from_atom(view->source), atom_is_list(view->source)).skeleton : NULL;
}

/* Closed callable carriers are already PeTTa values.  A generated evaluator
 * must not reinterpret their representation as a fresh call. */
bool petta_semantics_is_opaque_runtime_value(const Atom *value);
/* A lambda's canonical value, or a partial application of one: a closure a
 * program holds in its code once its lambdas are compiled.  It is a value
 * wherever it stands, and nothing in its encoding is code. */
bool petta_semantics_is_canonical_closure(const Atom *atom);
/* SWI-PeTTa's MORK space `&mork` (mork_ffi/morkspaces.pl) and its step
 * function `mm2-exec`, which is defined for that space alone. */
bool petta_semantics_is_mm2_exec(SymbolId head);
bool petta_semantics_is_mork_space_name(const Atom *atom);
/* An unapplied lambda takes all its parameters. A partial lambda takes
 * those beyond the captured prefix. Both present the same interface when
 * a function returns them. Nullary thunks have their own calling convention. */
bool petta_semantics_closure_remaining(const Atom *atom,
                                       CettaExprLen *remaining);
/* The child of a function body that gives the body's value, as SWI-PeTTa
 * reads a body it compiles: the body of let, chain and let*, the last form
 * of progn, the first of prog1.  Zero for any other body. */
CettaExprIndex petta_semantics_output_child(const Atom *body);
/* The child whose value a form written as an application's head answers as
 * its own, so that a partial application there keeps the evidence of its
 * declarations for the application the head is written in (stable-fixed's
 * translator passes it through these forms): a body's output child
 * (petta_semantics_output_child), the operand of once and transaction, the
 * goal of with_mutex, the template of match and the name that quote holds.
 * Zero for any other expression. */
CettaExprIndex petta_semantics_head_result_child(const Atom *head);
/* Whether the body of an equation runs although its function's declared
 * result is `Atom`, which holds every other body as data: `function` at its
 * head marks a body that runs to produce the atom.  A question about the body
 * as the equation writes it, never about the value that a variable there has
 * received. */
bool petta_semantics_held_body_runs(const Atom *body);

/*
 * A CLOSED open-cons chain denotes exactly the flat list it spells — the
 * reference cannot distinguish the two.  Rewrite every closed chain in the
 * atom to its flat image (recursively); a chain whose tail is unbound keeps
 * its carrier.  Returns the input atom unchanged when nothing rewrites.
 */
Atom *petta_semantics_flatten_closed_open_cons(Arena *arena, Atom *atom);

#endif /* CETTA_PETTA_SEMANTICS_H */
