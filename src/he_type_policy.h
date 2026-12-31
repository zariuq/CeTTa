#ifndef CETTA_HE_TYPE_POLICY_H
#define CETTA_HE_TYPE_POLICY_H

#include "atom.h"
#include "match.h"

/* HE can use a tuple as data through all its suffixes when each field
 * is one of these literals and the space has only named heads. */
static inline bool he_execution_literal_head(const Atom *head) {
    if (!head || head->kind != ATOM_GROUNDED)
        return false;
    switch (head->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BOOL: case GV_STRING:
    case GV_BIGINT: case GV_RATIONAL:
        return true;
    default:
        return false;
    }
}

/* HE interpretation demand is a judgment about source syntax and its
 * expected type. It precedes execution; it is not PeTTa's post-value guard. */
typedef enum {
    HE_TYPE_KEEP,
    HE_TYPE_CAST,
    HE_TYPE_INTERPRET,
} HeTypeDemand;

HeTypeDemand he_type_demand(const Atom *subject, Atom *expected,
                            Atom *metatype);
/* The source adapter derives the subject's native metatype identity directly. */
HeTypeDemand he_type_source_demand(const Atom *subject, Atom *expected);

/* A borrowed arrow view. Freshening and ownership belong to the existing
 * application continuation. Mode arrows are not ordinary HE function types. */
typedef struct {
    Atom *signature;
    CettaExprLen arity;
    Atom *result_type;
} HeTypeCall;

bool he_type_call_open(Atom *signature, HeTypeCall *call);
/* Whether `type` is written as the type of a tuple is: an expression that is
 * no function type. */
bool he_type_is_tuple_form(Atom *type);

typedef struct {
    Atom *binder;
    Atom *formal;
} HeTypeDomain;

/* The base language has no telescope binder. The caller supplies the active
 * profile capability rather than giving this module a mutable session. */
HeTypeDomain he_type_domain(Atom *domain, bool dependent_telescope);

typedef enum {
    HE_TYPE_ARGUMENT_ANY,
    HE_TYPE_ARGUMENT_METATYPE,
    HE_TYPE_ARGUMENT_INFER,
} HeTypeArgumentCheck;

HeTypeArgumentCheck he_type_argument_check(Atom *expected);
Atom *he_type_result_demand(Arena *arena, Atom *codomain);

/* HE's grounded operation types and library declarations: immutable after
 * construction, owned by the active runtime context and qualified by its
 * symbol table. Lookups build them on first use; false reports a failed
 * construction whose partial state is released before a later retry. */
bool he_library_tables_init(void);
/* Native module operation identity, supplied by the active HE catalog. */
extern _Thread_local SymbolId g_he_module_space_no_deps_symbol;
typedef struct CettaHeTypeTables CettaHeTypeTables;
CettaHeTypeTables *he_type_tables_new(void);
void he_type_tables_free(CettaHeTypeTables *tables);
CettaHeTypeTables *he_type_tables_exchange(CettaHeTypeTables *tables);
/* HE's grounded operations type themselves, as upstream's grounded atoms do
 * (Grounded::type_): the type is not a declaration atom in any space, and a
 * declaration a program writes for the name does not change it.  The types
 * of a grounded operation's name, or 0 for any other symbol, as the profile's
 * tier has them: each tier adds signatures to the one before it. */
typedef enum {
    /* Upstream's signatures, exactly. */
    HE_GROUNDED_TIER_UPSTREAM = 0,
    /* With CeTTa's extended signatures of upstream's operations. */
    HE_GROUNDED_TIER_EXTENSIONS,
    /* With the operations the extended profile alone provides: the
     * transform family, whose arguments stay syntax. */
    HE_GROUNDED_TIER_EXTENDED_PROFILE,
} HeGroundedTier;

uint32_t he_grounded_symbol_types(SymbolId symbol, HeGroundedTier tier,
                                  Atom *const **types);
/* One of upstream's grounded tokens, typed or not: Hyperon's reader builds a
 * grounded atom for it, so its metatype is Grounded. */
bool he_grounded_operation(SymbolId symbol);
/* The types he-dtt gives a grounded operation's name: upstream's, but for
 * the one the dependent-types edition changes. */
uint32_t he_dtt_grounded_symbol_types(SymbolId symbol, Atom *const **types);

/* The declarations of HE's standard library, in upstream's order, parsed by
 * he_library_tables_init.  In HE profiles they are the declarations of the
 * library module &self imports. */
size_t he_library_declaration_count(void);
Atom *he_library_declaration_at(size_t index);
Atom *he_library_compat_declaration_at(size_t index);
/* Standard equations of the same library module. The exact-semantics
 * profile installs them beside the declarations; other profiles do not. */
size_t he_library_equation_count(void);
Atom *he_library_equation_at(size_t index);
size_t he_dtt_library_atom_count(void);
Atom *he_dtt_library_atom_at(size_t index);
bool he_dtt_library_redefines(const Atom *head);
/* Whether a CeTTa library declaration with this subject concerns a name of
 * upstream's library: one upstream declares, or one it defines or uses
 * without declaring. */
bool he_library_names_subject(const Atom *subject);
/* Whether upstream declares `subject` with an arrow of this arity; a CeTTa
 * signature of another arity extends the name's call forms. */
bool he_library_declares(const Atom *subject);
bool he_library_declares_arity(const Atom *subject, CettaExprLen arity);

/* Interpreter type matching treats root Atom and %Undefined% symmetrically as
 * wildcards, and treats each nested %Undefined% as an independent wildcard at
 * every depth on both sides (while nested Atom stays concrete). Structural
 * inference has its own rules; do not substitute this relation for its
 * evidence checks. Matching/refinement uses the existing binding store and
 * trail, not a second unifier or a Boolean answer cache. */
static inline bool he_type_is_wildcard(const Atom *type) {
    return type && type->kind == ATOM_SYMBOL &&
           (atom_symbol_current_id(type) == g_builtin_syms.atom ||
            atom_symbol_current_id(type) == g_builtin_syms.undefined_type);
}
bool he_type_refine(Atom *actual, Atom *expected, Bindings *bindings,
                     Arena *arena);
bool he_type_refine_builder(Atom *actual, Atom *expected,
                             BindingsBuilder *builder, Arena *arena);

/* Applicability folds source arguments without executing them. Inference is
 * supplied by the existing type service; matching uses its existing trail.
 * Callers keep evaluation, overload selection, GC and outcome publication. */
typedef struct {
    Atom **items;
    uint32_t len, cap;
    Atom *inline_items[8];
} HeTypeErrors;

typedef struct {
    Atom **items;
    uint32_t len, cap;
    Atom *inline_items[4];
} HeTypeContracts;

void he_type_errors_init(HeTypeErrors *errors);
void he_type_errors_free(HeTypeErrors *errors);
bool he_type_errors_push(HeTypeErrors *errors, Atom *error);
void he_type_contracts_init(HeTypeContracts *contracts);
void he_type_contracts_free(HeTypeContracts *contracts);
bool he_type_contracts_push_unique(HeTypeContracts *contracts, Atom *type);

/* What `infer` answers for an argument whose types it cannot give: the call
 * stays undecided. */
#define HE_TYPES_UNREAD UINT32_MAX

/* What a search over types goes through, in atoms that it writes out and in
 * steps that it takes beside those that the size of its subject asks for,
 * before it leaves its subject undecided. */
#define HE_TYPE_SEARCH_LIMIT ((uint32_t)1u << 24)

/* The error of `subject`, whose types are more than HE_TYPE_SEARCH_LIMIT
 * allows. */
static inline Atom *he_type_search_limit_error(Arena *arena, Atom *subject) {
    return atom_error(arena, subject,
        atom_expr2(arena, atom_symbol(arena, "TypeSearchLimit"),
                   atom_int(arena, HE_TYPE_SEARCH_LIMIT)));
}

typedef enum {
    HE_TYPE_APPLICABLE,
    HE_TYPE_INAPPLICABLE,
    HE_TYPE_APPLICATION_INCOMPLETE,
} HeTypeApplicability;

typedef struct {
    void *context;
    /* The array is caller-owned; atoms belong to the application arena.
     * Callbacks must keep borrowed application terms stable. A service
     * doing type-level evaluation must prevent relocation of fold locals. */
    uint32_t (*infer)(void *context, Atom *subject, Atom ***types);
    /* Optional: the errors with which the last `infer` was left unfinished
     * by a bound on its search. They end the argument's branch, after its
     * types; the array belongs to the application arena. */
    uint32_t (*unfinished)(void *context, Atom ***errors);
    /* Optional: after an `infer` which found no type, the argument's errors
     * when every typing of it is one: they end the argument's branch, as the
     * call's errors. The array belongs to the application arena. */
    uint32_t (*argument_errors)(void *context, Atom ***errors);
    /* Optional: after an `infer`, the argument's typings that are errors
     * beside the types it found (HE's get_atom_types gives a head with a
     * value type as well as function types its tuple typing and its
     * application's errors): each error ends a branch of its own, after the
     * types.  The array belongs to the application arena. */
    uint32_t (*beside_errors)(void *context, Atom ***errors);
    /* Optional profile-owned normalization of an instantiated domain or
     * codomain before refinement. False retains an incomplete judgment;
     * it must not be turned into a type refutation. */
    bool (*normalize)(void *context, Atom *type, Atom **normalized);
    /* Optional representation projection, never an evaluation request. */
    Atom *(*source_argument)(void *context, Atom *argument);
    /* A refutation service may only reject established impossible pairs.
     * It receives the argument as well as one of its actual types, so a
     * client may decide the argument's typing itself. */
    bool (*refuted)(void *context, Atom *argument, Atom *actual,
                    Atom *expected);
    /* NULL uses HE interpreter refinement. Non-HE clients of the shared
     * applicability mechanism supply their own relation explicitly. */
    bool (*refine)(Atom *actual, Atom *expected, BindingsBuilder *, Arena *);
    /* Optional normal forms for a retry after syntactic refinement fails. */
    bool (*convert)(void *context, Atom **actual, Atom **expected,
                    const Bindings *bindings);
    /* A call that does not apply, where a type with variables failed, is
     * typed by the static checker, whose equalities all the arguments decide:
     * whether a call is well typed does not depend on where each argument
     * stands. The function types
     * `signature` takes in the valid typings of `call`. */
    uint32_t (*call_types)(void *context, Arena *arena, Atom *call,
                           Atom *signature, Atom ***types,
                           Atom ***errors, uint32_t *error_count);
    /* The remaining services are optional; NULL keeps HE's reading. They
     * serve a client whose telescope and type equality are richer. */
    /* Reads one domain. A binder that is not a variable is a name: it is
     * bound by `instantiate`, never by the binding store. */
    HeTypeDomain (*domain)(void *context, Atom *domain);
    /* The type with the names bound so far replaced by the source arguments
     * supplied for them. Required when `domain` can return a name. */
    Atom *(*instantiate)(void *context, Arena *arena, Atom *type,
                         Atom **names, Atom **arguments, size_t count);
    /* A formal that takes its argument as written, as Atom and %Undefined%
     * do. */
    bool (*takes_source)(void *context, Atom *expected);
    /* Consulted when refinement fails. It decides whether two types are
     * equivalent and learns no substitution. */
    bool (*equivalent)(void *context, Atom *actual, Atom *expected);
    /* Optional observation of an accepted instantiated codomain together
     * with its refinement. It runs before the fold releases its path. */
    bool (*accepted)(void *context, Atom *codomain, const Bindings *refinement);
    /* Optional: what a dependent position's variable binder names, once the
     * argument's type has met the position's, given the later parameter
     * types and the result type; NULL when no atom can be made. Without it a
     * binder names the argument as written. */
    Atom *(*receive)(void *context, Arena *arena, Atom *argument, Atom *domain,
                     Atom *binder, Atom **later, uint32_t later_count,
                     const Bindings *bindings);
    bool first_applicable;
    /* HE's search is depth first: every argument type that fails reports
     * its error, and the errors come in the order of that search. */
    bool depth_first_errors;
    /* Whether the call applies is all that is asked: the errors of one that
     * does not may be left out. */
    bool verdict_alone;
    /* Optional: set when an unfinished search's error comes, in that order,
     * before the first applicable path, or when no path applies after one:
     * the verdict then depends on the bound. */
    bool *unfinished_first;
    /* HE treats metatype recognition as an early success; its mismatch
     * still permits inferred declared types. Other clients may reject it. */
    bool infer_after_metatype_mismatch;
    /* A client that rejects the mismatch still admits an argument declared
     * to have that metatype: a computation answering an atom of that form. */
    bool metatype_by_declared_type;
    /* Report the result type after the argument path's refinement. */
    bool report_refined_result;
    /* A tuple is checked against its demand once it is computed: a range
     * Expression, which says only that the answer is one, meets the type of
     * any, and the demand stays the answer's (he_type_result_demand). */
    bool tuples_checked;
    /* An argument at %Undefined% is typed as at a type variable: every type
     * fits, and a typing that is an error is the call's. Without it nothing
     * is read there, as at Atom. */
    bool undefined_typed;
    /* A programmable classifier supplies positive membership answers;
     * absence and Undefined do not discharge a concrete argument contract. */
    bool require_positive_type;
    /* Optional, with the ownership of infer: the types that a search for the
     * first applicable path tries first, in the order of infer, and `*more`
     * where infer may have others.  Such an answer can accept a call; it
     * refutes none and gives no errors. */
    uint32_t (*infer_leading)(void *context, Atom *subject, Atom ***types,
                              bool *more);
    /* Optional: decides a call that the leading types leave open, without a
     * list of all types.  A call that applies receives in `chosen` the type
     * of each argument on the first applicable path; INCOMPLETE leaves it
     * open. */
    HeTypeApplicability (*choose)(void *context, Arena *arena, Atom *call,
                                  Atom *signature, Atom *expected_result,
                                  Atom **chosen);
    /* Optional: set where a call that does not apply has more paths than
     * HE_TYPE_SEARCH_LIMIT allows, and only the first were followed. */
    bool *limited;
} HeTypeApplicationServices;

HeTypeApplicability he_type_call_applicable(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent_telescope, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts);

#endif
