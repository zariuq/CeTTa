#include "he_type_policy.h"

#include "parser.h"
#include "symbol.h"
#include "search_machine.h"

#include <pthread.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>

/* HE's standard library declarations, in the order of upstream's
 * stdlib.metta (hyperon-experimental).  In HE profiles they are the
 * declarations of the library module &self imports. */
static const char *const HE_LIBRARY_DECLARATIONS[] = {
    "(: = (-> $t $t %Undefined%))",
    "(: ErrorType Type)",
    "(: SpaceType Type)",
    "(: BadType (-> Type Type ErrorDescription))",
    "(: BadArgType (-> Number Type Type ErrorDescription))",
    "(: IncorrectNumberOfArguments ErrorDescription)",
    "(: Error (-> Atom Atom ErrorType))",
    "(: return (-> $t $t))",
    "(: function (-> Atom Atom))",
    "(: eval (-> Atom Atom))",
    "(: evalc (-> Atom SpaceType Atom))",
    "(: chain (-> Atom Variable Atom %Undefined%))",
    "(: unify (-> Atom Atom Atom Atom %Undefined%))",
    "(: cons-atom (-> Atom Expression Atom))",
    "(: decons-atom (-> Expression Atom))",
    "(: context-space (-> SpaceType))",
    "(: collapse-bind (-> Atom Expression))",
    "(: superpose-bind (-> Expression Atom))",
    "(: metta (-> Atom Type SpaceType Atom))",
    "(: id (-> $t $t))",
    "(: noeval (-> Atom Atom))",
    "(: atom-subst (-> Atom Variable Atom Atom))",
    "(: if-decons-expr (-> Expression Variable Variable Atom Atom %Undefined%))",
    "(: if-error (-> Atom Atom Atom %Undefined%))",
    "(: return-on-error (-> Atom Atom %Undefined%))",
    "(: switch (-> %Undefined% Expression %Undefined%))",
    "(: switch-minimal (-> Atom Expression Atom))",
    "(: switch-internal (-> Atom Expression Atom))",
    "(: is-function (-> Type Bool))",
    "(: filter-atom (-> Expression Variable Atom Expression))",
    "(: map-atom (-> Expression Variable Atom Expression))",
    "(: foldl-atom (-> Expression Atom Variable Variable Atom %Undefined%))",
    "(: if (-> Bool Atom Atom $t))",
    "(: let (-> Atom %Undefined% Atom %Undefined%))",
    "(: let* (-> Expression Atom %Undefined%))",
    "(: add-reduct (-> SpaceType %Undefined% (->)))",
    "(: car-atom (-> Expression %Undefined%))",
    "(: cdr-atom (-> Expression Expression))",
    "(: quote (-> Atom Atom))",
    "(: unquote (-> %Undefined% %Undefined%))",
    "(: unique (-> Atom %Undefined%))",
    "(: union (-> Atom Atom %Undefined%))",
    "(: intersection (-> Atom Atom %Undefined%))",
    "(: subtraction (-> Atom Atom %Undefined%))",
    "(: add-reducts (-> SpaceType %Undefined% (->)))",
    "(: add-atoms (-> SpaceType Expression (->)))",
    "(: assertIncludes (-> Atom Expression (->)))",
    "(: assert (-> Atom (->)))",
    "(: @doc (-> Atom DocDescription DocInformal))",
    "(: @doc (-> Atom DocDescription DocParameters DocReturnInformal DocInformal))",
    "(: @desc (-> String DocDescription))",
    "(: @param (-> String DocParameterInformal))",
    "(: @param (-> DocType DocDescription DocParameter))",
    "(: @return (-> String DocReturnInformal))",
    "(: @return (-> DocType DocDescription DocReturn))",
    "(: @doc-formal (-> DocItem DocKindFunction DocType DocDescription DocParameters DocReturn DocFormal))",
    "(: @doc-formal (-> DocItem DocKindAtom DocType DocDescription DocFormal))",
    "(: @doc-formal (-> DocItem DocKindFunction DocType DocDescription DocFormal))",
    "(: @item (-> Atom DocItem))",
    "(: (@kind function) DocKindFunction)",
    "(: (@kind atom) DocKindAtom)",
    "(: @type (-> Type DocType))",
    "(: @params (-> Expression DocParameters))",
    "(: get-doc (-> SpaceType Atom %Undefined%))",
    "(: get-doc-single-atom (-> SpaceType Atom %Undefined%))",
    "(: get-doc-function (-> SpaceType Atom Type %Undefined%))",
    "(: undefined-doc-function-type (-> Expression Type))",
    "(: get-doc-params (-> Expression Atom Expression Expression))",
    "(: get-doc-atom (-> SpaceType Atom %Undefined%))",
    "(: help! (-> Atom (->)))",
    "(: help! (-> (->)))",
    "(: help-internal! (-> Atom (->)))",
    "(: help-internal! (-> Symbol (->)))",
    "(: help-space! (-> SpaceType (->)))",
    "(: help-param! (-> Atom (->)))",
    "(: for-each-in-atom (-> Expression Atom (->)))",
    "(: noreduce-eq (-> Atom Atom Bool))",
    "(: new-state (-> $t (StateMonad $t)))",
    "(: assertEqual (-> Atom Atom (->)))",
    "(: assertEqualMsg (-> Atom Atom Atom (->)))",
    "(: assertAlphaEqual (-> Atom Atom (->)))",
    "(: assertAlphaEqualMsg (-> Atom Atom Atom (->)))",
    "(: assertEqualToResult (-> Atom Atom (->)))",
    "(: assertEqualToResultMsg (-> Atom Atom Atom (->)))",
    "(: assertAlphaEqualToResult (-> Atom Atom (->)))",
    "(: assertAlphaEqualToResultMsg (-> Atom Atom Atom (->)))",
    "(: collapse (-> Atom Atom))",
    "(: case (-> Atom Expression %Undefined%))",
};

/* Upstream equations kept as physical occurrences. The first row stays
 * let. switch-internal is already one row of lib/stdlib.metta, so it is
 * not copied here. switch and case stay intrinsics. */
static const char *const HE_LIBRARY_EQUATIONS[] = {
    "(= (let $pattern $atom $template) (unify $atom $pattern $template Empty))",
    "(= (switch-minimal $atom $cases) (function (chain (decons-atom $cases) $list (chain (eval (switch-internal $atom $list)) $res (chain (eval (if-equal $res NotReducible Empty $res)) $x (return $x))))))",
};

/* HE-fixed library rows installed in place of legacy upstream rows: an
 * unknown part of a type matches any type in match-types too, as in the
 * type checker. */
static const char *const HE_DTT_LIBRARY_ATOMS[] = {
    "(= (match-types $type1 $type2 $then $else) (function (eval (if-equal $type1 %Undefined% (return $then) (eval (if-equal $type2 %Undefined% (return $then) (eval (if-equal $type1 Atom (return $then) (eval (if-equal $type2 Atom (return $then) (chain (eval (undefined-to-variables $type1)) $known1 (chain (eval (undefined-to-variables $type2)) $known2 (unify $known1 $known2 (return $then) (return $else))))))))))))))",
    "(@doc undefined-to-variables (@desc \"Replaces each %Undefined% inside a type by a fresh variable, so that an unknown part of a type matches any type\") (@params ((@param \"Type\"))) (@return \"Type with each %Undefined% replaced by a fresh variable\"))",
    "(= (undefined-to-variables $type) (function (eval (if-equal $type %Undefined% (return $unknown) (chain (eval (get-metatype $type)) $meta (eval (if-equal $meta Expression (chain (eval (map-atom $type $part (eval (undefined-to-variables $part)))) $mapped (return $mapped)) (return $type))))))))",
};

/* Names upstream's library defines or uses without declaring a type for
 * them.  A declaration CeTTa's library carries for such a name would retype
 * upstream's own calls, so HE profiles leave it out. */
static const char *const HE_LIBRARY_UNDECLARED_NAMES[] = {
    "@kind", "empty", "first-from-pair", "match-type-or", "match-types",
    "nop", "type-cast",
};


/* HE's grounded operations carry their own type, as upstream's grounded
 * atoms do (Grounded::type_ in hyperon-experimental's standard library): it
 * is not a declaration atom in any space, and a declaration a program writes
 * for the name does not change it.  These rows are upstream's answers to
 * (get-type NAME) for its grounded tokens; tokens whose grounded type is
 * %Undefined% are absent. */
static const struct {
    const char *name;
    const char *type;
} HE_GROUNDED_TYPES[] = {
    {"%", "(-> Number Number Number)"},
    {"*", "(-> Number Number Number)"},
    {"+", "(-> Number Number Number)"},
    {"-", "(-> Number Number Number)"},
    {"/", "(-> Number Number Number)"},
    {"<", "(-> Number Number Bool)"},
    {"<=", "(-> Number Number Bool)"},
    {"==", "(-> $t $t Bool)"},
    {"=alpha", "(-> Atom Atom Bool)"},
    {">", "(-> Number Number Bool)"},
    {">=", "(-> Number Number Bool)"},
    {"_assert-results-are-alpha-equal", "(-> Atom Atom Atom (->))"},
    {"_assert-results-are-alpha-equal-msg", "(-> Atom Atom Atom Atom (->))"},
    {"_assert-results-are-equal", "(-> Atom Atom Atom (->))"},
    {"_assert-results-are-equal-msg", "(-> Atom Atom Atom Atom (->))"},
    {"_collapse-add-next-atom-from-collapse-bind-result", "(-> Expression Expression Atom)"},
    {"_minimal-foldl-atom", "(-> Expression Atom Variable Variable Atom SpaceType %Undefined%)"},
    {"_new-state", "(-> $t Expression (StateMonad $t))"},
    {"abs-math", "(-> Number Number)"},
    {"acos-math", "(-> Number Number)"},
    {"add-atom", "(-> SpaceType Atom (->))"},
    {"and", "(-> Bool Bool Bool)"},
    {"asin-math", "(-> Number Number)"},
    {"atan-math", "(-> Number Number)"},
    {"bind!", "(-> Symbol %Undefined% (->))"},
    {"capture", "(-> Atom Atom)"},
    {"ceil-math", "(-> Number Number)"},
    {"change-state!", "(-> (StateMonad $tcso) $tcso (StateMonad $tcso))"},
    {"cos-math", "(-> Number Number)"},
    {"floor-math", "(-> Number Number)"},
    {"format-args", "(-> String Expression String)"},
    {"get-atoms", "(-> SpaceType Atom)"},
    {"get-metatype", "(-> Atom Atom)"},
    {"get-state", "(-> (StateMonad $tgso) $tgso)"},
    {"get-type", "(-> Atom %Undefined%)"},
    {"get-type-space", "(-> SpaceType Atom Atom)"},
    {"git-module!", "(-> Atom (->))"},
    {"if-equal", "(-> Atom Atom Atom Atom %Undefined%)"},
    {"import!", "(-> Atom Atom (->))"},
    {"include", "(-> Atom %Undefined%)"},
    {"index-atom", "(-> Expression Number Atom)"},
    {"intersection-atom", "(-> Expression Expression Atom)"},
    {"isinf-math", "(-> Number Bool)"},
    {"isnan-math", "(-> Number Bool)"},
    {"log-math", "(-> Number Number Number)"},
    {"match", "(-> SpaceType Atom Atom %Undefined%)"},
    {"max-atom", "(-> %Undefined% Number)"},
    {"min-atom", "(-> %Undefined% Number)"},
    {"mod-space!", "(-> Atom SpaceType)"},
    {"module-space-no-deps", "(-> SpaceType SpaceType)"},
    {"new-space", "(-> SpaceType)"},
    {"not", "(-> Bool Bool)"},
    {"or", "(-> Bool Bool Bool)"},
    {"pow-math", "(-> Number Number Number)"},
    {"print-alternatives!", "(-> Atom Expression (->))"},
    {"print-mods!", "(-> (->))"},
    {"println!", "(-> %Undefined% (->))"},
    {"register-module!", "(-> Atom (->))"},
    {"remove-atom", "(-> SpaceType Atom (->))"},
    {"round-math", "(-> Number Number)"},
    {"sealed", "(-> Expression Atom Atom)"},
    {"sin-math", "(-> Number Number)"},
    {"size-atom", "(-> Expression Number)"},
    {"sort-strings", "(-> Expression Expression)"},
    {"sqrt-math", "(-> Number Number)"},
    {"subtraction-atom", "(-> Expression Expression Atom)"},
    {"superpose", "(-> Expression %Undefined%)"},
    {"tan-math", "(-> Number Number)"},
    {"trace!", "(-> %Undefined% Atom %Undefined%)"},
    {"trunc-math", "(-> Number Number)"},
    {"union-atom", "(-> Expression Expression Atom)"},
    {"unique-atom", "(-> Expression Atom)"},
    {"xor", "(-> Bool Bool Bool)"},
};

/* Upstream's grounded tokens whose grounded type is %Undefined%, absent
 * from the rows above: their atoms are grounded operations all the same. */
static const char *const HE_GROUNDED_UNTYPED_NAMES[] = {"nop", "pragma!"};

/* The dependent-types edition gives one grounded operation another type:
 * get-type answers atoms, which are kept as they are. */
static const struct {
    const char *name;
    const char *type;
} HE_DTT_GROUNDED_TYPES[] = {
    {"get-type", "(-> Atom Atom)"},
};

/* CeTTa's extensions of grounded operations, outside the profile that keeps
 * upstream's exact semantics. */
static const struct {
    const char *name;
    const char *type;
} HE_GROUNDED_EXTENSION_TYPES[] = {
    {"@<", "(-> $a $b Bool)"},
    {"@<=", "(-> $a $b Bool)"},
    {"@>", "(-> $a $b Bool)"},
    {"@>=", "(-> $a $b Bool)"},
    {"//", "(-> Number Number Number)"},
    {"new-space", "(-> Atom SpaceType)"},
    {"new-space", "(-> Atom Atom SpaceType)"},
    {"import-as!", "(-> Atom Atom Atom (->))"},
    {"raise", "(-> %Undefined% %Undefined%)"},
};

/* The extended profile's own operations: the transform family.  An
 * operation keeps each argument as syntax; a data carrier keeps its field. */
static const struct {
    const char *name;
    uint8_t arity;
    bool carrier;
} HE_GROUNDED_EXTENDED_PROFILE_TYPES[] = {
    {"transform", 3u, false}, {"transform", 4u, false},
    {"tf:cand", 1u, true}, {"tf:cs", 1u, true}, {"tf:fired", 1u, true},
    {"tf:run", 4u, false}, {"tf:split", 2u, false},
    {"tf:propose", 3u, false},
    {"tf:saturate", 3u, false}, {"saturate", 3u, false},
    {"tf:fire", 3u, false}, {"tf:fire-into", 4u, false},
};

#define HE_GROUNDED_TYPE_SLOTS 256u
#define HE_GROUNDED_TYPES_PER_NAME 3u
#define HE_GROUNDED_TIERS 3u

/* A name's types in tier order; counts[t] is how many tier t has.
 * `operation` marks one of upstream's grounded tokens, typed or not;
 * `dtt_type` is the dependent-types edition's type, where it differs. */
typedef struct {
    SymbolId symbol;
    uint32_t counts[HE_GROUNDED_TIERS];
    Atom *types[HE_GROUNDED_TYPES_PER_NAME];
    Atom *dtt_type;
    bool operation;
} HeGroundedTypeSlot;

#define HE_LIBRARY_DECLARATION_COUNT \
    (sizeof HE_LIBRARY_DECLARATIONS / sizeof HE_LIBRARY_DECLARATIONS[0])
#define HE_LIBRARY_EQUATION_COUNT \
    (sizeof HE_LIBRARY_EQUATIONS / sizeof HE_LIBRARY_EQUATIONS[0])
#define HE_DTT_LIBRARY_ATOM_COUNT \
    (sizeof HE_DTT_LIBRARY_ATOMS / sizeof HE_DTT_LIBRARY_ATOMS[0])

struct CettaHeTypeTables {
    HeGroundedTypeSlot slots[HE_GROUNDED_TYPE_SLOTS];
    Arena arena;
    Atom *declarations[HE_LIBRARY_DECLARATION_COUNT];
    /* One-based row links for the immutable library, including overloads. */
    size_t subjects[HE_GROUNDED_TYPE_SLOTS];
    size_t previous[HE_LIBRARY_DECLARATION_COUNT];
    Atom *compat_doc_params;
    Atom *equations[HE_LIBRARY_EQUATION_COUNT];
    Atom *dtt_atoms[HE_DTT_LIBRARY_ATOM_COUNT];
    SymbolId undeclared[sizeof HE_LIBRARY_UNDECLARED_NAMES / sizeof HE_LIBRARY_UNDECLARED_NAMES[0]];
    SymbolId module_space_no_deps;
    uint64_t symbol_instance;
    bool initialized, loaded, dtt_loaded;
};
static _Thread_local CettaHeTypeTables *g_he_active_tables;
static _Thread_local CettaHeTypeTables *g_he_fallback_tables;
static pthread_key_t g_he_fallback_key;
static pthread_once_t g_he_fallback_once = PTHREAD_ONCE_INIT;
_Thread_local SymbolId g_he_module_space_no_deps_symbol = SYMBOL_ID_NONE;

CettaHeTypeTables *he_type_tables_new(void) {
    return calloc(1, sizeof(CettaHeTypeTables));
}
void he_type_tables_free(CettaHeTypeTables *tables) {
    if (!tables) return;
    if (tables->initialized) arena_free(&tables->arena);
    free(tables);
}
static void he_type_tables_thread_free(void *tables) {
    he_type_tables_free(tables);
}
static void he_type_tables_thread_key(void) {
    if (pthread_key_create(&g_he_fallback_key, he_type_tables_thread_free)) abort();
}
static CettaHeTypeTables *he_type_tables_current(void) {
    if (g_he_active_tables) return g_he_active_tables;
    if (!g_he_fallback_tables) {
        pthread_once(&g_he_fallback_once, he_type_tables_thread_key);
        g_he_fallback_tables = he_type_tables_new();
        if (!g_he_fallback_tables || pthread_setspecific(g_he_fallback_key, g_he_fallback_tables))
            cetta_oom(sizeof *g_he_fallback_tables);
    }
    return g_he_fallback_tables;
}
CettaHeTypeTables *he_type_tables_exchange(CettaHeTypeTables *tables) {
    CettaHeTypeTables *previous = g_he_active_tables;
    g_he_active_tables = tables;
    CettaHeTypeTables *current = tables ? tables : g_he_fallback_tables;
    g_he_module_space_no_deps_symbol = current ? current->module_space_no_deps : SYMBOL_ID_NONE;
    return previous;
}
#define g_he_grounded_slots (he_type_tables_current()->slots)
#define g_he_grounded_arena (he_type_tables_current()->arena)
#define g_he_library_declarations (he_type_tables_current()->declarations)
#define g_he_library_equations (he_type_tables_current()->equations)
#define g_he_library_undeclared (he_type_tables_current()->undeclared)

static HeGroundedTypeSlot *he_grounded_slot(SymbolId symbol, bool insert) {
    uint32_t start = ((uint32_t)symbol * 2654435761u) % HE_GROUNDED_TYPE_SLOTS;
    for (uint32_t probe = 0u; probe < HE_GROUNDED_TYPE_SLOTS; probe++) {
        HeGroundedTypeSlot *slot =
            &g_he_grounded_slots[(start + probe) % HE_GROUNDED_TYPE_SLOTS];
        if (slot->symbol == symbol)
            return slot;
        if (slot->symbol == SYMBOL_ID_NONE)
            return insert ? slot : NULL;
    }
    return NULL;
}

/* These fixed catalog terms contain expressions, symbols and scoped variables.
 * A byte bounds one node, one child edge and one padded token byte. Reserving
 * their arena room leaves the ordinary parser's atom constructors unchanged. */
static Atom *he_parse_catalog_atom(const char *text) {
    size_t length = strlen(text);
    size_t unit = sizeof(Atom) + sizeof(Atom *) + 16u;
    if (length > SIZE_MAX / unit) { errno = EOVERFLOW; return NULL; }
    if (!arena_try_reserve(&g_he_grounded_arena, length * unit)) return NULL;
    size_t pos = 0u;
    Atom *atom = parse_sexpr(&g_he_grounded_arena, text, &pos);
    if (atom && pos != length) { errno = EINVAL; return NULL; }
    return atom;
}

/* Tiers are added in order, so a type joins its tier and each later one. */
static bool he_grounded_add_type(const char *name, Atom *type,
                                 HeGroundedTier tier) {
    SymbolId symbol = symbol_try_intern_cstr(g_symbols, name);
    if (symbol == SYMBOL_ID_NONE) return false;
    HeGroundedTypeSlot *slot = he_grounded_slot(symbol, true);
    uint32_t held = slot ? slot->counts[HE_GROUNDED_TIERS - 1u] : 0u;
    if (!type || !slot || held == HE_GROUNDED_TYPES_PER_NAME)
        return false;
    slot->symbol = symbol;
    slot->types[held] = type;
    for (uint32_t later = tier; later < HE_GROUNDED_TIERS; later++)
        slot->counts[later] = held + 1u;
    return true;
}

/* Marks one of upstream's grounded tokens; a type given is the
 * dependent-types edition's. */
static bool he_grounded_mark(const char *name, Atom *dtt_type) {
    SymbolId symbol = symbol_try_intern_cstr(g_symbols, name);
    HeGroundedTypeSlot *slot = symbol == SYMBOL_ID_NONE ? NULL
        : he_grounded_slot(symbol, true);
    if (!slot) return false;
    slot->symbol = symbol;
    slot->operation = true;
    if (dtt_type) slot->dtt_type = dtt_type;
    return true;
}

static bool he_grounded_add(const char *name, const char *text,
                            HeGroundedTier tier) {
    return he_grounded_add_type(name, he_parse_catalog_atom(text), tier);
}

/* (-> Atom ... Atom RESULT) with `arity` arguments, built directly; each
 * distinct type is built once (`built` holds them by arity, carriers at 0). */
static Atom *he_syntax_keeping_type(uint8_t arity, bool carrier,
                                    Atom *built[5]) {
    Arena *a = &g_he_grounded_arena;
    uint8_t slot = carrier ? 0u : arity;
    if (arity > 4u || (carrier && arity != 1u))
        return NULL;
    if (built[slot])
        return built[slot];
    Atom *argument = atom_symbol_id(a, g_builtin_syms.atom);
    Atom *parts[6] = {atom_symbol_id(a, g_builtin_syms.arrow)};
    for (uint8_t field = 1u; field <= arity; field++)
        parts[field] = argument;
    parts[arity + 1u] = carrier
        ? atom_symbol(a, "TfData") : atom_undefined_type(a);
    return built[slot] = atom_expr(a, parts, (uint32_t)arity + 2u);
}


size_t he_library_declaration_count(void) {
    return he_library_tables_init() ? HE_LIBRARY_DECLARATION_COUNT : 0u;
}

Atom *he_library_declaration_at(size_t index) {
    return he_library_tables_init() && index < HE_LIBRARY_DECLARATION_COUNT
        ? g_he_library_declarations[index] : NULL;
}

Atom *he_library_compat_declaration_at(size_t index) {
    Atom *declaration = he_library_declaration_at(index);
    if (!declaration) return NULL;
    Atom *compat = he_type_tables_current()->compat_doc_params;
    return atom_eq(declaration->expr.elems[1], compat->expr.elems[1])
        ? compat : declaration;
}

size_t he_library_equation_count(void) {
    return he_library_tables_init() ? HE_LIBRARY_EQUATION_COUNT : 0u;
}

Atom *he_library_equation_at(size_t index) {
    return he_library_tables_init() && index < HE_LIBRARY_EQUATION_COUNT
        ? g_he_library_equations[index] : NULL;
}

/* he-dtt's library rows, read when he-dtt first asks for them: no other
 * profile reads them. */
static bool he_dtt_library_rows(void) {
    if (!he_library_tables_init())
        return false;
    CettaHeTypeTables *tables = he_type_tables_current();
    if (tables->dtt_loaded)
        return true;
    for (size_t i = 0u; i < HE_DTT_LIBRARY_ATOM_COUNT; i++) {
        Atom *row = he_parse_catalog_atom(HE_DTT_LIBRARY_ATOMS[i]);
        if (!row || row->kind != ATOM_EXPR || row->expr.len < 2u)
            return false;
        tables->dtt_atoms[i] = row;
    }
    tables->dtt_loaded = true;
    return true;
}

size_t he_dtt_library_atom_count(void) {
    return he_dtt_library_rows() ? HE_DTT_LIBRARY_ATOM_COUNT : 0u;
}

Atom *he_dtt_library_atom_at(size_t index) {
    return he_dtt_library_rows() && index < HE_DTT_LIBRARY_ATOM_COUNT
        ? he_type_tables_current()->dtt_atoms[index] : NULL;
}

/* Whether he-dtt's library rows define `head`, so that CeTTa's own
 * definition of it gives way to them. */
bool he_dtt_library_redefines(const Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL || !he_dtt_library_rows())
        return false;
    for (size_t i = 0u; i < HE_DTT_LIBRARY_ATOM_COUNT; i++) {
        Atom *row = he_type_tables_current()->dtt_atoms[i];
        if (!atom_is_symbol_id(row->expr.elems[0], g_builtin_syms.equals))
            continue;
        Atom *pattern = row->expr.elems[1];
        if (pattern->kind == ATOM_EXPR && pattern->expr.len &&
            atom_eq(pattern->expr.elems[0], (Atom *)head))
            return true;
    }
    return false;
}

static bool he_library_has_declaration(const Atom *subject, const CettaExprLen *arity) {
    if (!subject || !he_library_tables_init())
        return false;
    const CettaHeTypeTables *tables = he_type_tables_current();
    bool symbol = subject->kind == ATOM_SYMBOL;
    size_t row = symbol ? tables->subjects[atom_symbol_current_id(subject) % HE_GROUNDED_TYPE_SLOTS]
                        : HE_LIBRARY_DECLARATION_COUNT;
    while (row) {
        size_t i = row - 1u;
        Atom *declaration = tables->declarations[i];
        row = symbol ? tables->previous[i] : i;
        Atom *name = declaration->expr.elems[1];
        if (symbol ? !atom_is_symbol_id(name, atom_symbol_current_id(subject)) : !atom_eq(name, (Atom *)subject))
            continue;
        Atom *type = declaration->expr.elems[2];
        if (!arity || (type->kind == ATOM_EXPR && type->expr.len >= 2u &&
                       type->expr.len - 2u == *arity &&
                       atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow)))
            return true;
    }
    return false;
}

bool he_library_names_subject(const Atom *subject) {
    if (he_library_has_declaration(subject, NULL))
        return true;
    if (!subject || subject->kind != ATOM_SYMBOL || !he_library_tables_init())
        return false;
    for (size_t i = 0u; i < sizeof g_he_library_undeclared /
                            sizeof g_he_library_undeclared[0]; i++)
        if (atom_symbol_current_id(subject) == g_he_library_undeclared[i])
            return true;
    return false;
}

bool he_library_declares(const Atom *subject) {
    return he_library_has_declaration(subject, NULL);
}

bool he_library_declares_arity(const Atom *subject, CettaExprLen arity) {
    return he_library_has_declaration(subject, &arity);
}

static bool he_library_tables_build(void) {
    if (!arena_try_init_detached(&g_he_grounded_arena)) return false;
    he_type_tables_current()->initialized = true;
    /* A nested parameter list has a structural type of its own. Only the
     * legacy catalogue promises the metatype Expression in this field. */
    Atom *compat = he_parse_catalog_atom(
        "(: get-doc-params (-> Expression Atom Expression (Expression Atom)))");
    if (!compat || compat->kind != ATOM_EXPR || compat->expr.len != 3u)
        return false;
    he_type_tables_current()->compat_doc_params = compat;
    for (size_t i = 0u; i < HE_LIBRARY_DECLARATION_COUNT; i++) {
        Atom *declaration = he_parse_catalog_atom(HE_LIBRARY_DECLARATIONS[i]);
        if (!declaration || declaration->kind != ATOM_EXPR ||
            declaration->expr.len != 3u)
            return false;
        CettaHeTypeTables *tables = he_type_tables_current();
        tables->declarations[i] = declaration;
        Atom *subject = declaration->expr.elems[1];
        if (subject->kind == ATOM_SYMBOL) {
            size_t *head = &tables->subjects[atom_symbol_current_id(subject) % HE_GROUNDED_TYPE_SLOTS];
            tables->previous[i] = *head;
            *head = i + 1u;
        }
    }
    for (size_t i = 0u; i < HE_LIBRARY_EQUATION_COUNT; i++) {
        Atom *equation = he_parse_catalog_atom(HE_LIBRARY_EQUATIONS[i]);
        if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u ||
            !atom_is_symbol_id(equation->expr.elems[0], g_builtin_syms.equals))
            return false;
        g_he_library_equations[i] = equation;
    }
    for (size_t i = 0u; i < HE_LIBRARY_EQUATION_COUNT; i++) {
        Atom *equation = he_parse_catalog_atom(HE_LIBRARY_EQUATIONS[i]);
        if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u ||
            !atom_is_symbol_id(equation->expr.elems[0], g_builtin_syms.equals))
            return false;
        g_he_library_equations[i] = equation;
    }
    for (size_t i = 0u; i < sizeof g_he_library_undeclared /
                            sizeof g_he_library_undeclared[0]; i++) {
        g_he_library_undeclared[i] =
            symbol_try_intern_cstr(g_symbols, HE_LIBRARY_UNDECLARED_NAMES[i]);
        if (g_he_library_undeclared[i] == SYMBOL_ID_NONE)
            return false;
    }
    for (size_t i = 0u; i < sizeof HE_GROUNDED_TYPES / sizeof HE_GROUNDED_TYPES[0]; i++) {
        if (!he_grounded_add(HE_GROUNDED_TYPES[i].name,
                             HE_GROUNDED_TYPES[i].type,
                             HE_GROUNDED_TIER_UPSTREAM) ||
            !he_grounded_mark(HE_GROUNDED_TYPES[i].name, NULL))
            return false;
    }
    for (size_t i = 0u; i < sizeof HE_GROUNDED_UNTYPED_NAMES /
                            sizeof HE_GROUNDED_UNTYPED_NAMES[0]; i++) {
        if (!he_grounded_mark(HE_GROUNDED_UNTYPED_NAMES[i], NULL))
            return false;
    }
    for (size_t i = 0u; i < sizeof HE_DTT_GROUNDED_TYPES /
                            sizeof HE_DTT_GROUNDED_TYPES[0]; i++) {
        /* NULL marks a deliberately untyped token. A failed parse of a
         * declared DTT signature must instead abort catalogue construction. */
        Atom *type = he_parse_catalog_atom(HE_DTT_GROUNDED_TYPES[i].type);
        if (!type || !he_grounded_mark(HE_DTT_GROUNDED_TYPES[i].name, type))
            return false;
    }
    for (size_t i = 0u; i < sizeof HE_GROUNDED_EXTENSION_TYPES /
                            sizeof HE_GROUNDED_EXTENSION_TYPES[0]; i++) {
        if (!he_grounded_add(HE_GROUNDED_EXTENSION_TYPES[i].name,
                             HE_GROUNDED_EXTENSION_TYPES[i].type,
                             HE_GROUNDED_TIER_EXTENSIONS))
            return false;
    }
    Atom *syntax_keeping[5] = {NULL, NULL, NULL, NULL, NULL};
    for (size_t i = 0u; i < sizeof HE_GROUNDED_EXTENDED_PROFILE_TYPES /
                            sizeof HE_GROUNDED_EXTENDED_PROFILE_TYPES[0]; i++) {
        if (!he_grounded_add_type(
                HE_GROUNDED_EXTENDED_PROFILE_TYPES[i].name,
                he_syntax_keeping_type(
                    HE_GROUNDED_EXTENDED_PROFILE_TYPES[i].arity,
                    HE_GROUNDED_EXTENDED_PROFILE_TYPES[i].carrier,
                    syntax_keeping),
                HE_GROUNDED_TIER_EXTENDED_PROFILE))
            return false;
    }
    g_he_module_space_no_deps_symbol =
        symbol_lookup_cstr(g_symbols, "module-space-no-deps");
    he_type_tables_current()->module_space_no_deps = g_he_module_space_no_deps_symbol;
    he_type_tables_current()->loaded = g_he_module_space_no_deps_symbol != SYMBOL_ID_NONE;
    return he_type_tables_current()->loaded;
}

bool he_library_tables_init(void) {
    CettaHeTypeTables *tables = he_type_tables_current();
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (tables->initialized && tables->symbol_instance != instance) {
        arena_free(&tables->arena);
        memset(tables, 0, sizeof(*tables));
    }
    if (!tables->initialized) {
        tables->symbol_instance = instance;
        if (!he_library_tables_build()) {
            int error = errno;
            if (tables->initialized) arena_free(&tables->arena);
            memset(tables, 0, sizeof(*tables));
            g_he_module_space_no_deps_symbol = SYMBOL_ID_NONE;
            errno = error;
            return false;
        }
    }
    g_he_module_space_no_deps_symbol = tables->module_space_no_deps;
    return tables->loaded;
}

uint32_t he_grounded_symbol_types(SymbolId symbol, HeGroundedTier tier,
                                  Atom *const **types) {
    if (types)
        *types = NULL;
    if (symbol == SYMBOL_ID_NONE || !he_library_tables_init())
        return 0u;
    HeGroundedTypeSlot *slot = he_grounded_slot(symbol, false);
    uint32_t count = !slot ? 0u : slot->counts[tier];
    if (count != 0u && types)
        *types = slot->types;
    return count;
}

bool he_grounded_operation(SymbolId symbol) {
    if (symbol == SYMBOL_ID_NONE || !he_library_tables_init())
        return false;
    HeGroundedTypeSlot *slot = he_grounded_slot(symbol, false);
    return slot && slot->operation;
}

uint32_t he_dtt_grounded_symbol_types(SymbolId symbol, Atom *const **types) {
    if (types)
        *types = NULL;
    if (symbol == SYMBOL_ID_NONE || !he_library_tables_init())
        return 0u;
    HeGroundedTypeSlot *slot = he_grounded_slot(symbol, false);
    if (slot && slot->dtt_type) {
        if (types)
            *types = &slot->dtt_type;
        return 1u;
    }
    return he_grounded_symbol_types(symbol, HE_GROUNDED_TIER_UPSTREAM, types);
}

static HeTypeDemand he_type_demand_after_atom(
    const Atom *subject, Atom *expected, bool same_metatype, bool variable) {
    if (same_metatype ||
        (atom_is_symbol_id(expected, g_builtin_syms.expression) &&
         atom_is_list(subject)) || variable)
        return HE_TYPE_KEEP;
    if (subject->kind == ATOM_SYMBOL || subject->kind == ATOM_GROUNDED ||
        (subject->kind == ATOM_EXPR && subject->expr.len == 0u) ||
        atom_is_list_form(subject))
        return HE_TYPE_CAST;
    return HE_TYPE_INTERPRET;
}

HeTypeDemand he_type_demand(const Atom *subject, Atom *expected,
                            Atom *metatype) {
    if (atom_is_symbol_id(expected, g_builtin_syms.atom))
        return HE_TYPE_KEEP;
    return he_type_demand_after_atom(subject, expected,
        atom_eq(expected, metatype),
        atom_is_symbol_id(metatype, g_builtin_syms.variable));
}

HeTypeDemand he_type_source_demand(const Atom *subject, Atom *expected) {
    if (atom_is_symbol_id(expected, g_builtin_syms.atom))
        return HE_TYPE_KEEP;
    SymbolId metatype = atom_meta_type_id(subject);
    return he_type_demand_after_atom(subject, expected,
        atom_is_symbol_id(expected, metatype),
        metatype == g_builtin_syms.variable);
}

bool he_type_call_open(Atom *signature, HeTypeCall *call) {
    if (!signature || signature->kind != ATOM_EXPR ||
        signature->expr.len < 2u ||
        !atom_is_symbol_id(signature->expr.elems[0], g_builtin_syms.arrow))
        return false;
    if (call)
        *call = (HeTypeCall){
            .signature = signature,
            .arity = signature->expr.len - 2u,
            .result_type = signature->expr.elems[signature->expr.len - 1u],
        };
    return true;
}

bool he_type_is_tuple_form(Atom *type) {
    return type && type->kind == ATOM_EXPR && !he_type_call_open(type, NULL);
}

HeTypeDomain he_type_domain(Atom *domain, bool dependent_telescope) {
    if (dependent_telescope && domain && domain->kind == ATOM_EXPR &&
        domain->expr.len == 3u &&
        atom_is_symbol_id(domain->expr.elems[0], g_builtin_syms.colon) &&
        domain->expr.elems[1]->kind == ATOM_VAR)
        return (HeTypeDomain){domain->expr.elems[1], domain->expr.elems[2]};
    return (HeTypeDomain){NULL, domain};
}

HeTypeArgumentCheck he_type_argument_check(Atom *expected) {
    if (atom_is_symbol_id(expected, g_builtin_syms.atom) ||
        atom_is_symbol_id(expected, g_builtin_syms.undefined_type))
        return HE_TYPE_ARGUMENT_ANY;
    if (atom_is_meta_type(expected))
        return HE_TYPE_ARGUMENT_METATYPE;
    return HE_TYPE_ARGUMENT_INFER;
}

/* Whether a call of the range `*result` under `bindings` may answer an
 * expression of the type `expected`, although no substitution makes the two
 * alike.  A variable that stands for Atom or %Undefined% is a range as if one
 * of them were declared; of a range Expression where a tuple type is wanted
 * the answer is compared with that type, which `*result` then is. */
static bool he_type_range_leaves_open(const HeTypeApplicationServices *services,
                                      Arena *arena, const Bindings *bindings,
                                      Atom **result, Atom *expected) {
    if (!services->tuples_checked)
        return false;
    Atom *range = bindings_apply_if_vars(bindings, arena, *result);
    if (he_type_is_wildcard(range))
        return true;
    if (!he_type_is_tuple_form(expected) ||
        !atom_is_symbol_id(range, g_builtin_syms.expression))
        return false;
    *result = expected;
    return true;
}

Atom *he_type_result_demand(Arena *arena, Atom *codomain) {
    return atom_is_symbol_id(codomain, g_builtin_syms.expression)
        ? atom_undefined_type(arena) : codomain;
}

/* An identical rigid type symbol cannot learn a substitution. Keep the
 * common monomorphic case out of the general structural matcher. */
static bool he_type_same_symbol(const Atom *actual, const Atom *expected) {
    return actual && expected && actual->kind == ATOM_SYMBOL &&
           expected->kind == ATOM_SYMBOL && atom_symbols_equal(actual, expected);
}

bool he_type_refine(Atom *actual, Atom *expected, Bindings *bindings,
                     Arena *arena) {
    if (he_type_is_wildcard(actual) || he_type_is_wildcard(expected) ||
        he_type_same_symbol(actual, expected))
        return true;
    if (type_match_shares_space_class(actual, expected, bindings)) return true;
    return match_atoms_with_undefined_wildcard(actual, expected, bindings,
                                               arena);
}

bool he_type_refine_builder(Atom *actual, Atom *expected,
                             BindingsBuilder *builder, Arena *arena) {
    if (he_type_is_wildcard(actual) || he_type_is_wildcard(expected) ||
        he_type_same_symbol(actual, expected))
        return true;
    if (type_match_shares_space_class(actual, expected,
                                      bindings_builder_bindings(builder)))
        return true;
    return match_atoms_with_undefined_wildcard_builder(actual, expected,
                                                       builder, arena);
}

void he_type_errors_init(HeTypeErrors *errors) {
    errors->items = errors->inline_items;
    errors->len = 0u;
    errors->cap = sizeof errors->inline_items / sizeof errors->inline_items[0];
}

void he_type_errors_free(HeTypeErrors *errors) {
    if (!errors) return;
    if (errors->items != errors->inline_items) free(errors->items);
    he_type_errors_init(errors);
}

static bool grow_atoms(Atom ***items, uint32_t len, uint32_t *capacity,
                       Atom **inline_items) {
    if (len < *capacity) return true;
    uint32_t next = *capacity * 2u;
    if (next <= *capacity || (size_t)next > SIZE_MAX / sizeof(Atom *))
        return false;
    Atom **grown = cetta_malloc(sizeof(*grown) * (size_t)next);
    if (!grown) return false;
    memcpy(grown, *items, sizeof(*grown) * (size_t)len);
    if (*items != inline_items) free(*items);
    *items = grown;
    *capacity = next;
    return true;
}

bool he_type_errors_push(HeTypeErrors *errors, Atom *error) {
    if (!errors || errors->len == UINT32_MAX ||
        !grow_atoms(&errors->items, errors->len, &errors->cap, errors->inline_items))
        return false;
    errors->items[errors->len++] = error;
    return true;
}

void he_type_contracts_init(HeTypeContracts *contracts) {
    contracts->items = contracts->inline_items;
    contracts->len = 0u;
    contracts->cap = sizeof contracts->inline_items / sizeof contracts->inline_items[0];
}

void he_type_contracts_free(HeTypeContracts *contracts) {
    if (!contracts) return;
    if (contracts->items != contracts->inline_items) free(contracts->items);
    he_type_contracts_init(contracts);
}

bool he_type_contracts_push_unique(HeTypeContracts *contracts, Atom *type) {
    if (!contracts) return true;
    for (uint32_t i = 0u; i < contracts->len; i++)
        if (atom_eq(contracts->items[i], type)) return true;
    if (contracts->len == UINT32_MAX ||
        !grow_atoms(&contracts->items, contracts->len, &contracts->cap, contracts->inline_items))
        return false;
    contracts->items[contracts->len++] = type;
    return true;
}

typedef struct {
    Bindings *items;
    uint32_t len, cap;
    Bindings inline_items[4];
} ApplyBindings;

static void apply_bindings_init(ApplyBindings *bindings) {
    bindings->items = bindings->inline_items;
    bindings->len = 0u;
    bindings->cap = sizeof bindings->inline_items / sizeof bindings->inline_items[0];
}

static void apply_bindings_free(ApplyBindings *bindings) {
    for (uint32_t i = 0u; i < bindings->len; i++) bindings_free(&bindings->items[i]);
    if (bindings->items != bindings->inline_items) free(bindings->items);
    apply_bindings_init(bindings);
}

static Bindings *apply_bindings_push(ApplyBindings *bindings) {
    if (bindings->len == UINT32_MAX) return NULL;
    if (bindings->len == bindings->cap) {
        uint32_t capacity = bindings->cap * 2u;
        if (capacity <= bindings->cap) capacity = UINT32_MAX;
        if ((size_t)capacity > SIZE_MAX / sizeof(Bindings)) return NULL;
        Bindings *items = cetta_malloc(sizeof(*items) * (size_t)capacity);
        if (!items) return NULL;
        memcpy(items, bindings->items, sizeof(*items) * (size_t)bindings->len);
        if (bindings->items != bindings->inline_items) free(bindings->items);
        bindings->items = items;
        bindings->cap = capacity;
    }
    Bindings *slot = &bindings->items[bindings->len++];
    bindings_init(slot);
    return slot;
}

static bool apply_bindings_move(ApplyBindings *bindings, Bindings *source) {
    Bindings *slot = apply_bindings_push(bindings);
    if (!slot) return false;
    bindings_move(slot, source);
    return true;
}

static bool apply_bindings_clone(ApplyBindings *bindings, const Bindings *source) {
    Bindings *slot = apply_bindings_push(bindings);
    if (!slot) return false;
    if (bindings_clone(slot, source)) return true;
    bindings_free(slot);
    bindings->len--;
    return false;
}

static void apply_bindings_replace(ApplyBindings *destination, ApplyBindings *source) {
    apply_bindings_free(destination);
    if (source->items != source->inline_items) {
        destination->items = source->items;
        destination->len = source->len;
        destination->cap = source->cap;
    } else {
        memcpy(destination->inline_items, source->inline_items,
               sizeof(Bindings) * (size_t)source->len);
        destination->len = source->len;
    }
    apply_bindings_init(source);
}

static HeTypeDomain apply_domain(const HeTypeApplicationServices *services,
                                 Atom *domain, bool dependent) {
    return services->domain ? services->domain(services->context, domain)
        : he_type_domain(domain, dependent);
}

/* A name is instantiated in the later domains and in the result; only a
 * variable binder enters the binding store, bound to what the function
 * receives (services->receive) or else to the argument as written. A binder
 * a static typing already bound keeps that value. */
static bool apply_bind_domain(const HeTypeApplicationServices *services,
                              Arena *arena, BindingsBuilder *builder,
                              Atom *signature, CettaExprIndex index,
                              Atom *domain, Atom *argument, bool dependent) {
    HeTypeDomain view = apply_domain(services, domain, dependent);
    if (!view.binder || view.binder->kind != ATOM_VAR)
        return true;
    if (!services->receive)
        return bindings_builder_add_var_fresh(builder, view.binder, argument);
    const Bindings *current = bindings_builder_bindings(builder);
    Atom *bound = bindings_apply_if_vars(current, arena, view.binder);
    if (bound && !(bound->kind == ATOM_VAR &&
                   var_id_eq(bound->var_id, view.binder->var_id)))
        return true;
    /* The later parameter types and the result type. */
    Atom **later = signature->expr.elems + index + 2u;
    uint32_t later_count = (uint32_t)(signature->expr.len - index - 2u);
    Atom *received = services->receive(services->context, arena, argument,
                                       view.formal, view.binder, later,
                                       later_count, current);
    return received &&
        bindings_builder_add_var_fresh(builder, view.binder, received);
}

#define HE_TYPE_TELESCOPE_NAMES 8u

/* How many paths of HE's search a quiet fold over leading types follows. */
#define HE_TYPE_LEADING_PATHS 32u
/* What a fold over all types keeps counts, up to HE_TYPE_SEARCH_LIMIT, for a
 * path this much and four for each variable that it has bound, and a quarter of
 * this for an error; a fold that would keep more follows the first paths
 * alone.  Those paths, with few variables, take what the call is long, and do
 * not count. */
#define HE_TYPE_PATH_ATOMS 64u

static bool apply_refine(const HeTypeApplicationServices *services,
                          Atom *actual, Atom *expected, BindingsBuilder *builder,
                          Arena *arena) {
    bool (*refine)(Atom *, Atom *, BindingsBuilder *, Arena *) =
        services->refine ? services->refine : he_type_refine_builder;
    if (!services->convert)
        return refine(actual, expected, builder, arena);
    uint32_t mark = bindings_builder_save(builder);
    if (refine(actual, expected, builder, arena)) return true;
    bindings_builder_rollback(builder, mark);
    return services->convert(services->context, &actual, &expected,
                             bindings_builder_bindings(builder)) &&
        refine(actual, expected, builder, arena);
}

static Atom *argument_error(Arena *arena, Atom *expression, CettaExprIndex index,
                             Atom *expected, Atom *actual) {
    Atom *reason = atom_expr(arena, (Atom *[]){atom_symbol(arena, "BadArgType"),
                               atom_int(arena, (int64_t)index), expected, actual}, 4u);
    return atom_error(arena, expression, reason);
}

/* HE's search for an applicable path is depth first: each argument type is
 * a branch, tried in order, and an error comes where that search meets it.
 * The breadth-first fold records where each path comes from, its parent
 * path and the index of the argument type that continued it, and keeps
 * each error as a description at its place: a path at its level and the
 * type tried there (APPLY_AFTER_TYPES after all of them, APPLY_AT_PATH the
 * path itself). A call that applies needs none of them; a call that does
 * not has its errors built in the order of the search. A call that has not
 * branched, one path whose every argument took its first type, records
 * nothing: its history is implicit until it branches. Small calls use no
 * allocation for this. */
#define APPLY_AFTER_TYPES UINT32_MAX
#define APPLY_AT_PATH (UINT32_MAX - 1u)
#define APPLY_NO_PATH UINT32_MAX

typedef struct {
    uint32_t parent, choice;
} ApplyStep;

typedef enum {
    APPLY_PENDING_ARGUMENT,
    APPLY_PENDING_RESULT,
    APPLY_PENDING_READY,
} ApplyPendingKind;

/* An error not built yet: an argument's (index, expected, actual), a result
 * type's (expected, instance), or one built already (expected). */
typedef struct {
    uint32_t level, path, choice, index;
    ApplyPendingKind kind;
    bool unfinished;
    Atom *expected, *actual;
} ApplyPending;

typedef struct {
    /* While `straight`, levels 1..levels each hold the one step (0, 0) and
     * the current level `here` steps of it (0 or 1); nothing is stored. */
    bool straight;
    uint32_t levels, here;
    ApplyStep *steps;
    uint32_t step_len, step_cap;
    /* starts[l - 1]: the first step of level l. */
    uint32_t *starts;
    uint32_t start_len, start_cap;
    ApplyPending *pending;
    uint32_t pending_len, pending_cap;
    ApplyStep step_inline[16];
    uint32_t start_inline[8];
    ApplyPending pending_inline[8];
} ApplyOrder;

static inline void apply_order_init(ApplyOrder *order) {
    order->straight = true;
    order->levels = 0u;
    order->here = 0u;
    order->steps = order->step_inline;
    order->step_len = 0u;
    order->step_cap = sizeof order->step_inline / sizeof order->step_inline[0];
    order->starts = order->start_inline;
    order->start_len = 0u;
    order->start_cap = sizeof order->start_inline / sizeof order->start_inline[0];
    order->pending = order->pending_inline;
    order->pending_len = 0u;
    order->pending_cap = sizeof order->pending_inline / sizeof order->pending_inline[0];
}

static void apply_order_free(ApplyOrder *order) {
    if (order->steps != order->step_inline) free(order->steps);
    if (order->starts != order->start_inline) free(order->starts);
    if (order->pending != order->pending_inline) free(order->pending);
    apply_order_init(order);
}

static bool apply_order_grow(void **items, uint32_t *cap, const void *inline_items,
                             size_t size) {
    uint32_t wanted = *cap * 2u;
    if (wanted <= *cap || (size_t)wanted > SIZE_MAX / size) return false;
    void *grown = cetta_malloc(size * (size_t)wanted);
    if (!grown) return false;
    memcpy(grown, *items, size * (size_t)*cap);
    if (*items != inline_items) free(*items);
    *items = grown;
    *cap = wanted;
    return true;
}

static bool apply_order_start(ApplyOrder *order) {
    if (order->start_len == order->start_cap &&
        !apply_order_grow((void **)&order->starts, &order->start_cap,
                          order->start_inline, sizeof(uint32_t)))
        return false;
    order->starts[order->start_len++] = order->step_len;
    return true;
}

static bool apply_order_store(ApplyOrder *order, uint32_t parent, uint32_t choice) {
    if (order->step_len == order->step_cap &&
        !apply_order_grow((void **)&order->steps, &order->step_cap,
                          order->step_inline, sizeof(ApplyStep)))
        return false;
    order->steps[order->step_len++] = (ApplyStep){parent, choice};
    return true;
}

/* The paths of the next level begin. */
static inline bool apply_order_level(ApplyOrder *order) {
    if (order->straight) {
        order->levels++;
        order->here = 0u;
        return true;
    }
    return apply_order_start(order);
}

/* The call branches: its implicit history is stored. */
static bool apply_order_branch(ApplyOrder *order) {
    order->straight = false;
    for (uint32_t level = 1u; level <= order->levels; level++) {
        if (!apply_order_start(order)) return false;
        if ((level < order->levels || order->here) &&
            !apply_order_store(order, 0u, 0u))
            return false;
    }
    return true;
}

static inline bool apply_order_step(ApplyOrder *order, uint32_t parent, uint32_t choice) {
    if (order->straight) {
        if (order->here == 0u && parent == 0u && choice == 0u) {
            order->here = 1u;
            return true;
        }
        if (!apply_order_branch(order)) return false;
    }
    return apply_order_store(order, parent, choice);
}

static inline bool apply_order_pending(ApplyOrder *order, ApplyPending pending) {
    if (order->pending_len == order->pending_cap &&
        !apply_order_grow((void **)&order->pending, &order->pending_cap,
                          order->pending_inline, sizeof(ApplyPending)))
        return false;
    order->pending[order->pending_len++] = pending;
    return true;
}

/* Where an error stands among the steps as the search meets them: before the
 * step of the number `step`.  Before one step the errors of a longer path come
 * first, and those of one path by the type tried. */
typedef struct {
    uint32_t step, level, choice, index;
} ApplyPlace;

/* The step of a path of a level, 0 for the path that has none. */
static uint32_t apply_order_path(const ApplyOrder *order, uint32_t level, uint32_t path) {
    return level ? order->starts[level - 1u] + path + 1u : 0u;
}

/* Numbers the steps as the search meets them: at a step its number, and
 * step_len + 1 behind it that of the step after all that continue it.  The
 * steps of a level stand in the order of their paths, and those of one path
 * in the order of its types.  NULL where there is no memory. */
static uint32_t *apply_order_numbers(const ApplyOrder *order) {
    size_t len = (size_t)order->step_len + 1u;
    uint32_t *number = cetta_malloc(sizeof(uint32_t) * 2u * len);
    if (!number) return NULL;
    uint32_t *after = number + len;
    for (size_t at = 0u; at < len; at++) after[at] = 1u;
    uint32_t end = order->step_len;
    for (uint32_t level = order->start_len; level; level--) {
        for (uint32_t step = end; step > order->starts[level - 1u]; step--)
            after[apply_order_path(order, level - 1u, order->steps[step - 1u].parent)] += after[step];
        end = order->starts[level - 1u];
    }
    number[0] = 0u;
    for (uint32_t level = 1u; level <= order->start_len; level++) {
        uint32_t first = order->starts[level - 1u];
        end = level < order->start_len ? order->starts[level] : order->step_len;
        for (uint32_t step = first; step < end; step++) {
            uint32_t parent = order->steps[step].parent;
            number[step + 1u] = step > first && order->steps[step - 1u].parent == parent
                ? number[step] + after[step]
                : number[apply_order_path(order, level - 1u, parent)] + 1u;
        }
    }
    for (size_t at = 0u; at < len; at++) after[at] += number[at];
    return number;
}

/* The step before which a path's type `choice` has its error: the first that
 * continues the path with this type or a later one, or else the one after all
 * that continue the path. */
static uint32_t apply_order_place(const ApplyOrder *order, const uint32_t *number,
                                  uint32_t level, uint32_t path, uint32_t choice) {
    uint32_t low = level < order->start_len ? order->starts[level] : order->step_len;
    uint32_t end = level + 1u < order->start_len ? order->starts[level + 1u] : order->step_len;
    for (uint32_t high = end; low < high;) {
        uint32_t middle = low + (high - low) / 2u;
        ApplyStep step = order->steps[middle];
        if (step.parent < path || (step.parent == path && step.choice < choice))
            low = middle + 1u;
        else
            high = middle;
    }
    if (low < end && order->steps[low].parent == path) return number[low + 1u];
    return number[(size_t)order->step_len + 1u + apply_order_path(order, level, path)];
}

/* Whether an unfinished enumeration's error comes, in the order of the
 * search, before the applicable path `accepted` of level `level`, or there
 * is no applicable path after one. */
static bool apply_order_unfinished_first(const ApplyOrder *order, uint32_t level,
                                         uint32_t accepted, bool *answer) {
    *answer = false;
    bool any = false;
    for (uint32_t i = 0u; i < order->pending_len && !any; i++)
        any = order->pending[i].unfinished;
    if (!any) return true;
    if (accepted == APPLY_NO_PATH) {
        *answer = true;
        return true;
    }
    /* The errors beside the one path of a call that has not branched come
     * after it. */
    if (order->straight) return true;
    uint32_t *number = apply_order_numbers(order);
    if (!number) return false;
    uint32_t path = number[apply_order_path(order, level, accepted)];
    for (uint32_t i = 0u; i < order->pending_len && !*answer; i++) {
        const ApplyPending *pending = &order->pending[i];
        *answer = pending->unfinished &&
            apply_order_place(order, number, pending->level, pending->path,
                              pending->choice) <= path;
    }
    free(number);
    return true;
}

static Atom *apply_pending_error(Arena *arena, Atom *expression,
                                 const ApplyPending *pending) {
    switch (pending->kind) {
    case APPLY_PENDING_ARGUMENT:
        return argument_error(arena, expression, pending->index,
                              pending->expected, pending->actual);
    case APPLY_PENDING_RESULT:
        return atom_error(arena, expression,
            atom_expr3(arena, atom_symbol(arena, "BadType"),
                       pending->expected, pending->actual));
    case APPLY_PENDING_READY:
        return pending->expected;
    }
    return NULL;
}

static int apply_place_compare(const void *left, const void *right) {
    const ApplyPlace *x = left, *y = right;
    if (x->step != y->step) return x->step < y->step ? -1 : 1;
    if (x->level != y->level) return x->level > y->level ? -1 : 1;
    if (x->choice != y->choice) return x->choice < y->choice ? -1 : 1;
    return x->index < y->index ? -1 : x->index > y->index;
}

/* The errors of a call that does not apply, in the order of the search;
 * errors at one place in the order they were found. */
static bool apply_order_publish(const ApplyOrder *order, Arena *arena, Atom *expression,
                                HeTypeErrors *errors) {
    uint32_t count = order->pending_len;
    if (count == 0u) return true;
    if (count == 1u) {
        Atom *error = apply_pending_error(arena, expression, &order->pending[0]);
        return error && he_type_errors_push(errors, error);
    }
    uint32_t *number = order->straight ? NULL : apply_order_numbers(order);
    ApplyPlace *places = cetta_malloc(sizeof(*places) * (size_t)count);
    bool saved = places && (number || order->straight);
    for (uint32_t i = 0u; saved && i < count; i++) {
        const ApplyPending *pending = &order->pending[i];
        places[i] = (ApplyPlace){
            .step = number ? apply_order_place(order, number, pending->level,
                                               pending->path, pending->choice) : 0u,
            .level = pending->level, .choice = pending->choice, .index = i};
    }
    if (saved)
        qsort(places, count, sizeof(*places), apply_place_compare);
    for (uint32_t i = 0u; saved && i < count; i++) {
        Atom *error = apply_pending_error(arena, expression, &order->pending[places[i].index]);
        saved = error && he_type_errors_push(errors, error);
    }
    free(number);
    free(places);
    return saved;
}

/* One fold of a call. `quiet` keeps no errors: it answers whether the call
 * applies, as cheaply as can be. Each use is compiled for its own `quiet`.
 * With `cut` a fold follows the paths that HE's search tries first, with `all`
 * as many as HE_TYPE_SEARCH_LIMIT allows and none where that is not all of
 * them: a quiet one, over the leading types of each argument, accepts the path
 * that HE accepts, or says in `*cut` that a later one may still apply.  With
 * `chosen` each argument has only the type chosen for it. */
static inline __attribute__((always_inline)) HeTypeApplicability he_type_call_fold(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts, bool quiet, bool *cut,
    bool all, bool *open_failures, const Bindings *initial,
    Atom *const *chosen) {
    HeTypeCall call;
    uint32_t written = 0u;
    if (services && services->unfinished_first)
        *services->unfinished_first = false;
    if (!arena || !expression || !expected_result || !services || !services->infer ||
        !errors || !he_type_call_open(signature, &call))
        return HE_TYPE_APPLICATION_INCOMPLETE;
    CettaExprLen supplied = expression->kind == ATOM_EXPR && expression->expr.len
        ? expression->expr.len - 1u : 0u;
    if (supplied != call.arity) {
        return quiet || he_type_errors_push(errors, atom_error(arena, expression,
                   atom_symbol(arena, "IncorrectNumberOfArguments")))
            ? HE_TYPE_INAPPLICABLE : HE_TYPE_APPLICATION_INCOMPLETE;
    }

    if (services->normalize &&
        !services->normalize(services->context, expected_result, &expected_result))
        return HE_TYPE_APPLICATION_INCOMPLETE;
    ApplyBindings paths;
    apply_bindings_init(&paths);
    Bindings *start = apply_bindings_push(&paths);
    if (!start || (initial && !bindings_copy(start, initial))) {
        apply_bindings_free(&paths);
        return HE_TYPE_APPLICATION_INCOMPLETE;
    }
    /* HE's search places its paths and errors; see ApplyOrder. */
    bool depth_first = services->depth_first_errors && !quiet;
    ApplyOrder order;
    if (!quiet)
        apply_order_init(&order);
    uint32_t level = 0u;
    Atom *names[HE_TYPE_TELESCOPE_NAMES];
    Atom *named_arguments[HE_TYPE_TELESCOPE_NAMES];
    size_t named = 0u;
    for (CettaExprIndex i = 0u; i < call.arity && paths.len; i++) {
        Atom *domain = signature->expr.elems[i + 1u];
        if (named)
            domain = services->instantiate(services->context, arena, domain,
                                           names, named_arguments, named);
        Atom *argument = expression->expr.elems[i + 1u];
        if (services->source_argument)
            argument = services->source_argument(services->context, argument);
        ApplyBindings next;
        apply_bindings_init(&next);
        /* HE's typings of a written argument do not depend on the path that
         * asks for them: they are read where the first path does. */
        Atom **actual = NULL;
        uint32_t count = 0u;
        bool read = false, more = false;
        if (depth_first && !apply_order_level(&order)) goto incomplete;
        bool leading = quiet && cut && services->infer_leading &&
            argument && argument->kind == ATOM_EXPR;
        /* The paths come in the order of HE's search: once one may go on
         * beyond what is read of it, those after it are left. */
        bool ended = false;
        for (uint32_t p = 0u; p < paths.len && !ended; p++) {
            HeTypeDomain view = apply_domain(services, domain, dependent);
            Atom *expected = bindings_apply_if_vars(&paths.items[p], arena, view.formal);
            if (services->normalize &&
                !services->normalize(services->context, expected, &expected))
                goto incomplete;
            HeTypeArgumentCheck check = he_type_argument_check(expected);
            /* An expression alone can have no typing but errors. */
            bool any_type = services->undefined_typed &&
                atom_is_symbol_id(view.formal, g_builtin_syms.undefined_type) &&
                argument && (!quiet || argument->kind == ATOM_EXPR);
            if (any_type)
                check = HE_TYPE_ARGUMENT_INFER;
            /* A type variable whose value is a metatype demands it as if
             * written, except that it holds no expression: an expression is
             * evaluated for it, so its type compares with the metatype, with
             * the interpreter's matching, in which a value of type Atom fits
             * it.  A bare metatype needs no conversion of a profile's own. */
            bool metatype_variable = false;
            if (check == HE_TYPE_ARGUMENT_METATYPE && view.formal->kind == ATOM_VAR &&
                argument->kind == ATOM_EXPR &&
                services->infer_after_metatype_mismatch) {
                check = HE_TYPE_ARGUMENT_INFER;
                metatype_variable = true;
            }
            if (check == HE_TYPE_ARGUMENT_ANY ||
                (services->takes_source &&
                 services->takes_source(services->context, expected))) {
                if (services->receive) {
                    /* The binder names what the function receives here too. */
                    BindingsBuilder candidate;
                    if (!bindings_builder_init(&candidate, &paths.items[p])) goto incomplete;
                    bool bound = apply_bind_domain(services, arena, &candidate, signature, i,
                                                   domain, argument, dependent);
                    bool saved = !bound ||
                        (apply_bindings_clone(&next, bindings_builder_bindings(&candidate)) &&
                         (!depth_first || apply_order_step(&order, p, 0u)));
                    bindings_builder_free(&candidate);
                    if (!saved) goto incomplete;
                    continue;
                }
                if (!apply_bindings_move(&next, &paths.items[p]) ||
                    (depth_first && !apply_order_step(&order, p, 0u)))
                    goto incomplete;
                continue;
            }
            bool metatype_fits = check == HE_TYPE_ARGUMENT_METATYPE &&
                atom_meta_type_accepts(arena, expected, argument);
            if (check == HE_TYPE_ARGUMENT_METATYPE && !metatype_fits &&
                !services->infer_after_metatype_mismatch) {
                free(actual);
                actual = NULL;
                count = services->infer(services->context, argument, &actual);
                read = !leading && services->infer_leading;
                if (count == HE_TYPES_UNREAD) goto incomplete;
                for (uint32_t t = 0u; services->metatype_by_declared_type &&
                     !metatype_fits && t < count; t++)
                    metatype_fits = atom_eq(actual[t], expected);
                bool saved = true;
                if (!metatype_fits && !quiet) {
                    Atom *error = argument_error(arena, expression, i + 1u, expected,
                        count ? actual[0] : get_meta_type(arena, argument));
                    saved = depth_first
                        ? apply_order_pending(&order, (ApplyPending){i, p, 0u, 0u,
                              APPLY_PENDING_READY, false, error, NULL})
                        : he_type_errors_push(errors, error);
                }
                if (!saved) goto incomplete;
                if (!metatype_fits) continue;
            }
            if (metatype_fits) {
                BindingsBuilder candidate;
                if (!bindings_builder_init(&candidate, &paths.items[p])) goto incomplete;
                bool matched = apply_bind_domain(services, arena, &candidate, signature, i,
                                                 domain, argument, dependent);
                bool saved = !matched ||
                    (apply_bindings_clone(&next, bindings_builder_bindings(&candidate)) &&
                     (!depth_first || apply_order_step(&order, p, 0u)));
                bindings_builder_free(&candidate);
                if (!saved) goto incomplete;
                continue;
            }
            /* A metatype match is an early success, not a closed rejection.
             * Otherwise infer declared types and use ordinary refinement;
             * an undeclared subject can still have wildcard Undefined. */
            if (chosen && !read) {
                if (!chosen[i]) goto incomplete;
                actual = cetta_malloc(sizeof(*actual));
                if (!actual) goto incomplete;
                actual[0] = chosen[i];
                count = 1u;
                read = true;
            } else if (!read) {
                free(actual);
                actual = NULL;
                count = leading
                    ? services->infer_leading(services->context, argument, &actual,
                                              &more)
                    : services->infer(services->context, argument, &actual);
                read = services->infer_leading != NULL;
            }
            if (count == HE_TYPES_UNREAD) goto incomplete;
            ended = more;
            if (!count && ended)
                break;
            /* The errors with which the argument's enumeration was left
             * unfinished end its branch, after its types. */
            Atom **unfinished = NULL;
            uint32_t unfinished_count = services->unfinished
                ? services->unfinished(services->context, &unfinished) : 0u;
            if (!count) {
                bool saved = true;
                Atom **only = NULL;
                uint32_t only_count = !unfinished_count && services->argument_errors
                    ? services->argument_errors(services->context, &only) : 0u;
                if (unfinished_count) {
                    /* The branch has only its errors. */
                } else if (only_count) {
                    /* Every typing of the argument is an error: they are the
                     * branch's errors. */
                    for (uint32_t u = 0u; saved && !quiet && u < only_count; u++)
                        saved = depth_first
                            ? apply_order_pending(&order, (ApplyPending){i, p, APPLY_AFTER_TYPES,
                                  0u, APPLY_PENDING_READY, false, only[u], NULL})
                            : he_type_errors_push(errors, only[u]);
                } else if (services->require_positive_type) {
                    if (depth_first)
                        saved = apply_order_pending(&order, (ApplyPending){i, p, 0u, i + 1u,
                            APPLY_PENDING_ARGUMENT, false, expected,
                            atom_undefined_type(arena)});
                    else if (!quiet)
                        saved = he_type_errors_push(errors, argument_error(arena, expression,
                            i + 1u, expected, atom_undefined_type(arena)));
                } else {
                    saved = apply_bindings_move(&next, &paths.items[p]) &&
                        (!depth_first || apply_order_step(&order, p, 0u));
                }
                for (uint32_t u = 0u; saved && !quiet && u < unfinished_count; u++)
                    saved = depth_first
                        ? apply_order_pending(&order, (ApplyPending){i, p, APPLY_AFTER_TYPES,
                              0u, APPLY_PENDING_READY, true, unfinished[u], NULL})
                        : he_type_errors_push(errors, unfinished[u]);
                if (!saved) goto incomplete;
                continue;
            }
            bool found = false;
            bool kept = true;
            SearchContext trial;
            search_context_init_owned(&trial, &paths.items[p], NULL);
            for (uint32_t t = 0u; t < count && kept &&
                                  !(quiet && any_type && found); t++) {
                /* HE tries each of the argument's types as its own branch:
                 * in its search, each type that fails has its error in its
                 * place, whether or not another type continues the call. */
                if ((services->require_positive_type &&
                     atom_is_symbol_id(actual[t], g_builtin_syms.undefined_type)) ||
                    (services->refuted &&
                     services->refuted(services->context, argument, actual[t],
                                       expected))) {
                    if (depth_first)
                        kept = apply_order_pending(&order, (ApplyPending){i, p, t, i + 1u,
                            APPLY_PENDING_ARGUMENT, false, expected, actual[t]});
                    continue;
                }
                ChoicePoint point = search_context_save(&trial);
                bool matched = metatype_variable
                    ? he_type_refine_builder(actual[t], expected, search_context_builder(&trial), arena)
                    : apply_refine(services, actual[t], expected, search_context_builder(&trial), arena);
                if (!matched && services->equivalent) {
                    /* Undo the failed attempt's partial substitution. */
                    search_context_rollback(&trial, point);
                    point = search_context_save(&trial);
                    matched = services->equivalent(services->context, actual[t], expected);
                }
                matched = matched &&
                    apply_bind_domain(services, arena, search_context_builder(&trial),
                                      signature, i, domain, argument, dependent);
                if (cut && all) {
                    uint32_t bound = 4u * search_context_bindings(&trial)->len;
                    if (p >= HE_TYPE_LEADING_PATHS || bound > HE_TYPE_PATH_ATOMS ||
                        next.len >= HE_TYPE_LEADING_PATHS)
                        written += matched ? HE_TYPE_PATH_ATOMS + bound
                                           : HE_TYPE_PATH_ATOMS / 4u;
                }
                if (cut && (all ? written > HE_TYPE_SEARCH_LIMIT
                            : quiet ? matched && next.len == HE_TYPE_LEADING_PATHS
                                    : next.len + order.pending_len >= HE_TYPE_LEADING_PATHS)) {
                    ended = true;
                    break;
                }
                bool saved = !matched ||
                    (apply_bindings_clone(&next, search_context_bindings(&trial)) &&
                     (!depth_first || apply_order_step(&order, p, t)));
                search_context_rollback(&trial, point);
                if (!saved) {
                    search_context_free(&trial);
                    goto incomplete;
                }
                found |= matched;
                if (depth_first && !matched)
                    kept = apply_order_pending(&order, (ApplyPending){i, p, t, i + 1u,
                        APPLY_PENDING_ARGUMENT, false, expected, actual[t]});
            }
            search_context_free(&trial);
            /* A parameter with variables may be met once other arguments
             * bind them, or bind them differently. */
            if (!found && open_failures && atom_has_vars(view.formal))
                *open_failures = true;
            /* Outside HE's search, the types fail together. */
            bool saved = kept;
            for (uint32_t t = 0u; saved && !quiet && !depth_first && !found && t < count; t++)
                saved = he_type_errors_push(errors, argument_error(
                    arena, expression, i + 1u, expected, actual[t]));
            for (uint32_t u = 0u; saved && !quiet && u < unfinished_count; u++)
                saved = depth_first
                    ? apply_order_pending(&order, (ApplyPending){i, p, APPLY_AFTER_TYPES,
                          0u, APPLY_PENDING_READY, true, unfinished[u], NULL})
                    : he_type_errors_push(errors, unfinished[u]);
            /* The argument's error typings beside its types: each its own
             * branch's error, after the types. */
            Atom **beside = NULL;
            uint32_t beside_count = services->beside_errors
                ? services->beside_errors(services->context, &beside) : 0u;
            for (uint32_t u = 0u; saved && !quiet && u < beside_count; u++)
                saved = depth_first
                    ? apply_order_pending(&order, (ApplyPending){i, p, APPLY_AFTER_TYPES,
                          0u, APPLY_PENDING_READY, false, beside[u], NULL})
                    : he_type_errors_push(errors, beside[u]);
            if (!saved) goto incomplete;
        }
        if (ended)
            *cut = true;
        if (ended && all)
            goto incomplete;
        free(actual);
        apply_bindings_replace(&paths, &next);
        level++;
        if (paths.len && services->instantiate && named < HE_TYPE_TELESCOPE_NAMES) {
            HeTypeDomain view = apply_domain(services, signature->expr.elems[i + 1u], dependent);
            if (view.binder && view.binder->kind != ATOM_VAR) {
                names[named] = view.binder;
                named_arguments[named++] = argument;
            }
        }
        continue;
incomplete:
        free(actual);
        apply_bindings_free(&next);
        apply_bindings_free(&paths);
        if (!quiet)
            apply_order_free(&order);
        return HE_TYPE_APPLICATION_INCOMPLETE;
    }
    if (named)
        call.result_type = services->instantiate(services->context, arena, call.result_type,
                                                 names, named_arguments, named);
    bool accepted = false;
    uint32_t accepted_path = APPLY_NO_PATH;
    for (uint32_t p = 0u; p < paths.len; p++) {
        SearchContext trial;
        search_context_init_owned(&trial, &paths.items[p], NULL);
        Atom *result = dependent ? bindings_apply_if_vars(search_context_bindings(&trial), arena, call.result_type)
                                : call.result_type;
        if (services->normalize &&
            !services->normalize(services->context, result, &result)) {
            search_context_free(&trial);
            apply_bindings_free(&paths);
            if (!quiet)
                apply_order_free(&order);
            return HE_TYPE_APPLICATION_INCOMPLETE;
        }
        /* The result type as this path's argument typings instantiate it,
         * which a rejection names, as HE does. */
        Atom *instance = quiet ? NULL
            : bindings_apply_if_vars(search_context_bindings(&trial), arena, result);
        bool saved;
        bool matched;
        /* A result variable already filled by Atom or %Undefined% is
         * just as uninformative as a written wildcard. Matching the
         * variable itself would bind the caller to the wildcard. */
        if (services->tuples_checked && result->kind == ATOM_VAR &&
            he_type_is_wildcard(bindings_apply_if_vars(
                search_context_bindings(&trial), arena, result))) {
            matched = true;
        } else if (services->equivalent) {
            ChoicePoint point = search_context_save(&trial);
            matched = apply_refine(services, result, expected_result, search_context_builder(&trial), arena);
            if (!matched) {
                search_context_rollback(&trial, point);
                matched = services->equivalent(services->context, result, expected_result);
            }
        } else {
            matched = apply_refine(services, result, expected_result, search_context_builder(&trial), arena);
        }
        if (!matched)
            matched = he_type_range_leaves_open(services, arena,
                          search_context_bindings(&trial), &result, expected_result);
        if (matched) {
            if (!accepted) accepted_path = p;
            accepted = true;
            Atom *contract = bindings_apply_if_vars(search_context_bindings(&trial), arena, result);
            saved = he_type_contracts_push_unique(contracts, he_type_result_demand(arena, contract));
            if (saved && services->accepted)
                saved = services->accepted(services->context, contract,
                                          search_context_bindings(&trial));
        } else if (depth_first) {
            saved = apply_order_pending(&order, (ApplyPending){level, p, APPLY_AT_PATH, 0u,
                APPLY_PENDING_RESULT, false, expected_result, instance});
        } else {
            saved = quiet || he_type_errors_push(errors, atom_error(arena, expression,
                atom_expr3(arena, atom_symbol(arena, "BadType"), expected_result, instance)));
        }
        search_context_free(&trial);
        if (!matched && open_failures && atom_has_vars(call.result_type))
            *open_failures = true;
        if (!saved) {
            apply_bindings_free(&paths);
            if (!quiet)
                apply_order_free(&order);
            return HE_TYPE_APPLICATION_INCOMPLETE;
        }
        if (accepted && services->first_applicable)
            break;
    }
    apply_bindings_free(&paths);
    /* Whether the verdict waited on an unfinished enumeration, and the
     * errors of a call that does not apply, in the order of HE's search. */
    bool ordered = true;
    if (depth_first) {
        bool first = false;
        if (services->unfinished_first) {
            ordered = apply_order_unfinished_first(&order, level,
                accepted ? accepted_path : APPLY_NO_PATH, &first);
            *services->unfinished_first = first;
        }
        if (ordered && !accepted)
            ordered = apply_order_publish(&order, arena, expression, errors);
        apply_order_free(&order);
    }
    if (!ordered)
        return HE_TYPE_APPLICATION_INCOMPLETE;
    return accepted ? HE_TYPE_APPLICABLE : HE_TYPE_INAPPLICABLE;
}

/* Whether the call applies with the signature's variables bound as in
 * `initial`, or with the types `chosen` for its arguments. */
static HeTypeApplicability he_type_call_given(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts, const Bindings *initial,
    Atom *const *chosen) {
    return he_type_call_fold(arena, expression, signature, expected_result,
                             dependent, services, errors, contracts, true, NULL,
                             false, NULL, initial, chosen);
}

/* A call that does not apply, where a type with variables failed, is folded
 * again with the signature's variables bound as each of its static typings
 * binds them, whose equalities all the arguments decided. */
static HeTypeApplicability he_type_call_solved(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts,
    bool want_errors, uint32_t errors_before, bool *replaced_errors) {
    if (replaced_errors)
        *replaced_errors = false;
    Atom **types = NULL;
    Atom **solved_errors = NULL;
    uint32_t solved_error_count = 0u;
    uint32_t count = services->call_types(
        services->context, arena, expression, signature, &types,
        want_errors ? &solved_errors : NULL,
        want_errors ? &solved_error_count : NULL);
    if (count == HE_TYPES_UNREAD) {
        free(solved_errors);
        free(types);
        return HE_TYPE_APPLICATION_INCOMPLETE;
    }
    HeTypeApplicability result = HE_TYPE_INAPPLICABLE;
    for (uint32_t t = 0u; t < count && result == HE_TYPE_INAPPLICABLE; t++) {
        /* The signature's own variables, bound as the typing binds them. */
        Bindings initial;
        bindings_init(&initial);
        if (match_atoms(signature, types[t], &initial, arena))
            result = he_type_call_given(arena, expression, signature, expected_result,
                                        dependent, services, errors, contracts,
                                        &initial, NULL);
        bindings_free(&initial);
    }
    if (result == HE_TYPE_INAPPLICABLE && count == 0u && want_errors && errors &&
        solved_error_count > 0u) {
        errors->len = errors_before;
        for (uint32_t e = 0u; e < solved_error_count; e++) {
            if (!he_type_errors_push(errors, solved_errors[e])) {
                result = HE_TYPE_APPLICATION_INCOMPLETE;
                break;
            }
        }
        if (result == HE_TYPE_INAPPLICABLE && replaced_errors)
            *replaced_errors = true;
    }
    free(solved_errors);
    free(types);
    return result;
}

/* A call that the leading types of its arguments leave open is decided by
 * their parts (HeTypeApplicationServices.choose); INCOMPLETE where that leaves
 * it open too. */
static HeTypeApplicability he_type_call_chosen(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts) {
    if (!services->choose)
        return HE_TYPE_APPLICATION_INCOMPLETE;
    Atom **chosen = cetta_malloc(sizeof(*chosen) * expression->expr.len);
    if (!chosen)
        return HE_TYPE_APPLICATION_INCOMPLETE;
    HeTypeApplicability result = services->choose(services->context, arena,
        expression, signature, expected_result, chosen);
    if (result == HE_TYPE_APPLICABLE &&
        he_type_call_given(arena, expression, signature, expected_result,
                           dependent, services, errors, contracts, NULL,
                           chosen) != HE_TYPE_APPLICABLE)
        result = HE_TYPE_APPLICATION_INCOMPLETE;
    free(chosen);
    return result;
}

/* A call folded over all types of its arguments, with the errors of one that
 * does not apply; `solve`: one that does not is typed statically too. */
static HeTypeApplicability he_type_call_judged(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts, bool solve) {
    solve = solve && services && services->call_types && errors;
    uint32_t errors_before = errors ? errors->len : 0u;
    bool open = false, over = false, all = true;
    HeTypeApplicability result;
    do {
        all = !over;
        over = open = false;
        result = he_type_call_fold(arena, expression, signature,
            expected_result, dependent, services, errors, contracts, false,
            services && services->limited ? &over : NULL, all,
            solve ? &open : NULL, NULL, NULL);
    } while (over && all);
    if (over && result != HE_TYPE_APPLICABLE)
        *services->limited = true;
    if (result == HE_TYPE_INAPPLICABLE && open) {
        /* A moved argument stays after the binders its type names,
         * which scope to the right. */
        HeTypeApplicability retry = he_type_call_solved(arena, expression,
            signature, expected_result, dependent, services, errors, contracts,
            true, errors_before, NULL);
        if (retry == HE_TYPE_APPLICABLE)
            errors->len = errors_before;
        if (retry != HE_TYPE_INAPPLICABLE)
            return retry;
    }
    return result;
}

/* A call whose errors HE orders by its search is first folded quietly, over
 * the leading types of its arguments, and where those leave it open, over the
 * parts of its arguments.  One that does not apply, having accepted nothing, is
 * folded again for its errors.  A check that waits on unfinished enumerations
 * (he-dtt's bound) folds once with the search placed throughout. */
HeTypeApplicability he_type_call_applicable(
    Arena *arena, Atom *expression, Atom *signature, Atom *expected_result,
    bool dependent, const HeTypeApplicationServices *services,
    HeTypeErrors *errors, HeTypeContracts *contracts) {
    if (!services || !services->depth_first_errors || services->unfinished_first)
        return he_type_call_judged(arena, expression, signature, expected_result,
                                   dependent, services, errors, contracts, true);
    bool open = false;
    bool leading = services->first_applicable && !dependent &&
        services->infer_leading;
    bool cut = false;
    HeTypeApplicability result = he_type_call_fold(
        arena, expression, signature, expected_result, dependent, services,
        errors, contracts, true, leading ? &cut : NULL, false,
        &open, NULL, NULL);
    bool solved_errors_ready = false;
    if (result == HE_TYPE_INAPPLICABLE && cut) {
        HeTypeApplicability chosen = he_type_call_chosen(arena, expression,
            signature, expected_result, dependent, services, errors, contracts);
        if (chosen == HE_TYPE_APPLICABLE)
            return chosen;
        cut = chosen != HE_TYPE_INAPPLICABLE;
    } else if (result == HE_TYPE_INAPPLICABLE && open && services->call_types) {
        uint32_t errors_before = errors ? errors->len : 0u;
        bool want_errors = !services->verdict_alone && errors != NULL;
        result = he_type_call_solved(arena, expression, signature,
            expected_result, dependent, services, errors, contracts,
            want_errors, errors_before, &solved_errors_ready);
    }
    if (result != HE_TYPE_INAPPLICABLE || solved_errors_ready ||
        (services->verdict_alone && !cut))
        return result;
    return he_type_call_judged(arena, expression, signature, expected_result,
                               dependent, services, errors, contracts, cut);
}
