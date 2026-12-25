#include "prime_regular_kernel.h"
#include "prime_level.h"
#include "stats.h"
#include "symbol.h"

#include <pthread.h>
#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    CettaPrimeRegularKernelStatus status;
    Atom *type;
    bool type_is_sort;
    /* Every type of the term lies above the synthesized one.  Refutations
     * that compare the synthesized type with another are theorems only then
     * (see Normalization/Synthesis.lean in the Lean development). */
    bool principal;
    /* An abstraction's type follows its annotation, which its erased term
     * does not fix: principal only once an argument fixes the domain. */
    bool annotated_domain;
    /* Of an abstraction with a written domain: its synthesized type is below
     * every type of the written abstraction (see regular_written_principal). */
    bool written_principal;
    const char *reason;
} PrimeRegularKernelInfer;

typedef struct {
    CettaPrimeRegularKernelStatus status;
    Atom *term;
    const char *reason;
} PrimeRegularKernelNormal;

static bool regular_symbol(Atom *atom, const char *name) {
    return atom && atom_is_symbol(atom, name);
}

static bool regular_expr(Atom *atom, const char *head, CettaExprIndex len) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len == len &&
           regular_symbol(atom->expr.elems[0], head);
}

/* Internal occurrence of a global declaration.  Universe arguments are
 * explicit here even though the authored syntax elides them.  This keeps a
 * constant's global identity separate from each fresh polymorphic use. */
static bool regular_decl_const_shape(
    Atom *term, Atom **name_out, size_t *level_count_out) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len < 2u ||
        !regular_symbol(term->expr.elems[0], "DeclConst") ||
        !term->expr.elems[1] ||
        term->expr.elems[1]->kind != ATOM_SYMBOL) {
        return false;
    }
    if (name_out) *name_out = term->expr.elems[1];
    if (level_count_out)
        *level_count_out = (size_t)term->expr.len - 2u;
    return true;
}

static Atom *regular_expr4(
    Arena *arena, Atom *head, Atom *first, Atom *second, Atom *third) {
    Atom *elems[4] = {head, first, second, third};
    return atom_expr(arena, elems, 4u);
}

static bool regular_spend(CettaPrimeRegularKernelBudget *budget) {
    if (!budget || !budget->limited) return true;
    if (budget->remaining == 0u) return false;
    budget->remaining--;
    if (budget->spent != UINT64_MAX) budget->spent++;
    return true;
}

/* The search for the least level instance of the declarations a term uses
 * (Mettapedia, TypeTheory/UniverseLevel/LeastInstance.lean).  Each parameter
 * being solved holds the least level its constraints have forced so far, or
 * nothing while none has; a parameter an equation identified with another
 * one holds that parameter.  `raises` counts the changes, and `unreachable`
 * the bounds that no assignment reaches: a parameter stands for a level an
 * author writes, and those bounds lie above every such level. */
typedef struct {
    const uint64_t *parameters;
    Atom **assignments;
    size_t count;
    size_t raises;
    size_t unreachable;
} PrimeRegularLevelInstantiation;

static bool regular_level_instantiation_find(
    const PrimeRegularLevelInstantiation *instantiation,
    uint64_t parameter, size_t *index_out) {
    if (!instantiation) return false;
    for (size_t index = 0u; index < instantiation->count; index++) {
        if (instantiation->parameters[index] != parameter) continue;
        if (index_out) *index_out = index;
        return true;
    }
    return false;
}

static bool regular_level_parameter_syntax(
    Atom *level, uint64_t *parameter_out) {
    if (!regular_expr(level, "LevelParam", 2u) ||
        !level->expr.elems[1] ||
        level->expr.elems[1]->kind != ATOM_GROUNDED ||
        level->expr.elems[1]->ground.gkind != GV_INT ||
        level->expr.elems[1]->ground.ival < 0) {
        return false;
    }
    if (parameter_out)
        *parameter_out = (uint64_t)level->expr.elems[1]->ground.ival;
    return true;
}

/* A numeral of the level wire is a natural number of any size: an integer
 * atom that is not negative, a machine integer or a long one. */
bool cetta_prime_regular_kernel_level_numeral_v1(const Atom *numeral) {
    if (!numeral || numeral->kind != ATOM_GROUNDED) return false;
    if (numeral->ground.gkind == GV_INT) return numeral->ground.ival >= 0;
    if (numeral->ground.gkind != GV_BIGINT) return false;
    const char *digits = atom_bigint_cstr(numeral);
    return digits && digits[0] >= '0' && digits[0] <= '9';
}

CettaPrimeLevelStatusV1 cetta_prime_regular_kernel_level_numeral_value_v1(
    Arena *arena, const Atom *numeral,
    const CettaPrimeLevelNaturalV1 **natural_out) {
    if (natural_out) *natural_out = NULL;
    if (!arena || !natural_out ||
        !cetta_prime_regular_kernel_level_numeral_v1(numeral))
        return CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
    return numeral->ground.gkind == GV_INT
        ? cetta_prime_level_natural_v1(
              arena, (uint64_t)numeral->ground.ival, natural_out)
        : cetta_prime_level_natural_from_decimal_v1(
              arena, atom_bigint_cstr(numeral), natural_out);
}

Atom *cetta_prime_regular_kernel_level_numeral_atom_v1(
    Arena *arena, const CettaPrimeLevelNaturalV1 *natural) {
    uint64_t value = 0u;
    const char *digits = NULL;
    if (!arena) return NULL;
    if (cetta_prime_level_natural_fits_uint64_v1(natural, &value) &&
        value <= (uint64_t)INT64_MAX)
        return atom_int(arena, (int64_t)value);
    return cetta_prime_level_natural_decimal_v1(arena, natural, &digits) ==
                   CETTA_PRIME_LEVEL_OK_V1
        ? atom_bigint(arena, digits) : NULL;
}

static bool regular_level_numeral_is_zero(const Atom *numeral) {
    if (numeral->ground.gkind == GV_INT) return numeral->ground.ival == 0;
    const char *digits = atom_bigint_cstr(numeral);
    while (*digits == '0') digits++;
    return *digits == '\0';
}

/* Room for the decimal digits of a machine integer. */
#define REGULAR_LEVEL_MACHINE_NUMERAL_ROOM 24u

/* The decimal digits of a numeral without leading zeros, and how many there
 * are.  A machine integer is written into `room`. */
static const char *regular_level_numeral_digits(
    const Atom *numeral, char *room, size_t *length_out) {
    const char *digits = room;
    if (numeral->ground.gkind == GV_INT) {
        snprintf(
            room, REGULAR_LEVEL_MACHINE_NUMERAL_ROOM, "%" PRId64,
            numeral->ground.ival);
    } else {
        digits = atom_bigint_cstr(numeral);
        while (digits[0] == '0' && digits[1] != '\0') digits++;
    }
    *length_out = strlen(digits);
    return digits;
}

/* The order of two numerals of the level wire. */
static int regular_level_numeral_order(const void *left, const void *right) {
    const Atom *left_numeral = left;
    const Atom *right_numeral = right;
    if (left_numeral->ground.gkind == GV_INT &&
        right_numeral->ground.gkind == GV_INT)
        return (left_numeral->ground.ival > right_numeral->ground.ival) -
               (left_numeral->ground.ival < right_numeral->ground.ival);
    char left_room[REGULAR_LEVEL_MACHINE_NUMERAL_ROOM];
    char right_room[REGULAR_LEVEL_MACHINE_NUMERAL_ROOM];
    size_t left_length = 0u;
    size_t right_length = 0u;
    const char *left_digits = regular_level_numeral_digits(
        left_numeral, left_room, &left_length);
    const char *right_digits = regular_level_numeral_digits(
        right_numeral, right_room, &right_length);
    if (left_length != right_length)
        return left_length < right_length ? -1 : 1;
    return memcmp(left_digits, right_digits, left_length);
}

/* The levels above every level an author writes, `(LevelAbove n)`: the level
 * of the sort of all sets (n = 0), of its sort (n = 1), and so on.  They are
 * closed levels of the wire like the others.  They are not source spellings:
 * the notation of levels an author writes has no form for them. */
static bool regular_level_above_syntax(Atom *level) {
    return regular_expr(level, "LevelAbove", 2u) &&
           cetta_prime_regular_kernel_level_numeral_v1(level->expr.elems[1]);
}

/* Whether a level expression is spelled as a closed level constant: a
 * natural number, a Cantor normal form, or a level above them.  Whether the
 * constant is well formed is asked of its parts. */
static bool regular_level_closed_constant_shape(Atom *level) {
    return regular_expr(level, "LevelConst", 2u) ||
           regular_expr(level, "LevelCantor", 4u) ||
           regular_level_above_syntax(level);
}

/* The level `count` successors above another, `(LevelOffset level count)`
 * with a numeral of any length.  `(LevelSucc level)` is the one-step form:
 * the level one successor above. */
static bool regular_level_offset_syntax(Atom *level) {
    return regular_expr(level, "LevelOffset", 3u) &&
           cetta_prime_regular_kernel_level_numeral_v1(level->expr.elems[2]);
}

/* Whether a level expression mentions a level above every level an author
 * writes.  Successors and maxima only raise a level, so such an expression
 * denotes one of those levels under every valuation, and an expression that
 * mentions none denotes a level an author writes wherever its parameters
 * do. */
static bool regular_level_mentions_above(Atom *level) {
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level))
        return regular_level_mentions_above(level->expr.elems[1]);
    if (regular_expr(level, "LevelMax", 3u))
        return regular_level_mentions_above(level->expr.elems[1]) ||
               regular_level_mentions_above(level->expr.elems[2]);
    return regular_level_above_syntax(level);
}

static Atom *regular_level_apply_instantiation(
    Arena *arena, Atom *level,
    const PrimeRegularLevelInstantiation *instantiation,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete || !regular_spend(budget) || !level) {
        if (complete) *complete = false;
        return NULL;
    }
    uint64_t parameter = 0u;
    size_t index = 0u;
    if (regular_level_parameter_syntax(level, &parameter) &&
        regular_level_instantiation_find(
            instantiation, parameter, &index) &&
        instantiation->assignments[index]) {
        Atom *replacement = instantiation->assignments[index];
        if (atom_eq(replacement, level)) {
            *complete = false;
            return NULL;
        }
        return regular_level_apply_instantiation(
            arena, replacement, instantiation, budget, complete);
    }
    if (regular_level_closed_constant_shape(level) ||
        regular_expr(level, "LevelParam", 2u)) {
        return level;
    }
    if (regular_expr(level, "LevelSucc", 2u)) {
        Atom *inner = regular_level_apply_instantiation(
            arena, level->expr.elems[1], instantiation, budget, complete);
        return inner ? atom_expr2(arena, level->expr.elems[0], inner) : NULL;
    }
    if (regular_level_offset_syntax(level)) {
        Atom *inner = regular_level_apply_instantiation(
            arena, level->expr.elems[1], instantiation, budget, complete);
        return inner
            ? atom_expr3(
                  arena, level->expr.elems[0], inner, level->expr.elems[2])
            : NULL;
    }
    if (regular_expr(level, "LevelMax", 3u)) {
        Atom *left = regular_level_apply_instantiation(
            arena, level->expr.elems[1], instantiation, budget, complete);
        Atom *right = left ? regular_level_apply_instantiation(
            arena, level->expr.elems[2], instantiation, budget, complete)
            : NULL;
        return left && right
            ? atom_expr3(arena, level->expr.elems[0], left, right)
            : NULL;
    }
    *complete = false;
    return NULL;
}

static bool regular_level_mentions_instantiation_parameter(
    Atom *level, const PrimeRegularLevelInstantiation *instantiation) {
    uint64_t parameter = 0u;
    if (regular_level_parameter_syntax(level, &parameter))
        return regular_level_instantiation_find(
            instantiation, parameter, NULL);
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level))
        return regular_level_mentions_instantiation_parameter(
            level->expr.elems[1], instantiation);
    if (regular_expr(level, "LevelMax", 3u))
        return regular_level_mentions_instantiation_parameter(
                   level->expr.elems[1], instantiation) ||
               regular_level_mentions_instantiation_parameter(
                   level->expr.elems[2], instantiation);
    return false;
}

/* The level with every parameter being solved replaced by zero.  Applied to
 * a level whose assigned parameters are already replaced, it is the level at
 * the least value of the parameters that nothing has bounded. */
static Atom *regular_level_unsolved_at_zero(
    Arena *arena, Atom *level,
    const PrimeRegularLevelInstantiation *instantiation,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!regular_spend(budget)) {
        *complete = false;
        return NULL;
    }
    uint64_t parameter = 0u;
    if (regular_level_parameter_syntax(level, &parameter))
        return regular_level_instantiation_find(
                   instantiation, parameter, NULL)
            ? atom_expr2(
                  arena, atom_symbol(arena, "LevelConst"),
                  atom_int(arena, 0))
            : level;
    if (regular_expr(level, "LevelSucc", 2u)) {
        Atom *inner = regular_level_unsolved_at_zero(
            arena, level->expr.elems[1], instantiation, budget, complete);
        return inner ? atom_expr2(arena, level->expr.elems[0], inner) : NULL;
    }
    if (regular_level_offset_syntax(level)) {
        Atom *inner = regular_level_unsolved_at_zero(
            arena, level->expr.elems[1], instantiation, budget, complete);
        return inner
            ? atom_expr3(
                  arena, level->expr.elems[0], inner, level->expr.elems[2])
            : NULL;
    }
    if (regular_expr(level, "LevelMax", 3u)) {
        Atom *left = regular_level_unsolved_at_zero(
            arena, level->expr.elems[1], instantiation, budget, complete);
        Atom *right = left
            ? regular_level_unsolved_at_zero(
                  arena, level->expr.elems[2], instantiation, budget,
                  complete)
            : NULL;
        return left && right
            ? atom_expr3(arena, level->expr.elems[0], left, right) : NULL;
    }
    return level;
}

/* A level expression without parameters. */
static bool regular_level_syntax_closed(Atom *level) {
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level))
        return regular_level_syntax_closed(level->expr.elems[1]);
    if (regular_expr(level, "LevelMax", 3u))
        return regular_level_syntax_closed(level->expr.elems[1]) &&
               regular_level_syntax_closed(level->expr.elems[2]);
    return regular_level_closed_constant_shape(level);
}

static CettaPrimeRegularKernelStatus regular_level_under_offset(
    Arena *arena, Atom *level, const CettaPrimeLevelNaturalV1 *count,
    CettaPrimeRegularKernelBudget *budget, Atom **under_out,
    const char **reason_out);

static CettaPrimeRegularKernelStatus regular_level_status(
    CettaPrimeLevelStatusV1 status, const char **reason_out);

static CettaPrimeRegularKernelStatus regular_level_syntax_le(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *le_out,
    const char **reason_out);

static CettaPrimeRegularKernelStatus regular_level_instantiation_failure(
    const CettaPrimeRegularKernelBudget *budget, const char **reason_out) {
    if (reason_out) *reason_out = "level-instantiation-budget";
    return budget && budget->limited && budget->remaining == 0u
        ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
        : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
}

/* The least value of a level in the search: the parameters being solved at
 * what they hold, and at zero where nothing has bounded them.  It has no
 * parameter being solved. */
static CettaPrimeRegularKernelStatus regular_level_least_value(
    Arena *arena, Atom *level,
    const PrimeRegularLevelInstantiation *instantiation,
    CettaPrimeRegularKernelBudget *budget, Atom **value_out,
    const char **reason_out) {
    bool complete = true;
    Atom *held = regular_level_apply_instantiation(
        arena, level, instantiation, budget, &complete);
    *value_out = complete && held
        ? regular_level_unsolved_at_zero(
              arena, held, instantiation, budget, &complete)
        : NULL;
    return complete && *value_out
        ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
        : regular_level_instantiation_failure(budget, reason_out);
}

/* What the search found of a bound on the parameters being solved. */
typedef enum {
    /* The parameters reach the bound once the level does: they were raised
     * to it by the least assignment that does it, or nothing was demanded
     * of them. */
    PRIME_REGULAR_LEVEL_RAISED = 0,
    /* No least assignment exists, or it is no level expression. */
    PRIME_REGULAR_LEVEL_RAISE_OUTSIDE,
    /* No assignment exists: the bound lies above every level an author
     * writes, and a parameter stands for one of those. */
    PRIME_REGULAR_LEVEL_RAISE_UNREACHABLE
} PrimeRegularLevelRaise;

/* Why a use has no level instance: it would need one above every level an
 * author writes. */
static const char regular_level_instance_above_reason[] =
    "level-instantiation-above-written-levels";

/* Raise the parameters being solved so that `level` is at least
 * `lower_bound`, by the least assignment that does it.  A declaration is
 * used at its least level instance, so an assignment that is not the least
 * one would make the kernel judge a different term, and refute what holds
 * at the least one.
 *
 *   parameter        it is raised to the bound.
 *   successor        `bound <= level + 1` exactly when the least level whose
 *                    successor reaches the bound is at most `level`; that
 *                    level is passed down.  A counted successor passes down
 *                    the least level that reaches the bound under its count.
 *   maximum          with parameters on one side only and a closed bound:
 *                    nothing is demanded when the other side reaches the
 *                    bound, and otherwise the bound is passed to the side
 *                    with parameters.
 *
 * Where no least assignment exists, or it is no level expression, nothing is
 * assigned and `*found` tells that the bound is outside: the level under a
 * bound that is a bare parameter is none; a maximum with parameters on both
 * sides is reached by raising either; and how much of an open bound the
 * other side of a maximum covers varies with the valuation.
 *
 * A parameter stands for a level an author writes.  A bound above all of
 * those is reached by no assignment of the parameter: nothing is assigned,
 * and `*found` tells that the bound is unreachable. */
static CettaPrimeRegularKernelStatus
regular_level_raise_instantiation_parameters(
    Arena *arena, Atom *level, Atom *lower_bound,
    PrimeRegularLevelInstantiation *instantiation,
    CettaPrimeRegularKernelBudget *budget, PrimeRegularLevelRaise *found,
    const char **reason_out) {
    if (!regular_spend(budget) || !level || !lower_bound ||
        !instantiation || !found)
        return regular_level_instantiation_failure(budget, reason_out);
    uint64_t parameter = 0u;
    size_t index = 0u;
    if (regular_level_parameter_syntax(level, &parameter)) {
        if (!regular_level_instantiation_find(
                instantiation, parameter, &index))
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        if (regular_level_mentions_above(lower_bound)) {
            *found = PRIME_REGULAR_LEVEL_RAISE_UNREACHABLE;
            instantiation->unreachable++;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        Atom *prior = instantiation->assignments[index];
        /* A parameter that an equation identified with another one is raised
         * through that one, so that the two stay equal. */
        uint64_t identified = 0u;
        if (prior && regular_level_parameter_syntax(prior, &identified) &&
            regular_level_instantiation_find(instantiation, identified, NULL))
            return regular_level_raise_instantiation_parameters(
                arena, prior, lower_bound, instantiation, budget, found,
                reason_out);
        if (prior) {
            /* A bound the parameter already reaches changes nothing. */
            bool reached = false;
            CettaPrimeRegularKernelStatus status = regular_level_syntax_le(
                arena, lower_bound, prior, budget, &reached, reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            if (reached) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PRIME_DECLARATION_LEVEL_CONSTRAINT);
        instantiation->assignments[index] = prior
            ? atom_expr3(
                  arena, atom_symbol(arena, "LevelMax"),
                  prior, lower_bound)
            : lower_bound;
        instantiation->raises++;
        return instantiation->assignments[index] != NULL
            ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            : regular_level_instantiation_failure(budget, reason_out);
    }
    if (regular_level_closed_constant_shape(level))
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level)) {
        if (!regular_level_mentions_instantiation_parameter(
                level->expr.elems[1], instantiation))
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        /* One successor, or as many as the numeral counts. */
        const CettaPrimeLevelNaturalV1 *count = NULL;
        CettaPrimeRegularKernelStatus status = regular_level_status(
            level->expr.len == 2u
                ? cetta_prime_level_natural_v1(arena, 1u, &count)
                : cetta_prime_regular_kernel_level_numeral_value_v1(
                      arena, level->expr.elems[2], &count),
            reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        Atom *under = NULL;
        status = regular_level_under_offset(
            arena, lower_bound, count, budget, &under, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        if (!under) {
            *found = PRIME_REGULAR_LEVEL_RAISE_OUTSIDE;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        return regular_level_raise_instantiation_parameters(
            arena, level->expr.elems[1], under, instantiation, budget,
            found, reason_out);
    }
    if (regular_expr(level, "LevelMax", 3u)) {
        bool left = regular_level_mentions_instantiation_parameter(
            level->expr.elems[1], instantiation);
        bool right = regular_level_mentions_instantiation_parameter(
            level->expr.elems[2], instantiation);
        if (!left && !right) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        /* A bound that mentions a level above every written level is that
         * level under every valuation, as a closed bound is its value. */
        if ((left && right) ||
            (!regular_level_syntax_closed(lower_bound) &&
             !regular_level_mentions_above(lower_bound))) {
            *found = PRIME_REGULAR_LEVEL_RAISE_OUTSIDE;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        bool reached = false;
        CettaPrimeRegularKernelStatus status = regular_level_syntax_le(
            arena, lower_bound, level->expr.elems[left ? 2u : 1u], budget,
            &reached, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        if (reached) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        return regular_level_raise_instantiation_parameters(
            arena, level->expr.elems[left ? 1u : 2u], lower_bound,
            instantiation, budget, found, reason_out);
    }
    return regular_level_instantiation_failure(budget, reason_out);
}

static bool regular_level_instantiation_default_zero(
    Arena *arena, PrimeRegularLevelInstantiation *instantiation) {
    if (!arena || !instantiation) return false;
    Atom *zero = NULL;
    for (size_t index = 0u; index < instantiation->count; index++) {
        if (instantiation->assignments[index]) continue;
        if (!zero)
            zero = atom_expr2(
                arena, atom_symbol(arena, "LevelConst"),
                atom_int(arena, 0));
        instantiation->assignments[index] = zero;
    }
    return true;
}

static bool regular_level_instantiation_init(
    Arena *arena, const uint64_t *parameters, size_t parameter_count,
    PrimeRegularLevelInstantiation *instantiation) {
    if (!arena || !instantiation ||
        (parameter_count != 0u && !parameters) ||
        parameter_count > SIZE_MAX / sizeof(Atom *))
        return false;
    for (size_t left = 0u; left < parameter_count; left++) {
        if (parameters[left] > (uint64_t)INT64_MAX) return false;
        for (size_t right = 0u; right < left; right++)
            if (parameters[left] == parameters[right]) return false;
    }
    Atom **assignments = parameter_count == 0u
        ? NULL : arena_alloc(arena, parameter_count * sizeof(*assignments));
    if (parameter_count != 0u)
        memset(assignments, 0, parameter_count * sizeof(*assignments));
    *instantiation = (PrimeRegularLevelInstantiation){
        .parameters = parameters,
        .assignments = assignments,
        .count = parameter_count,
    };
    return true;
}

static Atom *regular_term_apply_level_assignments(
    Arena *arena, Atom *term,
    const PrimeRegularLevelInstantiation *instantiation,
    bool resolve_replacements,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete || !regular_spend(budget) || !term) {
        if (complete) *complete = false;
        return NULL;
    }
    uint64_t parameter = 0u;
    size_t parameter_index = 0u;
    if (regular_level_parameter_syntax(term, &parameter) &&
        regular_level_instantiation_find(
            instantiation, parameter, &parameter_index)) {
        Atom *replacement = instantiation->assignments[parameter_index];
        if (!replacement) {
            *complete = false;
            return NULL;
        }
        if (!resolve_replacements) return replacement;
        if (atom_eq(replacement, term)) {
            *complete = false;
            return NULL;
        }
        return regular_term_apply_level_assignments(
            arena, replacement, instantiation, true, budget, complete);
    }
    /* A closed level constant has no parameter: it is not walked, however
     * many terms it has. */
    if (term->kind != ATOM_EXPR || regular_level_closed_constant_shape(term))
        return term;
    if (term->expr.len > SIZE_MAX / sizeof(Atom *)) {
        *complete = false;
        return NULL;
    }
    Atom **items = arena_alloc(
        arena, sizeof(*items) * (size_t)term->expr.len);
    for (CettaExprIndex index = 0u; index < term->expr.len; index++) {
        items[index] = regular_term_apply_level_assignments(
            arena, term->expr.elems[index], instantiation,
            resolve_replacements, budget, complete);
        if (!items[index]) return NULL;
    }
    return atom_expr(arena, items, term->expr.len);
}

static Atom *regular_term_apply_level_instantiation(
    Arena *arena, Atom *term,
    const PrimeRegularLevelInstantiation *instantiation,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    return regular_term_apply_level_assignments(
        arena, term, instantiation, true, budget, complete);
}

void cetta_prime_regular_kernel_budget_init(
    CettaPrimeRegularKernelBudget *budget, bool limited, uint64_t steps) {
    if (!budget) return;
    budget->limited = limited;
    budget->remaining = limited ? steps : 0u;
    budget->spent = 0u;
    budget->within = NULL;
    budget->allowance = false;
}

/* `Sort` and `Level*` are the declaration-free internal tower wire.  They are
 * not CeTTa source spellings: the authored language elaborator owns that
 * interface.  U1 remains the canonical spelling of the embedded legacy
 * marker, namely sort zero. */
static bool regular_level_natural(Atom *atom, uint64_t *value_out) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_INT || atom->ground.ival < 0) {
        return false;
    }
    if (value_out) *value_out = (uint64_t)atom->ground.ival;
    return true;
}

/* A closed level constant has exactly one spelling.  A natural number n is
 * `(LevelConst n)`.  A level beyond the natural numbers and below
 * epsilon-zero is `(LevelCantor exponent coefficient remainder)`, which
 * stands for omega^exponent * coefficient + remainder in Cantor normal form:
 * exponent and remainder are closed constants in these same two spellings,
 * the exponent is not zero, the coefficient is a positive numeral, and the
 * remainder is below omega^exponent.  The n-th level above all of these is
 * `(LevelAbove n)`; it is no part of a Cantor normal form.  A numeral has
 * any number of digits.
 *
 * Over the constants and the parameters `(LevelParam i)` a level is built
 * with `(LevelSucc level)`, the level one successor up, with
 * `(LevelOffset level count)`, the level as many successors up as the
 * numeral counts, and with `(LevelMax left right)`.
 *
 * This reads one constant as its leading term; false is the level zero. */
static bool regular_level_constant_read(
    const void *handle, CettaPrimeLevelNotationReadTermV1 *term_out) {
    Atom *constant = (Atom *)handle;
    if (regular_expr(constant, "LevelConst", 2u)) {
        Atom *numeral = constant->expr.elems[1];
        if (!cetta_prime_regular_kernel_level_numeral_v1(numeral) ||
            regular_level_numeral_is_zero(numeral))
            return false;
        *term_out = (CettaPrimeLevelNotationReadTermV1){.number = numeral};
        return true;
    }
    if (regular_level_above_syntax(constant)) {
        *term_out = (CettaPrimeLevelNotationReadTermV1){
            .above = true,
            .number = constant->expr.elems[1],
        };
        return true;
    }
    if (!regular_expr(constant, "LevelCantor", 4u) ||
        !cetta_prime_regular_kernel_level_numeral_v1(constant->expr.elems[2]))
        return false;
    *term_out = (CettaPrimeLevelNotationReadTermV1){
        .exponent = constant->expr.elems[1],
        .number = constant->expr.elems[2],
        .remainder = constant->expr.elems[3],
    };
    return true;
}

/* The check of a closed level constant, one constant of it at a time.  The
 * constant the check starts from is paid for by the caller. */
typedef struct {
    Atom *root;
    CettaPrimeRegularKernelBudget *budget;
    bool *complete;
} RegularLevelConstantCheck;

/* What the check knows of a constant it has passed: nothing of zero, this
 * mark of a level above the Cantor normal forms, and of a term the term. */
static const char regular_level_checked_above = 0;

static CettaPrimeLevelStatusV1 regular_level_check_spend(
    RegularLevelConstantCheck *check, const void *handle) {
    if (handle == check->root || regular_spend(check->budget))
        return CETTA_PRIME_LEVEL_OK_V1;
    *check->complete = false;
    return CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
}

static CettaPrimeLevelStatusV1 regular_level_check_zero(
    void *context, const void *handle, void **value_out) {
    Atom *constant = (Atom *)handle;
    *value_out = NULL;
    /* A natural number has neither exponent nor remainder. */
    if (!constant) return CETTA_PRIME_LEVEL_OK_V1;
    CettaPrimeLevelStatusV1 status =
        regular_level_check_spend(context, handle);
    if (status != CETTA_PRIME_LEVEL_OK_V1) return status;
    /* What reads as zero is `(LevelConst 0)` or no constant at all. */
    return regular_expr(constant, "LevelConst", 2u) &&
           cetta_prime_regular_kernel_level_numeral_v1(
               constant->expr.elems[1])
        ? CETTA_PRIME_LEVEL_OK_V1
        : CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
}

static CettaPrimeLevelStatusV1 regular_level_check_above(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void **value_out) {
    (void)read;
    *value_out = (void *)&regular_level_checked_above;
    return regular_level_check_spend(context, handle);
}

/* A term: `(LevelConst n)` is a natural number.  In `LevelCantor` both
 * constants are Cantor normal forms, the exponent is positive, the
 * coefficient is positive, and the remainder is zero or leads with a smaller
 * exponent. */
static CettaPrimeLevelStatusV1 regular_level_check_term(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void *exponent_value,
    void *remainder_value, void **value_out) {
    RegularLevelConstantCheck *check = context;
    *value_out = (void *)handle;
    CettaPrimeLevelStatusV1 status = regular_level_check_spend(check, handle);
    if (status != CETTA_PRIME_LEVEL_OK_V1 || !read->exponent) return status;
    /* A natural number is written `LevelConst`, never with exponent zero. */
    if (!exponent_value || exponent_value == &regular_level_checked_above ||
        remainder_value == &regular_level_checked_above ||
        regular_level_numeral_is_zero(read->number))
        return CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
    if (!remainder_value) return CETTA_PRIME_LEVEL_OK_V1;
    CettaPrimeLevelNotationReadTermV1 rest = {0};
    int order = 0;
    regular_level_constant_read(read->remainder, &rest);
    status = cetta_prime_level_notation_compare_read_v1(
        regular_level_constant_read, regular_level_numeral_order,
        rest.exponent, read->exponent, &order);
    if (status != CETTA_PRIME_LEVEL_OK_V1) {
        *check->complete = false;
        return status;
    }
    return order < 0 ? CETTA_PRIME_LEVEL_OK_V1
                     : CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
}

/* Whether a closed level constant is well formed.  The step of the constant
 * itself is the caller's; each constant inside it is one step more. */
static bool regular_level_constant_syntax_check(
    Atom *constant, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    static const CettaPrimeLevelNotationFoldV1 fold = {
        .zero = regular_level_check_zero,
        .above = regular_level_check_above,
        .term = regular_level_check_term,
    };
    RegularLevelConstantCheck check = {
        .root = constant,
        .budget = budget,
        .complete = complete,
    };
    void *checked = NULL;
    CettaPrimeLevelStatusV1 status = cetta_prime_level_notation_fold_read_v1(
        regular_level_constant_read, &fold, &check, constant, &checked);
    if (status == CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1) *complete = false;
    return status == CETTA_PRIME_LEVEL_OK_V1;
}

static bool regular_level_syntax_check(
    Atom *level, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete) return false;
    if (!regular_spend(budget)) {
        *complete = false;
        return false;
    }
    if (!level) return false;
    uint64_t ignored = 0u;
    if (regular_expr(level, "LevelConst", 2u))
        return cetta_prime_regular_kernel_level_numeral_v1(
            level->expr.elems[1]);
    if (regular_expr(level, "LevelParam", 2u))
        return regular_level_natural(level->expr.elems[1], &ignored);
    if (regular_level_closed_constant_shape(level))
        return regular_level_constant_syntax_check(level, budget, complete);
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level))
        return regular_level_syntax_check(
            level->expr.elems[1], budget, complete);
    if (regular_expr(level, "LevelMax", 3u))
        return regular_level_syntax_check(
                   level->expr.elems[1], budget, complete) &&
               regular_level_syntax_check(
                   level->expr.elems[2], budget, complete);
    return false;
}

/* A closed admission may contain computed constants, successors, and maxima,
 * but no schematic level parameters.  Parameterized declarations are a
 * distinct fragment: they must be freshly instantiated before they enter a
 * closed judgment rather than borrowing the closed fragment's authority. */
static bool regular_closed_level_syntax_check(
    Atom *level, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete) return false;
    if (!regular_spend(budget)) {
        *complete = false;
        return false;
    }
    if (!level) return false;
    if (regular_expr(level, "LevelConst", 2u))
        return cetta_prime_regular_kernel_level_numeral_v1(
            level->expr.elems[1]);
    if (regular_level_closed_constant_shape(level))
        return regular_level_constant_syntax_check(level, budget, complete);
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level))
        return regular_closed_level_syntax_check(
            level->expr.elems[1], budget, complete);
    if (regular_expr(level, "LevelMax", 3u))
        return regular_closed_level_syntax_check(
                   level->expr.elems[1], budget, complete) &&
               regular_closed_level_syntax_check(
                   level->expr.elems[2], budget, complete);
    return false;
}

static bool regular_sort_syntax(
    Atom *term, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (regular_symbol(term, "U1")) return true;
    if (!regular_expr(term, "Sort", 2u)) return false;
    return regular_level_syntax_check(term->expr.elems[1], budget, complete);
}

static CettaPrimeRegularKernelStatus regular_level_status(
    CettaPrimeLevelStatusV1 status, const char **reason_out) {
    switch (status) {
    case CETTA_PRIME_LEVEL_OK_V1:
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    case CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1:
        if (reason_out) *reason_out = "level-out-of-memory";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    case CETTA_PRIME_LEVEL_BUDGET_EXHAUSTED_V1:
        if (reason_out) *reason_out = "level-normalization-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    case CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1:
        if (reason_out) *reason_out = "invalid-level-expression";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    if (reason_out) *reason_out = "unknown-level-status";
    return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
}

/* The notation of a closed level constant, one constant of it at a time.
 * `root`, where there is one, is a constant its caller has paid for. */
typedef struct {
    Arena *arena;
    Atom *root;
    CettaPrimeRegularKernelBudget *budget;
    CettaPrimeRegularKernelStatus status;
    const char **reason_out;
} RegularLevelConstantDecode;

static CettaPrimeLevelStatusV1 regular_level_decode_fail(
    RegularLevelConstantDecode *decode, CettaPrimeRegularKernelStatus status,
    const char *reason) {
    decode->status = status;
    if (decode->reason_out) *decode->reason_out = reason;
    return CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
}

/* What the level library answered, as the kernel reports it. */
static CettaPrimeLevelStatusV1 regular_level_decode_answer(
    RegularLevelConstantDecode *decode, CettaPrimeLevelStatusV1 answer) {
    if (answer != CETTA_PRIME_LEVEL_OK_V1)
        decode->status = regular_level_status(answer, decode->reason_out);
    return answer;
}

static CettaPrimeLevelStatusV1 regular_level_decode_spend(
    RegularLevelConstantDecode *decode, const void *handle) {
    if (handle == decode->root) return CETTA_PRIME_LEVEL_OK_V1;
    if (!regular_spend(decode->budget))
        return regular_level_decode_fail(
            decode, CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            "level-normalization-budget");
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PRIME_LEVEL_NORMALIZATION_STEP);
    return CETTA_PRIME_LEVEL_OK_V1;
}

static CettaPrimeLevelStatusV1 regular_level_decode_zero(
    void *context, const void *handle, void **value_out) {
    RegularLevelConstantDecode *decode = context;
    Atom *constant = (Atom *)handle;
    *value_out = NULL;
    /* A natural number has neither exponent nor remainder. */
    if (!constant) return CETTA_PRIME_LEVEL_OK_V1;
    CettaPrimeLevelStatusV1 status =
        regular_level_decode_spend(decode, handle);
    if (status != CETTA_PRIME_LEVEL_OK_V1) return status;
    /* What reads as zero is `(LevelConst 0)` or no constant at all. */
    return regular_expr(constant, "LevelConst", 2u) &&
           cetta_prime_regular_kernel_level_numeral_v1(
               constant->expr.elems[1])
        ? CETTA_PRIME_LEVEL_OK_V1
        : regular_level_decode_fail(
              decode, CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
              "invalid-level-expression");
}

static CettaPrimeLevelStatusV1 regular_level_decode_above(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void **value_out) {
    RegularLevelConstantDecode *decode = context;
    const CettaPrimeLevelNaturalV1 *number = NULL;
    const CettaPrimeLevelNotationV1 *notation = NULL;
    CettaPrimeLevelStatusV1 status =
        regular_level_decode_spend(decode, handle);
    if (status != CETTA_PRIME_LEVEL_OK_V1) return status;
    status = cetta_prime_regular_kernel_level_numeral_value_v1(
        decode->arena, read->number, &number);
    if (status == CETTA_PRIME_LEVEL_OK_V1)
        status = cetta_prime_level_notation_above_v1(
            decode->arena, number, &notation);
    *value_out = (void *)notation;
    return regular_level_decode_answer(decode, status);
}

/* The notation is built only in normal form, so a constant that is not one,
 * or that writes a natural number with exponent zero, is no level
 * expression. */
static CettaPrimeLevelStatusV1 regular_level_decode_term(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void *exponent_value,
    void *remainder_value, void **value_out) {
    RegularLevelConstantDecode *decode = context;
    const CettaPrimeLevelNaturalV1 *number = NULL;
    const CettaPrimeLevelNotationV1 *notation = NULL;
    CettaPrimeLevelStatusV1 status =
        regular_level_decode_spend(decode, handle);
    if (status != CETTA_PRIME_LEVEL_OK_V1) return status;
    if (read->exponent && !exponent_value)
        return regular_level_decode_fail(
            decode, CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
            "invalid-level-expression");
    status = cetta_prime_regular_kernel_level_numeral_value_v1(
        decode->arena, read->number, &number);
    if (status == CETTA_PRIME_LEVEL_OK_V1)
        status = read->exponent
            ? cetta_prime_level_notation_v1(
                  decode->arena, exponent_value, number, remainder_value,
                  &notation)
            : cetta_prime_level_notation_natural_v1(
                  decode->arena, number, &notation);
    *value_out = (void *)notation;
    return regular_level_decode_answer(decode, status);
}

/* The notation of a closed level constant in any of its spellings.  `paid`
 * tells that the caller has spent the step of the constant itself; each
 * constant inside it is one step more. */
static CettaPrimeRegularKernelStatus regular_decode_level_constant(
    Arena *arena, Atom *syntax, bool paid,
    CettaPrimeRegularKernelBudget *budget,
    const CettaPrimeLevelNotationV1 **notation_out, const char **reason_out) {
    static const CettaPrimeLevelNotationFoldV1 fold = {
        .zero = regular_level_decode_zero,
        .above = regular_level_decode_above,
        .term = regular_level_decode_term,
    };
    RegularLevelConstantDecode decode = {
        .arena = arena,
        .root = paid ? syntax : NULL,
        .budget = budget,
        .status = CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
        .reason_out = reason_out,
    };
    void *notation = NULL;
    *notation_out = NULL;
    CettaPrimeLevelStatusV1 status = cetta_prime_level_notation_fold_read_v1(
        regular_level_constant_read, &fold, &decode, syntax, &notation);
    if (status == CETTA_PRIME_LEVEL_OK_V1) {
        *notation_out = notation;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    return decode.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
        ? decode.status : regular_level_status(status, reason_out);
}

static CettaPrimeRegularKernelStatus regular_decode_level(
    Arena *arena, Atom *syntax, CettaPrimeRegularKernelBudget *budget,
    const CettaPrimeLevelV1 **level_out, const char **reason_out) {
    if (level_out) *level_out = NULL;
    if (!arena || !syntax || !budget || !level_out) {
        if (reason_out) *reason_out = "invalid-level-decoder-input";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "level-normalization-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PRIME_LEVEL_NORMALIZATION_STEP);
    uint64_t natural = 0u;
    CettaPrimeLevelStatusV1 level_status;
    if (regular_expr(syntax, "LevelConst", 2u) &&
        cetta_prime_regular_kernel_level_numeral_v1(syntax->expr.elems[1])) {
        const CettaPrimeLevelNaturalV1 *number = NULL;
        const CettaPrimeLevelNotationV1 *constant = NULL;
        level_status = cetta_prime_regular_kernel_level_numeral_value_v1(
            arena, syntax->expr.elems[1], &number);
        if (level_status == CETTA_PRIME_LEVEL_OK_V1)
            level_status = cetta_prime_level_notation_natural_v1(
                arena, number, &constant);
        if (level_status == CETTA_PRIME_LEVEL_OK_V1)
            level_status = cetta_prime_level_constant_v1(
                arena, constant, level_out);
        return regular_level_status(level_status, reason_out);
    }
    if (regular_expr(syntax, "LevelCantor", 4u) ||
        regular_level_above_syntax(syntax)) {
        const CettaPrimeLevelNotationV1 *constant = NULL;
        CettaPrimeRegularKernelStatus status = regular_decode_level_constant(
            arena, syntax, true, budget, &constant, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        level_status = cetta_prime_level_constant_v1(
            arena, constant, level_out);
        return regular_level_status(level_status, reason_out);
    }
    if (regular_expr(syntax, "LevelParam", 2u) &&
        regular_level_natural(syntax->expr.elems[1], &natural)) {
        level_status = cetta_prime_level_parameter_v1(
            arena, natural, level_out);
        return regular_level_status(level_status, reason_out);
    }
    if (regular_expr(syntax, "LevelSucc", 2u) ||
        regular_level_offset_syntax(syntax)) {
        /* A run of successors, one at a time or counted, is read without
         * recursing on its length: the successors are added up into one
         * count, and the level under the run is decoded once.  Each
         * successor of the run is one step, as each level is. */
        const CettaPrimeLevelNotationV1 *count = NULL;
        uint64_t single = 0u;
        Atom *under = syntax;
        level_status = CETTA_PRIME_LEVEL_OK_V1;
        for (;;) {
            bool one = regular_expr(under, "LevelSucc", 2u);
            if (!one && !regular_level_offset_syntax(under)) break;
            if (under != syntax) {
                if (!regular_spend(budget)) {
                    if (reason_out) *reason_out = "level-normalization-budget";
                    return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
                }
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_PRIME_LEVEL_NORMALIZATION_STEP);
            }
            if (one) {
                /* A successor is a node in memory, so their number is a
                 * machine number. */
                single++;
            } else {
                const CettaPrimeLevelNaturalV1 *counted = NULL;
                level_status =
                    cetta_prime_regular_kernel_level_numeral_value_v1(
                        arena, under->expr.elems[2], &counted);
                if (level_status == CETTA_PRIME_LEVEL_OK_V1)
                    level_status = cetta_prime_level_notation_offset_v1(
                        arena, count, counted, &count);
                if (level_status != CETTA_PRIME_LEVEL_OK_V1)
                    return regular_level_status(level_status, reason_out);
            }
            under = under->expr.elems[1];
        }
        const CettaPrimeLevelNaturalV1 *singles = NULL;
        const CettaPrimeLevelNaturalV1 *total = NULL;
        const CettaPrimeLevelV1 *inner = NULL;
        level_status = cetta_prime_level_natural_v1(arena, single, &singles);
        if (level_status == CETTA_PRIME_LEVEL_OK_V1)
            level_status = cetta_prime_level_notation_offset_v1(
                arena, count, singles, &count);
        if (level_status == CETTA_PRIME_LEVEL_OK_V1 &&
            !cetta_prime_level_notation_natural_value_v1(count, &total))
            level_status = CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
        if (level_status != CETTA_PRIME_LEVEL_OK_V1)
            return regular_level_status(level_status, reason_out);
        CettaPrimeRegularKernelStatus status = regular_decode_level(
            arena, under, budget, &inner, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        level_status = cetta_prime_level_offset_v1(
            arena, inner, total, level_out);
        return regular_level_status(level_status, reason_out);
    }
    if (regular_expr(syntax, "LevelMax", 3u)) {
        const CettaPrimeLevelV1 *left = NULL;
        const CettaPrimeLevelV1 *right = NULL;
        CettaPrimeRegularKernelStatus status = regular_decode_level(
            arena, syntax->expr.elems[1], budget, &left, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        status = regular_decode_level(
            arena, syntax->expr.elems[2], budget, &right, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        level_status = cetta_prime_level_maximum_v1(
            arena, left, right, level_out);
        return regular_level_status(level_status, reason_out);
    }
    if (reason_out) *reason_out = "invalid-level-expression";
    return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
}

static Atom *regular_level_zero_syntax(Arena *arena) {
    return atom_expr2(
        arena, atom_symbol(arena, "LevelConst"), atom_int(arena, 0));
}

/* The core spelling of a closed level constant, one notation of it at a
 * time. */
typedef struct {
    Arena *arena;
    Atom *zero;
} RegularLevelConstantSyntax;

static CettaPrimeLevelStatusV1 regular_level_spell_zero(
    void *context, const void *handle, void **value_out) {
    RegularLevelConstantSyntax *syntax = context;
    (void)handle;
    if (!syntax->zero) syntax->zero = regular_level_zero_syntax(syntax->arena);
    *value_out = syntax->zero;
    return CETTA_PRIME_LEVEL_OK_V1;
}

static CettaPrimeLevelStatusV1 regular_level_spell_above(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void **value_out) {
    RegularLevelConstantSyntax *syntax = context;
    (void)handle;
    Atom *numeral = cetta_prime_regular_kernel_level_numeral_atom_v1(
        syntax->arena, read->number);
    if (!numeral) return CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1;
    *value_out = atom_expr2(
        syntax->arena, atom_symbol(syntax->arena, "LevelAbove"), numeral);
    return CETTA_PRIME_LEVEL_OK_V1;
}

static CettaPrimeLevelStatusV1 regular_level_spell_term(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void *exponent_value,
    void *remainder_value, void **value_out) {
    RegularLevelConstantSyntax *syntax = context;
    (void)handle;
    Atom *numeral = cetta_prime_regular_kernel_level_numeral_atom_v1(
        syntax->arena, read->number);
    if (!numeral) return CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1;
    if (!read->exponent) {
        *value_out = atom_expr2(
            syntax->arena, atom_symbol(syntax->arena, "LevelConst"), numeral);
        return CETTA_PRIME_LEVEL_OK_V1;
    }
    Atom *items[4] = {
        atom_symbol(syntax->arena, "LevelCantor"), exponent_value, numeral,
        remainder_value,
    };
    *value_out = atom_expr(syntax->arena, items, 4u);
    return CETTA_PRIME_LEVEL_OK_V1;
}

/* The core spelling of a closed level constant: `(LevelConst n)` for a
 * natural number, `(LevelCantor exponent coefficient remainder)` beyond, and
 * `(LevelAbove n)` above the Cantor normal forms.  NULL when there is no
 * memory for it. */
static Atom *regular_level_constant_syntax(
    Arena *arena, const CettaPrimeLevelNotationV1 *notation) {
    static const CettaPrimeLevelNotationFoldV1 fold = {
        .zero = regular_level_spell_zero,
        .above = regular_level_spell_above,
        .term = regular_level_spell_term,
    };
    RegularLevelConstantSyntax syntax = {.arena = arena};
    void *constant = NULL;
    return cetta_prime_level_notation_fold_read_v1(
               cetta_prime_level_notation_read_v1, &fold, &syntax, notation,
               &constant) == CETTA_PRIME_LEVEL_OK_V1
        ? constant : NULL;
}

/* What is left of one natural number once another is taken from it, and
 * zero where the other is the larger. */
static CettaPrimeLevelStatusV1 regular_level_numbers_left(
    Arena *arena, const CettaPrimeLevelNaturalV1 *number,
    const CettaPrimeLevelNaturalV1 *taken,
    const CettaPrimeLevelNaturalV1 **left_out) {
    const CettaPrimeLevelNotationV1 *whole = NULL;
    const CettaPrimeLevelNotationV1 *rest = NULL;
    *left_out = NULL;
    CettaPrimeLevelStatusV1 status =
        cetta_prime_level_notation_natural_v1(arena, number, &whole);
    if (status == CETTA_PRIME_LEVEL_OK_V1)
        status = cetta_prime_level_notation_under_offset_v1(
            arena, whole, taken, &rest);
    if (status == CETTA_PRIME_LEVEL_OK_V1 &&
        !cetta_prime_level_notation_natural_value_v1(rest, left_out))
        status = CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
    return status;
}

/* The level `count` successors above another, in the spelling of the wire:
 * the level itself for no successor, `LevelSucc` for one, and `LevelOffset`
 * for more.  NULL when there is no memory for the numeral. */
static Atom *regular_level_offset_spelling(
    Arena *arena, Atom *level, const CettaPrimeLevelNaturalV1 *count) {
    uint64_t steps = 0u;
    if (!count) return level;
    if (cetta_prime_level_natural_fits_uint64_v1(count, &steps) &&
        steps == 1u)
        return atom_expr2(arena, atom_symbol(arena, "LevelSucc"), level);
    Atom *numeral = cetta_prime_regular_kernel_level_numeral_atom_v1(
        arena, count);
    return numeral
        ? atom_expr3(
              arena, atom_symbol(arena, "LevelOffset"), level, numeral)
        : NULL;
}

/* The least level that reaches `level` when it is raised by `count`
 * successors: that many successors removed where the level ends in them,
 * and the level itself where it is zero or a limit.  For one successor it is
 * the least level whose successor is at least `level`.  `*under_out` stays
 * NULL when that is no level expression, as for a parameter, whose value may
 * or may not be a successor. */
static CettaPrimeRegularKernelStatus regular_level_under_offset(
    Arena *arena, Atom *level, const CettaPrimeLevelNaturalV1 *count,
    CettaPrimeRegularKernelBudget *budget, Atom **under_out,
    const char **reason_out) {
    *under_out = NULL;
    if (!count) {
        /* No successor to remove. */
        if (!regular_spend(budget))
            return regular_level_instantiation_failure(budget, reason_out);
        *under_out = level;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (regular_expr(level, "LevelSucc", 2u) ||
        regular_level_offset_syntax(level)) {
        if (!regular_spend(budget))
            return regular_level_instantiation_failure(budget, reason_out);
        /* The successors the level ends in, against those to remove: what
         * is left of the first stays on the level, and what is left of the
         * second is removed from the level under them. */
        const CettaPrimeLevelNaturalV1 *ends_in = NULL;
        const CettaPrimeLevelNaturalV1 *kept = NULL;
        const CettaPrimeLevelNaturalV1 *further = NULL;
        CettaPrimeLevelStatusV1 numbers = level->expr.len == 2u
            ? cetta_prime_level_natural_v1(arena, 1u, &ends_in)
            : cetta_prime_regular_kernel_level_numeral_value_v1(
                  arena, level->expr.elems[2], &ends_in);
        if (numbers == CETTA_PRIME_LEVEL_OK_V1)
            numbers = regular_level_numbers_left(
                arena, ends_in, count, &kept);
        if (numbers == CETTA_PRIME_LEVEL_OK_V1)
            numbers = regular_level_numbers_left(
                arena, count, ends_in, &further);
        if (numbers != CETTA_PRIME_LEVEL_OK_V1)
            return regular_level_status(numbers, reason_out);
        if (further)
            return regular_level_under_offset(
                arena, level->expr.elems[1], further, budget, under_out,
                reason_out);
        *under_out = regular_level_offset_spelling(
            arena, level->expr.elems[1], kept);
        return *under_out
            ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            : regular_level_status(
                  CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1, reason_out);
    }
    if (regular_level_closed_constant_shape(level) ||
        regular_level_mentions_above(level)) {
        const CettaPrimeLevelNotationV1 *notation = NULL;
        const CettaPrimeLevelNotationV1 *under = NULL;
        CettaPrimeRegularKernelStatus status =
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        if (regular_level_closed_constant_shape(level)) {
            status = regular_decode_level_constant(
                arena, level, false, budget, &notation, reason_out);
        } else {
            /* A maximum with a level above every written level is that
             * level, whatever else it mentions. */
            const CettaPrimeLevelV1 *decoded = NULL;
            CettaPrimeLevelViewV1 view = {0};
            status = regular_decode_level(
                arena, level, budget, &decoded, reason_out);
            if (status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED &&
                (!cetta_prime_level_view_v1(decoded, &view) ||
                 view.parameter_count != 0u))
                status = regular_level_status(
                    CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1, reason_out);
            notation = view.constant;
        }
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        status = regular_level_status(
            cetta_prime_level_notation_under_offset_v1(
                arena, notation, count, &under),
            reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        *under_out = regular_level_constant_syntax(arena, under);
        return *under_out
            ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            : regular_level_status(
                  CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1, reason_out);
    }
    if (regular_expr(level, "LevelMax", 3u)) {
        Atom *left = NULL;
        Atom *right = NULL;
        CettaPrimeRegularKernelStatus status = regular_level_under_offset(
            arena, level->expr.elems[1], count, budget, &left, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !left)
            return status;
        status = regular_level_under_offset(
            arena, level->expr.elems[2], count, budget, &right, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !right)
            return status;
        *under_out = atom_expr3(arena, level->expr.elems[0], left, right);
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (!regular_spend(budget))
        return regular_level_instantiation_failure(budget, reason_out);
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

/* Whether one level is at most another under every valuation of the
 * parameters they mention. */
static CettaPrimeRegularKernelStatus regular_level_syntax_le(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *le_out,
    const char **reason_out) {
    const CettaPrimeLevelV1 *left_level = NULL;
    const CettaPrimeLevelV1 *right_level = NULL;
    CettaPrimeRegularKernelStatus status = regular_decode_level(
        arena, left, budget, &left_level, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    status = regular_decode_level(
        arena, right, budget, &right_level, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    return regular_level_status(
        cetta_prime_level_le_v1(left_level, right_level, le_out), reason_out);
}

static Atom *regular_sort_level_syntax(Arena *arena, Atom *sort) {
    if (regular_symbol(sort, "U1")) return regular_level_zero_syntax(arena);
    return regular_expr(sort, "Sort", 2u) ? sort->expr.elems[1] : NULL;
}

static Atom *regular_sort_successor(Arena *arena, Atom *sort) {
    Atom *level = regular_sort_level_syntax(arena, sort);
    return level ? atom_expr2(
        arena, atom_symbol(arena, "Sort"),
        atom_expr2(arena, atom_symbol(arena, "LevelSucc"), level)) : NULL;
}

static Atom *regular_sort_maximum(Arena *arena, Atom *left, Atom *right) {
    if (regular_symbol(left, "U1") && regular_symbol(right, "U1"))
        return atom_symbol(arena, "U1");
    Atom *left_level = regular_sort_level_syntax(arena, left);
    Atom *right_level = regular_sort_level_syntax(arena, right);
    return left_level && right_level
        ? atom_expr2(
              arena, atom_symbol(arena, "Sort"),
              atom_expr3(
                  arena, atom_symbol(arena, "LevelMax"),
                  left_level, right_level))
        : NULL;
}

static CettaPrimeRegularKernelStatus regular_decode_sort(
    Arena *arena, Atom *sort, CettaPrimeRegularKernelBudget *budget,
    const CettaPrimeLevelV1 **level_out, const char **reason_out) {
    if (regular_symbol(sort, "U1")) {
        CettaPrimeLevelStatusV1 status = cetta_prime_level_constant_v1(
            arena, NULL, level_out);
        return regular_level_status(status, reason_out);
    }
    if (!regular_expr(sort, "Sort", 2u)) {
        if (reason_out) *reason_out = "expected-universe-sort";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    return regular_decode_level(
        arena, sort->expr.elems[1], budget, level_out, reason_out);
}

bool cetta_prime_regular_kernel_unwrap_scoped(
    Atom *scoped, Atom **context_out, Atom **term_out) {
    if (!regular_expr(scoped, "PrimeScoped", 3u)) return false;
    if (context_out) *context_out = scoped->expr.elems[1];
    if (term_out) *term_out = scoped->expr.elems[2];
    return true;
}

static CettaPrimeRegularKernelResult regular_result(
    CettaPrimeRegularKernelStatus status, Atom *type, const char *reason) {
    return (CettaPrimeRegularKernelResult){
        .status = status,
        .type = type,
        .reason = reason,
    };
}

static PrimeRegularKernelInfer regular_infer_result(
    CettaPrimeRegularKernelStatus status, Atom *type, bool type_is_sort,
    const char *reason) {
    return (PrimeRegularKernelInfer){
        .status = status,
        .type = type,
        .type_is_sort = type_is_sort,
        .principal = true,
        .annotated_domain = false,
        .written_principal = false,
        .reason = reason,
    };
}

/* The same result, with the principality of its type recorded. */
static PrimeRegularKernelInfer regular_infer_principal(
    PrimeRegularKernelInfer result, bool principal) {
    result.principal = principal;
    return result;
}

/* Whether a synthesized type is below every type of its term. */
static bool regular_principal(PrimeRegularKernelInfer result) {
    return result.principal && !result.annotated_domain;
}

/* Whether a synthesized type is below every type of the written term.  The
 * equality of the type: judgments relates written terms typed at a common
 * type, the equality of their erasures there (`AEqual`,
 * TypedEquality/WrittenDomains.lean).  For a term whose root has no written
 * domain this is principality.  An abstraction with a written domain is typed
 * only at dependent function types whose domain equals the written one
 * (`ATyped.lamTyped_inv`), with its body typed at the codomain over it, and a
 * dependent function type is usable exactly at those with an equal domain and
 * a codomain above its own (`Below.pi_iff`).  So the synthesized type of the
 * written abstraction is below every type of it exactly when its body's
 * synthesized type is below every type of the written body. */
static bool regular_written_principal(PrimeRegularKernelInfer result) {
    return result.annotated_domain ? result.written_principal
                                   : regular_principal(result);
}

/* Whether two terms of one synthesized type that the algorithm does not
 * relate there are refuted equal, or left undecided.  Refuted when the type
 * is below every type of one of the written terms: written terms equal at a
 * type are equal there as erasures, that type is above the synthesized one,
 * a comparison at a larger type of terms of a smaller one is the comparison at
 * the smaller one (Normalization/Synthesis.lean), and there the algorithm
 * decides equality completely, by the normal forms of the admitted rules,
 * which are confluent and terminating.  So a declared unknown list and a
 * bound one get one verdict: `rev l` and `rev-onto nil l` have different
 * normal forms at the principal type `list`, whether `l` is a declared
 * constant or the variable of `(lam (l : list) ...)`, whose written domain
 * fixes the abstractions' type.  Otherwise the verdict is undecided.
 * The refutation is Presentation.TypedEquality.Normalization
 * .not_equal_of_unrelated (TypedEquality/Normalization/Synthesis.lean:792),
 * whose hypothesis is that the algorithm is complete for the package
 * (`AlgorithmicComplete`), and the printed reason names it.  Lean proves that
 * completeness for the bare tower (Normalization.TowerModel.complete,
 * Instances/TowerDecidability.lean:34); for the object package, given its
 * facts about the weak-head forms of its types
 * (object_algorithmicComplete_of_facts, PrimeCandidates/DeclarationBased/
 * CertifiedTransformProgram/ExecutableModel/ObjectSpineLift.lean:365); for
 * the object package with one admissible declared datatype whose fields are
 * the datatype itself or closed types and whose names avoid the model's own
 * (dataRules_algorithmicComplete, ExecutableModel/DataAlgorithmic.lean:438);
 * and for the lists at a closed element type (listAt_algorithmicComplete,
 * ExecutableModel/ParameterizedLists.lean:274).  It does not state it for
 * several datatypes, for datatypes with parameters in general, for families,
 * recursion, or rules admitted by a bound or a set solution.  There the
 * refutation rests on the algorithm being complete for them, as Abel, Öhman
 * and Vezzosi (2018) show for a type theory with such rules, and on the
 * rules being confluent and terminating, which Lean does not state yet; the
 * printed reason then says which kinds of declaration it assumes
 * completeness for (prime_scoped_judgment_completeness_assumed).  It names
 * declared datatypes even where the one-datatype theorem applies. */
static bool regular_unrelated_refuted(PrimeRegularKernelInfer left,
                                      PrimeRegularKernelInfer right) {
    return regular_written_principal(left) || regular_written_principal(right);
}

static _Thread_local Atom *g_regular_rules;

/* Whether the rule list has a guarded rule at all, and one that waits for an
 * observation: most have none, and then no question about guards walks the
 * rules.  Set with the list. */
static _Thread_local bool g_regular_rules_guarded = false;
static _Thread_local bool g_regular_rules_observed = false;
/* Whether the rules set for this call declare any family irrelevant. */
static _Thread_local bool g_regular_rules_irrelevant = false;

/* Rule firings, counted for the runtime's account of a call. */
static _Thread_local uint64_t g_regular_rule_firings = 0u;

/* The arity of a rule: a numeral, or `(PObserved n)` for a rule that
 * unfolds a call only where it is observed, that is, where another rule
 * inspects it as an argument.  A rule whose right side makes a new call of
 * the same kind on every use, such as the iteration of a stream, is admitted
 * so: it never unfolds by itself, and an observation unfolds it once. */
static bool regular_rule_arity(Atom *arity, size_t *n_out, bool *observed_out) {
    bool observed = false;
    if (regular_expr(arity, "PObserved", 2u)) {
        arity = arity->expr.elems[1];
        observed = true;
    }
    if (!arity || arity->kind != ATOM_GROUNDED || arity->ground.gkind != GV_INT ||
        arity->ground.ival < 0)
        return false;
    if (n_out) *n_out = (size_t)arity->ground.ival;
    if (observed_out) *observed_out = observed;
    return true;
}

/* Whether a rule of `name` in the rule list unfolds only under an
 * observation. */
static bool regular_name_observed(Atom *name) {
    if (!g_regular_rules_observed) return false;
    for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        bool observed = false;
        if (regular_expr(rule, "PrimeRule", 5u) && atom_eq(rule->expr.elems[1], name) &&
            regular_rule_arity(rule->expr.elems[2], NULL, &observed) && observed)
            return true;
    }
    return false;
}

/* Whether a rule of `name` in the rule list carries a guard: a guarded
 * argument, or an arity that waits for an observation. */
static bool regular_name_guarded(Atom *name) {
    if (!g_regular_rules_guarded) return false;
    for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (!regular_expr(rule, "PrimeRule", 5u) || !atom_eq(rule->expr.elems[1], name))
            continue;
        bool observed = false;
        if (regular_rule_arity(rule->expr.elems[2], NULL, &observed) && observed)
            return true;
        Atom *patterns = rule->expr.elems[3];
        if (patterns->kind != ATOM_EXPR) continue;
        for (CettaExprIndex i = 0u; i < patterns->expr.len; i++)
            if (regular_expr(patterns->expr.elems[i], "PGuard", 2u)) return true;
    }
    return false;
}

/* The constants met while asking whether a term reaches a guarded rule:
 * each is looked at once.  Without room for one more the answer is yes, the
 * side on which nothing is refuted. */
typedef struct {
    Atom **seen;
    size_t count;
    size_t capacity;
    bool full;
} PrimeRegularGuardSearch;

static bool regular_reaches_guarded(Atom *term, PrimeRegularGuardSearch *search);

static bool regular_name_reaches_guarded(Atom *name, PrimeRegularGuardSearch *search) {
    for (size_t i = 0u; i < search->count; i++)
        if (atom_eq(search->seen[i], name)) return false;
    if (search->count == search->capacity) {
        size_t next = search->capacity ? 2u * search->capacity : 16u;
        Atom **grown = realloc(search->seen, sizeof(Atom *) * next);
        if (!grown) {
            search->full = true;
            return true;
        }
        search->seen = grown;
        search->capacity = next;
    }
    search->seen[search->count++] = name;
    if (regular_name_guarded(name)) return true;
    for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (regular_expr(rule, "PrimeRule", 5u) && atom_eq(rule->expr.elems[1], name) &&
            regular_reaches_guarded(rule->expr.elems[4], search))
            return true;
    }
    return false;
}

static bool regular_reaches_guarded(Atom *term, PrimeRegularGuardSearch *search) {
    if (!term || term->kind != ATOM_EXPR) return false;
    Atom *name = NULL;
    if (regular_decl_const_shape(term, &name, NULL))
        return regular_name_reaches_guarded(name, search);
    for (CettaExprIndex i = 0u; i < term->expr.len; i++)
        if (regular_reaches_guarded(term->expr.elems[i], search)) return true;
    return false;
}

/* Whether `term` mentions a constant whose rules are guarded, or one whose
 * rules lead to such a constant.  A guarded rule waits at open arguments or
 * for an observation, so two terms that conversion does not relate may still
 * be equal by the rule's equation, which holds in every set solution: the
 * verdict is then undecided, never refuted. */
static bool regular_mentions_guarded(Atom *term) {
    if (!g_regular_rules_guarded) return false;
    PrimeRegularGuardSearch search = {.seen = NULL, .count = 0u, .capacity = 0u, .full = false};
    bool reached = regular_reaches_guarded(term, &search) || search.full;
    free(search.seen);
    return reached;
}

static PrimeRegularKernelNormal regular_normal_result(
    CettaPrimeRegularKernelStatus status, Atom *term, const char *reason) {
    return (PrimeRegularKernelNormal){
        .status = status,
        .term = term,
        .reason = reason,
    };
}

static bool regular_index(Atom *term, uint64_t *index_out) {
    if (!regular_expr(term, "idx", 2u)) return false;
    Atom *value = term->expr.elems[1];
    if (!value || value->kind != ATOM_GROUNDED ||
        value->ground.gkind != GV_INT || value->ground.ival < 0) {
        return false;
    }
    if (index_out) *index_out = (uint64_t)value->ground.ival;
    return true;
}

static Atom *regular_make_index(Arena *arena, uint64_t index) {
    if (!arena || index > (uint64_t)INT64_MAX) return NULL;
    return atom_expr2(
        arena, atom_symbol(arena, "idx"), atom_int(arena, (int64_t)index));
}

static bool regular_term_shape(Atom *term) {
    if (!term) return false;
    if (term->kind == ATOM_SYMBOL)
        return regular_symbol(term, "U0") || regular_symbol(term, "U1");
    if (term->kind != ATOM_EXPR) return false;
    if (regular_expr(term, "Sort", 2u)) return true;
    uint64_t ignored = 0u;
    if (term->expr.len == 2u)
        return regular_index(term, &ignored) || regular_expr(term, "Fst", 2u) ||
               regular_expr(term, "Snd", 2u) || regular_expr(term, "Refl", 2u);
    if (term->expr.len == 3u)
        return regular_expr(term, "Pi", 3u) ||
               regular_expr(term, "Sigma", 3u) ||
               regular_expr(term, "Lam", 3u) ||
               regular_expr(term, "App", 3u) ||
               regular_expr(term, "Pair", 3u);
    return regular_expr(term, "Id", 4u);
}

/* The proved Pattern boundary uses the intrinsic, unannotated `(Lam body)`
 * constructor.  The admitted Prime term representation above additionally supports its
 * annotated `(Lam domain body)` extension.  Keep the admitted root predicate
 * narrow while allowing the intrinsic checker to consume the proved form. */
static bool regular_intrinsic_term_shape(Atom *term) {
    return regular_term_shape(term) || regular_expr(term, "Lam", 2u) ||
           regular_decl_const_shape(term, NULL, NULL);
}

bool cetta_prime_regular_kernel_term_maybe_syntax(Atom *term) {
    return regular_term_shape(term);
}

bool cetta_prime_regular_kernel_intrinsic_term_maybe_syntax(Atom *term) {
    return regular_intrinsic_term_shape(term);
}

bool cetta_prime_regular_kernel_term_is_universe_sort_v1(Atom *term) {
    CettaPrimeRegularKernelBudget budget;
    cetta_prime_regular_kernel_budget_init(&budget, false, 0u);
    bool complete = true;
    return regular_sort_syntax(term, &budget, &complete) && complete;
}

/* The terms an author writes for a notation, first to last.  They are
 * collected from the last term back. */
typedef struct RegularQuotedTerms RegularQuotedTerms;
struct RegularQuotedTerms {
    Atom *term;
    const RegularQuotedTerms *rest;
    size_t count;
};

/* What an author writes for the terms collected: the numeral zero for none,
 * the term for one, and `(+ ...)` of two or more. */
static Atom *regular_quote_level_sum(
    Arena *arena, const RegularQuotedTerms *terms) {
    if (!terms) return atom_int(arena, 0);
    if (terms->count == 1u) return terms->term;
    if (terms->count > SIZE_MAX / sizeof(Atom *) - 1u) return NULL;
    Atom **items = arena_alloc(arena, sizeof(Atom *) * (terms->count + 1u));
    size_t index = 0u;
    items[index++] = atom_symbol(arena, "+");
    for (; terms; terms = terms->rest) items[index++] = terms->term;
    return atom_expr(arena, items, (CettaExprLen)index);
}

static CettaPrimeLevelStatusV1 regular_quote_level_zero(
    void *context, const void *handle, void **value_out) {
    (void)context;
    (void)handle;
    *value_out = NULL;
    return CETTA_PRIME_LEVEL_OK_V1;
}

/* A level above the Cantor normal forms is one no author writes. */
static CettaPrimeLevelStatusV1 regular_quote_level_above(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void **value_out) {
    (void)context;
    (void)handle;
    (void)read;
    *value_out = NULL;
    return CETTA_PRIME_LEVEL_INVALID_ARGUMENT_V1;
}

/* One term omega^e * n: a numeral where e is zero, and otherwise `omega`,
 * `(^ omega e)`, `(* omega n)` or `(* (^ omega e) n)`. */
static CettaPrimeLevelStatusV1 regular_quote_level_term(
    void *context, const void *handle,
    const CettaPrimeLevelNotationReadTermV1 *read, void *exponent_value,
    void *remainder_value, void **value_out) {
    Arena *arena = context;
    const RegularQuotedTerms *rest = remainder_value;
    const CettaPrimeLevelNaturalV1 *natural = NULL;
    uint64_t machine = 0u;
    (void)handle;
    Atom *written = cetta_prime_regular_kernel_level_numeral_atom_v1(
        arena, read->number);
    if (!written) return CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1;
    if (read->exponent) {
        Atom *power = atom_symbol(arena, "omega");
        if (!cetta_prime_level_notation_natural_value_v1(
                read->exponent, &natural) ||
            !cetta_prime_level_natural_fits_uint64_v1(natural, &machine) ||
            machine != 1u) {
            Atom *exponent = regular_quote_level_sum(arena, exponent_value);
            if (!exponent) return CETTA_PRIME_LEVEL_OUT_OF_MEMORY_V1;
            power = atom_expr3(
                arena, atom_symbol(arena, "^"), power, exponent);
        }
        written = cetta_prime_level_natural_fits_uint64_v1(
                      read->number, &machine) && machine == 1u
            ? power
            : atom_expr3(arena, atom_symbol(arena, "*"), power, written);
    }
    RegularQuotedTerms *terms = arena_alloc(arena, sizeof(*terms));
    *terms = (RegularQuotedTerms){
        .term = written,
        .rest = rest,
        .count = rest ? rest->count + 1u : 1u,
    };
    *value_out = terms;
    return CETTA_PRIME_LEVEL_OK_V1;
}

/* A closed level in the notation an author writes: a numeral for a natural
 * number; `omega`, `(^ omega e)`, `(* omega n)` or `(* (^ omega e) n)` for
 * one term omega^e * n; and `(+ ...)` of two or more terms with strictly
 * decreasing exponents, a natural number last.  A numeral is written in
 * full, whatever its length.  NULL for a level above the Cantor normal
 * forms, which no author writes, and when there is no memory. */
static Atom *regular_quote_level_notation(
    Arena *arena, const CettaPrimeLevelNotationV1 *notation) {
    static const CettaPrimeLevelNotationFoldV1 fold = {
        .zero = regular_quote_level_zero,
        .above = regular_quote_level_above,
        .term = regular_quote_level_term,
    };
    void *terms = NULL;
    return cetta_prime_level_notation_fold_read_v1(
               cetta_prime_level_notation_read_v1, &fold, arena, notation,
               &terms) == CETTA_PRIME_LEVEL_OK_V1
        ? regular_quote_level_sum(arena, terms) : NULL;
}

/* The names of the sorts above every universe an author writes.  This is
 * the one place where they are spelled. */
static const char regular_sort_name_of_sets[] = "set";
static const char regular_sort_name_of_classes[] = "class";

bool cetta_prime_regular_kernel_sort_above_word_v1(Atom *symbol) {
    return regular_symbol(symbol, regular_sort_name_of_sets) ||
           regular_symbol(symbol, regular_sort_name_of_classes);
}

bool cetta_prime_regular_kernel_sort_above_spelling_v1(
    Arena *arena, Atom *syntax, Atom **numeral_out) {
    if (numeral_out) *numeral_out = NULL;
    Atom *numeral = NULL;
    if (regular_symbol(syntax, regular_sort_name_of_sets))
        numeral = arena ? atom_int(arena, 0) : NULL;
    else if (regular_symbol(syntax, regular_sort_name_of_classes))
        numeral = arena ? atom_int(arena, 1) : NULL;
    else if (regular_expr(syntax, regular_sort_name_of_classes, 2u) &&
             cetta_prime_regular_kernel_level_numeral_v1(
                 syntax->expr.elems[1]))
        numeral = syntax->expr.elems[1];
    else
        return false;
    if (numeral_out) *numeral_out = numeral;
    return true;
}

Atom *cetta_prime_regular_kernel_sort_above_name_v1(
    Arena *arena, const CettaPrimeLevelNaturalV1 *n) {
    uint64_t value = 0u;
    if (!arena) return NULL;
    if (cetta_prime_level_natural_fits_uint64_v1(n, &value) && value <= 1u)
        return atom_symbol(
            arena, value == 0u ? regular_sort_name_of_sets
                               : regular_sort_name_of_classes);
    Atom *numeral = cetta_prime_regular_kernel_level_numeral_atom_v1(arena, n);
    return numeral
        ? atom_expr2(
              arena, atom_symbol(arena, regular_sort_name_of_classes),
              numeral)
        : NULL;
}

Atom *cetta_prime_regular_kernel_sort_above_term_v1(
    Arena *arena, Atom *numeral) {
    if (!arena || !cetta_prime_regular_kernel_level_numeral_v1(numeral))
        return NULL;
    return atom_expr2(
        arena, atom_symbol(arena, "Sort"),
        atom_expr2(arena, atom_symbol(arena, "LevelAbove"), numeral));
}

/* The closed constant of the level of a sort, or false where the level has
 * parameters, does not decode, or the term is no sort. */
static bool regular_quote_sort_constant(
    Arena *arena, Atom *term, const CettaPrimeLevelNotationV1 **constant_out) {
    if (!arena || !regular_expr(term, "Sort", 2u)) return false;
    CettaPrimeRegularKernelBudget budget;
    cetta_prime_regular_kernel_budget_init(&budget, false, 0u);
    const CettaPrimeLevelV1 *level = NULL;
    const char *reason = NULL;
    if (regular_decode_level(
            arena, term->expr.elems[1], &budget, &level, &reason) !=
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return false;
    CettaPrimeLevelViewV1 view = {0};
    if (!cetta_prime_level_view_v1(level, &view) ||
        view.parameter_count != 0u)
        return false;
    *constant_out = view.constant;
    return true;
}

Atom *cetta_prime_regular_kernel_quote_sort_above_v1(
    Arena *arena, Atom *term) {
    const CettaPrimeLevelNotationV1 *constant = NULL;
    const CettaPrimeLevelNaturalV1 *n = NULL;
    if (!regular_quote_sort_constant(arena, term, &constant) ||
        !cetta_prime_level_notation_above_value_v1(constant, &n))
        return NULL;
    return cetta_prime_regular_kernel_sort_above_name_v1(arena, n);
}

Atom *cetta_prime_regular_kernel_quote_closed_universe_sort_v1(
    Arena *arena, Atom *term) {
    const CettaPrimeLevelNotationV1 *constant = NULL;
    const CettaPrimeLevelNaturalV1 *n = NULL;
    if (!regular_quote_sort_constant(arena, term, &constant)) return NULL;
    if (cetta_prime_level_notation_above_value_v1(constant, &n))
        return cetta_prime_regular_kernel_sort_above_name_v1(arena, n);
    Atom *written = regular_quote_level_notation(arena, constant);
    return written
        ? atom_expr2(arena, atom_symbol(arena, "u"), written) : NULL;
}

static bool regular_decl_const_levels_check(
    Atom *term, bool closed,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!regular_decl_const_shape(term, NULL, NULL)) return false;
    for (CettaExprIndex index = 2u; index < term->expr.len; index++) {
        bool valid = closed
            ? regular_closed_level_syntax_check(
                  term->expr.elems[index], budget, complete)
            : regular_level_syntax_check(
                  term->expr.elems[index], budget, complete);
        if (!valid) return false;
    }
    return true;
}

static bool regular_decl_const_schema_key(
    Atom *term, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    size_t level_count = 0u;
    if (!regular_decl_const_shape(term, NULL, &level_count)) return false;
    for (size_t index = 0u; index < level_count; index++) {
        if (!regular_spend(budget)) {
            if (complete) *complete = false;
            return false;
        }
        uint64_t parameter = 0u;
        if (!regular_level_parameter_syntax(
                term->expr.elems[index + 2u], &parameter) ||
            parameter != (uint64_t)index)
            return false;
    }
    return true;
}

static bool regular_scope_check(Atom *term, uint64_t depth,
                           CettaPrimeRegularKernelBudget *budget,
                           bool *complete) {
    if (!complete || !*complete) return false;
    if (!regular_spend(budget)) {
        *complete = false;
        return false;
    }
    if (!term) return false;
    if (regular_symbol(term, "U0") || regular_symbol(term, "U1")) return true;
    if (regular_expr(term, "Sort", 2u))
        return regular_level_syntax_check(
            term->expr.elems[1], budget, complete);
    if (regular_decl_const_shape(term, NULL, NULL))
        return regular_decl_const_levels_check(
            term, false, budget, complete);
    uint64_t index = 0u;
    if (regular_index(term, &index)) return index < depth;
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u)) {
        return regular_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               depth != UINT64_MAX &&
               regular_scope_check(
                   term->expr.elems[2], depth + 1u, budget, complete);
    }
    if (regular_expr(term, "App", 3u) || regular_expr(term, "Pair", 3u)) {
        return regular_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               regular_scope_check(
                   term->expr.elems[2], depth, budget, complete);
    }
    if (regular_expr(term, "Fst", 2u) || regular_expr(term, "Snd", 2u) ||
        regular_expr(term, "Refl", 2u)) {
        return regular_scope_check(
            term->expr.elems[1], depth, budget, complete);
    }
    if (regular_expr(term, "Id", 4u)) {
        return regular_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               regular_scope_check(
                   term->expr.elems[2], depth, budget, complete) &&
               regular_scope_check(
                   term->expr.elems[3], depth, budget, complete);
    }
    return false;
}

static bool regular_intrinsic_scope_check(
    Atom *term, uint64_t depth, CettaPrimeRegularKernelBudget *budget,
    bool *complete) {
    if (!complete || !*complete) return false;
    if (!regular_spend(budget)) {
        *complete = false;
        return false;
    }
    if (!term) return false;
    if (regular_symbol(term, "U0") || regular_symbol(term, "U1")) return true;
    if (regular_expr(term, "Sort", 2u))
        return regular_level_syntax_check(
            term->expr.elems[1], budget, complete);
    if (regular_decl_const_shape(term, NULL, NULL))
        return regular_decl_const_levels_check(
            term, false, budget, complete);
    uint64_t index = 0u;
    if (regular_index(term, &index)) return index < depth;
    if (regular_expr(term, "Lam", 2u)) {
        return depth != UINT64_MAX && regular_intrinsic_scope_check(
            term->expr.elems[1], depth + 1u, budget, complete);
    }
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u)) {
        return regular_intrinsic_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               depth != UINT64_MAX &&
               regular_intrinsic_scope_check(
                   term->expr.elems[2], depth + 1u, budget, complete);
    }
    if (regular_expr(term, "App", 3u) || regular_expr(term, "Pair", 3u)) {
        return regular_intrinsic_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               regular_intrinsic_scope_check(
                   term->expr.elems[2], depth, budget, complete);
    }
    if (regular_expr(term, "Fst", 2u) || regular_expr(term, "Snd", 2u) ||
        regular_expr(term, "Refl", 2u)) {
        return regular_intrinsic_scope_check(
            term->expr.elems[1], depth, budget, complete);
    }
    if (regular_expr(term, "Id", 4u)) {
        return regular_intrinsic_scope_check(
                   term->expr.elems[1], depth, budget, complete) &&
               regular_intrinsic_scope_check(
                   term->expr.elems[2], depth, budget, complete) &&
               regular_intrinsic_scope_check(
                   term->expr.elems[3], depth, budget, complete);
    }
    return false;
}

static bool regular_intrinsic_levels_closed(
    Atom *term, CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete) return false;
    if (!regular_spend(budget)) {
        *complete = false;
        return false;
    }
    if (!term) return false;
    if (term->kind == ATOM_SYMBOL)
        return regular_symbol(term, "U0") || regular_symbol(term, "U1");
    if (regular_expr(term, "Sort", 2u))
        return regular_closed_level_syntax_check(
            term->expr.elems[1], budget, complete);
    if (regular_decl_const_shape(term, NULL, NULL))
        return regular_decl_const_levels_check(
            term, true, budget, complete);
    uint64_t ignored = 0u;
    if (regular_index(term, &ignored)) return true;
    if (regular_expr(term, "Lam", 2u) || regular_expr(term, "Fst", 2u) ||
        regular_expr(term, "Snd", 2u) || regular_expr(term, "Refl", 2u)) {
        return regular_intrinsic_levels_closed(
            term->expr.elems[1], budget, complete);
    }
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u) || regular_expr(term, "App", 3u) ||
        regular_expr(term, "Pair", 3u)) {
        return regular_intrinsic_levels_closed(
                   term->expr.elems[1], budget, complete) &&
               regular_intrinsic_levels_closed(
                   term->expr.elems[2], budget, complete);
    }
    if (regular_expr(term, "Id", 4u)) {
        return regular_intrinsic_levels_closed(
                   term->expr.elems[1], budget, complete) &&
               regular_intrinsic_levels_closed(
                   term->expr.elems[2], budget, complete) &&
               regular_intrinsic_levels_closed(
                   term->expr.elems[3], budget, complete);
    }
    return false;
}

static bool regular_context_contains_decl_key(
    Atom *context, Atom *key,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete || !key) return false;
    Atom *wanted_name = NULL;
    if (!regular_decl_const_shape(key, &wanted_name, NULL)) return false;
    Atom *cursor = context;
    while (cursor && !regular_symbol(cursor, "PrimeCtxNil")) {
        if (!regular_spend(budget)) {
            *complete = false;
            return false;
        }
        if (regular_expr(cursor, "PrimeCtxCons", 3u)) {
            cursor = cursor->expr.elems[2];
            continue;
        }
        if (regular_expr(cursor, "PrimeCtxDecl", 4u)) {
            Atom *candidate_name = NULL;
            if (!regular_decl_const_shape(
                    cursor->expr.elems[1], &candidate_name, NULL))
                return false;
            if (atom_eq(candidate_name, wanted_name)) return true;
            cursor = cursor->expr.elems[3];
            continue;
        }
        return false;
    }
    return false;
}

static CettaPrimeRegularKernelStatus regular_context_syntax(
    Atom *context, CettaPrimeRegularKernelBudget *budget,
    uint64_t *length_out, const char **reason_out) {
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "scoped-recognition-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (regular_symbol(context, "PrimeCtxNil")) {
        if (length_out) *length_out = 0u;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    bool local_entry = regular_expr(context, "PrimeCtxCons", 3u);
    bool declaration_entry = regular_expr(context, "PrimeCtxDecl", 4u);
    if (!local_entry && !declaration_entry) {
        if (reason_out) *reason_out = "outside-regular-context-syntax";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }

    Atom *key = declaration_entry ? context->expr.elems[1] : NULL;
    Atom *domain = declaration_entry
        ? context->expr.elems[2] : context->expr.elems[1];
    Atom *tail = declaration_entry
        ? context->expr.elems[3] : context->expr.elems[2];
    uint64_t tail_length = 0u;
    CettaPrimeRegularKernelStatus tail_status = regular_context_syntax(
        tail, budget, &tail_length, reason_out);
    if (tail_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return tail_status;
    if (local_entry && tail_length == UINT64_MAX) {
        if (reason_out) *reason_out = "regular-context-too-deep";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }

    if (declaration_entry) {
        bool key_complete = true;
        if (!regular_decl_const_schema_key(
                key, budget, &key_complete)) {
            if (reason_out)
                *reason_out = key_complete
                    ? "outside-declaration-constant-key"
                    : "scoped-recognition-budget";
            return key_complete
                ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
        bool duplicate_complete = true;
        if (regular_context_contains_decl_key(
                tail, key, budget, &duplicate_complete)) {
            if (reason_out) *reason_out = "duplicate-declaration-constant";
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
        }
        if (!duplicate_complete) {
            if (reason_out) *reason_out = "scoped-recognition-budget";
            return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
    }

    /* A domain may hold an unannotated lambda applied to arguments, as an
     * expected type may: its formation reads the redex (synthesis takes the
     * lambda's domains from the arguments). */
    bool complete = true;
    if (!regular_intrinsic_scope_check(domain, tail_length, budget, &complete)) {
        if (reason_out)
            *reason_out = complete
                ? "outside-regular-context-domain"
                : "scoped-recognition-budget";
        return complete
            ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
            : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (length_out)
        *length_out = local_entry ? tail_length + 1u : tail_length;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

static CettaPrimeRegularKernelStatus regular_classify_scoped_syntax(
    Atom *scoped, Atom *additional_term,
    Atom **context_out, Atom **term_out, uint64_t *length_out,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out) {
    Atom *context = NULL;
    Atom *term = NULL;
    if (!cetta_prime_regular_kernel_unwrap_scoped(scoped, &context, &term)) {
        if (reason_out) *reason_out = "not-prime-scoped";
        return CETTA_PRIME_REGULAR_KERNEL_NOT_SCOPED;
    }

    uint64_t length = 0u;
    CettaPrimeRegularKernelStatus context_status = regular_context_syntax(
        context, budget, &length, reason_out);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return context_status;

    bool complete = true;
    if (!regular_intrinsic_scope_check(term, length, budget, &complete)) {
        if (reason_out)
            *reason_out = complete
                ? "outside-regular-scoped-term"
                : "scoped-recognition-budget";
        return complete
            ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
            : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (additional_term &&
        !regular_intrinsic_scope_check(additional_term, length, budget, &complete)) {
        if (reason_out)
            *reason_out = complete
                ? "outside-regular-expected-type"
                : "scoped-recognition-budget";
        return complete
            ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
            : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }

    if (context_out) *context_out = context;
    if (term_out) *term_out = term;
    if (length_out) *length_out = length;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_classify_closed_syntax(
    Atom *term, CettaPrimeRegularKernelBudget *budget) {
    bool complete = true;
    if (regular_scope_check(term, 0u, budget, &complete)) {
        bool levels_complete = true;
        if (regular_intrinsic_levels_closed(
                term, budget, &levels_complete))
            return regular_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, NULL, NULL);
        if (!levels_complete)
            return regular_result(
                CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
                "closed-level-recognition-budget");
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_NOT_SCOPED, NULL,
            "schematic-level-outside-closed-fragment");
    }
    if (!complete)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
            "closed-regular-kernel-recognition-budget");
    return regular_result(
        CETTA_PRIME_REGULAR_KERNEL_NOT_SCOPED, NULL,
        "outside-closed-regular-kernel-syntax");
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_classify_closed_intrinsic_syntax(
    Atom *term, CettaPrimeRegularKernelBudget *budget) {
    bool complete = true;
    if (regular_intrinsic_scope_check(term, 0u, budget, &complete)) {
        bool levels_complete = true;
        if (regular_intrinsic_levels_closed(
                term, budget, &levels_complete))
            return regular_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, NULL, NULL);
        if (!levels_complete)
            return regular_result(
                CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
                "closed-level-recognition-budget");
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_NOT_SCOPED, NULL,
            "schematic-level-outside-closed-fragment");
    }
    if (!complete)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
            "closed-intrinsic-recognition-budget");
    return regular_result(
        CETTA_PRIME_REGULAR_KERNEL_NOT_SCOPED, NULL,
        "outside-closed-intrinsic-syntax");
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_classify_scoped_syntax(
    Atom *scoped, CettaPrimeRegularKernelBudget *budget) {
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus status = regular_classify_scoped_syntax(
        scoped, NULL, NULL, NULL, NULL, budget, &reason);
    return regular_result(status, NULL, reason);
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_classify_scoped_check_syntax(
    Atom *scoped, Atom *expected, CettaPrimeRegularKernelBudget *budget) {
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus status = regular_classify_scoped_syntax(
        scoped, expected, NULL, NULL, NULL, budget, &reason);
    return regular_result(status, NULL, reason);
}

static Atom *regular_shift(Arena *arena, Atom *term, int64_t amount,
                      uint64_t cutoff, bool *ok,
                      CettaPrimeRegularKernelBudget *budget) {
    if (!ok || !*ok || !regular_spend(budget) || !term) {
        if (ok) *ok = false;
        return NULL;
    }
    if (regular_symbol(term, "U0") || regular_symbol(term, "U1") ||
        regular_expr(term, "Sort", 2u) ||
        regular_decl_const_shape(term, NULL, NULL)) return term;
    uint64_t index = 0u;
    if (regular_index(term, &index)) {
        if (index < cutoff) return term;
        if (amount < 0) {
            uint64_t magnitude = (uint64_t)(-(amount + 1)) + 1u;
            if (index < magnitude) {
                *ok = false;
                return NULL;
            }
            index -= magnitude;
        } else {
            uint64_t magnitude = (uint64_t)amount;
            if (UINT64_MAX - index < magnitude) {
                *ok = false;
                return NULL;
            }
            index += magnitude;
        }
        Atom *shifted = regular_make_index(arena, index);
        if (!shifted) *ok = false;
        return shifted;
    }
    if (regular_expr(term, "Lam", 2u)) {
        if (cutoff == UINT64_MAX) {
            *ok = false;
            return NULL;
        }
        Atom *body = regular_shift(
            arena, term->expr.elems[1], amount, cutoff + 1u, ok, budget);
        return body ? atom_expr2(arena, term->expr.elems[0], body) : NULL;
    }
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u)) {
        Atom *domain = regular_shift(
            arena, term->expr.elems[1], amount, cutoff, ok, budget);
        if (!domain || cutoff == UINT64_MAX) {
            *ok = false;
            return NULL;
        }
        Atom *body = regular_shift(
            arena, term->expr.elems[2], amount, cutoff + 1u, ok, budget);
        if (!body) return NULL;
        return atom_expr3(arena, term->expr.elems[0], domain, body);
    }
    if (regular_expr(term, "App", 3u) || regular_expr(term, "Pair", 3u)) {
        Atom *function = regular_shift(
            arena, term->expr.elems[1], amount, cutoff, ok, budget);
        Atom *argument = function ? regular_shift(
            arena, term->expr.elems[2], amount, cutoff, ok, budget) : NULL;
        return function && argument
            ? atom_expr3(arena, term->expr.elems[0], function, argument)
            : NULL;
    }
    if (regular_expr(term, "Fst", 2u) || regular_expr(term, "Snd", 2u) ||
        regular_expr(term, "Refl", 2u)) {
        Atom *nested = regular_shift(
            arena, term->expr.elems[1], amount, cutoff, ok, budget);
        return nested ? atom_expr2(arena, term->expr.elems[0], nested) : NULL;
    }
    if (regular_expr(term, "Id", 4u)) {
        Atom *carrier = regular_shift(
            arena, term->expr.elems[1], amount, cutoff, ok, budget);
        Atom *left = carrier ? regular_shift(
            arena, term->expr.elems[2], amount, cutoff, ok, budget) : NULL;
        Atom *right = left ? regular_shift(
            arena, term->expr.elems[3], amount, cutoff, ok, budget) : NULL;
        return carrier && left && right
            ? regular_expr4(
                  arena, term->expr.elems[0], carrier, left, right)
            : NULL;
    }
    *ok = false;
    return NULL;
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_weaken_intrinsic_type_v1(
    Arena *arena, Atom *type, uint64_t assumptions,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !type || !budget || assumptions > (uint64_t)INT64_MAX)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "invalid-intrinsic-weakening-input");
    bool ok = true;
    Atom *weakened = regular_shift(
        arena, type, (int64_t)assumptions, 0u, &ok, budget);
    if (weakened && ok)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, weakened, NULL);
    if (budget->limited && budget->remaining == 0u)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
            "intrinsic-weakening-budget");
    return regular_result(
        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
        "intrinsic-weakening-failed");
}

static Atom *regular_substitute_zero_rec(
    Arena *arena, Atom *body, Atom *argument, uint64_t binder_depth,
    bool *ok, CettaPrimeRegularKernelBudget *budget) {
    if (!ok || !*ok || !regular_spend(budget) || !body) {
        if (ok) *ok = false;
        return NULL;
    }
    if (regular_symbol(body, "U0") || regular_symbol(body, "U1") ||
        regular_expr(body, "Sort", 2u) ||
        regular_decl_const_shape(body, NULL, NULL)) return body;
    uint64_t index = 0u;
    if (regular_index(body, &index)) {
        if (index < binder_depth) return body;
        if (index == binder_depth) {
            return regular_shift(
                arena, argument, (int64_t)binder_depth, 0u, ok, budget);
        }
        return regular_make_index(arena, index - 1u);
    }
    if (regular_expr(body, "Lam", 2u)) {
        if (binder_depth == UINT64_MAX) {
            *ok = false;
            return NULL;
        }
        Atom *nested = regular_substitute_zero_rec(
            arena, body->expr.elems[1], argument, binder_depth + 1u,
            ok, budget);
        return nested ? atom_expr2(arena, body->expr.elems[0], nested) : NULL;
    }
    if (regular_expr(body, "Pi", 3u) || regular_expr(body, "Sigma", 3u) ||
        regular_expr(body, "Lam", 3u)) {
        Atom *domain = regular_substitute_zero_rec(
            arena, body->expr.elems[1], argument, binder_depth, ok, budget);
        if (!domain || binder_depth == UINT64_MAX) {
            *ok = false;
            return NULL;
        }
        Atom *nested = regular_substitute_zero_rec(
            arena, body->expr.elems[2], argument, binder_depth + 1u,
            ok, budget);
        return nested
            ? atom_expr3(arena, body->expr.elems[0], domain, nested)
            : NULL;
    }
    if (regular_expr(body, "App", 3u) || regular_expr(body, "Pair", 3u)) {
        Atom *function = regular_substitute_zero_rec(
            arena, body->expr.elems[1], argument, binder_depth, ok, budget);
        Atom *value = function ? regular_substitute_zero_rec(
            arena, body->expr.elems[2], argument, binder_depth, ok, budget)
            : NULL;
        return function && value
            ? atom_expr3(arena, body->expr.elems[0], function, value)
            : NULL;
    }
    if (regular_expr(body, "Fst", 2u) || regular_expr(body, "Snd", 2u) ||
        regular_expr(body, "Refl", 2u)) {
        Atom *nested = regular_substitute_zero_rec(
            arena, body->expr.elems[1], argument, binder_depth, ok, budget);
        return nested ? atom_expr2(arena, body->expr.elems[0], nested) : NULL;
    }
    if (regular_expr(body, "Id", 4u)) {
        Atom *carrier = regular_substitute_zero_rec(
            arena, body->expr.elems[1], argument, binder_depth, ok, budget);
        Atom *left = carrier ? regular_substitute_zero_rec(
            arena, body->expr.elems[2], argument, binder_depth, ok, budget)
            : NULL;
        Atom *right = left ? regular_substitute_zero_rec(
            arena, body->expr.elems[3], argument, binder_depth, ok, budget)
            : NULL;
        return carrier && left && right
            ? regular_expr4(
                  arena, body->expr.elems[0], carrier, left, right)
            : NULL;
    }
    *ok = false;
    return NULL;
}

static Atom *regular_substitute_zero(
    Arena *arena, Atom *body, Atom *argument, bool *ok,
    CettaPrimeRegularKernelBudget *budget) {
    return regular_substitute_zero_rec(
        arena, body, argument, 0u, ok, budget);
}

/* Identity policy of the active profile (see the header). */
static _Thread_local int g_prime_identity_policy = CETTA_PRIME_IDENTITY_J;

void cetta_prime_identity_policy_set(int policy) {
    g_prime_identity_policy = policy;
}

int cetta_prime_identity_policy(void) { return g_prime_identity_policy; }

/* Computation rules supplied by the caller as data: definitions and the
 * recursors of admitted inductive types.  A rule is
 *   (PrimeRule head arity (pattern ...) rhs)
 * over kernel spelling, with pattern variables `(PVar k)`.  The table is
 * set for the duration of a kernel call by the layer that admitted the
 * rules; the kernel itself admits nothing here, it only computes. */
static _Thread_local Atom *g_regular_rules = NULL;

/* Whether a synthesized type is being presented to a caller.  The type of an
 * application is then the normal form of its function's codomain,
 * instantiated with the argument as written, so arguments keep their
 * spelling.  Checking and conversion decide judgments and reduce types only
 * to weak-head normal form.  Set for the duration of a synthesis call. */
static _Thread_local bool g_regular_present_types = false;

void cetta_prime_regular_kernel_rules_set(Atom *rules) {
    g_regular_rules = rules;
    g_regular_rules_guarded = false;
    g_regular_rules_observed = false;
    g_regular_rules_irrelevant = false;
    for (Atom *r = rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (!regular_expr(rule, "PrimeRule", 5u)) continue;
        if (regular_symbol(rule->expr.elems[2], "Irrelevant"))
            g_regular_rules_irrelevant = true;
        bool observed = false;
        if (regular_rule_arity(rule->expr.elems[2], NULL, &observed) && observed)
            g_regular_rules_guarded = g_regular_rules_observed = true;
        Atom *patterns = rule->expr.elems[3];
        for (CettaExprIndex i = 0u; patterns && patterns->kind == ATOM_EXPR &&
                                    i < patterns->expr.len; i++)
            if (regular_expr(patterns->expr.elems[i], "PGuard", 2u))
                g_regular_rules_guarded = true;
    }
}

Atom *cetta_prime_regular_kernel_rules_get(void) {
    return g_regular_rules;
}

/* Whether the space whose rules are set declares the family at the head of
 * `type` definitionally proof-irrelevant: a rule `(PrimeRule (Irrelevant F)
 * Irrelevant () J)`, which the admission of `set:irrelevant` publishes only
 * once J proves, propositionally, that any two inhabitants of every instance
 * of F are identical.  The rule has no constant at its head and no numeric
 * arity, so it never rewrites; typed conversion alone reads it. */
static bool regular_type_irrelevant(Atom *type) {
    if (!g_regular_rules || !g_regular_rules_irrelevant) return false;
    Atom *head = type;
    while (regular_expr(head, "App", 3u)) head = head->expr.elems[1];
    Atom *name = NULL;
    if (!regular_decl_const_shape(head, &name, NULL)) return false;
    for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (regular_expr(rule, "PrimeRule", 5u) &&
            regular_expr(rule->expr.elems[1], "Irrelevant", 2u) &&
            atom_eq(rule->expr.elems[1]->expr.elems[1], name) &&
            regular_symbol(rule->expr.elems[2], "Irrelevant"))
            return true;
    }
    return false;
}

/* The computation rules of the language-owned identity package, in the same
 * spelling as admitted rules.  The eliminator `id:eliminate` is declared under
 * every identity policy (its type is in the language declaration table of
 * prime_semantics.c); its one rule is
 *   id:eliminate A x P d y (Refl z)  =  d
 * matched linearly.  On a well-typed application, the path's type makes `z`,
 * `x` and `y` equal, so the endpoints need no comparison here; the kernel
 * computes only on terms it has typed.  Raw runtime calls keep their own
 * endpoint comparison in the evaluator.  No policy adds a computation rule
 * for uniqueness of identity proofs. */
static Atom *g_regular_language_rules;

static void regular_language_rules_build(void) {
    static Arena arena;
    arena_init_detached(&arena);
    Atom *variables[6];
    for (int64_t index = 0; index < 6; index++)
        variables[index] = atom_expr2(
            &arena, atom_symbol(&arena, "PVar"), atom_int(&arena, index));
    Atom *patterns[6] = {
        variables[0], variables[1], variables[2], variables[3], variables[4],
        atom_expr2(&arena, atom_symbol(&arena, "Refl"), variables[5])};
    Atom *rule_items[5] = {
        atom_symbol(&arena, "PrimeRule"), atom_symbol(&arena, "id:eliminate"),
        atom_int(&arena, 6), atom_expr(&arena, patterns, 6u), variables[3]};
    g_regular_language_rules = atom_expr3(
        &arena, atom_symbol(&arena, "LCons"),
        atom_expr(&arena, rule_items, 5u), atom_symbol(&arena, "LNil"));
}

static Atom *regular_language_rules(void) {
    static pthread_once_t built = PTHREAD_ONCE_INIT;
    (void)pthread_once(&built, regular_language_rules_build);
    return g_regular_language_rules;
}

static Atom *regular_rule_step_observing(Arena *arena, Atom *spine, bool *ok,
                                         CettaPrimeRegularKernelBudget *budget);

Atom *cetta_prime_regular_kernel_rule_contractum_counted_v1(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget,
    uint64_t *firings_out) {
    if (firings_out) *firings_out = 0u;
    if (!arena || !term || !budget || !regular_expr(term, "App", 3u))
        return NULL;
    uint64_t before = g_regular_rule_firings;
    bool ok = true;
    Atom *stepped = regular_rule_step_observing(arena, term, &ok, budget);
    if (firings_out) *firings_out = g_regular_rule_firings - before;
    if (!ok) return NULL;
    return stepped;
}

Atom *cetta_prime_regular_kernel_rule_contractum_v1(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget) {
    return cetta_prime_regular_kernel_rule_contractum_counted_v1(arena, term, budget, NULL);
}

static bool regular_name_guarded(Atom *name);
static PrimeRegularKernelNormal regular_normalize(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget);

bool cetta_prime_regular_kernel_rule_guarded_v1(Atom *name) {
    return name && regular_name_guarded(name);
}

Atom *cetta_prime_regular_kernel_rule_normal_form_v1(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget,
    uint64_t *firings_out) {
    if (firings_out) *firings_out = 0u;
    if (!arena || !term || !budget) return NULL;
    uint64_t before = g_regular_rule_firings;
    PrimeRegularKernelNormal normal = regular_normalize(arena, term, budget);
    if (firings_out) *firings_out = g_regular_rule_firings - before;
    return normal.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED ? normal.term : NULL;
}

/* The number of pattern-variable slots a rule's patterns name: one more
 * than the largest `(PVar k)` index, at any depth. */
static size_t regular_rule_slot_count(Atom *pattern) {
    if (!pattern) return 0u;
    if (regular_expr(pattern, "PVar", 2u)) {
        Atom *k = pattern->expr.elems[1];
        if (k->kind == ATOM_GROUNDED && k->ground.gkind == GV_INT &&
            k->ground.ival >= 0 && (uint64_t)k->ground.ival < (uint64_t)SIZE_MAX)
            return (size_t)k->ground.ival + 1u;
        return 0u;
    }
    if (pattern->kind != ATOM_EXPR) return 0u;
    size_t count = 0u;
    for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
        size_t child = regular_rule_slot_count(pattern->expr.elems[i]);
        if (child > count) count = child;
    }
    return count;
}

/* Whether `term` has no index bound outside it. */
static bool regular_term_closed(Atom *term, uint64_t depth) {
    if (!term || term->kind != ATOM_EXPR) return true;
    uint64_t index = 0u;
    if (regular_index(term, &index)) return index < depth;
    if (regular_expr(term, "Lam", 2u))
        return regular_term_closed(term->expr.elems[1], depth + 1u);
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u))
        return regular_term_closed(term->expr.elems[1], depth) &&
               regular_term_closed(term->expr.elems[2], depth + 1u);
    for (CettaExprIndex i = 1u; i < term->expr.len; i++)
        if (!regular_term_closed(term->expr.elems[i], depth)) return false;
    return true;
}

/* A rule admitted on evidence that its equations have a solution in sets,
 * not on a measure, marks the arguments it may unfold at with
 * `(PGuard pattern)`: the argument must be closed.  At an argument with a
 * variable the rule waits, so the rule never unfolds in an open term, and a
 * comparison that meets it unfolded is not refuted
 * (regular_mentions_guarded). */
static bool regular_rule_match(Atom *pat, Atom *term, Atom **binds, size_t nvars) {
    if (!pat || !term) return false;
    if (regular_expr(pat, "PGuard", 2u))
        return regular_term_closed(term, 0u) &&
               regular_rule_match(pat->expr.elems[1], term, binds, nvars);
    if (regular_expr(pat, "PVar", 2u)) {
        Atom *k = pat->expr.elems[1];
        if (k->kind != ATOM_GROUNDED || k->ground.gkind != GV_INT ||
            k->ground.ival < 0 || (size_t)k->ground.ival >= nvars)
            return false;
        size_t i = (size_t)k->ground.ival;
        if (!binds[i]) {
            binds[i] = term;
            return true;
        }
        return atom_eq(binds[i], term);
    }
    if (pat->kind == ATOM_EXPR && term->kind == ATOM_EXPR &&
        pat->expr.len == term->expr.len) {
        for (CettaExprIndex i = 0u; i < pat->expr.len; i++)
            if (!regular_rule_match(pat->expr.elems[i], term->expr.elems[i], binds, nvars))
                return false;
        return true;
    }
    return atom_eq(pat, term);
}

static Atom *regular_rule_instantiate(
    Arena *arena, Atom *rhs, Atom **binds, size_t nvars, uint64_t depth,
    bool *ok, CettaPrimeRegularKernelBudget *budget) {
    if (!rhs || !*ok) return NULL;
    if (regular_expr(rhs, "PVar", 2u)) {
        Atom *k = rhs->expr.elems[1];
        if (k->kind != ATOM_GROUNDED || k->ground.gkind != GV_INT ||
            k->ground.ival < 0 || (size_t)k->ground.ival >= nvars || !binds[k->ground.ival]) {
            *ok = false;
            return NULL;
        }
        Atom *value = binds[k->ground.ival];
        return depth ? regular_shift(arena, value, (int64_t)depth, 0u, ok, budget) : value;
    }
    if (rhs->kind != ATOM_EXPR) return rhs;
    Atom **items = arena_alloc(arena, sizeof(Atom *) * (size_t)rhs->expr.len);
    for (CettaExprIndex i = 0u; i < rhs->expr.len; i++) {
        bool under = false;
        if (regular_expr(rhs, "Lam", 2u) && i == 1u) under = true;
        if ((regular_expr(rhs, "Lam", 3u) || regular_expr(rhs, "Pi", 3u) ||
             regular_expr(rhs, "Sigma", 3u)) && i == 2u) under = true;
        items[i] = regular_rule_instantiate(arena, rhs->expr.elems[i], binds, nvars,
                                            under ? depth + 1u : depth, ok, budget);
        if (!*ok) return NULL;
    }
    return atom_expr(arena, items, rhs->expr.len);
}

/* The first rule of `rules` for `name` at arity `argc` whose patterns match
 * `args`, instantiated; NULL when none applies.  `observed` chooses the rules
 * that unfold only under an observation, and only those; otherwise they are
 * passed over. */
static Atom *regular_rule_step_in(Arena *arena, Atom *rules, Atom *name,
                                  Atom **args, size_t argc, bool observed, bool *ok,
                                  CettaPrimeRegularKernelBudget *budget) {
    for (Atom *r = rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (!regular_expr(rule, "PrimeRule", 5u)) continue;
        if (!atom_eq(rule->expr.elems[1], name)) continue;
        size_t arity = 0u;
        bool waits = false;
        if (!regular_rule_arity(rule->expr.elems[2], &arity, &waits) ||
            arity != argc || waits != observed)
            continue;
        Atom *pats = rule->expr.elems[3];
        if (pats->kind != ATOM_EXPR || pats->expr.len != argc) continue;
        /* One slot per pattern variable the rule names, however many. */
        size_t nvars = regular_rule_slot_count(pats);
        Atom **binds = arena_alloc(arena, sizeof(Atom *) * (nvars ? nvars : 1u));
        if (!binds) {
            *ok = false;
            return NULL;
        }
        memset(binds, 0, sizeof(Atom *) * (nvars ? nvars : 1u));
        bool matched = true;
        for (size_t i = 0u; i < argc && matched; i++)
            matched = regular_rule_match(pats->expr.elems[i], args[i], binds, nvars);
        if (!matched) continue;
        bool inst_ok = true;
        Atom *result = regular_rule_instantiate(arena, rule->expr.elems[4], binds, nvars, 0u,
                                                &inst_ok, budget);
        if (!inst_ok || !result) {
            *ok = false;
            return NULL;
        }
        g_regular_rule_firings++;
        return result;
    }
    return NULL;
}

/* One computation step at the head of a normalized application spine, by
 * the first admitted or language-owned rule whose patterns match; NULL when
 * no rule applies. */
static Atom *regular_rule_step(Arena *arena, Atom *spine, bool observed, bool *ok,
                               CettaPrimeRegularKernelBudget *budget) {
    if (!regular_expr(spine, "App", 3u)) return NULL;
    size_t argc = 0u;
    Atom *cursor = spine;
    while (regular_expr(cursor, "App", 3u)) {
        argc++;
        cursor = cursor->expr.elems[1];
    }
    Atom *name = NULL;
    if (!regular_decl_const_shape(cursor, &name, NULL)) return NULL;
    Atom **args = arena_alloc(arena, sizeof(Atom *) * argc);
    if (!args) {
        *ok = false;
        return NULL;
    }
    cursor = spine;
    for (size_t i = argc; i > 0u; i--) {
        args[i - 1u] = cursor->expr.elems[2];
        cursor = cursor->expr.elems[1];
    }
    Atom *result = regular_rule_step_in(
        arena, g_regular_rules, name, args, argc, observed, ok, budget);
    if (result || !*ok || observed) return result;
    return regular_rule_step_in(
        arena, regular_language_rules(), name, args, argc, false, ok, budget);
}

static PrimeRegularKernelNormal regular_step_observing(
    Arena *arena, Atom *spine, CettaPrimeRegularKernelBudget *budget);

static PrimeRegularKernelNormal regular_normalize(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget) {
    if (!regular_spend(budget))
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL, "normalization-budget");
    if (!term || !regular_intrinsic_term_shape(term))
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL,
            "outside-regular-kernel-term");
    if (g_regular_rules && regular_decl_const_shape(term, NULL, NULL)) {
        Atom *name = NULL;
        regular_decl_const_shape(term, &name, NULL);
        for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
            Atom *rule = r->expr.elems[1];
            if (!regular_expr(rule, "PrimeRule", 5u) || !atom_eq(rule->expr.elems[1], name)) continue;
            Atom *arity = rule->expr.elems[2];
            if (arity->kind == ATOM_GROUNDED && arity->ground.gkind == GV_INT && arity->ground.ival == 0)
                return regular_normalize(arena, rule->expr.elems[4], budget);
        }
    }
    if (regular_symbol(term, "U0") || regular_symbol(term, "U1") ||
        regular_expr(term, "Sort", 2u) || regular_expr(term, "idx", 2u) ||
        regular_decl_const_shape(term, NULL, NULL)) {
        if (regular_expr(term, "Sort", 2u)) {
            const CettaPrimeLevelV1 *level = NULL;
            const char *reason = NULL;
            CettaPrimeRegularKernelStatus status = regular_decode_sort(
                arena, term, budget, &level, &reason);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return regular_normal_result(status, NULL, reason);
        }
        if (regular_decl_const_shape(term, NULL, NULL)) {
            for (CettaExprIndex index = 2u;
                 index < term->expr.len; index++) {
                const CettaPrimeLevelV1 *level = NULL;
                const char *reason = NULL;
                CettaPrimeRegularKernelStatus status = regular_decode_level(
                    arena, term->expr.elems[index], budget, &level, &reason);
                if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                    return regular_normal_result(status, NULL, reason);
            }
        }
        return regular_normal_result(CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, term, NULL);
    }
    if (regular_expr(term, "Lam", 2u)) {
        PrimeRegularKernelNormal body = regular_normalize(
            arena, term->expr.elems[1], budget);
        if (body.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return body;
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            atom_expr2(arena, term->expr.elems[0], body.term), NULL);
    }
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u) ||
        regular_expr(term, "Lam", 3u)) {
        PrimeRegularKernelNormal domain = regular_normalize(
            arena, term->expr.elems[1], budget);
        if (domain.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return domain;
        PrimeRegularKernelNormal body = regular_normalize(
            arena, term->expr.elems[2], budget);
        if (body.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return body;
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            atom_expr3(arena, term->expr.elems[0], domain.term, body.term),
            NULL);
    }
    if (regular_expr(term, "Id", 4u)) {
        PrimeRegularKernelNormal carrier = regular_normalize(
            arena, term->expr.elems[1], budget);
        if (carrier.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return carrier;
        PrimeRegularKernelNormal left = regular_normalize(
            arena, term->expr.elems[2], budget);
        if (left.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return left;
        PrimeRegularKernelNormal right = regular_normalize(
            arena, term->expr.elems[3], budget);
        if (right.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return right;
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            regular_expr4(
                arena, atom_symbol(arena, "Id"), carrier.term,
                left.term, right.term),
            NULL);
    }
    if (regular_expr(term, "Fst", 2u) || regular_expr(term, "Snd", 2u) ||
        regular_expr(term, "Refl", 2u)) {
        PrimeRegularKernelNormal nested = regular_normalize(
            arena, term->expr.elems[1], budget);
        if (nested.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return nested;
        if (regular_expr(term, "Fst", 2u) &&
            regular_expr(nested.term, "Pair", 3u)) {
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                nested.term->expr.elems[1], NULL);
        }
        if (regular_expr(term, "Snd", 2u) &&
            regular_expr(nested.term, "Pair", 3u)) {
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                nested.term->expr.elems[2], NULL);
        }
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            atom_expr2(arena, term->expr.elems[0], nested.term), NULL);
    }
    if (regular_expr(term, "App", 3u) || regular_expr(term, "Pair", 3u)) {
        PrimeRegularKernelNormal first = regular_normalize(
            arena, term->expr.elems[1], budget);
        if (first.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return first;
        PrimeRegularKernelNormal second = regular_normalize(
            arena, term->expr.elems[2], budget);
        if (second.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return second;
        if (regular_expr(term, "App", 3u) &&
            (regular_expr(first.term, "Lam", 2u) ||
             regular_expr(first.term, "Lam", 3u))) {
            bool ok = true;
            Atom *lambda_body = first.term->expr.elems[
                first.term->expr.len == 2u ? 1u : 2u];
            Atom *substituted = regular_substitute_zero(
                arena, lambda_body, second.term, &ok, budget);
            if (!ok || !substituted)
                return regular_normal_result(
                    CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
                    "beta-substitution-failed");
            return regular_normalize(arena, substituted, budget);
        }
        Atom *normal = atom_expr3(arena, term->expr.elems[0], first.term, second.term);
        if (regular_expr(term, "App", 3u)) {
            PrimeRegularKernelNormal step = regular_step_observing(arena, normal, budget);
            if (step.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return step;
            if (step.term) return regular_normalize(arena, step.term, budget);
        }
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, normal, NULL);
    }
    return regular_normal_result(
        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
        "regular-normalizer-missing-constructor");
}

/* ------------------------------------------------------------------------ */
/* Weak-head normal forms.                                                    */
/*                                                                            */
/* Weak-head reduction contracts a beta redex, a projection of a pair, or a   */
/* computation rule at the head of a spine applied to exactly the rule's      */
/* arity; the arguments the rule inspects are first brought to weak-head      */
/* normal form in place, and so are the parts of them that a nested pattern   */
/* inspects.  Otherwise it reduces in the function position of an             */
/* application or under a projection, and stops.  It never reduces under a    */
/* binder or in an argument the rules do not inspect.  This is the reduction  */
/* of the normalization model, and it is deterministic.  Every typed term     */
/* reaches its weak-head normal form in the packages whose strong             */
/* normalization Lean states (objectRules_sn, objectRulesInstances_sn and     */
/* dataRules_sn, PrimeCandidates/DeclarationBased/CertifiedTransformProgram/  */
/* ExecutableModel); elsewhere that is not a theorem, and the budget bounds   */
/* the reduction.  Conversion needs nothing more than this reduction.         */
/* ------------------------------------------------------------------------ */

static PrimeRegularKernelNormal regular_whnf(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget);

/* The weak-head normal form of an argument that a rule inspects.  It is
 * observed: past its weak-head normal form, a call whose rule waits for an
 * observation unfolds, and again while the head is such a call.  Nowhere
 * else does such a rule fire. */
static PrimeRegularKernelNormal regular_whnf_observed(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget) {
    PrimeRegularKernelNormal current = regular_whnf(arena, term, budget);
    while (g_regular_rules_observed &&
           current.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        bool ok = true;
        Atom *stepped = regular_rule_step(arena, current.term, true, &ok, budget);
        if (!ok)
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
                "rule-instantiation-failed");
        if (!stepped) return current;
        current = regular_whnf(arena, stepped, budget);
    }
    return current;
}

/* Whether some rule of `rules` for `name` at arity `argc` exists and, when
 * `position` is below `argc`, whether one inspects that argument, that is,
 * has a pattern there that is not a variable. */
static bool regular_rules_at(Atom *rules, Atom *name, size_t argc,
                             size_t position) {
    for (Atom *r = rules; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
        Atom *rule = r->expr.elems[1];
        if (!regular_expr(rule, "PrimeRule", 5u) ||
            !atom_eq(rule->expr.elems[1], name))
            continue;
        size_t arity = 0u;
        if (!regular_rule_arity(rule->expr.elems[2], &arity, NULL) || arity != argc)
            continue;
        if (position >= argc) return true;
        Atom *patterns = rule->expr.elems[3];
        if (patterns->kind != ATOM_EXPR || patterns->expr.len != argc)
            continue;
        if (!regular_expr(patterns->expr.elems[position], "PVar", 2u))
            return true;
    }
    return false;
}

/* `term` with every position that `pattern` inspects below its root brought
 * to weak-head normal form: a rule whose patterns nest constructors looks at
 * the arguments of an argument, and those must show their constructors
 * too.  The root is brought to weak-head normal form by the caller. */
static PrimeRegularKernelNormal regular_normalize(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget);

static PrimeRegularKernelNormal regular_whnf_along(
    Arena *arena, Atom *pattern, Atom *term,
    CettaPrimeRegularKernelBudget *budget) {
    /* A guarded argument that is closed is computed to its value, which the
     * pattern below the guard then reads. */
    if (regular_expr(pattern, "PGuard", 2u)) {
        if (!regular_term_closed(term, 0u))
            return regular_normal_result(CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, term, NULL);
        return regular_normalize(arena, term, budget);
    }
    if (!regular_expr(pattern, "App", 3u) || !regular_expr(term, "App", 3u))
        return regular_normal_result(CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, term, NULL);
    PrimeRegularKernelNormal function = regular_whnf_along(
        arena, pattern->expr.elems[1], term->expr.elems[1], budget);
    if (function.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return function;
    Atom *argument = term->expr.elems[2];
    Atom *inner = pattern->expr.elems[2];
    if (!regular_expr(inner, "PVar", 2u)) {
        PrimeRegularKernelNormal head = regular_whnf_observed(arena, argument, budget);
        if (head.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return head;
        PrimeRegularKernelNormal along = regular_whnf_along(arena, inner, head.term, budget);
        if (along.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return along;
        argument = along.term;
    }
    if (function.term == term->expr.elems[1] && argument == term->expr.elems[2])
        return regular_normal_result(CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, term, NULL);
    return regular_normal_result(
        CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
        atom_expr3(arena, term->expr.elems[0], function.term, argument), NULL);
}

/* The weak-head normal form of the spine `head args`, whose head is already
 * in weak-head normal form and is not a lambda.  When the head is a constant
 * with rules at exactly this arity, the inspected arguments are reduced and
 * the first matching rule fires: `*stepped` receives its instance.  Otherwise
 * the spine, with its inspected arguments reduced, is the normal form. */
static PrimeRegularKernelNormal regular_whnf_spine(
    Arena *arena, Atom *spine, Atom **stepped,
    CettaPrimeRegularKernelBudget *budget) {
    *stepped = NULL;
    size_t argc = 0u;
    Atom *cursor = spine;
    while (regular_expr(cursor, "App", 3u)) {
        argc++;
        cursor = cursor->expr.elems[1];
    }
    Atom *name = NULL;
    if (!regular_decl_const_shape(cursor, &name, NULL))
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, spine, NULL);
    Atom *tables[2] = {g_regular_rules, regular_language_rules()};
    if (!regular_rules_at(tables[0], name, argc, argc) &&
        !regular_rules_at(tables[1], name, argc, argc))
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, spine, NULL);
    /* The arguments are held by the spine's own length. */
    Atom **args = arena_alloc(arena, sizeof(Atom *) * argc);
    if (!args)
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "spine-argument-storage");
    Atom *head = cursor;
    cursor = spine;
    for (size_t i = argc; i > 0u; i--) {
        args[i - 1u] = cursor->expr.elems[2];
        cursor = cursor->expr.elems[1];
    }
    bool reduced = false;
    for (size_t i = 0u; i < argc; i++) {
        if (!regular_rules_at(tables[0], name, argc, i) &&
            !regular_rules_at(tables[1], name, argc, i))
            continue;
        PrimeRegularKernelNormal inspected = regular_whnf_observed(arena, args[i], budget);
        if (inspected.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return inspected;
        if (inspected.term != args[i]) {
            args[i] = inspected.term;
            reduced = true;
        }
        /* A pattern nested below the argument's constructor looks further:
         * the positions it inspects are reduced in place as well. */
        for (size_t t = 0u; t < 2u; t++) {
            for (Atom *r = tables[t]; regular_expr(r, "LCons", 3u); r = r->expr.elems[2]) {
                Atom *rule = r->expr.elems[1];
                if (!regular_expr(rule, "PrimeRule", 5u) ||
                    !atom_eq(rule->expr.elems[1], name))
                    continue;
                Atom *patterns = rule->expr.elems[3];
                if (patterns->kind != ATOM_EXPR || (size_t)patterns->expr.len != argc)
                    continue;
                PrimeRegularKernelNormal along = regular_whnf_along(
                    arena, patterns->expr.elems[i], args[i], budget);
                if (along.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                    return along;
                if (along.term != args[i]) {
                    args[i] = along.term;
                    reduced = true;
                }
            }
        }
    }
    bool ok = true;
    Atom *result = NULL;
    for (size_t t = 0u; t < 2u && !result && ok; t++)
        result = regular_rule_step_in(arena, tables[t], name, args, argc, false, &ok, budget);
    if (!ok)
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "rule-instantiation-failed");
    if (result) {
        *stepped = result;
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, NULL, NULL);
    }
    if (!reduced)
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, spine, NULL);
    Atom *rebuilt = head;
    for (size_t i = 0u; i < argc; i++)
        rebuilt = atom_expr3(arena, atom_symbol(arena, "App"), rebuilt, args[i]);
    return regular_normal_result(
        CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, rebuilt, NULL);
}

static PrimeRegularKernelNormal regular_whnf(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget) {
    Atom *current = term;
    for (;;) {
        if (!regular_spend(budget))
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL,
                "normalization-budget");
        if (!current || !regular_intrinsic_term_shape(current))
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL,
                "outside-regular-kernel-term");
        if (regular_decl_const_shape(current, NULL, NULL)) {
            Atom *name = NULL;
            regular_decl_const_shape(current, &name, NULL);
            Atom *unfolded = NULL;
            for (Atom *r = g_regular_rules; regular_expr(r, "LCons", 3u);
                 r = r->expr.elems[2]) {
                Atom *rule = r->expr.elems[1];
                if (!regular_expr(rule, "PrimeRule", 5u) ||
                    !atom_eq(rule->expr.elems[1], name))
                    continue;
                Atom *arity = rule->expr.elems[2];
                if (arity->kind == ATOM_GROUNDED &&
                    arity->ground.gkind == GV_INT && arity->ground.ival == 0) {
                    unfolded = rule->expr.elems[4];
                    break;
                }
            }
            if (!unfolded)
                return regular_normal_result(
                    CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, current, NULL);
            current = unfolded;
            continue;
        }
        if (regular_expr(current, "Fst", 2u) || regular_expr(current, "Snd", 2u)) {
            PrimeRegularKernelNormal pair = regular_whnf(
                arena, current->expr.elems[1], budget);
            if (pair.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return pair;
            if (regular_expr(pair.term, "Pair", 3u)) {
                current = pair.term->expr.elems[
                    regular_expr(current, "Fst", 2u) ? 1u : 2u];
                continue;
            }
            return regular_normal_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                pair.term == current->expr.elems[1]
                    ? current
                    : atom_expr2(arena, current->expr.elems[0], pair.term),
                NULL);
        }
        if (regular_expr(current, "App", 3u)) {
            PrimeRegularKernelNormal function = regular_whnf(
                arena, current->expr.elems[1], budget);
            if (function.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return function;
            Atom *argument = current->expr.elems[2];
            if (regular_expr(function.term, "Lam", 2u) ||
                regular_expr(function.term, "Lam", 3u)) {
                bool ok = true;
                Atom *body = function.term->expr.elems[
                    function.term->expr.len == 2u ? 1u : 2u];
                Atom *reduct = regular_substitute_zero(
                    arena, body, argument, &ok, budget);
                if (!ok || !reduct)
                    return regular_normal_result(
                        budget && budget->limited && budget->remaining == 0u
                            ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
                            : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                        NULL, "beta-substitution-failed");
                current = reduct;
                continue;
            }
            Atom *spine = function.term == current->expr.elems[1]
                ? current
                : atom_expr3(arena, current->expr.elems[0], function.term, argument);
            Atom *stepped = NULL;
            PrimeRegularKernelNormal stuck = regular_whnf_spine(
                arena, spine, &stepped, budget);
            if (stuck.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return stuck;
            if (!stepped) return stuck;
            current = stepped;
            continue;
        }
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, current, NULL);
    }
}

Atom *cetta_prime_regular_kernel_rule_weak_head_normal_form_v1(
    Arena *arena, Atom *term, CettaPrimeRegularKernelBudget *budget,
    uint64_t *firings_out) {
    if (firings_out) *firings_out = 0u;
    if (!arena || !term || !budget) return NULL;
    uint64_t before = g_regular_rule_firings;
    PrimeRegularKernelNormal normal = regular_whnf(arena, term, budget);
    if (firings_out) *firings_out = g_regular_rule_firings - before;
    return normal.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED ? normal.term : NULL;
}

/* Whether an argument of `spine` is a call whose rule waits for an
 * observation. */
static bool regular_spine_has_observed_argument(Atom *spine) {
    for (Atom *cursor = spine; regular_expr(cursor, "App", 3u);
         cursor = cursor->expr.elems[1]) {
        Atom *head = cursor->expr.elems[2];
        while (regular_expr(head, "App", 3u)) head = head->expr.elems[1];
        Atom *name = NULL;
        if (regular_decl_const_shape(head, &name, NULL) && regular_name_observed(name))
            return true;
    }
    return false;
}

/* One computation step at the head of `spine`, its term NULL when no rule
 * applies.  When no rule applies as the arguments stand and one of them is a
 * call waiting for an observation, the arguments the rules inspect are
 * observed (regular_whnf_spine) and the step is tried there. */
static PrimeRegularKernelNormal regular_step_observing(
    Arena *arena, Atom *spine, CettaPrimeRegularKernelBudget *budget) {
    bool ok = true;
    Atom *stepped = regular_rule_step(arena, spine, false, &ok, budget);
    if (!ok)
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "rule-instantiation-failed");
    if (stepped || !regular_spine_has_observed_argument(spine))
        return regular_normal_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, stepped, NULL);
    Atom *observed = NULL;
    PrimeRegularKernelNormal stuck = regular_whnf_spine(arena, spine, &observed, budget);
    if (stuck.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return stuck;
    return regular_normal_result(CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, observed, NULL);
}

static Atom *regular_rule_step_observing(Arena *arena, Atom *spine, bool *ok,
                                         CettaPrimeRegularKernelBudget *budget) {
    PrimeRegularKernelNormal step = regular_step_observing(arena, spine, budget);
    if (step.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        *ok = false;
        return NULL;
    }
    return step.term;
}

static CettaPrimeRegularKernelStatus regular_equal_normal_terms(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation);

/* Equality of two universe levels during the search for the least instance.
 * Two parameters nothing has bounded are identified.  Any other equation
 * with a parameter being solved is two bounds, each met by a least raise;
 * what holds a parameter so far is a lower bound on it, never its value, so
 * an equation is not refuted from it.  Level equations the raises do not
 * settle stay outside the fragment instead of becoming a false mismatch. */
static CettaPrimeRegularKernelStatus
regular_equal_sort_levels_instantiating(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    Atom *left_level = regular_sort_level_syntax(arena, left);
    Atom *right_level = regular_sort_level_syntax(arena, right);
    if (!left_level || !right_level || !instantiation) {
        if (reason_out) *reason_out = "invalid-level-equality-instantiation";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }

    bool complete = true;
    Atom *instantiated_left = regular_level_apply_instantiation(
        arena, left_level, instantiation, budget, &complete);
    Atom *instantiated_right = complete
        ? regular_level_apply_instantiation(
              arena, right_level, instantiation, budget, &complete)
        : NULL;
    if (!complete || !instantiated_left || !instantiated_right) {
        if (reason_out) *reason_out = "level-instantiation-budget";
        return budget && budget->limited && budget->remaining == 0u
            ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
            : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    if (atom_eq(instantiated_left, instantiated_right)) {
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }

    uint64_t left_parameter = 0u;
    uint64_t right_parameter = 0u;
    size_t left_parameter_index = 0u;
    size_t right_parameter_index = 0u;
    bool left_is_fresh_parameter =
        regular_level_parameter_syntax(
            instantiated_left, &left_parameter) &&
        regular_level_instantiation_find(
            instantiation, left_parameter, &left_parameter_index) &&
        !instantiation->assignments[left_parameter_index];
    bool right_is_fresh_parameter =
        regular_level_parameter_syntax(
            instantiated_right, &right_parameter) &&
        regular_level_instantiation_find(
            instantiation, right_parameter, &right_parameter_index) &&
        !instantiation->assignments[right_parameter_index];
    if (left_is_fresh_parameter && right_is_fresh_parameter) {
        size_t assigned_index = left_parameter_index > right_parameter_index
            ? left_parameter_index : right_parameter_index;
        Atom *representative = left_parameter_index > right_parameter_index
            ? instantiated_right : instantiated_left;
        instantiation->assignments[assigned_index] = representative;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PRIME_DECLARATION_LEVEL_CONSTRAINT);
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    bool left_solved = regular_level_mentions_instantiation_parameter(
        left_level, instantiation);
    bool right_solved = regular_level_mentions_instantiation_parameter(
        right_level, instantiation);
    if (left_solved || right_solved) {
        /* An equation is two bounds.  A side with parameters being solved is
         * raised to the least value of the other side, by the least
         * assignment that reaches it; the two least values are then
         * compared.  With such parameters on one side only, a difference
         * that remains is one at every instance
         * (`Below.no_solution_of_eq_left`).  With them on both sides it may
         * close after another raise, and where the rounds here do not close
         * it there is no verdict. */
        for (unsigned round = 0u;; round++) {
            Atom *left_value = NULL;
            Atom *right_value = NULL;
            CettaPrimeRegularKernelStatus status = regular_level_least_value(
                arena, left_level, instantiation, budget, &left_value,
                reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            status = regular_level_least_value(
                arena, right_level, instantiation, budget, &right_value,
                reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            bool below = false;
            bool above = false;
            status = regular_level_syntax_le(
                arena, left_value, right_value, budget, &below, reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            status = regular_level_syntax_le(
                arena, right_value, left_value, budget, &above, reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            if (below && above) {
                *equal_out = true;
                return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
            }
            if (round == 4u) break;
            size_t raises = instantiation->raises;
            PrimeRegularLevelRaise found = PRIME_REGULAR_LEVEL_RAISED;
            if (!below && right_solved)
                status = regular_level_raise_instantiation_parameters(
                    arena, right_level, left_value, instantiation, budget,
                    &found, reason_out);
            else if (!above && left_solved)
                status = regular_level_raise_instantiation_parameters(
                    arena, left_level, right_value, instantiation, budget,
                    &found, reason_out);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
            if (found == PRIME_REGULAR_LEVEL_RAISE_UNREACHABLE) {
                /* One side lies above every written level, and the other
                 * reaches it only through a parameter: at no instance are
                 * the two equal. */
                *equal_out = false;
                return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
            }
            if (found == PRIME_REGULAR_LEVEL_RAISE_OUTSIDE) {
                if (reason_out)
                    *reason_out =
                        "level-equality-instantiation-outside-fragment";
                return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
            }
            if (instantiation->raises == raises) break;
        }
        if (left_solved && right_solved) {
            if (reason_out)
                *reason_out = "level-equality-instantiation-outside-fragment";
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
        }
        *equal_out = false;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }

    const CettaPrimeLevelV1 *left_normal = NULL;
    const CettaPrimeLevelV1 *right_normal = NULL;
    CettaPrimeRegularKernelStatus status = regular_decode_level(
        arena, instantiated_left, budget, &left_normal, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    status = regular_decode_level(
        arena, instantiated_right, budget, &right_normal, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    return regular_level_status(
        cetta_prime_level_equal_v1(left_normal, right_normal, equal_out),
        reason_out);
}

static CettaPrimeRegularKernelStatus regular_equal_decl_constants(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    Atom *left_name = NULL;
    Atom *right_name = NULL;
    size_t left_levels = 0u;
    size_t right_levels = 0u;
    if (!regular_decl_const_shape(left, &left_name, &left_levels) ||
        !regular_decl_const_shape(right, &right_name, &right_levels)) {
        if (reason_out) *reason_out = "invalid-declaration-constant";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    if (!atom_eq(left_name, right_name) || left_levels != right_levels) {
        *equal_out = false;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    for (size_t index = 0u; index < left_levels; index++) {
        Atom *left_sort = atom_expr2(
            arena, atom_symbol(arena, "Sort"),
            left->expr.elems[index + 2u]);
        Atom *right_sort = atom_expr2(
            arena, atom_symbol(arena, "Sort"),
            right->expr.elems[index + 2u]);
        bool level_equal = false;
        CettaPrimeRegularKernelStatus status;
        if (instantiation) {
            status = regular_equal_sort_levels_instantiating(
                arena, left_sort, right_sort, budget, &level_equal,
                reason_out, instantiation);
        } else {
            const CettaPrimeLevelV1 *left_level = NULL;
            const CettaPrimeLevelV1 *right_level = NULL;
            status = regular_decode_level(
                arena, left->expr.elems[index + 2u], budget,
                &left_level, reason_out);
            if (status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                status = regular_decode_level(
                    arena, right->expr.elems[index + 2u], budget,
                    &right_level, reason_out);
            if (status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                status = regular_level_status(
                    cetta_prime_level_equal_v1(
                        left_level, right_level, &level_equal),
                    reason_out);
        }
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return status;
        if (!level_equal) {
            *equal_out = false;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
    }
    *equal_out = true;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

static CettaPrimeRegularKernelStatus regular_equal_normal_terms(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    if (!equal_out) {
        if (reason_out) *reason_out = "invalid-conversion-comparison-output";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "conversion-comparison-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    bool left_sort = regular_symbol(left, "U1") ||
        regular_expr(left, "Sort", 2u);
    bool right_sort = regular_symbol(right, "U1") ||
        regular_expr(right, "Sort", 2u);
    if (left_sort || right_sort) {
        if (!left_sort || !right_sort) {
            *equal_out = false;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        if (instantiation)
            return regular_equal_sort_levels_instantiating(
                arena, left, right, budget, equal_out, reason_out,
                instantiation);
        const CettaPrimeLevelV1 *left_level = NULL;
        const CettaPrimeLevelV1 *right_level = NULL;
        CettaPrimeRegularKernelStatus status = regular_decode_sort(
            arena, left, budget, &left_level, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        status = regular_decode_sort(
            arena, right, budget, &right_level, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        return regular_level_status(
            cetta_prime_level_equal_v1(left_level, right_level, equal_out),
            reason_out);
    }
    bool left_decl = regular_decl_const_shape(left, NULL, NULL);
    bool right_decl = regular_decl_const_shape(right, NULL, NULL);
    if (left_decl || right_decl) {
        if (!left_decl || !right_decl) {
            *equal_out = false;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        return regular_equal_decl_constants(
            arena, left, right, budget, equal_out, reason_out,
            instantiation);
    }
    if (!left || !right || left->kind != ATOM_EXPR ||
        right->kind != ATOM_EXPR || left->expr.len != right->expr.len) {
        *equal_out = atom_eq(left, right);
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    for (CettaExprIndex index = 0u; index < left->expr.len; index++) {
        bool children_equal = false;
        CettaPrimeRegularKernelStatus status = regular_equal_normal_terms(
            arena, left->expr.elems[index], right->expr.elems[index],
            budget, &children_equal, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        if (!children_equal) {
            *equal_out = false;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
    }
    *equal_out = true;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

static Atom *regular_context_extend(Arena *arena, Atom *context, Atom *domain) {
    return atom_expr3(
        arena, atom_symbol(arena, "PrimeCtxCons"), domain, context);
}

static Atom *regular_context_lookup(
    Arena *arena, Atom *context, uint64_t index,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!complete || !*complete) return NULL;
    Atom *cursor = context;
    uint64_t current = 0u;
    while (cursor) {
        if (!regular_spend(budget)) {
            *complete = false;
            return NULL;
        }
        if (regular_expr(cursor, "PrimeCtxDecl", 4u)) {
            cursor = cursor->expr.elems[3];
            continue;
        }
        if (!regular_expr(cursor, "PrimeCtxCons", 3u)) return NULL;
        if (current == index) {
            if (index >= (uint64_t)INT64_MAX) return NULL;
            bool ok = true;
            Atom *shifted = regular_shift(
                arena, cursor->expr.elems[1], (int64_t)(index + 1u),
                0u, &ok, budget);
            if (!shifted && !ok && budget && budget->limited &&
                budget->remaining == 0u) {
                *complete = false;
            }
            return shifted;
        }
        if (current == UINT64_MAX) return NULL;
        current++;
        cursor = cursor->expr.elems[2];
    }
    return NULL;
}

static Atom *regular_context_lookup_declaration(
    Arena *arena, Atom *context, Atom *key,
    CettaPrimeRegularKernelBudget *budget, bool *complete) {
    if (!arena || !context || !key || !complete || !*complete) return NULL;
    Atom *wanted_name = NULL;
    size_t wanted_levels = 0u;
    if (!regular_decl_const_shape(
            key, &wanted_name, &wanted_levels))
        return NULL;
    Atom *cursor = context;
    uint64_t local_depth = 0u;
    while (cursor) {
        if (!regular_spend(budget)) {
            *complete = false;
            return NULL;
        }
        if (regular_expr(cursor, "PrimeCtxCons", 3u)) {
            if (local_depth == UINT64_MAX) return NULL;
            local_depth++;
            cursor = cursor->expr.elems[2];
            continue;
        }
        if (regular_expr(cursor, "PrimeCtxDecl", 4u)) {
            Atom *schema_key = cursor->expr.elems[1];
            Atom *schema_name = NULL;
            size_t schema_levels = 0u;
            if (!regular_decl_const_shape(
                    schema_key, &schema_name, &schema_levels))
                return NULL;
            if (atom_eq(schema_name, wanted_name)) {
                /* A universe-polymorphic constant written without levels,
                 * as a stored equation writes the language's eliminator, is
                 * its lowest instance: every level at 0. */
                if (wanted_levels == 0u && schema_levels > 0u &&
                    schema_levels < SIZE_MAX / sizeof(Atom *) - 2u) {
                    Atom **items = arena_alloc(
                        arena, sizeof(Atom *) * (schema_levels + 2u));
                    if (!items) return NULL;
                    items[0] = key->expr.elems[0];
                    items[1] = key->expr.elems[1];
                    for (size_t index = 0u; index < schema_levels; index++)
                        items[index + 2u] = atom_expr2(
                            arena, atom_symbol(arena, "LevelConst"),
                            atom_int(arena, 0));
                    Atom *lowest = atom_expr(
                        arena, items, (CettaExprLen)(schema_levels + 2u));
                    return regular_context_lookup_declaration(
                        arena, context, lowest, budget, complete);
                }
                if (schema_levels != wanted_levels ||
                    wanted_levels > SIZE_MAX / sizeof(uint64_t) ||
                    wanted_levels > SIZE_MAX / sizeof(Atom *))
                    return NULL;
                Atom *instantiated_type = cursor->expr.elems[2];
                if (wanted_levels != 0u) {
                    uint64_t *parameters = arena_alloc(
                        arena, wanted_levels * sizeof(*parameters));
                    Atom **assignments = arena_alloc(
                        arena, wanted_levels * sizeof(*assignments));
                    size_t replacement_count = 0u;
                    for (size_t index = 0u;
                         index < wanted_levels; index++) {
                        Atom *argument = key->expr.elems[index + 2u];
                        if (atom_eq(
                                schema_key->expr.elems[index + 2u],
                                argument))
                            continue;
                        parameters[replacement_count] = (uint64_t)index;
                        assignments[replacement_count] = argument;
                        replacement_count++;
                    }
                    PrimeRegularLevelInstantiation schema_instance = {
                        .parameters = parameters,
                        .assignments = assignments,
                        .count = replacement_count,
                    };
                    instantiated_type = replacement_count == 0u
                        ? instantiated_type :
                        /* Caller arguments are outside the schema's level
                         * binders, so substitute them simultaneously. */
                        regular_term_apply_level_assignments(
                            arena, instantiated_type, &schema_instance,
                            false, budget, complete);
                    if (!instantiated_type || !*complete) return NULL;
                }
                if (local_depth > (uint64_t)INT64_MAX) return NULL;
                bool ok = true;
                Atom *shifted = regular_shift(
                    arena, instantiated_type, (int64_t)local_depth,
                    0u, &ok, budget);
                if (!shifted && !ok && budget && budget->limited &&
                    budget->remaining == 0u) {
                    *complete = false;
                }
                return shifted;
            }
            cursor = cursor->expr.elems[3];
            continue;
        }
        return NULL;
    }
    return NULL;
}

static Atom *regular_context_declaration_type_in_block(
    Atom *context, Atom *key, CettaPrimeRegularKernelBudget *budget,
    bool *complete) {
    if (!context || !key || !complete || !*complete) return NULL;
    Atom *cursor = context;
    while (regular_expr(cursor, "PrimeCtxDecl", 4u)) {
        if (!regular_spend(budget)) {
            *complete = false;
            return NULL;
        }
        if (atom_eq(cursor->expr.elems[1], key))
            return cursor->expr.elems[2];
        cursor = cursor->expr.elems[3];
    }
    return NULL;
}

/* Fresh polymorphic occurrences may solve to the same closed universe
 * instance.  A declaration context is a finite map, so canonicalize those
 * coincident entries after level solving instead of replaying a redundant
 * binding.  Different types at one closed key are an impossible result of
 * instantiation and therefore fail construction. */
static Atom *regular_context_deduplicate_declarations(
    Arena *arena, Atom *context, CettaPrimeRegularKernelBudget *budget,
    bool *complete) {
    if (!arena || !context || !complete || !*complete ||
        !regular_spend(budget)) {
        if (complete) *complete = false;
        return NULL;
    }
    if (regular_symbol(context, "PrimeCtxNil")) return context;
    if (regular_expr(context, "PrimeCtxCons", 3u)) {
        Atom *tail = regular_context_deduplicate_declarations(
            arena, context->expr.elems[2], budget, complete);
        return tail && *complete
            ? atom_expr3(
                  arena, atom_symbol(arena, "PrimeCtxCons"),
                  context->expr.elems[1], tail)
            : NULL;
    }
    if (!regular_expr(context, "PrimeCtxDecl", 4u)) {
        *complete = false;
        return NULL;
    }
    Atom *tail = regular_context_deduplicate_declarations(
        arena, context->expr.elems[3], budget, complete);
    if (!tail || !*complete) return NULL;
    Atom *existing_type = regular_context_declaration_type_in_block(
        tail, context->expr.elems[1], budget, complete);
    if (!*complete) return NULL;
    if (existing_type) {
        if (!atom_eq(existing_type, context->expr.elems[2])) {
            *complete = false;
            return NULL;
        }
        return tail;
    }
    return regular_expr4(
        arena, atom_symbol(arena, "PrimeCtxDecl"),
        context->expr.elems[1], context->expr.elems[2], tail);
}

static PrimeRegularKernelInfer regular_infer(
    Arena *arena, Atom *context, Atom *term,
    CettaPrimeRegularKernelBudget *budget,
    PrimeRegularLevelInstantiation *instantiation);

/* ------------------------------------------------------------------------ */
/* Conversion directed by types.                                              */
/*                                                                            */
/* Two terms are compared at a type.  At a dependent function type both are  */
/* applied to a fresh variable and the applications compared at the          */
/* codomain; at a dependent pair type their projections are compared.  So    */
/* eta for functions and pairs holds without contracting anything, and        */
/* equations that fire only at full arity see every argument.  Types are      */
/* compared by their formers; neutral terms by their heads and, argument by   */
/* argument, at the types the head's type assigns.  Terms and types are      */
/* brought to weak-head normal form only where the comparison inspects them,  */
/* never under a binder and never by eta, so on typed inputs the comparison   */
/* follows the derivation of each side's equality with itself.  It ends       */
/* where the package's reduction terminates (see the weak-head normal forms   */
/* above); elsewhere the budget ends it.                                      */
/* All inputs are terms the kernel has already typed.                         */
/* ------------------------------------------------------------------------ */

static bool regular_is_sort(Atom *term) {
    return regular_symbol(term, "U1") || regular_expr(term, "Sort", 2u);
}

/* The type formers the normalization model discriminates in weak-head normal
 * form (`Former` in TypedEquality/Normalization/Injectivity.lean): a universe
 * or ground head, a dependent function type, a dependent pair type and an
 * identity type. Anything else is REGULAR_FORMER_NONE. */
typedef enum {
    REGULAR_FORMER_NONE = 0,
    REGULAR_FORMER_HEAD,
    REGULAR_FORMER_PI,
    REGULAR_FORMER_SIGMA,
    REGULAR_FORMER_ID,
} RegularFormer;

static RegularFormer regular_former(Atom *whnf) {
    if (regular_is_sort(whnf) || regular_symbol(whnf, "U0"))
        return REGULAR_FORMER_HEAD;
    if (regular_expr(whnf, "Pi", 3u)) return REGULAR_FORMER_PI;
    if (regular_expr(whnf, "Sigma", 3u)) return REGULAR_FORMER_SIGMA;
    if (regular_expr(whnf, "Id", 4u)) return REGULAR_FORMER_ID;
    return REGULAR_FORMER_NONE;
}

/* Two types in weak-head normal form are distinct when one has a former and
 * the other does not have its outer shape (`TypeEq.shape_of_whnf`). */
static bool regular_formers_discriminate(Atom *left_whnf, Atom *right_whnf) {
    RegularFormer left = regular_former(left_whnf);
    RegularFormer right = regular_former(right_whnf);
    return (left != REGULAR_FORMER_NONE || right != REGULAR_FORMER_NONE) &&
           left != right;
}

/* Two universes are equal types only when they are the same head
 * (`TypeEq.head_injective`), and two tower universes are the same head
 * exactly when their levels have equal canonical forms
 * (`Tower.headSame_sort_iff`, from `normalize_eq_iff` in
 * UniverseLevel/Algebra.lean); a lambda whose written universe differs is
 * refuted by `ATyped.lamTyped_head_mismatch`.  Only closed levels are
 * compared here: a level with parameters may still be constrained by its
 * elaboration. */
static bool regular_universes_discriminate(
    Arena *arena, Atom *left_whnf, Atom *right_whnf,
    CettaPrimeRegularKernelBudget *budget) {
    if (!regular_expr(left_whnf, "Sort", 2u) ||
        !regular_expr(right_whnf, "Sort", 2u))
        return false;
    bool complete = true;
    if (!regular_closed_level_syntax_check(
            left_whnf->expr.elems[1], budget, &complete) ||
        !regular_closed_level_syntax_check(
            right_whnf->expr.elems[1], budget, &complete) ||
        !complete)
        return false;
    const CettaPrimeLevelV1 *left = NULL;
    const CettaPrimeLevelV1 *right = NULL;
    if (regular_decode_level(arena, left_whnf->expr.elems[1], budget, &left,
                             NULL) != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED ||
        regular_decode_level(arena, right_whnf->expr.elems[1], budget, &right,
                             NULL) != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return false;
    /* Levels that could not be compared are not known to differ. */
    bool equal = false;
    return cetta_prime_level_equal_v1(left, right, &equal) ==
               CETTA_PRIME_LEVEL_OK_V1 &&
           !equal;
}

static CettaPrimeRegularKernelStatus regular_conv_budget(
    CettaPrimeRegularKernelBudget *budget, const char **reason_out) {
    if (reason_out) *reason_out = "conversion-comparison-budget";
    return budget && budget->limited && budget->remaining == 0u
        ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
        : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
}

static CettaPrimeRegularKernelStatus regular_conv_at(
    Arena *arena, Atom *context, Atom *left, Atom *right, Atom *type,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation);

static CettaPrimeRegularKernelStatus regular_conv_whnf_types(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation);

static CettaPrimeRegularKernelStatus regular_conv_types(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation);

/* Neutral terms and constructor spines in weak-head normal form: equal heads,
 * then equal arguments at the types the head assigns.  On equality `type_out`, when requested, receives
 * the common type. */
static CettaPrimeRegularKernelStatus regular_conv_neutral(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out, Atom **type_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *equal_out = false;
    if (type_out) *type_out = NULL;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "conversion-comparison-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    uint64_t left_index = 0u;
    uint64_t right_index = 0u;
    bool left_is_index = regular_index(left, &left_index);
    bool right_is_index = regular_index(right, &right_index);
    if (left_is_index || right_is_index) {
        if (!left_is_index || !right_is_index || left_index != right_index)
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        if (type_out) {
            bool complete = true;
            *type_out = regular_context_lookup(
                arena, context, left_index, budget, &complete);
            if (!*type_out) {
                if (!complete) return regular_conv_budget(budget, reason_out);
                if (reason_out) *reason_out = "conversion-loose-index";
                return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
            }
        }
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    bool left_decl = regular_decl_const_shape(left, NULL, NULL);
    bool right_decl = regular_decl_const_shape(right, NULL, NULL);
    if (left_decl || right_decl) {
        if (!left_decl || !right_decl)
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        bool same = false;
        CettaPrimeRegularKernelStatus status = regular_equal_decl_constants(
            arena, left, right, budget, &same, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !same)
            return status;
        if (type_out) {
            bool complete = true;
            *type_out = regular_context_lookup_declaration(
                arena, context, left, budget, &complete);
            if (!*type_out) {
                if (!complete) return regular_conv_budget(budget, reason_out);
                if (reason_out) *reason_out = "conversion-undeclared-constant";
                return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
            }
        }
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (regular_expr(left, "App", 3u) && regular_expr(right, "App", 3u)) {
        bool heads_equal = false;
        Atom *function_type = NULL;
        CettaPrimeRegularKernelStatus status = regular_conv_neutral(
            arena, context, left->expr.elems[1], right->expr.elems[1],
            budget, &heads_equal, &function_type, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !heads_equal)
            return status;
        PrimeRegularKernelNormal function_normal = regular_whnf(
            arena, function_type, budget);
        if (function_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = function_normal.reason;
            return function_normal.status;
        }
        if (!regular_expr(function_normal.term, "Pi", 3u)) {
            if (reason_out) *reason_out = "conversion-application-head-type";
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
        }
        bool arguments_equal = false;
        status = regular_conv_at(
            arena, context, left->expr.elems[2], right->expr.elems[2],
            function_normal.term->expr.elems[1], budget, &arguments_equal,
            reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !arguments_equal)
            return status;
        if (type_out) {
            bool ok = true;
            *type_out = regular_substitute_zero(
                arena, function_normal.term->expr.elems[2],
                left->expr.elems[2], &ok, budget);
            if (!ok || !*type_out) return regular_conv_budget(budget, reason_out);
        }
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    bool first = regular_expr(left, "Fst", 2u) && regular_expr(right, "Fst", 2u);
    bool second = regular_expr(left, "Snd", 2u) && regular_expr(right, "Snd", 2u);
    if (first || second) {
        bool pairs_equal = false;
        Atom *pair_type = NULL;
        CettaPrimeRegularKernelStatus status = regular_conv_neutral(
            arena, context, left->expr.elems[1], right->expr.elems[1],
            budget, &pairs_equal, &pair_type, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !pairs_equal)
            return status;
        if (type_out) {
            PrimeRegularKernelNormal pair_normal = regular_whnf(
                arena, pair_type, budget);
            if (pair_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                if (reason_out) *reason_out = pair_normal.reason;
                return pair_normal.status;
            }
            if (!regular_expr(pair_normal.term, "Sigma", 3u)) {
                if (reason_out) *reason_out = "conversion-projection-head-type";
                return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
            }
            if (first) {
                *type_out = pair_normal.term->expr.elems[1];
            } else {
                bool ok = true;
                *type_out = regular_substitute_zero(
                    arena, pair_normal.term->expr.elems[2],
                    atom_expr2(arena, atom_symbol(arena, "Fst"),
                               left->expr.elems[1]),
                    &ok, budget);
                if (!ok || !*type_out)
                    return regular_conv_budget(budget, reason_out);
            }
        }
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (atom_eq(left, right)) {
        if (type_out) {
            PrimeRegularKernelInfer inferred = regular_infer(
                arena, context, left, budget, instantiation);
            if (inferred.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                if (reason_out) *reason_out = inferred.reason;
                return inferred.status;
            }
            *type_out = inferred.type;
        }
        *equal_out = true;
    }
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

/* Two types in weak-head normal form, compared by their formers; their
 * components are compared after their own weak-head reduction. */
static CettaPrimeRegularKernelStatus regular_conv_whnf_types(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *equal_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "conversion-comparison-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (regular_is_sort(left) || regular_is_sort(right))
        return regular_equal_normal_terms(
            arena, left, right, budget, equal_out, reason_out, instantiation);
    bool binders = (regular_expr(left, "Pi", 3u) && regular_expr(right, "Pi", 3u)) ||
        (regular_expr(left, "Sigma", 3u) && regular_expr(right, "Sigma", 3u));
    if (binders) {
        bool domains_equal = false;
        CettaPrimeRegularKernelStatus status = regular_conv_types(
            arena, context, left->expr.elems[1], right->expr.elems[1],
            budget, &domains_equal, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !domains_equal)
            return status;
        return regular_conv_types(
            arena, regular_context_extend(arena, context, left->expr.elems[1]),
            left->expr.elems[2], right->expr.elems[2], budget, equal_out,
            reason_out, instantiation);
    }
    if (regular_expr(left, "Id", 4u) && regular_expr(right, "Id", 4u)) {
        bool part_equal = false;
        CettaPrimeRegularKernelStatus status = regular_conv_types(
            arena, context, left->expr.elems[1], right->expr.elems[1],
            budget, &part_equal, reason_out, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !part_equal)
            return status;
        for (CettaExprIndex endpoint = 2u; endpoint <= 3u; endpoint++) {
            status = regular_conv_at(
                arena, context, left->expr.elems[endpoint],
                right->expr.elems[endpoint], left->expr.elems[1], budget,
                &part_equal, reason_out, instantiation);
            if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !part_equal)
                return status;
        }
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (regular_expr(left, "Pi", 3u) || regular_expr(left, "Sigma", 3u) ||
        regular_expr(left, "Id", 4u) || regular_expr(right, "Pi", 3u) ||
        regular_expr(right, "Sigma", 3u) || regular_expr(right, "Id", 4u))
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    return regular_conv_neutral(
        arena, context, left, right, budget, equal_out, NULL, reason_out,
        instantiation);
}

/* Two types, compared after weak-head reduction. */
static CettaPrimeRegularKernelStatus regular_conv_types(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *equal_out = false;
    PrimeRegularKernelNormal left_normal = regular_whnf(arena, left, budget);
    if (left_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = left_normal.reason;
        return left_normal.status;
    }
    PrimeRegularKernelNormal right_normal = regular_whnf(arena, right, budget);
    if (right_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = right_normal.reason;
        return right_normal.status;
    }
    return regular_conv_whnf_types(
        arena, context, left_normal.term, right_normal.term, budget,
        equal_out, reason_out, instantiation);
}

/* Two terms compared at a type.  Equal means joined: both sides reach one
 * form by β, η and the admitted rules, and each rule step is an instance of
 * an admitted equation.  Lean reads every typed instance of a package's
 * equations as an equality of its judgment
 * (Presentation.TypedEquality.Annotated.equation_holds,
 * TypedEquality/Annotated/DefinedConstants.lean:198), and the admission
 * theorems give the package a set model in which they hold; so an
 * Established verdict by conversion holds there, at open terms too.  That the
 * comparison stops at open terms is bounded by its budget, not by a Lean
 * theorem: a comparison that runs the budget out answers Incomplete. */
static CettaPrimeRegularKernelStatus regular_conv_at(
    Arena *arena, Atom *context, Atom *left, Atom *right, Atom *type,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *equal_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "conversion-comparison-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    PrimeRegularKernelNormal type_normal = regular_whnf(arena, type, budget);
    if (type_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = type_normal.reason;
        return type_normal.status;
    }
    Atom *normal_type = type_normal.term;
    /* In a space that carves out proof irrelevance for this family, any two
     * of its inhabitants are one; elsewhere they are compared as below. */
    if (regular_type_irrelevant(normal_type)) {
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (regular_expr(normal_type, "Pi", 3u)) {
        bool ok = true;
        Atom *shifted_left = regular_shift(arena, left, 1, 0u, &ok, budget);
        Atom *shifted_right = ok
            ? regular_shift(arena, right, 1, 0u, &ok, budget) : NULL;
        if (!ok || !shifted_left || !shifted_right)
            return regular_conv_budget(budget, reason_out);
        Atom *variable = regular_make_index(arena, 0u);
        return regular_conv_at(
            arena,
            regular_context_extend(arena, context, normal_type->expr.elems[1]),
            atom_expr3(arena, atom_symbol(arena, "App"), shifted_left, variable),
            atom_expr3(arena, atom_symbol(arena, "App"), shifted_right, variable),
            normal_type->expr.elems[2], budget, equal_out, reason_out,
            instantiation);
    }
    if (regular_expr(normal_type, "Sigma", 3u)) {
        Atom *left_first = atom_expr2(arena, atom_symbol(arena, "Fst"), left);
        Atom *right_first = atom_expr2(arena, atom_symbol(arena, "Fst"), right);
        CettaPrimeRegularKernelStatus status = regular_conv_at(
            arena, context, left_first, right_first,
            normal_type->expr.elems[1], budget, equal_out, reason_out,
            instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !*equal_out)
            return status;
        bool ok = true;
        Atom *second_type = regular_substitute_zero(
            arena, normal_type->expr.elems[2], left_first, &ok, budget);
        if (!ok || !second_type) return regular_conv_budget(budget, reason_out);
        return regular_conv_at(
            arena, context, atom_expr2(arena, atom_symbol(arena, "Snd"), left),
            atom_expr2(arena, atom_symbol(arena, "Snd"), right), second_type,
            budget, equal_out, reason_out, instantiation);
    }
    if (regular_is_sort(normal_type))
        return regular_conv_types(
            arena, context, left, right, budget, equal_out, reason_out,
            instantiation);
    PrimeRegularKernelNormal left_normal = regular_whnf(arena, left, budget);
    if (left_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = left_normal.reason;
        return left_normal.status;
    }
    PrimeRegularKernelNormal right_normal = regular_whnf(arena, right, budget);
    if (right_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = right_normal.reason;
        return right_normal.status;
    }
    if (regular_expr(normal_type, "Id", 4u) &&
        regular_expr(left_normal.term, "Refl", 2u) &&
        regular_expr(right_normal.term, "Refl", 2u))
        return regular_conv_at(
            arena, context, left_normal.term->expr.elems[1],
            right_normal.term->expr.elems[1], normal_type->expr.elems[1],
            budget, equal_out, reason_out, instantiation);
    return regular_conv_neutral(
        arena, context, left_normal.term, right_normal.term, budget,
        equal_out, NULL, reason_out, instantiation);
}


static CettaPrimeRegularKernelStatus regular_type_sort(
    Arena *arena, Atom *context, Atom *type,
    CettaPrimeRegularKernelBudget *budget, Atom **sort_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    PrimeRegularKernelInfer inferred = regular_infer(
        arena, context, type, budget, instantiation);
    if (inferred.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = inferred.reason;
        return inferred.status;
    }
    const CettaPrimeLevelV1 *level = NULL;
    Atom *sort = inferred.type;
    CettaPrimeRegularKernelStatus decoded = regular_decode_sort(
        arena, sort, budget, &level, reason_out);
    if (decoded == CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS) {
        /* A type is formed when its synthesized type reduces to a universe
         * (`Synth.isType_iff`, TypedEquality/Normalization/Checking.lean);
         * the reduct need not be written as one. */
        PrimeRegularKernelNormal normal = regular_whnf(
            arena, inferred.type, budget);
        if (normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = normal.reason;
            return normal.status;
        }
        sort = normal.term;
        decoded = regular_decode_sort(arena, sort, budget, &level, reason_out);
    }
    if (decoded != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (decoded == CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED ||
            decoded == CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE)
            return decoded;
        /* A position that must hold a formed type of the fragment holds
         * something whose inferred type is not a universe sort (for example,
         * a legacy-ground inhabitant used as a type).  This is a coverage
         * boundary, not a counterexample. */
        if (reason_out) *reason_out = "expected-formed-type";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    if (sort_out) *sort_out = sort;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

static CettaPrimeRegularKernelStatus regular_ordinary_type(
    Arena *arena, Atom *context, Atom *type,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    return regular_type_sort(
        arena, context, type, budget, NULL, reason_out, instantiation);
}

static CettaPrimeRegularKernelStatus regular_sort_le(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *le_out,
    const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    if (le_out) *le_out = false;
    if (!le_out) {
        if (reason_out) *reason_out = "invalid-level-order-output";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    Atom *left_level_syntax = regular_sort_level_syntax(arena, left);
    Atom *right_level_syntax = regular_sort_level_syntax(arena, right);
    if (!left_level_syntax || !right_level_syntax) {
        if (reason_out) *reason_out = "expected-universe-sort";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    bool complete = true;
    Atom *instantiated_left = instantiation
        ? regular_level_apply_instantiation(
              arena, left_level_syntax, instantiation, budget, &complete)
        : left_level_syntax;
    Atom *instantiated_right = complete && instantiation
        ? regular_level_apply_instantiation(
              arena, right_level_syntax, instantiation, budget, &complete)
        : right_level_syntax;
    if (!complete || !instantiated_left || !instantiated_right) {
        if (reason_out) *reason_out = "level-instantiation-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    const CettaPrimeLevelV1 *left_level = NULL;
    const CettaPrimeLevelV1 *right_level = NULL;
    CettaPrimeRegularKernelStatus status = regular_decode_sort(
        arena, atom_expr2(
            arena, atom_symbol(arena, "Sort"), instantiated_left),
        budget, &left_level, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    status = regular_decode_sort(
        arena, atom_expr2(
            arena, atom_symbol(arena, "Sort"), instantiated_right),
        budget, &right_level, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    status = regular_level_status(
        cetta_prime_level_le_v1(left_level, right_level, le_out), reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    if (*le_out || !instantiation)
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (!regular_level_mentions_instantiation_parameter(
            right_level_syntax, instantiation)) {
        if (!regular_level_mentions_instantiation_parameter(
                instantiated_left, instantiation))
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        /* The left level still has parameters that nothing has bounded.  A
         * declaration is used at its least instance, where they are zero,
         * and a later bound only raises the left level.  So the order is the
         * one at zero: where it fails there it fails at every instance, and
         * where it holds the judgment is checked again at the completed
         * instance. */
        complete = true;
        Atom *least_left = regular_level_unsolved_at_zero(
            arena, instantiated_left, instantiation, budget, &complete);
        if (!complete || !least_left) {
            if (reason_out) *reason_out = "level-instantiation-budget";
            return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
        status = regular_decode_sort(
            arena, atom_expr2(
                arena, atom_symbol(arena, "Sort"), least_left),
            budget, &left_level, reason_out);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        return regular_level_status(
            cetta_prime_level_le_v1(left_level, right_level, le_out),
            reason_out);
    }
    /* The right level has parameters being solved.  The least value of the
     * left level, with the parameters nothing has bounded at zero, is a
     * bound every instance must reach: the right level is raised to it by
     * the least assignment that does so (`raise_forced`). */
    Atom *bound = NULL;
    status = regular_level_least_value(
        arena, left_level_syntax, instantiation, budget, &bound, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    PrimeRegularLevelRaise found = PRIME_REGULAR_LEVEL_RAISED;
    status = regular_level_raise_instantiation_parameters(
        arena, right_level_syntax, bound, instantiation, budget,
        &found, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    if (found == PRIME_REGULAR_LEVEL_RAISE_UNREACHABLE) {
        /* The left level lies above every written level, and the right one
         * reaches it only through a parameter: the order fails at every
         * instance. */
        *le_out = false;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (found == PRIME_REGULAR_LEVEL_RAISE_OUTSIDE) {
        /* No least instance to judge at: neither established nor refuted. */
        if (reason_out)
            *reason_out = "level-instantiation-outside-fragment";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    /* The raise reaches the bound.  It leaves the comparison open only where
     * it moved a parameter of the left level as well, as for a level that
     * must exceed itself: no verdict there. */
    status = regular_level_least_value(
        arena, left_level_syntax, instantiation, budget, &bound, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    complete = true;
    instantiated_right = regular_level_apply_instantiation(
        arena, right_level_syntax, instantiation, budget, &complete);
    if (!complete || !instantiated_right) {
        if (reason_out) *reason_out = "level-instantiation-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    status = regular_level_syntax_le(
        arena, bound, instantiated_right, budget, le_out, reason_out);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    if (*le_out) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (reason_out)
        *reason_out =
            "level-instantiation-lower-bound-mentions-solved-parameter";
    return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
}

bool cetta_prime_regular_kernel_sort_within_v1(Arena *arena, Atom *lower,
                                              Atom *upper) {
    if (!arena || !regular_expr(lower, "Sort", 2u) || !regular_expr(upper, "Sort", 2u))
        return false;
    CettaPrimeRegularKernelBudget budget;
    cetta_prime_regular_kernel_budget_init(&budget, true, 4096u);
    bool le = false;
    const char *reason = NULL;
    return regular_sort_le(arena, lower, upper, &budget, &le, &reason, NULL) ==
               CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED && le;
}

/* Whether a type has a rigid shape: it is usable only at the types equal to
 * it, and only the types equal to it are usable at it (`RigidShape.rigid`,
 * `RigidShape.below_eq`, TypedEquality/Normalization/Synthesis.lean).  In
 * weak-head normal form a universe is not rigid, a dependent function type is
 * rigid when its codomain is, a dependent pair type when both components are,
 * and every other type form (the ground head, a neutral type, an identity
 * type, a declared type) is, being equal to no universe, dependent function
 * type or dependent pair type (`Below.rigid`). */
static CettaPrimeRegularKernelStatus regular_rigid_shape(
    Arena *arena, Atom *type, CettaPrimeRegularKernelBudget *budget,
    bool *rigid_out, const char **reason_out) {
    *rigid_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "rigidity-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    PrimeRegularKernelNormal normal = regular_whnf(arena, type, budget);
    if (normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = normal.reason;
        return normal.status;
    }
    Atom *form = normal.term;
    if (regular_is_sort(form)) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (regular_expr(form, "Pi", 3u))
        return regular_rigid_shape(
            arena, form->expr.elems[2], budget, rigid_out, reason_out);
    if (regular_expr(form, "Sigma", 3u)) {
        CettaPrimeRegularKernelStatus domain = regular_rigid_shape(
            arena, form->expr.elems[1], budget, rigid_out, reason_out);
        if (domain != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !*rigid_out)
            return domain;
        return regular_rigid_shape(
            arena, form->expr.elems[2], budget, rigid_out, reason_out);
    }
    *rigid_out = true;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

/* For a principality flag: rigid when rigidity is established. */
static bool regular_rigid(
    Arena *arena, Atom *type, CettaPrimeRegularKernelBudget *budget) {
    bool rigid = false;
    return regular_rigid_shape(arena, type, budget, &rigid, NULL) ==
               CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED && rigid;
}

/* Whether a type is usable at another: cumulative subtyping, decided from the
 * lower type's weak-head normal form clause by clause
 * (TypedEquality/Normalization/BelowDecidability.lean, `Below.decide`):
 *   a universe is usable exactly at the universes above it
 *   (`Below.universe_iff`);
 *   a dependent function type exactly at dependent function types with an
 *   equal domain and a codomain above its own, over its own domain
 *   (`Below.pi_iff`);
 *   a dependent pair type exactly at dependent pair types whose domain is
 *   above its domain and whose codomain is above its codomain, over its own
 *   domain (`Below.sigma_iff`);
 *   any other type exactly at the types equal to it (`RigidShape.below_iff`).
 * `below_out` is meaningful when the status is ESTABLISHED. */
static CettaPrimeRegularKernelStatus regular_type_below(
    Arena *arena, Atom *context, Atom *lower, Atom *upper,
    CettaPrimeRegularKernelBudget *budget, bool *below_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *below_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "subtyping-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (atom_eq(lower, upper)) {
        *below_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    /* Equal types first.  Not while level parameters are being solved:
     * there conversion raises them to make the two types equal, which asks
     * for more than usability does, and the instance found would not be the
     * least.  The clauses below decide usability of equal types as well. */
    if (!instantiation) {
        bool equal = false;
        CettaPrimeRegularKernelStatus converted = regular_conv_types(
            arena, context, lower, upper, budget, &equal, reason_out, NULL);
        if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return converted;
        if (equal) {
            *below_out = true;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
    }
    PrimeRegularKernelNormal lower_normal = regular_whnf(arena, lower, budget);
    if (lower_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = lower_normal.reason;
        return lower_normal.status;
    }
    PrimeRegularKernelNormal upper_normal = regular_whnf(arena, upper, budget);
    if (upper_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = upper_normal.reason;
        return upper_normal.status;
    }
    Atom *low = lower_normal.term;
    Atom *up = upper_normal.term;
    if (regular_is_sort(low)) {
        if (!regular_is_sort(up)) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        return regular_sort_le(
            arena, low, up, budget, below_out, reason_out, instantiation);
    }
    if (regular_expr(low, "Pi", 3u)) {
        if (!regular_expr(up, "Pi", 3u)) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        bool domains_equal = false;
        CettaPrimeRegularKernelStatus domains = regular_conv_types(
            arena, context, low->expr.elems[1], up->expr.elems[1], budget,
            &domains_equal, reason_out, instantiation);
        if (domains != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !domains_equal)
            return domains;
        return regular_type_below(
            arena, regular_context_extend(arena, context, low->expr.elems[1]),
            low->expr.elems[2], up->expr.elems[2], budget, below_out,
            reason_out, instantiation);
    }
    if (regular_expr(low, "Sigma", 3u)) {
        if (!regular_expr(up, "Sigma", 3u)) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        CettaPrimeRegularKernelStatus domain = regular_type_below(
            arena, context, low->expr.elems[1], up->expr.elems[1], budget,
            below_out, reason_out, instantiation);
        if (domain != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !*below_out)
            return domain;
        *below_out = false;
        return regular_type_below(
            arena, regular_context_extend(arena, context, low->expr.elems[1]),
            low->expr.elems[2], up->expr.elems[2], budget, below_out,
            reason_out, instantiation);
    }
    /* A rigid type is usable only at the types equal to it.  Without level
     * parameters to solve, conversion found this one unequal above. */
    if (!instantiation) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    return regular_conv_whnf_types(
        arena, context, low, up, budget, below_out, reason_out,
        instantiation);
}

/* Whether two types have no common upper bound, so that terms of them are
 * equal at no type (`Synth.not_equal_types`).  `apart_out` is set only when
 * that is proved (TypedEquality/Normalization/Synthesis.lean):
 *   two universes are bounded by their join (`boundedAbove_universes`);
 *   a universe and a dependent function or pair type are apart
 *   (`not_boundedAbove_universe_pi`, `not_boundedAbove_universe_sigma`), and
 *   so are a dependent function type and a dependent pair type
 *   (`not_boundedAbove_pi_sigma`);
 *   dependent function types with unequal domains are apart
 *   (`not_boundedAbove_pi_domains`), with equal ones exactly when their
 *   codomains are (`not_boundedAbove_pi_codomains`);
 *   dependent pair types with apart domains are apart
 *   (`not_boundedAbove_sigma_domains`), with equal domains when their
 *   codomains are (`not_boundedAbove_sigma_codomains`);
 *   a rigid type and a type not usable at it are apart
 *   (`Rigid.not_boundedAbove`). */
static CettaPrimeRegularKernelStatus regular_types_apart(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *apart_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *apart_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "apartness-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    PrimeRegularKernelNormal left_normal = regular_whnf(arena, left, budget);
    if (left_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = left_normal.reason;
        return left_normal.status;
    }
    PrimeRegularKernelNormal right_normal = regular_whnf(arena, right, budget);
    if (right_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = right_normal.reason;
        return right_normal.status;
    }
    Atom *l = left_normal.term;
    Atom *r = right_normal.term;
    bool left_sort = regular_is_sort(l), right_sort = regular_is_sort(r);
    bool left_pi = regular_expr(l, "Pi", 3u), right_pi = regular_expr(r, "Pi", 3u);
    bool left_sigma = regular_expr(l, "Sigma", 3u);
    bool right_sigma = regular_expr(r, "Sigma", 3u);
    if (left_sort && right_sort) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if ((left_sort && (right_pi || right_sigma)) ||
        (right_sort && (left_pi || left_sigma)) ||
        (left_pi && right_sigma) || (left_sigma && right_pi)) {
        *apart_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (left_pi && right_pi) {
        bool domains_equal = false;
        CettaPrimeRegularKernelStatus converted = regular_conv_types(
            arena, context, l->expr.elems[1], r->expr.elems[1], budget,
            &domains_equal, reason_out, instantiation);
        if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return converted;
        if (!domains_equal) {
            *apart_out = true;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
        return regular_types_apart(
            arena, regular_context_extend(arena, context, l->expr.elems[1]),
            l->expr.elems[2], r->expr.elems[2], budget, apart_out, reason_out,
            instantiation);
    }
    if (left_sigma && right_sigma) {
        CettaPrimeRegularKernelStatus domains = regular_types_apart(
            arena, context, l->expr.elems[1], r->expr.elems[1], budget,
            apart_out, reason_out, instantiation);
        if (domains != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || *apart_out)
            return domains;
        /* The codomains are compared when the domains are equal.  Pair types
         * with unequal domains can still have a common upper bound, so while
         * level parameters are being solved the domains are asked to be
         * equal as they stand, for every value of the parameters, and no
         * parameter is raised to make them so. */
        bool domains_equal = false;
        CettaPrimeRegularKernelStatus converted = regular_conv_types(
            arena, context, l->expr.elems[1], r->expr.elems[1], budget,
            &domains_equal, reason_out, NULL);
        if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !domains_equal)
            return converted;
        return regular_types_apart(
            arena, regular_context_extend(arena, context, l->expr.elems[1]),
            l->expr.elems[2], r->expr.elems[2], budget, apart_out, reason_out,
            instantiation);
    }
    bool below = false;
    CettaPrimeRegularKernelStatus decided = CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (!left_sort && !left_pi && !left_sigma)
        decided = regular_type_below(
            arena, context, r, l, budget, &below, reason_out, instantiation);
    else
        decided = regular_type_below(
            arena, context, l, r, budget, &below, reason_out, instantiation);
    if (decided != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return decided;
    *apart_out = !below;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

static CettaPrimeRegularKernelStatus regular_check_term(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation);
static CettaPrimeRegularKernelStatus regular_check_term_seen(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation,
    PrimeRegularKernelInfer *synthesized);

/* Checking a term that is not an introduction form, from its synthesized
 * type.  A caller that has already synthesized that type passes it here
 * rather than synthesizing it a second time. */
static CettaPrimeRegularKernelStatus regular_check_inferred(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    PrimeRegularKernelInfer inferred, CettaPrimeRegularKernelBudget *budget,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    /* Checking also covers a lambda returning another unannotated lambda:
     * propagate a constant-family result type backwards through its spine.
     * This constructs a Pi typing derivation; it does not accept a redex by
     * merely checking its reduct (which would forget unused bad arguments). */
    Atom *application_head = term;
    while (inferred.status == CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS &&
           regular_expr(application_head, "App", 3u)) {
        if (!regular_spend(budget)) {
            if (reason_out) *reason_out = "checking-budget";
            return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
        application_head = application_head->expr.elems[1];
    }
    if (inferred.status == CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS &&
        regular_expr(term, "App", 3u) &&
        (regular_expr(application_head, "Lam", 2u) ||
         regular_expr(application_head, "Lam", 3u))) {
        Atom *domain = NULL;
        Atom *function = term->expr.elems[1];
        if (regular_expr(function, "Lam", 3u)) {
            /* An explicit domain is the input contract, not a request to
             * recover the argument's smallest synthesizable type.  It can
             * also supply the type of a checking-only argument. */
            domain = function->expr.elems[1];
        } else {
            PrimeRegularKernelInfer argument = regular_infer(
                arena, context, term->expr.elems[2], budget, instantiation);
            if (argument.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                if (reason_out) *reason_out = argument.reason;
                return argument.status;
            }
            domain = argument.type;
        }
        CettaPrimeRegularKernelStatus formed = regular_ordinary_type(
            arena, context, domain, budget, reason_out, instantiation);
        if (formed != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return formed;
        if (regular_expr(function, "Lam", 3u)) {
            CettaPrimeRegularKernelStatus argument_status = regular_check_term(
                arena, context, term->expr.elems[2], domain,
                budget, reason_out, instantiation);
            if (argument_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return argument_status;
        }
        bool ok = true;
        Atom *codomain = regular_shift(arena, expected, 1, 0u, &ok, budget);
        if (!ok || !codomain) {
            if (reason_out) *reason_out = "application-codomain-shift-failed";
            return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
        }
        return regular_check_term(
            arena, context, function,
            atom_expr3(arena, atom_symbol(arena, "Pi"), domain, codomain),
            budget, reason_out, instantiation);
    }
    if (inferred.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if (reason_out) *reason_out = inferred.reason;
        return inferred.status;
    }
    /* The synthesized type must be usable at the expected one
     * (`KernelTyping.switch`); when it is not, a principal synthesized type
     * refutes the check (`Synth.not_typed`).  Where it is not because a
     * level parameter being solved would have to stand for a level above
     * every level an author writes, the reason says that. */
    bool below = false;
    size_t unreachable = instantiation ? instantiation->unreachable : 0u;
    CettaPrimeRegularKernelStatus decided = regular_type_below(
        arena, context, inferred.type, expected, budget, &below, reason_out,
        instantiation);
    if (decided != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return decided;
    if (below) return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    if (reason_out)
        *reason_out =
            instantiation && instantiation->unreachable != unreachable
                ? regular_level_instance_above_reason : "type-mismatch";
    return regular_principal(inferred) ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                                       : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED;
}

/* Checking that also reports, through `synthesized` when it is given, the
 * principality of the subject's synthesized type, which checking computes
 * on the way.  Synthesizing the subject again would repeat the whole check
 * of every nested subject. */
static CettaPrimeRegularKernelStatus regular_check_term_seen(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation,
    PrimeRegularKernelInfer *synthesized) {
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "checking-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (regular_expr(term, "Lam", 2u)) {
        if (synthesized)
            *synthesized = regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false,
                "cannot-synthesize-lambda");
        PrimeRegularKernelNormal expected_normal = regular_whnf(
            arena, expected, budget);
        if (expected_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = expected_normal.reason;
            return expected_normal.status;
        }
        if (!regular_expr(expected_normal.term, "Pi", 3u)) {
            if (reason_out) *reason_out = "lambda-needs-function-type";
            return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
        }
        Atom *extended = regular_context_extend(
            arena, context, expected_normal.term->expr.elems[1]);
        return regular_check_term(
            arena, extended, term->expr.elems[1],
            expected_normal.term->expr.elems[2], budget, reason_out,
            instantiation);
    }
    if (regular_expr(term, "Lam", 3u)) {
        CettaPrimeRegularKernelStatus annotation_status = regular_ordinary_type(
            arena, context, term->expr.elems[1], budget, reason_out,
            instantiation);
        if (annotation_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return annotation_status;
        PrimeRegularKernelNormal expected_normal = regular_whnf(
            arena, expected, budget);
        if (expected_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = expected_normal.reason;
            return expected_normal.status;
        }
        if (!regular_expr(expected_normal.term, "Pi", 3u)) {
            if (reason_out) *reason_out = "lambda-needs-function-type";
            return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
        }
        bool domains_equal = false;
        CettaPrimeRegularKernelStatus converted = regular_conv_types(
            arena, context, term->expr.elems[1],
            expected_normal.term->expr.elems[1], budget,
            &domains_equal, reason_out, instantiation);
        if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return converted;
        if (!domains_equal) {
            /* A written domain is a contract: the lambda is typed at a
             * dependent function type only if its written domain equals the
             * domain (`ATyped.lamTyped_inv`). When one of the two domains in
             * weak-head normal form is a type former the other does not have,
             * or both are universes with distinct closed levels, they are
             * unequal and the lambda is refuted
             * (`ATyped.lamTyped_domain_mismatch`,
             * `ATyped.lamTyped_head_mismatch`,
             * TypedEquality/Normalization/WrittenDomains.lean). Any other
             * mismatch needs completeness of conversion and stays open. */
            if (reason_out) *reason_out = "lambda-domain-mismatch";
            PrimeRegularKernelNormal written = regular_whnf(
                arena, term->expr.elems[1], budget);
            PrimeRegularKernelNormal domain = regular_whnf(
                arena, expected_normal.term->expr.elems[1], budget);
            if (written.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED &&
                domain.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED &&
                (regular_formers_discriminate(written.term, domain.term) ||
                 regular_universes_discriminate(
                     arena, written.term, domain.term, budget)))
                return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
            return CETTA_PRIME_REGULAR_KERNEL_UNDECIDED;
        }
        Atom *extended = regular_context_extend(
            arena, context, expected_normal.term->expr.elems[1]);
        PrimeRegularKernelInfer body = regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false, NULL);
        CettaPrimeRegularKernelStatus body_status = regular_check_term_seen(
            arena, extended, term->expr.elems[2],
            expected_normal.term->expr.elems[2], budget, reason_out,
            instantiation, synthesized ? &body : NULL);
        if (synthesized && body_status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (body.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                PrimeRegularKernelInfer result = regular_infer_principal(
                    regular_infer_result(
                        CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                        atom_expr3(arena, atom_symbol(arena, "Pi"),
                                   term->expr.elems[1], body.type),
                        false, NULL),
                    regular_principal(body));
                result.annotated_domain = true;
                result.written_principal = regular_written_principal(body);
                *synthesized = result;
            } else {
                *synthesized = body;
            }
        }
        return body_status;
    }
    if (regular_expr(term, "Pair", 3u)) {
        if (synthesized)
            *synthesized = regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false,
                "pair-needs-pair-type");
        PrimeRegularKernelNormal expected_normal = regular_whnf(
            arena, expected, budget);
        if (expected_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = expected_normal.reason;
            return expected_normal.status;
        }
        if (!regular_expr(expected_normal.term, "Sigma", 3u)) {
            if (reason_out) *reason_out = "pair-needs-pair-type";
            return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
        }
        Atom *domain = expected_normal.term->expr.elems[1];
        Atom *codomain = expected_normal.term->expr.elems[2];
        CettaPrimeRegularKernelStatus first_status = regular_check_term(
            arena, context, term->expr.elems[1], domain, budget, reason_out,
            instantiation);
        if (first_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return first_status;
        bool ok = true;
        Atom *second_expected = regular_substitute_zero(
            arena, codomain, term->expr.elems[1], &ok, budget);
        if (!ok || !second_expected) {
            if (reason_out) *reason_out = "pair-codomain-substitution-failed";
            return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
        }
        return regular_check_term(
            arena, context, term->expr.elems[2], second_expected,
            budget, reason_out, instantiation);
    }
    if (regular_expr(term, "Refl", 2u)) {
        PrimeRegularKernelNormal expected_normal = regular_whnf(
            arena, expected, budget);
        if (expected_normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
            if (reason_out) *reason_out = expected_normal.reason;
            return expected_normal.status;
        }
        if (!regular_expr(expected_normal.term, "Id", 4u)) {
            if (reason_out) *reason_out = "reflexivity-needs-identity-type";
            return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
        }
        /* Introduction checks at the supplied carrier, which may be a
         * cumulative enlargement of the subject's inferred type or may
         * supply information needed to check an unannotated lambda.  Check
         * the original subject before conversion, preserving its premises. */
        Atom *subject = term->expr.elems[1];
        PrimeRegularKernelInfer reflected = regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false, NULL);
        CettaPrimeRegularKernelStatus subject_status = regular_check_term_seen(
            arena, context, subject, expected_normal.term->expr.elems[1],
            budget, reason_out, instantiation, synthesized ? &reflected : NULL);
        if (subject_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return subject_status;
        for (size_t endpoint = 2u; endpoint <= 3u; ++endpoint) {
            bool equal = false;
            CettaPrimeRegularKernelStatus converted = regular_conv_at(
                arena, context, subject,
                expected_normal.term->expr.elems[endpoint],
                expected_normal.term->expr.elems[1],
                budget, &equal, reason_out, instantiation);
            if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return converted;
            if (!equal) {
                if (reason_out) *reason_out = "reflexivity-endpoint-mismatch";
                return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
            }
        }
        if (synthesized) {
            if (reflected.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                /* Reflexivity has a least type exactly at a rigid carrier
                 * (`KernelTyping.refl`, `refl_type_no_least_type`). */
                bool principal = regular_principal(reflected) &&
                    regular_rigid(arena, reflected.type, budget);
                *synthesized = regular_infer_principal(regular_infer_result(
                    CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                    regular_expr4(
                        arena, atom_symbol(arena, "Id"), reflected.type,
                        subject, subject),
                    false, NULL), principal);
            } else {
                *synthesized = reflected;
            }
        }
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    PrimeRegularKernelInfer inferred = regular_infer(
        arena, context, term, budget, instantiation);
    if (synthesized) *synthesized = inferred;
    return regular_check_inferred(
        arena, context, term, expected, inferred, budget, reason_out,
        instantiation);
}

static CettaPrimeRegularKernelStatus regular_check_term(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    CettaPrimeRegularKernelBudget *budget, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    return regular_check_term_seen(
        arena, context, term, expected, budget, reason_out, instantiation,
        NULL);
}

static PrimeRegularKernelInfer regular_infer(
    Arena *arena, Atom *context, Atom *term,
    CettaPrimeRegularKernelBudget *budget,
    PrimeRegularLevelInstantiation *instantiation) {
    if (!regular_spend(budget))
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL, false,
            "synthesis-budget");
    if (!term || !regular_intrinsic_term_shape(term))
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false,
            "outside-regular-kernel-term");
    if (regular_symbol(term, "U0"))
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            atom_symbol(arena, "U1"), true, NULL);
    if (regular_symbol(term, "U1") || regular_expr(term, "Sort", 2u)) {
        bool complete = true;
        if (!regular_sort_syntax(term, budget, &complete))
            return regular_infer_result(
                complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                         : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                NULL, false,
                complete ? "invalid-universe-sort"
                         : "level-normalization-budget");
        Atom *successor = regular_sort_successor(arena, term);
        return successor
            ? regular_infer_result(
                  CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                  successor, true, NULL)
            : regular_infer_result(
                  CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                NULL, false, "universe-successor-construction-failed");
    }
    if (regular_decl_const_shape(term, NULL, NULL)) {
        /* The level parameters of a declaration stand for levels an author
         * writes, and its type was formed under that.  So a declaration has
         * no instance at a level above all of those: used at one, it has no
         * type. */
        for (CettaExprIndex index = 2u; index < term->expr.len; index++)
            if (regular_level_mentions_above(term->expr.elems[index]))
                return regular_infer_result(
                    CETTA_PRIME_REGULAR_KERNEL_REFUTED, NULL, false,
                    regular_level_instance_above_reason);
        bool complete = true;
        Atom *type = regular_context_lookup_declaration(
            arena, context, term, budget, &complete);
        return type
            ? regular_infer_result(
                  CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, type,
                  regular_symbol(type, "U1") ||
                      regular_expr(type, "Sort", 2u),
                  NULL)
            : regular_infer_result(
                  complete ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                           : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                  NULL, false,
                  complete ? "undeclared-constant" : "synthesis-budget");
    }
    uint64_t index = 0u;
    if (regular_index(term, &index)) {
        bool complete = true;
        Atom *type = regular_context_lookup(
            arena, context, index, budget, &complete);
        return type
            ? regular_infer_result(
                  CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, type,
                  regular_symbol(type, "U1") ||
                      regular_expr(type, "Sort", 2u),
                  NULL)
            : regular_infer_result(
                  complete ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                           : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                  NULL, false,
                  complete ? "loose-index" : "synthesis-budget");
    }
    if (regular_expr(term, "Pi", 3u) || regular_expr(term, "Sigma", 3u)) {
        const char *reason = NULL;
        Atom *domain_sort = NULL;
        CettaPrimeRegularKernelStatus domain_status = regular_type_sort(
            arena, context, term->expr.elems[1], budget,
            &domain_sort, &reason, instantiation);
        if (domain_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(domain_status, NULL, false, reason);
        Atom *extended = regular_context_extend(
            arena, context, term->expr.elems[1]);
        Atom *body_sort = NULL;
        CettaPrimeRegularKernelStatus body_status = regular_type_sort(
            arena, extended, term->expr.elems[2], budget,
            &body_sort, &reason, instantiation);
        if (body_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(body_status, NULL, false, reason);
        Atom *joined_sort = regular_sort_maximum(
            arena, domain_sort, body_sort);
        if (!joined_sort)
            return regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                NULL, false, "universe-join-construction-failed");
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            joined_sort, true, NULL);
    }
    if (regular_expr(term, "Lam", 2u))
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false,
            "cannot-synthesize-lambda");
    if (regular_expr(term, "Lam", 3u)) {
        const char *reason = NULL;
        CettaPrimeRegularKernelStatus domain_status = regular_ordinary_type(
            arena, context, term->expr.elems[1], budget, &reason,
            instantiation);
        if (domain_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(domain_status, NULL, false, reason);
        Atom *extended = regular_context_extend(
            arena, context, term->expr.elems[1]);
        PrimeRegularKernelInfer body = regular_infer(
            arena, extended, term->expr.elems[2], budget, instantiation);
        if (body.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return body;
        PrimeRegularKernelInfer result = regular_infer_principal(
            regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                atom_expr3(
                    arena, atom_symbol(arena, "Pi"),
                    term->expr.elems[1], body.type),
                false, NULL),
            regular_principal(body));
        result.annotated_domain = true;
        result.written_principal = regular_written_principal(body);
        return result;
    }
    if (regular_expr(term, "Id", 4u)) {
        const char *reason = NULL;
        Atom *carrier_sort = NULL;
        CettaPrimeRegularKernelStatus carrier_status = regular_type_sort(
            arena, context, term->expr.elems[1], budget,
            &carrier_sort, &reason, instantiation);
        if (carrier_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(
                carrier_status, NULL, false, reason);
        CettaPrimeRegularKernelStatus left_status = regular_check_term(
            arena, context, term->expr.elems[2], term->expr.elems[1],
            budget, &reason, instantiation);
        if (left_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(left_status, NULL, false, reason);
        CettaPrimeRegularKernelStatus right_status = regular_check_term(
            arena, context, term->expr.elems[3], term->expr.elems[1],
            budget, &reason, instantiation);
        if (right_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(right_status, NULL, false, reason);
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            carrier_sort, true, NULL);
    }
    if (regular_expr(term, "Pair", 3u))
        return regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false,
            "pair-needs-pair-type");
    if (regular_expr(term, "Fst", 2u) || regular_expr(term, "Snd", 2u)) {
        PrimeRegularKernelInfer pair = regular_infer(
            arena, context, term->expr.elems[1], budget, instantiation);
        if (pair.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return pair;
        PrimeRegularKernelNormal pair_type = g_regular_present_types
            ? regular_normalize(arena, pair.type, budget)
            : regular_whnf(arena, pair.type, budget);
        if (pair_type.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(
                pair_type.status, NULL, false, pair_type.reason);
        if (!regular_expr(pair_type.term, "Sigma", 3u))
            return regular_infer_result(
                regular_principal(pair) ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                                        : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
                NULL, false, "expected-pair-type");
        if (regular_expr(term, "Fst", 2u))
            return regular_infer_principal(regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                pair_type.term->expr.elems[1],
                regular_symbol(pair_type.term->expr.elems[1], "U1") ||
                    regular_expr(
                        pair_type.term->expr.elems[1], "Sort", 2u),
                NULL), regular_principal(pair));
        Atom *first_projection = atom_expr2(
            arena, atom_symbol(arena, "Fst"), term->expr.elems[1]);
        bool ok = true;
        Atom *result_type = regular_substitute_zero(
            arena, pair_type.term->expr.elems[2], first_projection,
            &ok, budget);
        if (!ok || !result_type)
            return regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                "projection-codomain-substitution-failed");
        return regular_infer_principal(regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            result_type,
            regular_symbol(result_type, "U1") ||
                regular_expr(result_type, "Sort", 2u),
            NULL), regular_principal(pair));
    }
    if (regular_expr(term, "Refl", 2u)) {
        PrimeRegularKernelInfer reflected = regular_infer(
            arena, context, term->expr.elems[1], budget, instantiation);
        if (reflected.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return reflected;
        /* A term of a type that is not rigid is also a term of the types
         * above it, so its reflexivity proof has an identity type at each
         * and none of them is least (`refl_type_no_least_type`,
         * `refl_family_no_least_type`); at a rigid carrier the synthesized
         * identity type is principal (`KernelTyping.refl`). */
        bool principal = regular_principal(reflected) &&
            regular_rigid(arena, reflected.type, budget);
        return regular_infer_principal(regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
            regular_expr4(
                arena, atom_symbol(arena, "Id"), reflected.type,
                term->expr.elems[1], term->expr.elems[1]),
            false, NULL), principal);
    }
    if (regular_expr(term, "App", 3u)) {
        /* Unannotated lambdas nested at the head of a spine of two or more
         * arguments, `((lam x (lam y b)) a1 a2)`: each takes as its domain
         * the synthesized type of its own argument, moved under the binders
         * before it, and the annotated spine is synthesized as written.  The
         * annotations come from the arguments, so the synthesized type is not
         * claimed to be the least one. */
        if (regular_expr(term->expr.elems[1], "App", 3u)) {
            size_t argc = 0u;
            Atom *head = term;
            while (regular_expr(head, "App", 3u)) {
                argc++;
                head = head->expr.elems[1];
            }
            if (regular_expr(head, "Lam", 2u) &&
                regular_expr(head->expr.elems[1], "Lam", 2u)) {
                Atom **args = arena_alloc(arena, sizeof(Atom *) * argc);
                if (!args)
                    return regular_infer_result(
                        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                        "spine-argument-storage");
                Atom *cursor = term;
                for (size_t i = argc; i > 0u; i--) {
                    args[i - 1u] = cursor->expr.elems[2];
                    cursor = cursor->expr.elems[1];
                }
                size_t bare = 0u;
                for (Atom *lam = head; bare < argc && regular_expr(lam, "Lam", 2u);
                     lam = lam->expr.elems[1])
                    bare++;
                Atom **domains = arena_alloc(arena, sizeof(Atom *) * bare);
                if (!domains)
                    return regular_infer_result(
                        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                        "spine-argument-storage");
                for (size_t i = 0u; i < bare; i++) {
                    PrimeRegularKernelInfer argument = regular_infer(
                        arena, context, args[i], budget, instantiation);
                    if (argument.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                        return argument;
                    bool ok = true;
                    domains[i] = i == 0u ? argument.type
                        : regular_shift(arena, argument.type, (int64_t)i, 0u,
                                        &ok, budget);
                    if (!ok || !domains[i])
                        return regular_infer_result(
                            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
                            false, "domain-shift-failed");
                }
                /* Rebuild the head innermost first: the i-th bare lambda
                 * gets domains[i]. */
                Atom **lams = arena_alloc(arena, sizeof(Atom *) * bare);
                if (!lams)
                    return regular_infer_result(
                        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                        "spine-argument-storage");
                Atom *lam = head;
                for (size_t i = 0u; i < bare; i++) {
                    lams[i] = lam;
                    lam = lam->expr.elems[1];
                }
                Atom *annotated = lam;
                for (size_t i = bare; i > 0u; i--)
                    annotated = atom_expr3(arena, atom_symbol(arena, "Lam"),
                                           domains[i - 1u], annotated);
                for (size_t i = 0u; i < argc; i++)
                    annotated = atom_expr3(arena, atom_symbol(arena, "App"),
                                           annotated, args[i]);
                return regular_infer_principal(
                    regular_infer(arena, context, annotated, budget,
                                  instantiation),
                    false);
            }
        }
        /* A directly applied unannotated lambda gets its domain from the
         * argument, not from beta-normalizing away the application. Infer the
         * body in that extended context and substitute in its dependent type.
         * Both domain and codomain must be formed before accepting the redex. */
        if (regular_expr(term->expr.elems[1], "Lam", 2u)) {
            PrimeRegularKernelInfer argument = regular_infer(
                arena, context, term->expr.elems[2], budget, instantiation);
            if (argument.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return argument;
            const char *reason = NULL;
            CettaPrimeRegularKernelStatus domain_status = regular_ordinary_type(
                arena, context, argument.type, budget, &reason, instantiation);
            if (domain_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return regular_infer_result(domain_status, NULL, false, reason);
            Atom *extended = regular_context_extend(arena, context, argument.type);
            PrimeRegularKernelInfer body = regular_infer(
                arena, extended, term->expr.elems[1]->expr.elems[1],
                budget, instantiation);
            if (body.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return body;
            CettaPrimeRegularKernelStatus codomain_status = regular_ordinary_type(
                arena, extended, body.type, budget, &reason, instantiation);
            if (codomain_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return regular_infer_result(codomain_status, NULL, false, reason);
            bool ok = true;
            Atom *result_type = regular_substitute_zero(
                arena, body.type, term->expr.elems[2], &ok, budget);
            if (!ok || !result_type)
                return regular_infer_result(
                    CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                    "result-substitution-failed");
            /* Principal whenever the argument's and the body's synthesized
             * types are: a larger domain types the body at a larger type
             * (`KernelTyping.redex`, `Typed.ctxBelow`). */
            return regular_infer_principal(regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, result_type,
                regular_symbol(result_type, "U1") ||
                    regular_expr(result_type, "Sort", 2u),
                NULL),
                regular_principal(argument) && regular_principal(body));
        }
        PrimeRegularKernelInfer function = regular_infer(
            arena, context, term->expr.elems[1], budget, instantiation);
        if (function.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return function;
        if (function.type_is_sort)
            return regular_infer_result(
                regular_principal(function) ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                                            : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
                NULL, false, "application-function-has-upper-sort");
        PrimeRegularKernelNormal function_type = g_regular_present_types
            ? regular_normalize(arena, function.type, budget)
            : regular_whnf(arena, function.type, budget);
        if (function_type.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(
                function_type.status, NULL, false, function_type.reason);
        if (!regular_expr(function_type.term, "Pi", 3u))
            return regular_infer_result(
                regular_principal(function) ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                                            : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
                NULL, false, "expected-function-type");
        const char *reason = NULL;
        Atom *argument = term->expr.elems[2];
        /* An annotated abstraction needs the argument's synthesized type for
         * principality; checking the argument reports it. */
        PrimeRegularKernelInfer fixed = regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL, false, NULL);
        CettaPrimeRegularKernelStatus argument_status = regular_check_term_seen(
            arena, context, argument, function_type.term->expr.elems[1],
            budget, &reason, instantiation,
            function.annotated_domain ? &fixed : NULL);
        if (argument_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_infer_result(argument_status, NULL, false, reason);
        bool ok = true;
        Atom *result_type = regular_substitute_zero(
            arena, function_type.term->expr.elems[2],
            term->expr.elems[2], &ok, budget);
        if (!ok || !result_type)
            return regular_infer_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
                "result-substitution-failed");
        /* An annotated abstraction's domain is fixed by an argument whose
         * principal synthesized type is rigid: a rigid type usable at the
         * written domain equals it (`RigidShape.rigid`), so the body's type
         * over the domain is the redex's principal one (`KernelTyping.redex`).
         * An argument of a smaller non-rigid type leaves the body's type over
         * the written domain possibly larger than the least. */
        bool principal = regular_principal(function);
        if (function.annotated_domain)
            principal = function.principal && regular_principal(fixed) &&
                fixed.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED &&
                regular_rigid(arena, fixed.type, budget);
        return regular_infer_principal(regular_infer_result(
            CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, result_type,
            regular_symbol(result_type, "U1") ||
                regular_expr(result_type, "Sort", 2u),
            NULL), principal);
    }
    return regular_infer_result(
        CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL, false,
        "regular-inference-missing-constructor");
}

/* Successful context formation is pure once universe solving is absent.
 * Keep an owned syntax key so a later mutable caller graph cannot change
 * what was checked. Key comparison uses exact data identity, not a profile's
 * value equality. Each use still checks its actual term and resource bank. */
typedef struct PrimeRegularContextMemoEntry {
    struct PrimeRegularContextMemoEntry *next;
    Atom *snapshot;
    uint32_t hash;
    uint64_t length;
} PrimeRegularContextMemoEntry;
struct CettaPrimeRegularKernelContextMemoV1 {
    struct CettaPrimeRegularKernelContextMemoV1 *previous;
    Arena *owner;
    uint64_t epoch;
    uint32_t arena_identity;
    const SymbolTable *symbols;
    uint64_t symbol_instance;
    Arena storage;
    PrimeRegularContextMemoEntry *entries;
    uint64_t hits,stored;
};
static _Thread_local CettaPrimeRegularKernelContextMemoV1 *g_regular_context_memo;
bool cetta_prime_regular_kernel_context_memo_stats_v1(
    const CettaPrimeRegularKernelContextMemoV1 *memo,uint64_t *hits,uint64_t *stored) {
    if(!memo)return false;
    if(hits)*hits=memo->hits;
    if(stored)*stored=memo->stored;
    return true;
}
CettaPrimeRegularKernelContextMemoV1 *cetta_prime_regular_kernel_context_memo_enter_v1(Arena *owner) {
    if(!owner || !owner->identity)return NULL;
    CettaPrimeRegularKernelContextMemoV1 *memo=calloc(1u,sizeof(*memo));
    if(!memo)return NULL;
    memo->owner=owner;memo->epoch=owner->reset_epoch;
    memo->arena_identity=owner->identity;memo->symbols=g_symbols;
    memo->symbol_instance=symbol_table_instance_id(g_symbols);
    arena_init_detached(&memo->storage);
    if(!memo->storage.identity) {arena_free(&memo->storage);free(memo);return NULL;}
    memo->previous=g_regular_context_memo;g_regular_context_memo=memo;
    return memo;
}
void cetta_prime_regular_kernel_context_memo_leave_v1(CettaPrimeRegularKernelContextMemoV1 *memo) {
    if(!memo)return;
    if(memo!=g_regular_context_memo)abort();
    g_regular_context_memo=memo->previous;
    arena_free(&memo->storage);free(memo);
}
static CettaPrimeRegularKernelStatus regular_context_valid(
    Arena *,Atom *,CettaPrimeRegularKernelBudget *,uint64_t *,
    const char **,PrimeRegularLevelInstantiation *);
static CettaPrimeRegularKernelStatus regular_context_valid_uncached(
    Arena *arena, Atom *context, CettaPrimeRegularKernelBudget *budget,
    uint64_t *length_out, const char **reason_out,
    PrimeRegularLevelInstantiation *instantiation) {
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "context-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (regular_symbol(context, "PrimeCtxNil")) {
        if (length_out) *length_out = 0u;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    bool local_entry = regular_expr(context, "PrimeCtxCons", 3u);
    bool declaration_entry = regular_expr(context, "PrimeCtxDecl", 4u);
    if (!local_entry && !declaration_entry) {
        if (reason_out) *reason_out = "outside-regular-context-syntax";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    Atom *key = declaration_entry ? context->expr.elems[1] : NULL;
    Atom *domain = declaration_entry
        ? context->expr.elems[2] : context->expr.elems[1];
    Atom *tail = declaration_entry
        ? context->expr.elems[3] : context->expr.elems[2];
    uint64_t tail_length = 0u;
    CettaPrimeRegularKernelStatus tail_status = regular_context_valid(
        arena, tail, budget, &tail_length, reason_out, instantiation);
    if (tail_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return tail_status;
    if (local_entry && tail_length == UINT64_MAX) {
        if (reason_out) *reason_out = "regular-context-too-deep";
        return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    if (declaration_entry) {
        bool key_complete = true;
        if (!regular_decl_const_schema_key(
                key, budget, &key_complete)) {
            if (reason_out)
                *reason_out = key_complete
                    ? "outside-declaration-constant-key"
                    : "context-budget";
            return key_complete
                ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
        bool duplicate_complete = true;
        if (regular_context_contains_decl_key(
                tail, key, budget, &duplicate_complete)) {
            if (reason_out) *reason_out = "duplicate-declaration-constant";
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
        }
        if (!duplicate_complete) {
            if (reason_out) *reason_out = "context-budget";
            return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
        }
    }
    bool scope_complete = true;
    if (!regular_intrinsic_scope_check(domain, tail_length, budget,
                                       &scope_complete)) {
        if (reason_out)
            *reason_out = scope_complete
                ? "outside-regular-context-domain" : "context-budget";
        return scope_complete
            ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
            : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    CettaPrimeRegularKernelStatus domain_status = regular_ordinary_type(
        arena, tail, domain, budget, reason_out, instantiation);
    if (domain_status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED && length_out)
        *length_out = local_entry ? tail_length + 1u : tail_length;
    return domain_status;
}

static CettaPrimeRegularKernelStatus regular_context_valid(
    Arena *arena,Atom *context,CettaPrimeRegularKernelBudget *budget,
    uint64_t *length_out,const char **reason_out,PrimeRegularLevelInstantiation *instantiation) {
    CettaPrimeRegularKernelContextMemoV1 *memo=g_regular_context_memo;
    bool admitted=memo && !instantiation && context && memo->owner==arena &&
        memo->epoch==arena->reset_epoch && memo->arena_identity==arena->identity &&
        memo->symbols==g_symbols && memo->symbol_instance==symbol_table_instance_id(g_symbols);
    uint32_t hash=admitted ? atom_hash(context) : 0u;
    if(admitted)for(PrimeRegularContextMemoEntry *entry=memo->entries;entry;entry=entry->next)
        if(entry->hash==hash && atom_data_identical(entry->snapshot,context)) {
            if(!regular_spend(budget)) {
                if(reason_out)*reason_out="context-budget";
                return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
            }
            if(memo->hits!=UINT64_MAX)memo->hits++;
            if(length_out)*length_out=entry->length;
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        }
    uint64_t length=0u;
    CettaPrimeRegularKernelStatus status=regular_context_valid_uncached(
        arena,context,budget,&length,reason_out,instantiation);
    if(status==CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        if(length_out)*length_out=length;
        if(admitted) {
            Atom *snapshot=atom_deep_copy(&memo->storage,context);
            if(snapshot) {
                PrimeRegularContextMemoEntry *entry=arena_alloc(&memo->storage,sizeof(*entry));
                *entry=(PrimeRegularContextMemoEntry){.next=memo->entries,.snapshot=snapshot,.hash=hash,.length=length};
                memo->entries=entry;
                if(memo->stored!=UINT64_MAX)memo->stored++;
            }
        }
    }
    return status;
}

struct CettaPrimeRegularKernelPreparedExpectedV1 {
    Atom *context;
    Atom *expected;
    uint64_t context_length;
};

CettaPrimeRegularKernelPreparedExpectedResultV1
cetta_prime_regular_kernel_prepare_intrinsic_expected_v1(
    Arena *arena, Atom *context, Atom *expected,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !expected || !budget)
        return (CettaPrimeRegularKernelPreparedExpectedResultV1){
            .status = CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            .reason = "invalid-intrinsic-expected-input",
        };
    uint64_t length = 0u;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus context_status = regular_context_valid(
        arena, context, budget, &length, &reason, NULL);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelPreparedExpectedResultV1){
            .status = context_status,
            .reason = reason,
        };
    bool complete = true;
    if (!regular_intrinsic_scope_check(expected, length, budget, &complete))
        return (CettaPrimeRegularKernelPreparedExpectedResultV1){
            .status = complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                               : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            .reason = complete ? "outside-intrinsic-expected"
                               : "intrinsic-scope-budget",
        };
    CettaPrimeRegularKernelStatus formed = regular_ordinary_type(
        arena, context, expected, budget, &reason, NULL);
    if (formed != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelPreparedExpectedResultV1){
            .status = formed,
            .reason = reason,
        };
    CettaPrimeRegularKernelPreparedExpectedV1 *prepared = arena_alloc(
        arena, sizeof(*prepared));
    prepared->context = context;
    prepared->expected = expected;
    prepared->context_length = length;
    return (CettaPrimeRegularKernelPreparedExpectedResultV1){
        .status = CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
        .prepared = prepared,
    };
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_check_prepared_intrinsic_v1(
    Arena *arena, const CettaPrimeRegularKernelPreparedExpectedV1 *prepared,
    Atom *term, CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !prepared || !term || !budget)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "invalid-prepared-intrinsic-input");
    bool complete = true;
    if (!regular_intrinsic_scope_check(
            term, prepared->context_length, budget, &complete))
        return regular_result(
            complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                     : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            NULL, complete ? "outside-intrinsic-term"
                           : "intrinsic-scope-budget");
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus checked = regular_check_term(
        arena, prepared->context, term, prepared->expected, budget, &reason,
        NULL);
    return regular_result(
        checked,
        checked == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            ? prepared->expected : NULL,
        reason);
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_check_intrinsic(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !term || !expected || !budget)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "invalid-intrinsic-check-input");

    CettaPrimeRegularKernelPreparedExpectedResultV1 prepared =
        cetta_prime_regular_kernel_prepare_intrinsic_expected_v1(
            arena, context, expected, budget);
    if (prepared.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(prepared.status, NULL, prepared.reason);
    return cetta_prime_regular_kernel_check_prepared_intrinsic_v1(
        arena, prepared.prepared, term, budget);
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_synth_intrinsic_v1(
    Arena *arena, Atom *context, Atom *term,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !term || !budget)
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "invalid-intrinsic-synthesis-input");
    uint64_t context_length = 0u;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus context_status = regular_context_valid(
        arena, context, budget, &context_length, &reason, NULL);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(context_status, NULL, reason);
    bool complete = true;
    if (!regular_intrinsic_scope_check(
            term, context_length, budget, &complete))
        return regular_result(
            complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                     : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            NULL, complete ? "outside-intrinsic-term"
                           : "intrinsic-scope-budget");
    bool presenting = g_regular_present_types;
    g_regular_present_types = true;
    PrimeRegularKernelInfer inferred = regular_infer(
        arena, context, term, budget, NULL);
    g_regular_present_types = presenting;
    return regular_result(
        inferred.status, inferred.type, inferred.reason);
}

CettaPrimeRegularKernelNormalFormV1
cetta_prime_regular_kernel_normalize_intrinsic_v1(
    Arena *arena, Atom *context, Atom *term,
    CettaPrimeRegularKernelBudget *budget) {
    CettaPrimeRegularKernelResult source =
        cetta_prime_regular_kernel_synth_intrinsic_v1(
            arena, context, term, budget);
    if (source.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelNormalFormV1){
            budget && budget->limited && budget->remaining == 0u
                ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED : source.status,
            NULL, NULL, NULL, source.reason};
    PrimeRegularKernelNormal normal = regular_normalize(arena, term, budget);
    if (normal.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
        /* Structural helpers can fail after spending their final unit.
         * Exhaustion is an incomplete computation, not a type refutation. */
        if (budget->limited && budget->remaining == 0u)
            return (CettaPrimeRegularKernelNormalFormV1){
                CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED, NULL, NULL, NULL,
                "normalization-budget"};
        return (CettaPrimeRegularKernelNormalFormV1){
            normal.status, NULL, NULL, NULL, normal.reason};
    }
    /* The source has already synthesized. Compute its dependent type too:
     * an instantiated codomain can contain Fst(Pair(...)), whose unannotated
     * pair is a checking form rather than a synthesizing form. This does not
     * admit an arbitrary caller-supplied type by normalizing away bad syntax. */
    PrimeRegularKernelNormal normal_type =
        regular_normalize(arena, source.type, budget);
    if (normal_type.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelNormalFormV1){
            budget->limited && budget->remaining == 0u
                ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED : normal_type.status,
            NULL, NULL, NULL, normal_type.reason};
    CettaPrimeRegularKernelResult checked =
        cetta_prime_regular_kernel_check_intrinsic(
            arena, context, normal.term, normal_type.term, budget);
    if (checked.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelNormalFormV1){
            budget->limited && budget->remaining == 0u
                ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED : checked.status,
            NULL, NULL, NULL, checked.reason};
    return (CettaPrimeRegularKernelNormalFormV1){
        CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED, normal.term, normal_type.term,
        source.type, NULL};
}

static CettaPrimeRegularKernelResult
regular_level_instantiation_result(
    CettaPrimeRegularKernelStatus status, const char *reason) {
    return regular_result(status, NULL, reason);
}

static CettaPrimeRegularKernelFormedSchemaV1 regular_formed_schema_result(
    CettaPrimeRegularKernelStatus status, Atom *term,
    const char *reason) {
    return (CettaPrimeRegularKernelFormedSchemaV1){
        .status = status,
        .term = term,
        .reason = reason,
    };
}

static CettaPrimeRegularKernelResult
regular_level_instantiation_substitution_failure(
    const CettaPrimeRegularKernelBudget *budget) {
    return regular_level_instantiation_result(
        budget && budget->limited && budget->remaining == 0u
            ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
            : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
        budget && budget->limited && budget->remaining == 0u
            ? "level-instantiation-budget"
            : "level-instantiation-substitution-failed");
}

/* Whether the search for the least instance is over after a round.  A round
 * is one search pass, which raises the parameters as the judgment demands,
 * and the judgment at the instance it reached.  The round is the last one
 * when the judgment holds there, when the engine gave no verdict, or when
 * the pass raised nothing: then every comparison of the pass was made at
 * the instance itself.  Otherwise a comparison made before a later raise is
 * out of date, and the search goes on from the assignment it reached; every
 * raise is forced, so the assignment stays below every instance at which
 * the judgment holds (`Below.passes`). */
static bool regular_level_search_over(
    CettaPrimeRegularKernelStatus status,
    const PrimeRegularLevelInstantiation *instantiation, size_t raises) {
    return status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED ||
           status == CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED ||
           status == CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE ||
           instantiation->raises == raises;
}

/* More rounds than there are parameters, and two: the raises feed one
 * another without end, as for a level that must exceed itself. */
static bool regular_level_search_exhausted(
    const PrimeRegularLevelInstantiation *instantiation, size_t round) {
    return round > instantiation->count + 1u;
}

static CettaPrimeRegularKernelResult
regular_synth_or_normalize_instantiating_levels(
    Arena *arena, Atom *context, Atom *term,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget,
    CettaPrimeRegularKernelNormalFormV1 *normal) {
    if (!arena || !context || !term || !budget)
        return regular_level_instantiation_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            "invalid-level-instantiating-synthesis-input");
    if (parameter_count == 0u && normal) {
        *normal = cetta_prime_regular_kernel_normalize_intrinsic_v1(
            arena, context, term, budget);
        return regular_result(normal->status, normal->type, normal->reason);
    }
    if (parameter_count == 0u)
        return cetta_prime_regular_kernel_synth_intrinsic_v1(
            arena, context, term, budget);

    PrimeRegularLevelInstantiation instantiation;
    if (!regular_level_instantiation_init(
            arena, parameters, parameter_count, &instantiation))
        return regular_level_instantiation_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            "invalid-level-instantiation-parameters");

    for (size_t round = 0u;; round++) {
        size_t raises = instantiation.raises;
        uint64_t context_length = 0u;
        const char *reason = NULL;
        CettaPrimeRegularKernelStatus context_status = regular_context_valid(
            arena, context, budget, &context_length, &reason, &instantiation);
        if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_level_instantiation_result(context_status, reason);
        bool complete = true;
        if (!regular_intrinsic_scope_check(
                term, context_length, budget, &complete))
            return regular_level_instantiation_result(
                complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                         : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                complete ? "outside-intrinsic-term"
                         : "intrinsic-scope-budget");
        PrimeRegularKernelInfer proposed = regular_infer(
            arena, context, term, budget, &instantiation);
        if (proposed.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_result(
                proposed.status, proposed.type, proposed.reason);
        if (!regular_level_instantiation_default_zero(arena, &instantiation))
            return regular_level_instantiation_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                "level-instantiation-default-failed");

        complete = true;
        Atom *instantiated_context = regular_term_apply_level_instantiation(
            arena, context, &instantiation, budget, &complete);
        instantiated_context = complete && instantiated_context
            ? regular_context_deduplicate_declarations(
                  arena, instantiated_context, budget, &complete)
            : NULL;
        Atom *instantiated_term = complete
            ? regular_term_apply_level_instantiation(
                  arena, term, &instantiation, budget, &complete)
            : NULL;
        if (!complete || !instantiated_context || !instantiated_term)
            return regular_level_instantiation_substitution_failure(budget);
        CettaPrimeRegularKernelResult result =
            cetta_prime_regular_kernel_synth_intrinsic_v1(
                arena, instantiated_context, instantiated_term, budget);
        if (regular_level_search_over(result.status, &instantiation, raises)) {
            if (normal && result.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) {
                *normal = cetta_prime_regular_kernel_normalize_intrinsic_v1(
                    arena, instantiated_context, instantiated_term, budget);
                return regular_result(normal->status, normal->type, normal->reason);
            }
            return result;
        }
        if (regular_level_search_exhausted(&instantiation, round))
            return regular_level_instantiation_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
                "level-instantiation-does-not-settle");
    }
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_synth_intrinsic_instantiating_levels_v1(
    Arena *arena, Atom *context, Atom *term,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    return regular_synth_or_normalize_instantiating_levels(
        arena, context, term, parameters, parameter_count, budget, NULL);
}

CettaPrimeRegularKernelNormalFormV1
cetta_prime_regular_kernel_normalize_intrinsic_instantiating_levels_v1(
    Arena *arena, Atom *context, Atom *term,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    CettaPrimeRegularKernelNormalFormV1 normal = {0};
    CettaPrimeRegularKernelResult result =
        regular_synth_or_normalize_instantiating_levels(
            arena, context, term, parameters, parameter_count, budget, &normal);
    if (result.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelNormalFormV1){
            result.status, NULL, NULL, NULL, result.reason};
    return normal;
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_check_intrinsic_instantiating_levels_v1(
    Arena *arena, Atom *context, Atom *term, Atom *expected,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !term || !expected || !budget)
        return regular_level_instantiation_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            "invalid-level-instantiating-check-input");
    if (parameter_count == 0u)
        return cetta_prime_regular_kernel_check_intrinsic(
            arena, context, term, expected, budget);

    PrimeRegularLevelInstantiation instantiation;
    if (!regular_level_instantiation_init(
            arena, parameters, parameter_count, &instantiation))
        return regular_level_instantiation_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            "invalid-level-instantiation-parameters");
    for (size_t round = 0u;; round++) {
        size_t raises = instantiation.raises;
        uint64_t context_length = 0u;
        const char *reason = NULL;
        CettaPrimeRegularKernelStatus status = regular_context_valid(
            arena, context, budget, &context_length, &reason, &instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_level_instantiation_result(status, reason);
        bool complete = true;
        if (!regular_intrinsic_scope_check(
                expected, context_length, budget, &complete) ||
            !regular_intrinsic_scope_check(
                term, context_length, budget, &complete))
            return regular_level_instantiation_result(
                complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                         : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                complete ? "outside-intrinsic-check"
                         : "intrinsic-scope-budget");
        status = regular_ordinary_type(
            arena, context, expected, budget, &reason, &instantiation);
        if (status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            status = regular_check_term(
                arena, context, term, expected, budget, &reason,
                &instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_level_instantiation_result(status, reason);
        if (!regular_level_instantiation_default_zero(arena, &instantiation))
            return regular_level_instantiation_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                "level-instantiation-default-failed");

        complete = true;
        Atom *instantiated_context = regular_term_apply_level_instantiation(
            arena, context, &instantiation, budget, &complete);
        instantiated_context = complete && instantiated_context
            ? regular_context_deduplicate_declarations(
                  arena, instantiated_context, budget, &complete)
            : NULL;
        Atom *instantiated_term = complete
            ? regular_term_apply_level_instantiation(
                  arena, term, &instantiation, budget, &complete)
            : NULL;
        Atom *instantiated_expected = complete
            ? regular_term_apply_level_instantiation(
                  arena, expected, &instantiation, budget, &complete)
            : NULL;
        if (!complete || !instantiated_context || !instantiated_term ||
            !instantiated_expected)
            return regular_level_instantiation_substitution_failure(budget);
        CettaPrimeRegularKernelResult result =
            cetta_prime_regular_kernel_check_intrinsic(
                arena, instantiated_context, instantiated_term,
                instantiated_expected, budget);
        if (regular_level_search_over(result.status, &instantiation, raises))
            return result;
        if (regular_level_search_exhausted(&instantiation, round))
            return regular_level_instantiation_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
                "level-instantiation-does-not-settle");
    }
}

CettaPrimeRegularKernelFormedSchemaV1
cetta_prime_regular_kernel_form_intrinsic_level_schema_v1(
    Arena *arena, Atom *context, Atom *expected,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !expected || !budget)
        return regular_formed_schema_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            NULL,
            "invalid-level-instantiating-formation-input");

    PrimeRegularLevelInstantiation storage = {0};
    PrimeRegularLevelInstantiation *instantiation = NULL;
    if (parameter_count != 0u) {
        if (!regular_level_instantiation_init(
                arena, parameters, parameter_count, &storage))
            return regular_formed_schema_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
                "invalid-level-instantiation-parameters");
        instantiation = &storage;
    }
    for (size_t round = 0u;; round++) {
        size_t raises = instantiation ? instantiation->raises : 0u;
        uint64_t context_length = 0u;
        const char *reason = NULL;
        CettaPrimeRegularKernelStatus status = regular_context_valid(
            arena, context, budget, &context_length, &reason, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_formed_schema_result(status, NULL, reason);
        bool complete = true;
        if (!regular_intrinsic_scope_check(
                expected, context_length, budget, &complete))
            return regular_formed_schema_result(
                complete ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                         : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                NULL,
                complete ? "outside-intrinsic-expected"
                         : "intrinsic-scope-budget");
        status = regular_ordinary_type(
            arena, context, expected, budget, &reason, instantiation);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return regular_formed_schema_result(status, NULL, reason);
        if (instantiation &&
            !regular_level_instantiation_default_zero(arena, instantiation))
            return regular_formed_schema_result(
                CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                NULL,
                "level-instantiation-default-failed");

        Atom *instantiated_context = context;
        Atom *instantiated_expected = expected;
        if (instantiation) {
            complete = true;
            instantiated_context = regular_term_apply_level_instantiation(
                arena, context, instantiation, budget, &complete);
            instantiated_context = complete && instantiated_context
                ? regular_context_deduplicate_declarations(
                      arena, instantiated_context, budget, &complete)
                : NULL;
            instantiated_expected = complete
                ? regular_term_apply_level_instantiation(
                      arena, expected, instantiation, budget, &complete)
                : NULL;
        }
        if (!complete || !instantiated_context || !instantiated_expected)
            return regular_formed_schema_result(
                budget && budget->limited && budget->remaining == 0u
                    ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
                    : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                NULL,
                budget && budget->limited && budget->remaining == 0u
                    ? "level-instantiation-budget"
                    : "level-instantiation-substitution-failed");
        CettaPrimeRegularKernelPreparedExpectedResultV1 replay =
            cetta_prime_regular_kernel_prepare_intrinsic_expected_v1(
                arena, instantiated_context, instantiated_expected, budget);
        if (!instantiation ||
            regular_level_search_over(replay.status, instantiation, raises))
            return regular_formed_schema_result(
                replay.status,
                replay.status == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
                    ? instantiated_expected : NULL,
                replay.reason);
        if (regular_level_search_exhausted(instantiation, round))
            return regular_formed_schema_result(
                CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS, NULL,
                "level-instantiation-does-not-settle");
    }
}

CettaPrimeRegularKernelResult
cetta_prime_regular_kernel_form_intrinsic_instantiating_levels_v1(
    Arena *arena, Atom *context, Atom *expected,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    CettaPrimeRegularKernelFormedSchemaV1 formed =
        cetta_prime_regular_kernel_form_intrinsic_level_schema_v1(
            arena, context, expected, parameters, parameter_count,
            budget);
    return regular_level_instantiation_result(formed.status, formed.reason);
}

static CettaPrimeRegularKernelStatus regular_prepare_scoped(
    Arena *arena, Atom *scoped, Atom **context_out, Atom **term_out,
    uint64_t *length_out, CettaPrimeRegularKernelBudget *budget,
    const char **reason_out) {
    uint64_t length = 0u;
    Atom *context = NULL;
    Atom *term = NULL;
    CettaPrimeRegularKernelStatus syntax_status = regular_classify_scoped_syntax(
        scoped, NULL, &context, &term, &length, budget, reason_out);
    if (syntax_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return syntax_status;

    uint64_t semantic_length = 0u;
    CettaPrimeRegularKernelStatus context_status = regular_context_valid(
        arena, context, budget, &semantic_length, reason_out, NULL);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return context_status;
    if (semantic_length != length) {
        if (reason_out) *reason_out = "context-length-engine-mismatch";
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    }
    if (context_out) *context_out = context;
    if (term_out) *term_out = term;
    if (length_out) *length_out = length;
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_synth(
    Arena *arena, Atom *scoped, CettaPrimeRegularKernelBudget *budget) {
    Atom *context = NULL;
    Atom *term = NULL;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus prepared = regular_prepare_scoped(
        arena, scoped, &context, &term, NULL, budget, &reason);
    if (prepared != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(prepared, NULL, reason);
    bool presenting = g_regular_present_types;
    g_regular_present_types = true;
    PrimeRegularKernelInfer inferred = regular_infer(
        arena, context, term, budget, NULL);
    g_regular_present_types = presenting;
    return regular_result(inferred.status, inferred.type, inferred.reason);
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_check(
    Arena *arena, Atom *scoped, Atom *expected,
    CettaPrimeRegularKernelBudget *budget) {
    Atom *context = NULL;
    Atom *term = NULL;
    uint64_t length = 0u;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus syntax_status = regular_classify_scoped_syntax(
        scoped, expected, &context, &term, &length, budget, &reason);
    if (syntax_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(syntax_status, NULL, reason);
    uint64_t semantic_length = 0u;
    CettaPrimeRegularKernelStatus context_status = regular_context_valid(
        arena, context, budget, &semantic_length, &reason, NULL);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(context_status, NULL, reason);
    if (semantic_length != length) {
        return regular_result(
            CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE, NULL,
            "context-length-engine-mismatch");
    }
    CettaPrimeRegularKernelStatus formed = regular_ordinary_type(
        arena, context, expected, budget, &reason, NULL);
    if (formed != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return regular_result(formed, NULL, reason);
    CettaPrimeRegularKernelStatus checked = regular_check_term(
        arena, context, term, expected, budget, &reason, NULL);
    return regular_result(checked, checked == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
        ? expected : NULL, reason);
}

/* Two contexts are equal when they have the same shape, the same
 * declarations and equal types entry by entry, each compared in the context
 * before it. */
static CettaPrimeRegularKernelStatus regular_conv_contexts(
    Arena *arena, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget, bool *equal_out,
    const char **reason_out, PrimeRegularLevelInstantiation *instantiation) {
    *equal_out = false;
    if (!regular_spend(budget)) {
        if (reason_out) *reason_out = "conversion-comparison-budget";
        return CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED;
    }
    if (atom_eq(left, right)) {
        *equal_out = true;
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    }
    if (regular_expr(left, "PrimeCtxDecl", 4u) &&
        regular_expr(right, "PrimeCtxDecl", 4u)) {
        if (!atom_eq(left->expr.elems[1], right->expr.elems[1]) ||
            !atom_eq(left->expr.elems[2], right->expr.elems[2]))
            return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
        return regular_conv_contexts(
            arena, left->expr.elems[3], right->expr.elems[3], budget,
            equal_out, reason_out, instantiation);
    }
    if (!regular_expr(left, "PrimeCtxCons", 3u) ||
        !regular_expr(right, "PrimeCtxCons", 3u))
        return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
    bool rest_equal = false;
    CettaPrimeRegularKernelStatus status = regular_conv_contexts(
        arena, left->expr.elems[2], right->expr.elems[2], budget,
        &rest_equal, reason_out, instantiation);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED || !rest_equal)
        return status;
    return regular_conv_types(
        arena, left->expr.elems[2], left->expr.elems[1], right->expr.elems[1],
        budget, equal_out, reason_out, instantiation);
}

/* The conversion question while level parameters are being solved.  Only
 * what every instance with the two terms equal satisfies is asked of the
 * parameters, so that what they hold stays below every such instance
 * (Mettapedia, TypeTheory/UniverseLevel/LeastInstance.lean, `Below.step`).
 *   Two terms equal at a common type have synthesized types with a common
 *   upper bound.  That asks for equal domains of function types and for
 *   nothing of universes in result position, so the types are tested for
 *   apartness and never made equal: a parameter that the typing fixes is
 *   not raised to bring one synthesized universe up to the other.
 *   The terms are then compared at the left type.  A comparison at a type
 *   reads the type's formers and domains and no level in result position,
 *   and those are the same in every common upper bound.
 * The trials of the fixed-level decision (equal synthesized types, one side
 * at the other's type) are not made here: each is sufficient and none is
 * necessary, and a raise made for one would not be forced. */
static CettaPrimeRegularKernelConversionDecision
regular_decide_conversion_solving_levels(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    PrimeRegularKernelInfer left_type, PrimeRegularKernelInfer right_type,
    CettaPrimeRegularKernelBudget *budget,
    PrimeRegularLevelInstantiation *instantiation) {
    const char *reason = NULL;
    if (regular_principal(left_type) && regular_principal(right_type)) {
        bool apart = false;
        CettaPrimeRegularKernelStatus separated = regular_types_apart(
            arena, context, left_type.type, right_type.type, budget, &apart,
            &reason, instantiation);
        if (separated != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = separated,
                .operands_admitted = true,
                .left_type = left_type.type,
                .right_type = right_type.type,
                .reason = reason,
            };
        if (apart)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = CETTA_PRIME_REGULAR_KERNEL_REFUTED,
                .operands_admitted = true,
                .left_type = left_type.type,
                .right_type = right_type.type,
                .reason = "conversion-type-mismatch",
            };
    }
    bool equal = false;
    CettaPrimeRegularKernelStatus converted = regular_conv_at(
        arena, context, left, right, left_type.type, budget, &equal, &reason,
        instantiation);
    if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = converted,
            .operands_admitted = true,
            .left_type = left_type.type,
            .right_type = right_type.type,
            .reason = reason,
        };
    return (CettaPrimeRegularKernelConversionDecision){
        .status = equal ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            : (regular_unrelated_refuted(left_type, right_type) &&
                 !regular_mentions_guarded(left) && !regular_mentions_guarded(right))
                ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
        .operands_admitted = true,
        .equal = equal,
        .left_type = left_type.type,
        .right_type = right_type.type,
        .reason = equal ? NULL : "not-convertible",
    };
}

static CettaPrimeRegularKernelConversionDecision
regular_decide_prepared_conversion(
    Arena *arena, Atom *left_context, Atom *left,
    Atom *right_context, Atom *right,
    CettaPrimeRegularKernelBudget *budget,
    PrimeRegularLevelInstantiation *instantiation) {
    const char *reason = NULL;
    if (!atom_eq(left_context, right_context)) {
        /* Contexts spelled differently may still be equal.  Terms of
         * contexts that are not equal are not compared: the judgment is not
         * posed, so nothing is refuted. */
        bool same = false;
        CettaPrimeRegularKernelStatus contexts = regular_conv_contexts(
            arena, left_context, right_context, budget, &same, &reason,
            instantiation);
        if (contexts != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = contexts,
                .reason = reason,
            };
        if (!same)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
                .operands_admitted = true,
                .reason = "conversion-context-mismatch",
            };
    }

    Atom *left_inferred_type = NULL;
    Atom *right_inferred_type = NULL;
    PrimeRegularKernelInfer left_type = regular_infer(
        arena, left_context, left, budget, instantiation);
    if (left_type.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = left_type.status,
            .reason = left_type.reason,
        };
    PrimeRegularKernelInfer right_type = regular_infer(
        arena, right_context, right, budget, instantiation);
    if (right_type.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = right_type.status,
            .left_type = left_type.type,
            .reason = right_type.reason,
        };
    left_inferred_type = left_type.type;
    right_inferred_type = right_type.type;
    if (instantiation)
        return regular_decide_conversion_solving_levels(
            arena, left_context, left, right, left_type, right_type, budget,
            instantiation);
    bool types_equal = false;
    CettaPrimeRegularKernelStatus type_conversion = regular_conv_types(
        arena, left_context, left_type.type, right_type.type, budget,
        &types_equal, &reason, NULL);
    if (type_conversion != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = type_conversion,
            .operands_admitted = true,
            .left_type = left_inferred_type,
            .right_type = right_inferred_type,
            .reason = reason,
        };
    if (!types_equal) {
        /* Two types synthesized in different universes lie together in the
         * larger one, by cumulativity, and equality of types does not depend
         * on the universe it is stated in: compare them as types. */
        PrimeRegularKernelNormal left_sort = regular_whnf(
            arena, left_inferred_type, budget);
        PrimeRegularKernelNormal right_sort = left_sort.status ==
                CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            ? regular_whnf(arena, right_inferred_type, budget)
            : left_sort;
        if (right_sort.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = right_sort.status,
                .operands_admitted = true,
                .left_type = left_inferred_type,
                .right_type = right_inferred_type,
                .reason = right_sort.reason,
            };
        if (regular_is_sort(left_sort.term) && regular_is_sort(right_sort.term)) {
            bool equal_types = false;
            CettaPrimeRegularKernelStatus as_types = regular_conv_types(
                arena, left_context, left, right, budget, &equal_types,
                &reason, NULL);
            if (as_types != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = as_types,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = reason,
                };
            return (CettaPrimeRegularKernelConversionDecision){
                .status = equal_types ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
                    : (regular_unrelated_refuted(left_type, right_type) &&
                 !regular_mentions_guarded(left) && !regular_mentions_guarded(right))
                        ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                        : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
                .operands_admitted = true,
                .equal = equal_types,
                .left_type = left_inferred_type,
                .right_type = right_inferred_type,
                .reason = equal_types ? NULL : "not-convertible",
            };
        }
        /* Terms whose principal synthesized types have no common upper bound
         * are equal at no type (`Synth.not_equal_types`).  Distinct principal
         * types alone do not suffice: a family into `Sort 0` and one into
         * `Sort 1` over one domain are both terms of the latter's type. */
        if (regular_principal(left_type) && regular_principal(right_type)) {
            bool apart = false;
            CettaPrimeRegularKernelStatus separated = regular_types_apart(
                arena, left_context, left_inferred_type, right_inferred_type,
                budget, &apart, &reason, NULL);
            if (separated == CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED ||
                separated == CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = separated,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = reason,
                };
            if (separated == CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED && apart)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = CETTA_PRIME_REGULAR_KERNEL_REFUTED,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = "conversion-type-mismatch",
                };
        }
        /* One side may also have the other's synthesized type.  If it checks
         * there, the two are compared there: equality there is equality at a
         * common type.  When that type is principal for the other side,
         * inequality there is inequality at every type, since a comparison at
         * a larger type, of terms of the principal type, is a comparison at
         * the principal type (`not_equal_of_unrelated`,
         * `Algorithmic.terms_down`). */
        for (int side = 0; side < 2; ++side) {
            Atom *subject = side == 0 ? left : right;
            Atom *common = side == 0 ? right_inferred_type : left_inferred_type;
            bool common_principal = side == 0 ? regular_principal(right_type)
                                              : regular_principal(left_type);
            const char *common_reason = NULL;
            CettaPrimeRegularKernelStatus fits = regular_check_term(
                arena, left_context, subject, common, budget,
                &common_reason, NULL);
            if (fits == CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED ||
                fits == CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = fits,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = common_reason,
                };
            if (fits != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) continue;
            bool equal_at_common = false;
            CettaPrimeRegularKernelStatus compared = regular_conv_at(
                arena, left_context, left, right, common, budget,
                &equal_at_common, &reason, NULL);
            if (compared != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = compared,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = reason,
                };
            if (equal_at_common)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED,
                    .operands_admitted = true,
                    .equal = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                };
            if (common_principal && !regular_mentions_guarded(left) &&
                !regular_mentions_guarded(right))
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = CETTA_PRIME_REGULAR_KERNEL_REFUTED,
                    .operands_admitted = true,
                    .left_type = left_inferred_type,
                    .right_type = right_inferred_type,
                    .reason = "not-convertible",
                };
        }
        return (CettaPrimeRegularKernelConversionDecision){
            .status = CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
            .operands_admitted = true,
            .left_type = left_inferred_type,
            .right_type = right_inferred_type,
            .reason = "conversion-type-mismatch",
        };
    }

    bool equal = false;
    CettaPrimeRegularKernelStatus converted = regular_conv_at(
        arena, left_context, left, right, left_type.type, budget, &equal,
        &reason, NULL);
    if (converted != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = converted,
            .operands_admitted = true,
            .left_type = left_inferred_type,
            .right_type = right_inferred_type,
            .reason = reason,
        };
    return (CettaPrimeRegularKernelConversionDecision){
        .status = equal ? CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED
            : (regular_unrelated_refuted(left_type, right_type) &&
                 !regular_mentions_guarded(left) && !regular_mentions_guarded(right))
                ? CETTA_PRIME_REGULAR_KERNEL_REFUTED
                : CETTA_PRIME_REGULAR_KERNEL_UNDECIDED,
        .operands_admitted = true,
        .equal = equal,
        .left_type = left_inferred_type,
        .right_type = right_inferred_type,
        .reason = equal ? NULL : "not-convertible",
    };
}

CettaPrimeRegularKernelConversionDecision
cetta_prime_regular_kernel_decide_conversion(
    Arena *arena, Atom *left_scoped, Atom *right_scoped,
    CettaPrimeRegularKernelBudget *budget) {
    Atom *left_context = NULL;
    Atom *left = NULL;
    Atom *right_context = NULL;
    Atom *right = NULL;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus left_prepared = regular_prepare_scoped(
        arena, left_scoped, &left_context, &left, NULL, budget, &reason);
    if (left_prepared != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = left_prepared,
            .reason = reason,
        };
    CettaPrimeRegularKernelStatus right_prepared = regular_prepare_scoped(
        arena, right_scoped, &right_context, &right, NULL, budget, &reason);
    if (right_prepared != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = right_prepared,
            .reason = reason,
        };
    return regular_decide_prepared_conversion(
        arena, left_context, left, right_context, right, budget, NULL);
}

CettaPrimeRegularKernelConversionDecision
cetta_prime_regular_kernel_decide_intrinsic_conversion_v1(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !left || !right || !budget)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            .reason = "invalid-intrinsic-conversion-input",
        };
    uint64_t context_length = 0u;
    const char *reason = NULL;
    CettaPrimeRegularKernelStatus context_status = regular_context_valid(
        arena, context, budget, &context_length, &reason, NULL);
    if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = context_status,
            .reason = reason,
        };
    bool left_complete = true;
    if (!regular_intrinsic_scope_check(
            left, context_length, budget, &left_complete))
        return (CettaPrimeRegularKernelConversionDecision){
            .status = left_complete
                ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            .reason = left_complete ? "outside-intrinsic-left"
                                    : "intrinsic-conversion-budget",
        };
    bool right_complete = true;
    if (!regular_intrinsic_scope_check(
            right, context_length, budget, &right_complete))
        return (CettaPrimeRegularKernelConversionDecision){
            .status = right_complete
                ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
            .reason = right_complete ? "outside-intrinsic-right"
                                     : "intrinsic-conversion-budget",
        };
    return regular_decide_prepared_conversion(
        arena, context, left, context, right, budget, NULL);
}

CettaPrimeRegularKernelConversionDecision
cetta_prime_regular_kernel_decide_intrinsic_conversion_instantiating_levels_v1(
    Arena *arena, Atom *context, Atom *left, Atom *right,
    const uint64_t *parameters, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget) {
    if (!arena || !context || !left || !right || !budget)
        return (CettaPrimeRegularKernelConversionDecision){
            .status = CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            .reason = "invalid-level-instantiating-conversion-input",
        };
    if (parameter_count == 0u)
        return cetta_prime_regular_kernel_decide_intrinsic_conversion_v1(
            arena, context, left, right, budget);

    PrimeRegularLevelInstantiation instantiation;
    if (!regular_level_instantiation_init(
            arena, parameters, parameter_count, &instantiation))
        return (CettaPrimeRegularKernelConversionDecision){
            .status = CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
            .reason = "invalid-level-instantiation-parameters",
        };
    for (size_t round = 0u;; round++) {
        size_t raises = instantiation.raises;
        uint64_t context_length = 0u;
        const char *reason = NULL;
        CettaPrimeRegularKernelStatus context_status = regular_context_valid(
            arena, context, budget, &context_length, &reason, &instantiation);
        if (context_status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = context_status,
                .reason = reason,
            };
        bool complete = true;
        if (!regular_intrinsic_scope_check(
                left, context_length, budget, &complete) ||
            !regular_intrinsic_scope_check(
                right, context_length, budget, &complete))
            return (CettaPrimeRegularKernelConversionDecision){
                .status = complete
                    ? CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS
                    : CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED,
                .reason = complete ? "outside-intrinsic-conversion"
                                   : "intrinsic-conversion-budget",
            };

        CettaPrimeRegularKernelConversionDecision proposed =
            regular_decide_prepared_conversion(
                arena, context, left, context, right, budget, &instantiation);
        if (proposed.status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED &&
            proposed.status != CETTA_PRIME_REGULAR_KERNEL_REFUTED)
            return proposed;
        if (!regular_level_instantiation_default_zero(arena, &instantiation))
            return (CettaPrimeRegularKernelConversionDecision){
                .status = CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                .reason = "level-instantiation-default-failed",
            };

        complete = true;
        Atom *instantiated_context = regular_term_apply_level_instantiation(
            arena, context, &instantiation, budget, &complete);
        instantiated_context = complete && instantiated_context
            ? regular_context_deduplicate_declarations(
                  arena, instantiated_context, budget, &complete)
            : NULL;
        Atom *instantiated_left = complete
            ? regular_term_apply_level_instantiation(
                  arena, left, &instantiation, budget, &complete)
            : NULL;
        Atom *instantiated_right = complete
            ? regular_term_apply_level_instantiation(
                  arena, right, &instantiation, budget, &complete)
            : NULL;
        if (!complete || !instantiated_context || !instantiated_left ||
            !instantiated_right)
            return (CettaPrimeRegularKernelConversionDecision){
                .status = budget->limited && budget->remaining == 0u
                    ? CETTA_PRIME_REGULAR_KERNEL_BUDGET_EXHAUSTED
                    : CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE,
                .reason = budget->limited && budget->remaining == 0u
                    ? "level-instantiation-budget"
                    : "level-instantiation-substitution-failed",
            };
        CettaPrimeRegularKernelConversionDecision decision =
            cetta_prime_regular_kernel_decide_intrinsic_conversion_v1(
                arena, instantiated_context, instantiated_left,
                instantiated_right, budget);
        if (regular_level_search_over(
                decision.status, &instantiation, raises)) {
            /* The instance found is below every instance at which the two
             * terms are equal.  That they are unequal at it refutes the
             * question only when the search refuted it from what every
             * instance needs; otherwise a larger instance may have them
             * equal, and the question stays open. */
            if (decision.status == CETTA_PRIME_REGULAR_KERNEL_REFUTED &&
                proposed.status != CETTA_PRIME_REGULAR_KERNEL_REFUTED)
                return (CettaPrimeRegularKernelConversionDecision){
                    .status = CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
                    .operands_admitted = decision.operands_admitted,
                    .left_type = decision.left_type,
                    .right_type = decision.right_type,
                    .reason = "conversion-refuted-at-least-instance-only",
                };
            return decision;
        }
        if (regular_level_search_exhausted(&instantiation, round))
            return (CettaPrimeRegularKernelConversionDecision){
                .status = CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS,
                .reason = "level-instantiation-does-not-settle",
            };
    }
}

CettaPrimeRegularKernelStatus
cetta_prime_regular_kernel_raise_level_parameters_v1(
    Arena *arena, Atom *level, Atom *bound,
    const uint64_t *parameters, Atom **assignments, size_t parameter_count,
    CettaPrimeRegularKernelBudget *budget, bool *outside_out) {
    if (!arena || !level || !bound || !budget || !outside_out ||
        (parameter_count != 0u && (!parameters || !assignments)))
        return CETTA_PRIME_REGULAR_KERNEL_ENGINE_FAILURE;
    PrimeRegularLevelInstantiation instantiation = {
        .parameters = parameters,
        .assignments = assignments,
        .count = parameter_count,
    };
    const char *reason = NULL;
    PrimeRegularLevelRaise found = PRIME_REGULAR_LEVEL_RAISED;
    *outside_out = false;
    CettaPrimeRegularKernelStatus status =
        regular_level_raise_instantiation_parameters(
            arena, level, bound, &instantiation, budget, &found, &reason);
    if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
    if (found == PRIME_REGULAR_LEVEL_RAISE_UNREACHABLE)
        return CETTA_PRIME_REGULAR_KERNEL_REFUTED;
    *outside_out = found == PRIME_REGULAR_LEVEL_RAISE_OUTSIDE;
    if (*outside_out) return status;
    for (size_t index = 0u; index < parameter_count; index++) {
        if (!assignments[index]) continue;
        const CettaPrimeLevelV1 *held = NULL;
        CettaPrimeLevelViewV1 view = {0};
        status = regular_decode_level(
            arena, assignments[index], budget, &held, &reason);
        if (status != CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED) return status;
        if (!cetta_prime_level_view_v1(held, &view) ||
            view.parameter_count != 0u)
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
        assignments[index] = view.constant
            ? regular_level_constant_syntax(arena, view.constant)
            : regular_level_zero_syntax(arena);
        if (!assignments[index])
            return CETTA_PRIME_REGULAR_KERNEL_OUT_OF_CLASS;
    }
    return CETTA_PRIME_REGULAR_KERNEL_ESTABLISHED;
}

CettaPrimeRegularKernelResult cetta_prime_regular_kernel_convert(
    Arena *arena, Atom *left_scoped, Atom *right_scoped,
    CettaPrimeRegularKernelBudget *budget) {
    CettaPrimeRegularKernelConversionDecision decision =
        cetta_prime_regular_kernel_decide_conversion(
            arena, left_scoped, right_scoped, budget);
    return regular_result(decision.status, NULL, decision.reason);
}
