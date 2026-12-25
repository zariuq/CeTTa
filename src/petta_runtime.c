#define _GNU_SOURCE
#include "petta_runtime.h"

#include "eval.h"
#include "library.h"
#include "petta_arithmetic.h"
#include "petta_numeric.h"

#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

struct CettaPettaRuntimeState {
    pthread_mutex_t random_mutex;
    bool random_mutex_ready;
    uint64_t random_state;
    const SymbolTable *symbol_table;
    uint64_t symbol_table_instance;
    SymbolId argv;
    SymbolId current_time;
    SymbolId format_time;
    SymbolId random_int;
    SymbolId random_float;
    SymbolId rng_marker;
    bool symbol_facts_ready;
};

typedef enum {
    PETTA_RUNTIME_OP_NONE = 0,
    PETTA_RUNTIME_OP_ARGV,
    PETTA_RUNTIME_OP_CURRENT_TIME,
    PETTA_RUNTIME_OP_FORMAT_TIME,
    PETTA_RUNTIME_OP_RANDOM_INT,
    PETTA_RUNTIME_OP_RANDOM_FLOAT,
} PettaRuntimeOp;

static PettaRuntimeOp petta_runtime_op_by_spelling(SymbolId head) {
    if (g_symbols && head != SYMBOL_ID_NONE) {
        if (symbol_eq_cstr(g_symbols, head, "argv"))
            return PETTA_RUNTIME_OP_ARGV;
        if (symbol_eq_cstr(g_symbols, head, "current-time"))
            return PETTA_RUNTIME_OP_CURRENT_TIME;
        if (symbol_eq_cstr(g_symbols, head, "format-time"))
            return PETTA_RUNTIME_OP_FORMAT_TIME;
        if (symbol_eq_cstr(g_symbols, head, "random-int"))
            return PETTA_RUNTIME_OP_RANDOM_INT;
        if (symbol_eq_cstr(g_symbols, head, "random-float"))
            return PETTA_RUNTIME_OP_RANDOM_FLOAT;
    }
    return PETTA_RUNTIME_OP_NONE;
}

static bool petta_runtime_symbol_facts_current(
    const struct CettaPettaRuntimeState *state) {
    return state && state->symbol_facts_ready && g_symbols &&
           state->symbol_table == g_symbols &&
           state->symbol_table_instance ==
               symbol_table_instance_id(g_symbols);
}

static PettaRuntimeOp petta_runtime_op(
    const CettaLibraryContext *context, SymbolId head) {
    if (!petta_program_language_has_word(head))
        return PETTA_RUNTIME_OP_NONE;
    const struct CettaPettaRuntimeState *state =
        context ? context->petta_runtime : NULL;
    if (!petta_runtime_symbol_facts_current(state))
        return petta_runtime_op_by_spelling(head);
    if (head == state->argv)
        return PETTA_RUNTIME_OP_ARGV;
    if (head == state->current_time)
        return PETTA_RUNTIME_OP_CURRENT_TIME;
    if (head == state->format_time)
        return PETTA_RUNTIME_OP_FORMAT_TIME;
    if (head == state->random_int)
        return PETTA_RUNTIME_OP_RANDOM_INT;
    if (head == state->random_float)
        return PETTA_RUNTIME_OP_RANDOM_FLOAT;
    return PETTA_RUNTIME_OP_NONE;
}

static uint64_t petta_runtime_mix64(uint64_t value) {
    value ^= value >> 30u;
    value *= UINT64_C(0xbf58476d1ce4e5b9);
    value ^= value >> 27u;
    value *= UINT64_C(0x94d049bb133111eb);
    value ^= value >> 31u;
    return value;
}

static uint64_t petta_runtime_initial_seed(const void *identity) {
    const char *controlled = getenv("CETTA_PETTA_RANDOM_SEED");
    if (controlled && controlled[0] != '\0') {
        char *end = NULL;
        errno = 0;
        uint64_t parsed = strtoull(controlled, &end, 0);
        if (end && *end == '\0' && errno == 0)
            return parsed;
    }
    struct timespec realtime = {0};
    struct timespec monotonic = {0};
    (void)clock_gettime(CLOCK_REALTIME, &realtime);
    (void)clock_gettime(CLOCK_MONOTONIC, &monotonic);
    uint64_t seed = (uint64_t)realtime.tv_sec ^
        ((uint64_t)realtime.tv_nsec << 32u) ^
        (uint64_t)monotonic.tv_sec ^
        ((uint64_t)monotonic.tv_nsec << 1u) ^
        (uint64_t)(uintptr_t)identity ^
        ((uint64_t)(unsigned)getpid() << 17u);
    return petta_runtime_mix64(seed);
}

struct CettaPettaRuntimeState *cetta_petta_runtime_state_new(void) {
    struct CettaPettaRuntimeState *state = calloc(1u, sizeof(*state));
    if (!state)
        return NULL;
    int error = pthread_mutex_init(&state->random_mutex, NULL);
    state->random_mutex_ready = error == 0;
    if (!state->random_mutex_ready) {
        free(state);
        errno = error;
        return NULL;
    }
    state->random_state = petta_runtime_initial_seed(state);
    state->symbol_table = g_symbols;
    state->symbol_table_instance = symbol_table_instance_id(g_symbols);
    if (g_symbols && state->symbol_table_instance != 0u) {
        state->argv = symbol_intern_cstr(g_symbols, "argv");
        state->current_time = symbol_intern_cstr(
            g_symbols, "current-time");
        state->format_time = symbol_intern_cstr(
            g_symbols, "format-time");
        state->random_int = symbol_intern_cstr(
            g_symbols, "random-int");
        state->random_float = symbol_intern_cstr(
            g_symbols, "random-float");
        state->rng_marker = symbol_intern_cstr(g_symbols, "&rng");
        state->symbol_facts_ready =
            state->argv != SYMBOL_ID_NONE &&
            state->current_time != SYMBOL_ID_NONE &&
            state->format_time != SYMBOL_ID_NONE &&
            state->random_int != SYMBOL_ID_NONE &&
            state->random_float != SYMBOL_ID_NONE &&
            state->rng_marker != SYMBOL_ID_NONE;
    }
    return state;
}

void cetta_petta_runtime_state_free(
    struct CettaPettaRuntimeState *state) {
    if (!state)
        return;
    if (state->random_mutex_ready)
        pthread_mutex_destroy(&state->random_mutex);
    free(state);
}

static uint64_t petta_runtime_random_u64(
    struct CettaPettaRuntimeState *state) {
    state->random_state += UINT64_C(0x9e3779b97f4a7c15);
    return petta_runtime_mix64(state->random_state);
}

static uint64_t petta_runtime_random_bounded(
    struct CettaPettaRuntimeState *state, uint64_t bound) {
    if (bound == 0u)
        return petta_runtime_random_u64(state);
    uint64_t threshold = (uint64_t)(0u - bound) % bound;
    for (;;) {
        uint64_t value = petta_runtime_random_u64(state);
        if (value >= threshold)
            return value % bound;
    }
}

bool cetta_random_between(struct CettaPettaRuntimeState *state,
    int64_t minimum, int64_t maximum, int64_t *value) {
    if (!state || !state->random_mutex_ready || !value || minimum > maximum)
        return false;
    pthread_mutex_lock(&state->random_mutex);
    uint64_t bound = (uint64_t)maximum - (uint64_t)minimum + 1u;
    uint64_t offset = petta_runtime_random_bounded(state, bound);
    pthread_mutex_unlock(&state->random_mutex);
    *value = (int64_t)((uint64_t)minimum + offset);
    return true;
}

bool cetta_random_state(struct CettaPettaRuntimeState *state, uint64_t *value) {
    if (!state || !state->random_mutex_ready || !value)
        return false;
    pthread_mutex_lock(&state->random_mutex);
    *value = state->random_state;
    pthread_mutex_unlock(&state->random_mutex);
    return true;
}

bool cetta_random_restart(struct CettaPettaRuntimeState *state, uint64_t value) {
    if (!state || !state->random_mutex_ready)
        return false;
    pthread_mutex_lock(&state->random_mutex);
    state->random_state = value;
    pthread_mutex_unlock(&state->random_mutex);
    return true;
}

static bool petta_runtime_is_rng_marker(
    const CettaLibraryContext *context, const Atom *atom) {
    if (!atom || atom->kind != ATOM_SYMBOL)
        return false;
    const struct CettaPettaRuntimeState *state =
        context ? context->petta_runtime : NULL;
    if (petta_runtime_symbol_facts_current(state))
        return atom_symbol_current_id(atom) == state->rng_marker;
    return atom_symbol_equals_cstr(atom, "&rng");
}

static bool petta_runtime_int64(const Atom *atom, int64_t *value) {
    if (!atom || !value || atom->kind != ATOM_GROUNDED)
        return false;
    if (atom->ground.gkind == GV_INT) {
        *value = atom->ground.ival;
        return true;
    }
#if CETTA_BUILD_WITH_GMP
    if (atom->ground.gkind == GV_BIGINT) {
        mpz_t integer;
        mpz_init(integer);
        bool valid = atom_bigint_get_mpz(atom, integer) &&
            mpz_fits_slong_p(integer);
        if (valid) {
            long narrowed = mpz_get_si(integer);
            *value = (int64_t)narrowed;
            valid = (long)*value == narrowed;
        }
        mpz_clear(integer);
        return valid;
    }
#endif
    return false;
}

static bool petta_runtime_double(const Atom *atom, double *value) {
    if (!atom || !value || atom->kind != ATOM_GROUNDED)
        return false;
    switch (atom->ground.gkind) {
    case GV_INT:
        *value = (double)atom->ground.ival;
        return true;
    case GV_FLOAT:
        *value = atom->ground.fval;
        return true;
#if CETTA_BUILD_WITH_GMP
    case GV_BIGINT: {
        mpz_t integer;
        mpz_init(integer);
        bool valid = atom_bigint_get_mpz(atom, integer);
        if (valid)
            *value = mpz_get_d(integer);
        mpz_clear(integer);
        return valid;
    }
    case GV_RATIONAL: {
        mpq_t rational;
        mpq_init(rational);
        bool valid = atom_rational_get_mpq(atom, rational);
        if (valid)
            *value = mpq_get_d(rational);
        mpq_clear(rational);
        return valid;
    }
#endif
    default:
        return false;
    }
}

static const char *petta_runtime_text(Atom *atom) {
    if (!atom)
        return NULL;
    if (atom->kind == ATOM_SYMBOL)
        return atom_name_cstr(atom);
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING)
        return atom->ground.sval;
    return NULL;
}

bool cetta_wall_time(double *instant) {
    struct timespec now;
    if (!instant || clock_gettime(CLOCK_REALTIME, &now))
        return false;
    *instant = (double)now.tv_sec + (double)now.tv_nsec / 1000000000.0;
    return true;
}

static bool petta_format_time_directive(char directive) {
    return strchr(
        "aAbBcCdDeFgGhHIjklmMnNpPrRStTuUVwWxXyYzZ+", directive) != NULL;
}

static bool petta_format_append(
    char *output, size_t capacity, size_t *length,
    const char *text, size_t text_length) {
    if (!output || !length || !text ||
        text_length >= capacity || *length > capacity - text_length - 1u) {
        return false;
    }
    memcpy(output + *length, text, text_length);
    *length += text_length;
    output[*length] = '\0';
    return true;
}

bool cetta_format_civil_time(
    const char *format, double instant, const struct tm *civil,
    char *output, size_t capacity) {
    if (!format || !isfinite(instant) || !civil || !output || capacity == 0u ||
        instant < -0x1p63 || instant >= 0x1p63)
        return false;
    int64_t seconds = (int64_t)instant;
    size_t length = 0u;
    output[0] = '\0';
    for (size_t index = 0u; format[index] != '\0'; index++) {
        if (format[index] != '%') {
            if (!petta_format_append(
                    output, capacity, &length, format + index, 1u)) {
                return false;
            }
            continue;
        }
        index++;
        if (format[index] == '\0')
            return false;
        if (format[index] == '%') {
            if (!petta_format_append(output, capacity, &length, "%", 1u))
                return false;
            continue;
        }
        if (format[index] == 's') {
            char epoch[64];
            int written = snprintf(
                epoch, sizeof(epoch), "%" PRIdMAX, (intmax_t)seconds);
            if (written <= 0 || (size_t)written >= sizeof(epoch) ||
                !petta_format_append(
                    output, capacity, &length, epoch, (size_t)written)) {
                return false;
            }
            continue;
        }
        if (format[index] == 'f' ||
            (format[index] >= '0' && format[index] <= '9')) {
            size_t precision = 6u;
            if (format[index] != 'f') {
                precision = 0u;
                while (format[index] >= '0' && format[index] <= '9') {
                    if (precision > (capacity - 1u) / 10u)
                        return false;
                    precision = precision * 10u +
                        (size_t)(format[index] - '0');
                    index++;
                }
                if (format[index] != 'f' || precision >= capacity)
                    return false;
            }
            if (precision == 0u)
                continue;
            char fraction[4096];
            if (!cetta_petta_number_format_fraction(
                    fraction, sizeof(fraction), instant, precision) ||
                !petta_format_append(
                    output, capacity, &length, fraction, precision)) {
                return false;
            }
            continue;
        }
        if (format[index] == ':' && format[index + 1u] == 'z') {
            char offset[16];
            size_t written = strftime(offset, sizeof(offset), "%z", civil);
            if (written != 5u ||
                !petta_format_append(output, capacity, &length, offset, 3u) ||
                !petta_format_append(
                    output, capacity, &length, ":", 1u) ||
                !petta_format_append(
                    output, capacity, &length, offset + 3u, 2u)) {
                return false;
            }
            index++;
            continue;
        }
        /* A leading space tells an empty conversion, such as %p in a
         * locale without day periods, from a buffer that is too small. */
        char directive[4] = {' ', '%', '\0', '\0'};
        if (!petta_format_time_directive(format[index]))
            return false;
        directive[2] = format[index] == '+' ? 'c' : format[index];
        char piece[256];
        size_t written = strftime(piece, sizeof(piece), directive, civil);
        if (written == 0u ||
            !petta_format_append(
                output, capacity, &length, piece + 1u, written - 1u)) {
            return false;
        }
    }
    return true;
}

static PeTTaNamedArity petta_runtime_arity(
    CettaExprLen supplied, CettaExprLen minimum,
    CettaExprLen maximum) {
    return (PeTTaNamedArity){
        .known = true,
        .exact = supplied >= minimum && supplied <= maximum,
        .larger = supplied < maximum,
        .smaller = supplied > minimum,
    };
}

/* `git-import!` interned once per symbol-table instance: this authority is
 * consulted on every canonical and prepared PeTTa call, so it must compare
 * identifiers rather than spellings. */
static SymbolId petta_runtime_git_import_symbol(void) {
    static _Thread_local const SymbolTable *table = NULL;
    static _Thread_local uint64_t table_instance_id = 0u;
    static _Thread_local SymbolId symbol = SYMBOL_ID_NONE;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (!g_symbols)
        return SYMBOL_ID_NONE;
    if (table != g_symbols || table_instance_id != instance) {
        table = g_symbols;
        table_instance_id = instance;
        symbol = symbol_intern_cstr(g_symbols, "git-import!");
    }
    return symbol;
}

static SymbolId petta_runtime_static_import_symbol(void) {
    static _Thread_local const SymbolTable *table = NULL;
    static _Thread_local uint64_t table_instance_id = 0u;
    static _Thread_local SymbolId symbol = SYMBOL_ID_NONE;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (!g_symbols)
        return SYMBOL_ID_NONE;
    if (table != g_symbols || table_instance_id != instance) {
        table = g_symbols;
        table_instance_id = instance;
        symbol = symbol_intern_cstr(g_symbols, "static-import!");
    }
    return symbol;
}

PeTTaNamedArity cetta_petta_runtime_named_arity(
    const CettaLibraryContext *context,
    SymbolId head, CettaExprLen supplied) {
    /* Importing lib_import installs one capability-indexed native family.
     * Keep its accepted interval here, at the same named-arity authority
     * consulted by canonical and prepared PeTTa calls.  The evaluator owns
     * the effect itself; before the capability is present the authored head
     * remains ordinary uninterpreted MeTTa syntax. */
    if (context && g_symbols && head != SYMBOL_ID_NONE &&
        head == petta_runtime_git_import_symbol() &&
        cetta_library_petta_lib_import_enabled(context)) {
        return petta_runtime_arity(supplied, 1u, 4u);
    }
    /* static-import! Space File, which the embedded Prolog loads. */
    if (context && g_symbols && head != SYMBOL_ID_NONE &&
        head == petta_runtime_static_import_symbol() &&
        cetta_library_petta_lib_import_enabled(context) &&
        cetta_lib_prolog_runtime_available(context->lib_prolog)) {
        return petta_runtime_arity(supplied, 2u, 2u);
    }
    switch (petta_runtime_op(context, head)) {
    case PETTA_RUNTIME_OP_ARGV:
    case PETTA_RUNTIME_OP_FORMAT_TIME:
        return petta_runtime_arity(supplied, 1u, 1u);
    case PETTA_RUNTIME_OP_CURRENT_TIME:
        return petta_runtime_arity(supplied, 0u, 0u);
    case PETTA_RUNTIME_OP_RANDOM_INT:
    case PETTA_RUNTIME_OP_RANDOM_FLOAT:
        return petta_runtime_arity(supplied, 2u, 3u);
    case PETTA_RUNTIME_OP_NONE:
        return (PeTTaNamedArity){0};
    }
    return (PeTTaNamedArity){0};
}

static bool petta_runtime_argv(
    const CettaLibraryContext *context, Arena *arena,
    Atom *expression, Atom **result) {
    if (expression->expr.len != 2u)
        return true;
    Atom *index_atom = expression->expr.elems[1];
    if (!index_atom || index_atom->kind != ATOM_GROUNDED ||
        index_atom->ground.gkind != GV_INT || index_atom->ground.ival < 0) {
        return true;
    }
    uint64_t index = (uint64_t)index_atom->ground.ival;
    const char *text = NULL;
    if (index == 0u) {
        if (context->script_path[0] != '\0')
            text = context->script_path;
    } else if (index - 1u < (uint64_t)context->cmdline_arg_len) {
        text = context->cmdline_args[index - 1u];
    }
    if (!text)
        return true;
    *result = cetta_petta_number_parse_atom(
        arena, (const uint8_t *)text, strlen(text),
        CETTA_PETTA_NUMBER_ATOM_TEXT);
    if (!*result)
        *result = atom_symbol(arena, text);
    return *result != NULL;
}

static bool petta_runtime_current_time(Arena *arena, Atom **result) {
    double instant;
    if (!cetta_wall_time(&instant))
        return false;
    *result = atom_float(arena, instant);
    return *result != NULL;
}

static bool petta_runtime_format_time(
    Arena *arena, Atom *expression,
    Atom **result, bool *recognized) {
    if (expression->expr.len != 2u)
        return true;
    const char *format = petta_runtime_text(expression->expr.elems[1]);
    if (!format)
        return true;
    double instant;
    char formatted[4096];
    if (!cetta_wall_time(&instant))
        return false;
    time_t seconds = (time_t)instant;
    struct tm local;
    if (!localtime_r(&seconds, &local) ||
        !cetta_format_civil_time(
            format, instant, &local, formatted, sizeof(formatted))) {
        *recognized = false;
        return false;
    }
    *result = atom_symbol(arena, formatted);
    return *result != NULL;
}

static bool petta_runtime_integer_atom(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
           (atom->ground.gkind == GV_INT ||
            atom->ground.gkind == GV_BIGINT);
}

#if CETTA_BUILD_WITH_GMP
static bool petta_runtime_integer_mpz(const Atom *atom, mpz_t out) {
    if (atom->ground.gkind == GV_INT) {
        mpz_set_si(out, (long)atom->ground.ival);
        return true;
    }
    return atom_bigint_get_mpz(atom, out);
}

/* One of the integers MINIMUM..MAXIMUM, uniformly, for bounds past 64 bits:
 * the range's bits drawn from the generator, a draw past the range drawn
 * again.  Called with the generator's lock held. */
static Atom *petta_runtime_random_between_big(
    struct CettaPettaRuntimeState *state, Arena *arena,
    const mpz_t minimum, const mpz_t maximum) {
    mpz_t range, draw, word;
    mpz_inits(range, draw, word, NULL);
    mpz_sub(range, maximum, minimum);
    mpz_add_ui(range, range, 1u);
    size_t bits = mpz_sizeinbase(range, 2);
    do {
        mpz_set_ui(draw, 0u);
        for (size_t taken = 0u; taken < bits; taken += 64u) {
            uint64_t value = petta_runtime_random_u64(state);
            mpz_mul_2exp(draw, draw, 64u);
            mpz_set_ui(word, (unsigned long)(value >> 32));
            mpz_mul_2exp(word, word, 32u);
            mpz_add_ui(draw, draw, (unsigned long)(value & 0xffffffffu));
            mpz_add(draw, draw, word);
        }
        mpz_fdiv_r_2exp(draw, draw, bits);
    } while (mpz_cmp(draw, range) >= 0);
    mpz_add(draw, draw, minimum);
    Atom *result = mpz_fits_slong_p(draw)
        ? atom_int(arena, (int64_t)mpz_get_si(draw))
        : atom_bigint_from_mpz(arena, draw);
    mpz_clears(range, draw, word, NULL);
    return result;
}
#endif

/* SWI-PeTTa's random-int is random_between/3 (library(random)): for two
 * integers, big ones included, one of Min..Max, and no answer when Min is
 * above Max; for anything else must_be(integer, X) raises, Min first:
 * instantiation_error for an unbound bound, (type_error integer X)
 * otherwise, both with no context.  A constant such as pi is no integer
 * there. */
static bool petta_runtime_random_int(
    CettaLibraryContext *context, Arena *arena,
    Atom *expression, Atom **result, bool *recognized) {
    CettaExprIndex start = 1u;
    CettaExprLen arguments = expression->expr.len - 1u;
    if (arguments == 3u) {
        if (!petta_runtime_is_rng_marker(
                context, expression->expr.elems[1]))
            return true;
        start++;
    } else if (arguments != 2u) {
        return true;
    }
    for (CettaExprIndex index = start; index < start + 2u; index++) {
        Atom *bound = expression->expr.elems[index];
        if (!petta_runtime_integer_atom(bound)) {
            *result = petta_semantics_must_be_integer_error(arena, bound);
            return *result != NULL;
        }
    }
    struct CettaPettaRuntimeState *state = context->petta_runtime;
    if (!state || !state->random_mutex_ready)
        return false;
    int64_t minimum;
    int64_t maximum;
    if (petta_runtime_int64(expression->expr.elems[start], &minimum) &&
        petta_runtime_int64(expression->expr.elems[start + 1u], &maximum)) {
        if (minimum > maximum)
            return true;
        int64_t value;
        if (!cetta_random_between(state, minimum, maximum, &value))
            return false;
        *result = atom_int(arena, value);
        return *result != NULL;
    }
#if CETTA_BUILD_WITH_GMP
    mpz_t low, high;
    mpz_inits(low, high, NULL);
    bool read = petta_runtime_integer_mpz(expression->expr.elems[start],
                                          low) &&
        petta_runtime_integer_mpz(expression->expr.elems[start + 1u], high);
    bool empty = read && mpz_cmp(low, high) > 0;
    if (read && !empty) {
        pthread_mutex_lock(&state->random_mutex);
        *result = petta_runtime_random_between_big(state, arena, low, high);
        pthread_mutex_unlock(&state->random_mutex);
    }
    mpz_clears(low, high, NULL);
    if (!read) {
        *recognized = false;
        return false;
    }
    return empty || *result != NULL;
#else
    *recognized = false;
    return false;
#endif
}

/* SWI-PeTTa's random-float: arith_arg/1 reads Min, then Max (a string or
 * an expression raises its own term, with no context), then
 * Result is Min + R * (Max - Min) runs in random-float's clause,
 * random-float/3, or random-float/4 with &rng: is/2 evaluates Min before
 * Max, raising instantiation_error or (type_error evaluable (/ X 0)) there,
 * a constant such as pi evaluates, and a result the float flags refuse
 * raises in the clause too (float_overflow for an infinite one, undefined
 * for a NaN).  R is uniform in (0, 1). */
static bool petta_runtime_random_float_evaluate(
    Arena *arena, const PettaArithmeticClause *clause, const char *function,
    Atom *left, Atom *right, Atom **value) {
    Atom *operands[2] = {left, right};
    CettaCallOutcome outcome = cetta_call_failure();
    if (!petta_arithmetic_evaluate(arena, clause, function, operands,
                                   function ? 2u : 1u, &outcome) ||
        !outcome.term)
        return false;
    *value = outcome.term;
    return true;
}

static bool petta_runtime_random_float(
    CettaLibraryContext *context, Arena *arena,
    Atom *expression, Atom **result, bool *recognized) {
    CettaExprIndex start = 1u;
    CettaExprLen arguments = expression->expr.len - 1u;
    if (arguments == 3u) {
        if (!petta_runtime_is_rng_marker(
                context, expression->expr.elems[1]))
            return true;
        start++;
    } else if (arguments != 2u) {
        return true;
    }
    for (CettaExprIndex index = start; index < start + 2u; index++) {
        Atom *arg = expression->expr.elems[index];
        if (arg->kind == ATOM_EXPR ||
            (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING)) {
            *result = petta_semantics_arithmetic_operand_error(arena, arg);
            return *result != NULL;
        }
    }
    struct CettaPettaRuntimeState *state = context->petta_runtime;
    if (!state || !state->random_mutex_ready)
        return false;
    pthread_mutex_lock(&state->random_mutex);
    double unit = 0.0;
    while (unit == 0.0)
        unit = (double)(petta_runtime_random_u64(state) >> 11u) * 0x1.0p-53;
    pthread_mutex_unlock(&state->random_mutex);
    Atom *low_atom = expression->expr.elems[start];
    Atom *high_atom = expression->expr.elems[start + 1u];
    double minimum;
    double maximum;
    if (low_atom->kind == ATOM_GROUNDED && high_atom->kind == ATOM_GROUNDED &&
        (low_atom->ground.gkind == GV_INT ||
         low_atom->ground.gkind == GV_FLOAT) &&
        (high_atom->ground.gkind == GV_INT ||
         high_atom->ground.gkind == GV_FLOAT) &&
        petta_runtime_double(low_atom, &minimum) &&
        petta_runtime_double(high_atom, &maximum)) {
        double span = maximum - minimum;
        double value = minimum + unit * span;
        if (isfinite(span) && isfinite(value)) {
            *result = atom_float(arena, value);
            return *result != NULL;
        }
    }
    /* Anything else is is/2's, in the clause. */
    PettaArithmeticClause clause = {
        .op = atom_symbol_current_id(expression->expr.elems[0]),
        .arity = (int64_t)arguments + 1,
    };
    Atom *low = NULL;
    Atom *high = NULL;
    Atom *span = NULL;
    Atom *scaled = NULL;
    Atom *drawn = atom_float(arena, unit);
    if (!drawn ||
        !petta_runtime_random_float_evaluate(arena, &clause, NULL, low_atom,
                                             NULL, &low))
        return false;
    if (!atom_is_error(low) &&
        !petta_runtime_random_float_evaluate(arena, &clause, NULL, high_atom,
                                             NULL, &high))
        return false;
    if (atom_is_error(low) || atom_is_error(high)) {
        *result = atom_is_error(low) ? low : high;
        return true;
    }
    if (!petta_runtime_random_float_evaluate(arena, &clause, "-", high, low,
                                             &span))
        return false;
    if (!atom_is_error(span) &&
        !petta_runtime_random_float_evaluate(arena, &clause, "*", drawn,
                                             span, &scaled))
        return false;
    if (atom_is_error(span)) {
        *result = span;
        return true;
    }
    if (atom_is_error(scaled)) {
        *result = scaled;
        return true;
    }
    if (!petta_runtime_random_float_evaluate(arena, &clause, "+", low,
                                             scaled, result))
        return false;
    (void)recognized;
    return true;
}

static bool petta_runtime_evaluate(
    CettaLibraryContext *context, PettaRuntimeOp op,
    Arena *arena, Atom *expression,
    Atom **result, bool *recognized);

bool cetta_petta_runtime_call(
    CettaLibraryContext *context,
    Arena *arena, Atom *expression,
    Atom **result, bool *recognized) {
    if (result)
        *result = NULL;
    if (recognized)
        *recognized = false;
    if (!context || !arena || !expression || !result || !recognized ||
        expression->kind != ATOM_EXPR || expression->expr.len == 0u ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL) {
        return false;
    }
    SymbolId head = atom_symbol_current_id(expression->expr.elems[0]);
    PettaRuntimeOp op = petta_runtime_op(context, head);
    if (op == PETTA_RUNTIME_OP_NONE)
        return false;
    *recognized = true;
    /* A step that runs again is given the time and the numbers that it has
     * acted on. */
    CettaOutsideCall outside;
    CettaCallOutcome kept = cetta_call_failure();
    if (!cetta_eval_outside_call_begin)
        return petta_runtime_evaluate(context, op, arena, expression, result, recognized);
    if (!cetta_eval_outside_call_begin(&outside, arena, expression->expr.elems[0],
            expression->expr.elems + 1, (uint32_t)(expression->expr.len - 1u), NULL, &kept)) {
        *result = kept.term;
        return true;
    }
    bool completed = petta_runtime_evaluate(context, op, arena, expression,
                                            result, recognized);
    if (completed && *result)
        kept = cetta_call_value(*result);
    cetta_eval_outside_call_end(&outside, completed && *result ? &kept : NULL);
    return completed;
}

static bool petta_runtime_evaluate(
    CettaLibraryContext *context, PettaRuntimeOp op,
    Arena *arena, Atom *expression,
    Atom **result, bool *recognized) {
    switch (op) {
    case PETTA_RUNTIME_OP_ARGV:
        return petta_runtime_argv(context, arena, expression, result);
    case PETTA_RUNTIME_OP_CURRENT_TIME:
        return expression->expr.len == 1u
            ? petta_runtime_current_time(arena, result) : true;
    case PETTA_RUNTIME_OP_FORMAT_TIME:
        return petta_runtime_format_time(
            arena, expression, result, recognized);
    case PETTA_RUNTIME_OP_RANDOM_INT:
        return petta_runtime_random_int(
            context, arena, expression, result, recognized);
    case PETTA_RUNTIME_OP_RANDOM_FLOAT:
        return petta_runtime_random_float(
            context, arena, expression, result, recognized);
    case PETTA_RUNTIME_OP_NONE:
        return false;
    }
    return false;
}
