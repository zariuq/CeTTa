/* checked.c - the checked-execution registry at run time (checked.h).
 *
 * The entries, modes, observation points and causes are the records of lib/checked_routes.data,
 * through src/generated/checked_routes.generated.h.  This module keeps each entry's state, parses
 * the switch, samples, counts verdicts and writes the report; the routes and the comparisons stay
 * at their own sites. */
#include "checked.h"
#include "proof_program.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>

uint8_t cetta_check_state[CETTA_CHECK_ROUTE_COUNT];

/* The Enum cells of the Routes table, as the values they name. */
#define CHECK_CELL_fast CETTA_CHECK_MODE_FAST
#define CHECK_CELL_reference CETTA_CHECK_MODE_REFERENCE
typedef enum { CHECK_REACTION_abort, CHECK_REACTION_error, CHECK_REACTION_flag } CheckReaction;

typedef struct {
    const char *spelling;
    unsigned default_mode;
    unsigned admits; /* one bit per mode */
    CheckReaction reaction;
} CheckEntry;

#define CHECK_ENTRY(code, spelling, schema, default_mode, fast, reference, checked, sampled, reaction) \
    [CETTA_CHECK_##code] = {spelling, CHECK_CELL_##default_mode,                                      \
                            (fast) << CETTA_CHECK_MODE_FAST | (reference) << CETTA_CHECK_MODE_REFERENCE | \
                            (checked) << CETTA_CHECK_MODE_CHECKED | (sampled) << CETTA_CHECK_MODE_SAMPLED, \
                            CHECK_REACTION_##reaction},
static const CheckEntry check_entries[CETTA_CHECK_ROUTE_COUNT] = {CETTA_CHECK_ROUTE_ROWS(CHECK_ENTRY)};
#undef CHECK_ENTRY

#define CHECK_SPELLING(code, spelling) [CETTA_CHECK_MODE_##code] = spelling,
static const char *const check_mode_spellings[CETTA_CHECK_MODE_COUNT] = {CETTA_CHECK_MODE_ROWS(CHECK_SPELLING)};
#undef CHECK_SPELLING
#define CHECK_SPELLING(code, spelling) [CETTA_CHECK_CAUSE_##code] = spelling,
static const char *const check_cause_spellings[CETTA_CHECK_CAUSE_COUNT] = {CETTA_CHECK_CAUSE_ROWS(CHECK_SPELLING)};
#undef CHECK_SPELLING

typedef struct {
    CettaCheckRoute route;
    const char *spelling;
} CheckPoint;
#define CHECK_POINT(code, route, spelling) [CETTA_CHECK_POINT_##code] = {CETTA_CHECK_##route, spelling},
static const CheckPoint check_points[CETTA_CHECK_POINT_COUNT] = {CETTA_CHECK_POINT_ROWS(CHECK_POINT)};
#undef CHECK_POINT

/* The causes each entry's schema may leave uncovered. */
typedef struct {
    CettaCheckSchema schema;
    CettaCheckCause cause;
} CheckSchemaCause;
#define CHECK_SCHEMA_CAUSE(schema, cause) {CETTA_CHECK_SCHEMA_##schema, CETTA_CHECK_CAUSE_##cause},
static const CheckSchemaCause check_schema_causes[] = {CETTA_CHECK_SCHEMA_CAUSE_ROWS(CHECK_SCHEMA_CAUSE)};
#undef CHECK_SCHEMA_CAUSE
#define CHECK_SCHEMA(code, spelling, schema, ...) [CETTA_CHECK_##code] = CETTA_CHECK_SCHEMA_##schema,
static const CettaCheckSchema check_entry_schemas[CETTA_CHECK_ROUTE_COUNT] = {CETTA_CHECK_ROUTE_ROWS(CHECK_SCHEMA)};
#undef CHECK_SCHEMA

#define ENGINE_NAME(code, spelling) [CETTA_ENGINE_##code] = spelling,
static const char *const engine_names[CETTA_ENGINE_COUNT] = {CETTA_PROOF_ENGINE_ROWS(ENGINE_NAME)};
#undef ENGINE_NAME
#define ENGINE_DEFAULT(code, engine) [CETTA_CHECK_##code] = CETTA_ENGINE_##engine,
static const CettaProofEngine engine_defaults[CETTA_CHECK_ROUTE_COUNT] = {
    CETTA_PROOF_KERNEL_ROWS(ENGINE_DEFAULT)
};
#undef ENGINE_DEFAULT
static CettaProofEngines engine_pairs[CETTA_CHECK_ROUTE_COUNT];
static bool requested_routes[CETTA_CHECK_ROUTE_COUNT];

bool cetta_check_requested(CettaCheckRoute route) {
    return (unsigned)route < CETTA_CHECK_ROUTE_COUNT && requested_routes[route];
}

const char *cetta_proof_engine_name(CettaProofEngine engine) {
    return (unsigned)engine < CETTA_ENGINE_COUNT ? engine_names[engine] : NULL;
}

static bool engine_parse(const char *text, size_t len, CettaProofEngine *engine) {
    for (unsigned i = 0u; i < CETTA_ENGINE_COUNT; ++i)
        if (strlen(engine_names[i]) == len && !memcmp(text, engine_names[i], len)) {
            *engine = (CettaProofEngine)i;
            return true;
        }
    return false;
}

bool cetta_proof_engine_parse(const char *text, CettaProofEngine *engine) {
    return text && engine && engine_parse(text, strlen(text), engine);
}

CettaProofEngine cetta_proof_engine_default(CettaCheckRoute route) {
    return (unsigned)route < CETTA_CHECK_ROUTE_COUNT ? engine_defaults[route] : CETTA_ENGINE_AUTO;
}

CettaProofEngines cetta_check_engines(CettaCheckRoute route) {
    return (unsigned)route < CETTA_CHECK_ROUTE_COUNT ? engine_pairs[route] : (CettaProofEngines){0};
}

/* The standalone C libraries link the registry without the interpreters.
 * A named procedure requiring one must fail explicitly in such a build. */
#pragma weak cetta_proof_program_open
#pragma weak cetta_proof_program_close

void cetta_proof_programs_close(CettaProofPrograms *programs) {
    if (programs->primary.terms) cetta_proof_program_close(&programs->primary);
    if (programs->peer.terms) cetta_proof_program_close(&programs->peer);
    *programs = (CettaProofPrograms){0};
}

bool cetta_proof_programs_open(CettaProofPrograms *programs, CettaCheckRoute route,
                               CettaProofEngines engines, const CettaProofLanguage *language) {
    *programs = (CettaProofPrograms){0};
    if (engines.compare && (!engines.primary || engines.primary == engines.compare)) return false;
    for (unsigned i = 0; i < 2; ++i) {
        CettaProofProgram *p = i ? &programs->peer : &programs->primary;
        p->engine = i ? engines.compare : engines.primary;
        if (p->engine == CETTA_ENGINE_AUTO || p->engine == CETTA_ENGINE_NATIVE) continue;
        if (!cetta_proof_program_open || !cetta_proof_program_close ||
            !cetta_proof_program_open(p, route, p->engine, language)) {
            cetta_proof_programs_close(programs);
            return false;
        }
    }
    return true;
}

bool cetta_proof_select(CettaCheckRoute route, CettaProofEngine requested,
                        CettaProofEngines *selection, FILE *err) {
    if (!selection || cetta_proof_engine_default(route) == CETTA_ENGINE_AUTO ||
        !cetta_proof_engine_name(requested))
        return false;
    CettaProofEngines pair = engine_pairs[route];
    if (!pair.compare) {
        pair.primary = requested ? requested : engine_defaults[route];
        if (cetta_check_requested(route)) {
            CettaCheckMode mode = cetta_check_mode(route);
            if (mode == CETTA_CHECK_MODE_FAST) pair.primary = CETTA_ENGINE_NATIVE;
            else if (route == CETTA_CHECK_KERNEL_LEAN) {
                if (mode == CETTA_CHECK_MODE_REFERENCE) pair.primary = CETTA_ENGINE_METTA;
                else if (mode == CETTA_CHECK_MODE_CHECKED)
                    pair.compare = pair.primary == CETTA_ENGINE_NATIVE ? CETTA_ENGINE_METTA : CETTA_ENGINE_NATIVE;
            } else {
                /* The unqualified reference and checked modes of the older
                 * kernels explicitly select their compiled implementations. */
                pair.primary = CETTA_ENGINE_AUTO;
            }
        }
    }
    if (requested && requested != pair.primary) {
        if (err) fprintf(err, "--engine %s conflicts with %s answering through %s\n",
                         engine_names[requested], check_entries[route].spelling,
                         pair.primary ? engine_names[pair.primary] : "its legacy checker");
        return false;
    }
    *selection = pair;
    return true;
}

static bool check_parse_pair(const char *text, size_t len, CettaProofEngines *pair) {
    const char *plus = memchr(text, '+', len);
    if (!plus) return false;
    size_t n = (size_t)(plus - text);
    return engine_parse(text, n, &pair->primary) &&
           engine_parse(plus + 1, len - n - 1u, &pair->compare) &&
           pair->primary != CETTA_ENGINE_AUTO && pair->compare != CETTA_ENGINE_AUTO &&
           pair->primary != pair->compare;
}

/* Counts of an active entry, per observation point: agree, disagree, and not covered by cause. */
#define CHECK_SLOTS (2u + (unsigned)CETTA_CHECK_CAUSE_COUNT)
static uint32_t check_periods[CETTA_CHECK_ROUTE_COUNT];
static uint64_t check_met[CETTA_CHECK_ROUTE_COUNT];
static uint64_t *check_counts[CETTA_CHECK_ROUTE_COUNT];
static char *check_report_path;
static bool check_report_registered;
static int check_report_written;

CettaCheckMode cetta_check_mode(CettaCheckRoute route) {
    unsigned state = cetta_check_state[route];
    return (CettaCheckMode)(state ? state - 1u : check_entries[route].default_mode);
}

uint32_t cetta_check_period(CettaCheckRoute route) {
    switch (cetta_check_mode(route)) {
    case CETTA_CHECK_MODE_CHECKED: return 1u;
    case CETTA_CHECK_MODE_SAMPLED: return check_periods[route];
    default: return 0u;
    }
}

bool cetta_check_sample(CettaCheckRoute route) {
    uint32_t period = cetta_check_period(route);
    if (period <= 1u) return period == 1u;
    return __atomic_fetch_add(&check_met[route], 1u, __ATOMIC_RELAXED) % period == 0u;
}

const char *cetta_check_route_spelling(CettaCheckRoute route) {
    return (unsigned)route < CETTA_CHECK_ROUTE_COUNT ? check_entries[route].spelling : NULL;
}

void cetta_check_count(CettaCheckRoute route, CettaCheckPoint point, CettaCheckVerdict verdict,
                       CettaCheckCause cause, uint64_t count) {
    if ((unsigned)route >= CETTA_CHECK_ROUTE_COUNT || (unsigned)point >= CETTA_CHECK_POINT_COUNT) return;
    uint64_t *counts = check_counts[route];
    if (!counts) return;
    unsigned slot;
    switch (verdict) {
    case CETTA_CHECK_VERDICT_AGREE: slot = 0u; break;
    case CETTA_CHECK_VERDICT_DISAGREE: slot = 1u; break;
    case CETTA_CHECK_VERDICT_UNCOVERED:
        if ((unsigned)cause >= CETTA_CHECK_CAUSE_COUNT) return;
        slot = 2u + (unsigned)cause;
        break;
    default: return;
    }
    __atomic_fetch_add(&counts[(size_t)point * CHECK_SLOTS + slot], count, __ATOMIC_RELAXED);
    if (verdict == CETTA_CHECK_VERDICT_DISAGREE && check_entries[route].reaction == CHECK_REACTION_abort)
        cetta_check_report();
}

/* ── the report ─────────────────────────────────────────────────────────── */

static void check_print_mode(FILE *out, CettaCheckRoute route) {
    CettaCheckMode mode = cetta_check_mode(route);
    fputs(check_mode_spellings[mode], out);
    if (engine_pairs[route].compare)
        fprintf(out, ":%s+%s", engine_names[engine_pairs[route].primary],
                engine_names[engine_pairs[route].compare]);
    if (mode == CETTA_CHECK_MODE_SAMPLED) fprintf(out, ":%u", (unsigned)check_periods[route]);
}

static bool check_schema_counts(CettaCheckSchema schema, CettaCheckCause cause) {
    for (size_t i = 0u; i < sizeof check_schema_causes / sizeof *check_schema_causes; i++)
        if (check_schema_causes[i].schema == schema && check_schema_causes[i].cause == cause) return true;
    return false;
}

/* One block per process, appended: the modes of the active entries, then for each of their
 * points the agreements, the disagreements and, for each cause the schema declares (or that was
 * met), the observations not covered. */
void cetta_check_report(void) {
    bool active = false;
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) active = active || check_counts[r];
    if (!active || !check_report_path || __atomic_exchange_n(&check_report_written, 1, __ATOMIC_ACQ_REL))
        return;
    FILE *out = fopen(check_report_path, "a");
    if (!out) {
        fprintf(stderr, "CETTA_CHECK_REPORT: cannot write %s: %s\n", check_report_path, strerror(errno));
        return;
    }
    fputs("(check-run", out);
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) {
        if (!check_counts[r]) continue;
        fprintf(out, " (%s ", check_entries[r].spelling);
        check_print_mode(out, (CettaCheckRoute)r);
        fputc(')', out);
    }
    fputs(")\n", out);
    for (unsigned p = 0u; p < CETTA_CHECK_POINT_COUNT; p++) {
        CettaCheckRoute r = check_points[p].route;
        const uint64_t *counts = check_counts[r];
        if (!counts) continue;
        const char *entry = check_entries[r].spelling, *point = check_points[p].spelling;
        uint64_t seen[CHECK_SLOTS];
        for (unsigned s = 0u; s < CHECK_SLOTS; s++)
            seen[s] = __atomic_load_n(&counts[(size_t)p * CHECK_SLOTS + s], __ATOMIC_RELAXED);
        fprintf(out, "(check %s %s agree %llu)\n", entry, point, (unsigned long long)seen[0]);
        fprintf(out, "(check %s %s disagree %llu)\n", entry, point, (unsigned long long)seen[1]);
        for (unsigned c = 0u; c < CETTA_CHECK_CAUSE_COUNT; c++)
            if (seen[2u + c] || check_schema_counts(check_entry_schemas[r], (CettaCheckCause)c))
                fprintf(out, "(check %s %s not-covered %s %llu)\n", entry, point, check_cause_spellings[c],
                        (unsigned long long)seen[2u + c]);
    }
    if (fclose(out) != 0)
        fprintf(stderr, "CETTA_CHECK_REPORT: cannot write %s: %s\n", check_report_path, strerror(errno));
}

/* ── the switch ─────────────────────────────────────────────────────────── */

static void check_list_entries(FILE *err) {
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
        fprintf(err, "%s%s", r ? ", " : "", check_entries[r].spelling);
}

static void check_list_modes(FILE *err, unsigned admits) {
    bool first = true;
    for (unsigned m = 0u; m < CETTA_CHECK_MODE_COUNT; m++) {
        if (!(admits >> m & 1u)) continue;
        fprintf(err, "%s%s%s", first ? "" : ", ", check_mode_spellings[m], m == CETTA_CHECK_MODE_SAMPLED ? ":N" : "");
        first = false;
    }
}

/* The mode spelled by text[0, len), with its period when sampled; false, with the reason written,
 * when there is none. */
static bool check_parse_mode(const char *text, size_t len, const char *source, FILE *err,
                             CettaCheckMode *mode, uint32_t *period) {
    size_t name_len = len;
    const char *colon = memchr(text, ':', len);
    if (colon) name_len = (size_t)(colon - text);
    for (unsigned m = 0u; m < CETTA_CHECK_MODE_COUNT; m++) {
        if (strlen(check_mode_spellings[m]) != name_len || memcmp(text, check_mode_spellings[m], name_len) != 0)
            continue;
        *mode = (CettaCheckMode)m;
        *period = 0u;
        if (m != CETTA_CHECK_MODE_SAMPLED) {
            if (!colon) return true;
            fprintf(err, "%s: mode %s takes no count, in '%.*s'\n", source, check_mode_spellings[m], (int)len, text);
            return false;
        }
        uint64_t n = 0u;
        size_t digits = colon ? len - name_len - 1u : 0u;
        bool ok = digits > 0u && digits <= 10u;
        for (size_t i = 0u; ok && i < digits; i++) {
            char c = colon[1 + i];
            ok = c >= '0' && c <= '9';
            n = n * 10u + (uint64_t)(c - '0');
        }
        if (!ok || n == 0u || n > UINT32_MAX) {
            fprintf(err, "%s: sampled takes a count, sampled:N with N from 1 to %u, in '%.*s'\n", source,
                    (unsigned)UINT32_MAX, (int)len, text);
            return false;
        }
        *period = (uint32_t)n;
        return true;
    }
    fprintf(err, "%s: unknown mode '%.*s' (modes: ", source, (int)len, text);
    check_list_modes(err, (1u << CETTA_CHECK_MODE_COUNT) - 1u);
    fputs(")\n", err);
    return false;
}

static void check_set(uint8_t *state, uint32_t *periods, unsigned route, CettaCheckMode mode, uint32_t period) {
    bool as_built = mode == check_entries[route].default_mode && mode != CETTA_CHECK_MODE_SAMPLED;
    state[route] = (uint8_t)(as_built ? 0u : 1u + (unsigned)mode);
    periods[route] = mode == CETTA_CHECK_MODE_SAMPLED ? period : 0u;
}

bool cetta_check_configure(const char *spec, const char *source, FILE *err) {
    uint8_t state[CETTA_CHECK_ROUTE_COUNT];
    uint32_t periods[CETTA_CHECK_ROUTE_COUNT];
    CettaProofEngines pairs[CETTA_CHECK_ROUTE_COUNT];
    bool requested[CETTA_CHECK_ROUTE_COUNT];
    memcpy(requested, requested_routes, sizeof requested);
    memcpy(pairs, engine_pairs, sizeof pairs);
    memcpy(state, cetta_check_state, sizeof state);
    memcpy(periods, check_periods, sizeof periods);
    for (const char *at = spec; *spec;) {
        const char *end = strchr(at, ',');
        size_t len = end ? (size_t)(end - at) : strlen(at);
        if (len == 0u) {
            fprintf(err, "%s: empty setting in '%s'\n", source, spec);
            return false;
        }
        const char *equals = memchr(at, '=', len);
        CettaCheckMode mode;
        uint32_t period;
        if (!equals) {
            if (!check_parse_mode(at, len, source, err, &mode, &period)) return false;
            bool any = false;
            for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
                if (check_entries[r].admits >> mode & 1u) {
                    requested[r] = true;
                    pairs[r] = (CettaProofEngines){0};
                    check_set(state, periods, r, mode, period);
                    any = true;
                }
            if (!any) {
                fprintf(err, "%s: no entry admits mode %s\n", source, check_mode_spellings[mode]);
                return false;
            }
        } else {
            size_t name_len = (size_t)(equals - at);
            unsigned route = CETTA_CHECK_ROUTE_COUNT;
            for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
                if (strlen(check_entries[r].spelling) == name_len &&
                    memcmp(at, check_entries[r].spelling, name_len) == 0)
                    route = r;
            if (route == CETTA_CHECK_ROUTE_COUNT) {
                fprintf(err, "%s: unknown entry '%.*s' (entries: ", source, (int)name_len, at);
                check_list_entries(err);
                fputs(")\n", err);
                return false;
            }
            const char *value = equals + 1;
            size_t value_len = len - name_len - 1u;
            requested[route] = true;
            pairs[route] = (CettaProofEngines){0};
            if (value_len >= 8u && !memcmp(value, "checked:", 8u) && engine_defaults[route]) {
                if (!check_parse_pair(value + 8u, value_len - 8u, &pairs[route])) {
                    fprintf(err, "%s: %s needs two distinct engines in checked:A+B (native, metta, derived)\n",
                            source, check_entries[route].spelling);
                    return false;
                }
                mode = CETTA_CHECK_MODE_CHECKED;
                period = 0u;
            } else if (!check_parse_mode(value, value_len, source, err, &mode, &period)) return false;
            if (!(check_entries[route].admits >> mode & 1u)) {
                fprintf(err, "%s: entry %s does not admit mode %s (it admits ", source,
                        check_entries[route].spelling, check_mode_spellings[mode]);
                check_list_modes(err, check_entries[route].admits);
                fputs(")\n", err);
                return false;
            }
            check_set(state, periods, route, mode, period);
        }
        if (!end) break;
        at = end + 1;
    }
#ifdef CETTA_CHECKED_EXECUTION_OFF
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
        if (state[r]) {
            fprintf(err, "%s: checked execution is compiled out of this build (CETTA_CHECKED_EXECUTION_OFF): "
                    "%s runs as built\n", source, check_entries[r].spelling);
            return false;
        }
#endif
    uint64_t *counts[CETTA_CHECK_ROUTE_COUNT] = {0};
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
        if (state[r] && !check_counts[r]) {
            counts[r] = calloc((size_t)CETTA_CHECK_POINT_COUNT * CHECK_SLOTS, sizeof *counts[r]);
            if (!counts[r]) {
                for (unsigned q = 0u; q < r; q++) free(counts[q]);
                fprintf(err, "%s: out of memory\n", source);
                return false;
            }
        }
    const char *report = getenv("CETTA_CHECK_REPORT");
    size_t report_len = report ? strlen(report) : 0u;
    char *path = report_len ? malloc(report_len + 1u) : NULL;
    if (path) memcpy(path, report, report_len + 1u);
    if (report_len && !path) {
        for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) free(counts[r]);
        fprintf(err, "%s: out of memory\n", source);
        return false;
    }
    memcpy(requested_routes, requested, sizeof requested);
    memcpy(engine_pairs, pairs, sizeof pairs);
    memcpy(cetta_check_state, state, sizeof state);
    memcpy(check_periods, periods, sizeof periods);
    bool active = false;
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) {
        if (counts[r]) check_counts[r] = counts[r];
        if (!state[r]) { /* set at start-up, before any observation */
            free(check_counts[r]);
            check_counts[r] = NULL;
        }
        active = active || check_counts[r];
    }
    free(check_report_path);
    check_report_path = path;
    if (active && path && !check_report_registered) check_report_registered = atexit(cetta_check_report) == 0;
    return true;
}

__attribute__((constructor)) static void check_start(void) {
    const char *spec = getenv("CETTA_CHECK");
    if (spec && !cetta_check_configure(spec, "CETTA_CHECK", stderr)) exit(2);
}
