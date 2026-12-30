/* tcalc_cli.c - runs a tcalc program and prints its interpretations. */
#include "tcalc_cli.h"
#include "tcalc_context.h"
#include "tcalc_core.h"
#include "tcalc_binder.h"
#include "tcalc_memory.h"
#include "tcalc_notation.h"
#include "tcalc_pool.h"
#include "tcalc_syntax.h"
#include "tcalc_x86.h"
#include "../kernel/kernel.h"
#include "tcalc_parallel.h"
#include "../../src/checked.h"
#include "../../src/deep_call.h"
#include "../../src/runner.h"

#include <errno.h>
#include <inttypes.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

/* The version of the calculus this core implements: RuleSyntax/Core.lean at one
 * frame, with the step disciplines of RuleSyntax/JointFirings (source hashes in
 * docs/tcalc.md). */
#define TCALC_VERSION "0.1"
#define TCALC_DEFAULT_BUDGET UINT64_C(100000)

typedef struct {
    bool has_step, all_steps, has_ask, has_store, has_matches, has_backend, has_observe,
        has_schedule, has_budget, has_again, has_region, has_internal, has_binders;
    bool indexed, has_oslf, reference;
    TcInternalPolicy internal;
    TcStep step;
    TcAsk ask;
    TcStore store;
    TcMatches matches;
    TcBackend backend;
    TcObserve observe;
    RunSchedule schedule;
    uint64_t budget, again;
    const char *region; size_t region_length;   /* NAME+NAME..., resolved later */
} Profile;

/* The number between these two places. */
static bool units_of(const char *text, const char *end, uint64_t *units) {
    char *stop;
    errno = 0;
    uintmax_t n = strtoumax(text, &stop, 10);
    *units = (uint64_t)n;
    return errno != ERANGE && stop == end && n <= UINT64_MAX && *text >= '0' && *text <= '9';
}

static bool parse_profile(const char *text, Profile *p, FILE *err) {
    memset(p, 0, sizeof *p);
    if (!text) return true;
    for (const char *at = text; *at;) {
        const char *end = at;
        while (*end && *end != ';' && *end != ',') end++;
        const char *eq = memchr(at, '=', (size_t)(end - at));
        if (end > at) {
            if (!eq) { fprintf(err, "error: a profile setting is AXIS=VALUE: %.*s\n", (int)(end - at), at); return false; }
            size_t klen = (size_t)(eq - at), vlen = (size_t)(end - eq - 1);
            const char *v = eq + 1;
            bool ok = true, twice = false;
            if (klen == 4 && memcmp(at, "step", 4) == 0) {
                twice = p->has_step;
                if (vlen == 3 && memcmp(v, "all", 3) == 0) p->all_steps = true;
                else ok = tc_step_from_name(v, vlen, &p->step);
                p->has_step = ok;
            } else if (klen == 3 && memcmp(at, "ask", 3) == 0) {
                twice = p->has_ask;
                ok = p->has_ask = tc_ask_from_name(v, vlen, &p->ask);
            } else if (klen == 5 && memcmp(at, "store", 5) == 0) {
                twice = p->has_store;
                ok = p->has_store = tc_store_from_name(v, vlen, &p->store);
            } else if (klen == 7 && memcmp(at, "matches", 7) == 0) {
                twice = p->has_matches;
                ok = p->has_matches = tc_matches_from_name(v, vlen, &p->matches);
            } else if (klen == 8 && memcmp(at, "internal", 8) == 0) {
                twice = p->has_internal;
                ok = p->has_internal = tc_internal_from_name(v, vlen, &p->internal);
            } else if (klen == 7 && memcmp(at, "backend", 7) == 0) {
                twice = p->has_backend;
                ok = p->has_backend = tc_backend_from_name(v, vlen, &p->backend);
            } else if (klen == 6 && memcmp(at, "budget", 6) == 0) {
                twice = p->has_budget;
                ok = p->has_budget = units_of(v, end, &p->budget) && p->budget;
            } else if (klen == 5 && memcmp(at, "again", 5) == 0) {
                twice = p->has_again;
                ok = p->has_again = units_of(v, end, &p->again);
            } else if (klen == 6 && memcmp(at, "region", 6) == 0) {
                twice = p->has_region;
                p->region = v;
                p->region_length = vlen;
                p->has_region = ok = vlen > 0;
            } else if (klen == 7 && memcmp(at, "observe", 7) == 0) {
                twice = p->has_observe;
                ok = p->has_observe = tc_observe_from_name(v, vlen, &p->observe);
            } else if (klen == 7 && memcmp(at, "binders", 7) == 0) {
                twice = p->has_binders;
                p->has_binders = true;
                p->indexed = vlen == 7 && memcmp(v, "indices", 7) == 0;
                ok = p->indexed || (vlen == 5 && memcmp(v, "names", 5) == 0);
            } else if (klen == 8 && memcmp(at, "schedule", 8) == 0) {
                twice = p->has_schedule;
                ok = p->has_schedule = run_schedule_from_name(v, vlen, &p->schedule);
            } else if (klen == 4 && memcmp(at, "oslf", 4) == 0) {
                twice = p->has_oslf;
                p->has_oslf = true;
                p->reference = vlen == 9 && memcmp(v, "reference", 9) == 0;
                ok = p->reference || (vlen == 4 && memcmp(v, "auto", 4) == 0);
            } else {
                fprintf(err, "error: no profile axis is called %.*s\n", (int)klen, at);
                return false;
            }
            if (twice) {
                fprintf(err, "error: the profile sets %.*s twice\n", (int)klen, at);
                return false;
            }
            if (!ok) { fprintf(err, "error: the profile value %.*s is not one this axis takes\n", (int)(end - at), at); return false; }
        }
        at = *end ? end + 1 : end;
    }
    return true;
}

bool tcalc_profile_budget(const char *profile, uint64_t *budget, FILE *err) {
    Profile settings;
    if (!parse_profile(profile, &settings, err)) return false;
    *budget = settings.has_budget ? settings.budget : TCALC_DEFAULT_BUDGET;
    return true;
}

/* The rule indices a region of the profile names. */
static bool resolve_region(const TcProgram *program, const Profile *p, uint32_t **out,
                           uint32_t *count, FILE *err) {
    *out = NULL;
    *count = 0;
    for (const char *at = p->region, *stop = p->region + p->region_length; at < stop;) {
        const char *end = at;
        while (end < stop && *end != '+') end++;
        uint32_t found = UINT32_MAX;
        for (uint32_t k = 0; k < tc_program_rules(program); k++) {
            const char *name = tc_program_rule_name(program, k);
            if (strlen(name) == (size_t)(end - at) && memcmp(name, at, (size_t)(end - at)) == 0) found = k;
        }
        if (found == UINT32_MAX) {
            fprintf(err, "error: the profile's region names no rule %.*s\n", (int)(end - at), at);
            free(*out);
            return false;
        }
        uint32_t *g = realloc(*out, (*count + 1) * sizeof *g);
        if (!g) { free(*out); return false; }
        *out = g;
        (*out)[(*count)++] = found;
        at = end < stop ? end + 1 : end;
    }
    return true;
}

/* An outcome may go straight to another checker. Keep the actual bound
 * indices for that reader. Human output retains the occurrence's names. */
typedef struct { TcNotation notation; bool indexed; } Rendering;

static char *term_text(const TcTerms *terms, TcTerm term, Rendering rendering, TcSpelling labels) {
    char *buf = NULL;
    size_t len = 0;
    FILE *f = tc_text_open(&buf, &len);
    if (!f) return NULL;
    if (rendering.indexed) tc_print(terms, term, f);
    else if (rendering.notation == TC_NOTATION_TCALC) tc_print_spelling(terms, term, labels, f);
    else tc_notation_print_atom(rendering.notation, terms, term, f);
    if (tc_text_close(f)) return buf;
    free(buf);
    return NULL;
}

static int text_order(const void *a, const void *b) {
    return strcmp(*(char *const *)a, *(char *const *)b);
}

/* A state's atoms as text, each after a space, in the order of their text: a
 * state is a bag, and this order is for reading only. */
static char *atoms_text(const TcTerms *terms, const TcTerm *atoms, size_t n, Rendering rendering,
                        TcSpelling labels) {
    char **atom = calloc(n ? n : 1, sizeof *atom);
    bool ok = atom != NULL;
    size_t length = 1;
    TcSpellingView names = tc_spelling_view(terms, labels, atoms, n, TC_SPELL_RUNS);
    for (size_t i = 0; ok && i < n; i++) {
        TcSpelling spelling = tc_spelling_at(&names, i);
        ok = (atom[i] = term_text(terms, atoms[i], rendering, spelling)) != NULL;
        if (ok) length += strlen(atom[i]) + 1;
    }
    tc_spelling_close(&names);
    char *text = ok ? malloc(length) : NULL;
    if (text) {
        qsort(atom, n, sizeof *atom, text_order);
        char *at = text;
        for (size_t i = 0; i < n; i++) {
            *at++ = ' ';
            size_t l = strlen(atom[i]);
            memcpy(at, atom[i], l);
            at += l;
        }
        *at = 0;
    }
    for (size_t i = 0; atom && i < n; i++) free(atom[i]);
    free(atom);
    return text;
}

/* Run traces often display the same atoms at many consecutive steps.
 * For a dense set of repeated terms, rank the distinct renderings once
 * and count their occurrences per state. Binder spellings can differ
 * between copies, so they keep the occurrence-sensitive printer. */
typedef struct {
    TcTerm id;
    char *text;
    size_t bytes, copies, prefix, live;
} RunWord;

static int word_order(const void *p, const void *q) {
    return strcmp(((const RunWord *)p)->text, ((const RunWord *)q)->text);
}

/* The byte offsets of a sorted rendering form prefix sums by rank.
 * Keep these sums in a Fenwick tree. Each edit moves one suffix of
 * the line. It never consults the order used to choose a successor. */
static void add_width(RunWord *words, size_t n, size_t index, size_t change) {
    for (; index < n; index |= index + 1) words[index].prefix += change;
}

static size_t word_offset(const RunWord *words, size_t index) {
    size_t before = 0;
    for (; index; index &= index - 1) before += words[index-1].prefix;
    return before;
}

static void write_copies(char *at, const RunWord *w, size_t n) {
    for (; n; --n) {
        *at++ = ' ';
        memcpy(at, w->text, w->bytes);
        at += w->bytes;
    }
}

/* Reserve and validate before the first write. The ordinary printer
 * remains available when this representation would be expensive. */
static bool edited_run(FILE *out, const TcRunEdit *edit, size_t edits, size_t states,
                       RunWord *words, size_t used, RunWord *const *by_id) {
    size_t length = 0;
    for (size_t j = 0; j < used; ++j) {
        RunWord *w = &words[j];
        size_t width = w->bytes + 1;
        if (w->copies > (SIZE_MAX - length) / width) return false;
        size_t bytes = width * w->copies;
        add_width(words, used, j, bytes);
        length += bytes;
        w->live = w->copies;
    }
    size_t cap = length, after = length;
    for (size_t k = 0; k < edits; ++k) {
        RunWord *w = by_id[edit[k].atom];
        size_t width = w->bytes + 1;
        int32_t count = edit[k].amount;
        if (count < 0) {
            size_t gone = (size_t)-(int64_t)count;
            if (gone > w->live) return false;
            w->live -= gone;
            after -= gone * width;
        } else {
            if ((size_t)count > (SIZE_MAX - after) / width) return false;
            w->live += (size_t)count;
            after += (size_t)count * width;
            if (cap < after) cap = after;
        }
    }
    if (cap > SIZE_MAX - 8) return false;
    char *line = malloc(cap + 8);
    if (!line) return false;
    memcpy(line, "(state", 6);
    char *data = line + 6, *at = data;
    for (size_t j = 0; j < used; ++j) {
        write_copies(at, words+j, words[j].copies);
        at += words[j].copies * (words[j].bytes + 1);
    }
    size_t k = 0;
    for (size_t i = 0; i < states; ++i) {
        for (; k < edits && edit[k].outcome == i; ++k) {
            RunWord *w = by_id[edit[k].atom];
            size_t rank = (size_t)(w - words), pos = word_offset(words, rank);
            int32_t count = edit[k].amount;
            size_t remove = count < 0 ? (size_t)-(int64_t)count * (w->bytes + 1) : 0;
            size_t insert = count > 0 ? (size_t)count * (w->bytes + 1) : 0;
            memmove(data + pos + insert, data + pos + remove, length - pos - remove);
            if (insert) write_copies(data + pos, w, (size_t)count);
            /* The difference is in unsigned arithmetic. Each affected
             * sum contains at least the bytes being taken out. */
            add_width(words, used, rank, insert - remove);
            length += insert - remove;
        }
        data[length] = ')';
        data[length+1] = '\n';
        fwrite(line, 1, length + 8, out);
    }
    free(line);
    return true;
}

static bool rank_run_words(const TcTerms *terms, const TcOutcomes *o,
                           Rendering rendering, size_t n, char **text,
                           FILE *out, bool *printed) {
    if (n < 3 || tc_terms_have_binding(terms)) return false;
    size_t edits = 0;
    const TcRunEdit *edit = tc_outcome_edits(o, &edits);
    size_t lists = edit ? 1 : n;
    size_t total = 0;
    TcTerm high = 0;
    for (size_t i = 0; i < lists; ++i) {
        size_t count;
        const TcTerm *atoms = tc_outcome_atoms(o, i, &count);
        if (total > SIZE_MAX - count || tc_listed_spellings(terms, o, i, false)) return false;
        total += count;
        for (size_t j = 0; j < count; ++j)
            if (atoms[j] > high) high = atoms[j];
    }
    if (edit) {
        if (edits > SIZE_MAX - total) return false;
        total += edits;
        for (size_t k = 0; k < edits; ++k)
            if (edit[k].atom > high) high = edit[k].atom;
    }
    if (!total || total / lists > SIZE_MAX / 4 || (edit ? high > 4*total : high > total/2))
        return false;
    size_t cap = edit ? total : 4 * (total / n);
    if (!cap || cap > SIZE_MAX / sizeof(RunWord)) return false;
    RunWord **by_id = calloc((size_t)high + 1u, sizeof(*by_id));
    RunWord *words = calloc(cap, sizeof(*words));
    size_t used = 0;
    bool ok = false;
    if (!by_id || !words) goto done;
    for (size_t i = 0; i < lists + (edit != NULL); ++i) {
        size_t count = edits;
        const TcTerm *atoms = i < lists ? tc_outcome_atoms(o, i, &count) : NULL;
        for (size_t j = 0; j < count; ++j) {
            TcTerm id = atoms ? atoms[j] : edit[j].atom;
            if (by_id[id]) {
                if (edit && atoms) ++by_id[id]->copies;
                continue;
            }
            if (used == cap) goto done;
            RunWord *w = by_id[id] = &words[used++];
            w->id = id;
            w->copies = edit && atoms;
            w->text = term_text(terms, id, rendering, tc_spelling(terms, id));
            if (!w->text) goto done;
            w->bytes = strlen(w->text);
        }
    }
    qsort(words, used, sizeof(*words), word_order);
    for (size_t j = 0; j < used; ++j) by_id[words[j].id] = &words[j];
    if (edit) {
        *printed = ok = edited_run(out, edit, edits, n, words, used, by_id);
        goto done;
    }
    for (size_t i = 0; i < n; ++i) {
        size_t count, bytes = 1u;
        const TcTerm *atoms = tc_outcome_atoms(o, i, &count);
        for (size_t j = 0; j < count; ++j) {
            RunWord *w = by_id[atoms[j]];
            if (w->bytes >= SIZE_MAX - bytes) goto done;
            bytes += w->bytes + 1u;
            ++w->copies;
        }
        char *at = text[i] = malloc(bytes);
        if (!at) goto done;
        for (size_t j = 0; j < used; ++j) {
            RunWord *w = &words[j];
            while (w->copies) {
                *at++ = ' ';
                memcpy(at, w->text, w->bytes);
                at += w->bytes;
                --w->copies;
            }
        }
        *at = 0;
    }
    ok = true;
done:
    for (size_t i = 0; i < used; ++i) free(words[i].text);
    free(words);
    free(by_id);
    if (!ok) {
        for (size_t i = 0; i < n; ++i) {
            free(text[i]);
            text[i] = NULL;
        }
    }
    return ok;
}

/* The interpretation line: every choice the run made, including the ones
 * nobody named.  The region is a choice of every and unique, the schedule of
 * a run, and are printed where they are made. */
static void print_interpretation(TcProgram *program, const TcInterpretation *how,
                                 const TcProgram *state, FILE *out) {
    fprintf(out, "(interpretation (version tcalc@%s) (step %s) (ask %s) (store %s)",
            TCALC_VERSION, tc_step_name(how->step), tc_ask_name(how->ask), tc_store_name(how->store));
    if (how->step == TC_STEP_EVERY || how->step == TC_STEP_UNIQUE) {
        fputs(" (region", out);
        if (!how->regions) fputs(" all", out);
        for (uint32_t i = 0; i < how->regions; i++)
            fprintf(out, " %s", tc_program_rule_name(program, how->region[i]));
        fputc(')', out);
    }
    fprintf(out, " (matches %s) (solver %s) (observe %s)", tc_matches_name(how->matches),
            (how->conditions || tc_program_has_binding(program) || (state && tc_program_has_binding(state)))
                ? "scoped-pattern" : "mgu-first-order",
            tc_observe_name(how->observe));
    if (how->observe == TC_OBSERVE_RUN) fprintf(out, " (schedule %s)", run_schedule_name(how->schedule));
    if (how->internal != TC_INTERNAL_PRESENTATION)
        fprintf(out, " (internal %s)", tc_internal_name(how->internal));
    fprintf(out, " (budget %" PRIu64, how->budget);
    if (how->again) fprintf(out, " (again %" PRIu64 ")", how->again);
    fprintf(out, ") (backend %s))\n", tc_backend_name(how->backend));
}

/* A host that counts its work (cetta's runtime statistics) learns the atoms
 * tcalc's own maps of atoms held at the end of an exploration; the standalone
 * runner has none. */
void cetta_tcalc_note_stored_atoms(uint64_t atoms) __attribute__((weak));

/* How successors are found: the entry tcalc.shortcuts of checked execution
 * (src/checked.h).  fast takes the shortcuts (the default), reference computes
 * every successor in full, checked does both and compares them, sampled:N does
 * so at one observation in N.  The output is the same, but for a disagreement,
 * which a compared run reports; the gates run every fixture checked. */
static void shortcuts_chosen(TcInterpretation *how) {
    how->shortcuts = TC_SHORTCUTS_TAKEN;
    if (!CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS)) return;
    switch (cetta_check_mode(CETTA_CHECK_TCALC_SHORTCUTS)) {
    case CETTA_CHECK_MODE_REFERENCE: how->shortcuts = TC_SHORTCUTS_NONE; break;
    case CETTA_CHECK_MODE_CHECKED: how->shortcuts = TC_SHORTCUTS_CHECKED; break;
    case CETTA_CHECK_MODE_SAMPLED:
        how->shortcuts = TC_SHORTCUTS_SAMPLED;
        how->shortcut_period = cetta_check_period(CETTA_CHECK_TCALC_SHORTCUTS);
        break;
    default: break;
    }
}

/* The verdicts of the shortcuts a run compared, counted for the report of
 * checked execution. */
static void shortcuts_counted(const TcOutcomes *o) {
    if (!CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS)) return;
    static const CettaCheckPoint point[TC_SHORTCUT_POINTS] = {
        [TC_SHORTCUT_SUCCESSOR] = CETTA_CHECK_POINT_TCALC_SHORTCUTS_SUCCESSOR,
        [TC_SHORTCUT_STATE] = CETTA_CHECK_POINT_TCALC_SHORTCUTS_STATE,
        [TC_SHORTCUT_DELTA_STEP] = CETTA_CHECK_POINT_TCALC_SHORTCUTS_DELTA_STEP,
    };
    for (int p = 0; p < TC_SHORTCUT_POINTS; p++) {
        cetta_check_count(CETTA_CHECK_TCALC_SHORTCUTS, point[p], CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT,
                          tc_outcomes_shortcuts_agreed(o, (TcShortcutPoint)p));
        cetta_check_count(CETTA_CHECK_TCALC_SHORTCUTS, point[p], CETTA_CHECK_VERDICT_DISAGREE,
                          CETTA_CHECK_CAUSE_COUNT, tc_outcomes_shortcuts_disagreements(o, (TcShortcutPoint)p));
        cetta_check_count(CETTA_CHECK_TCALC_SHORTCUTS, point[p], CETTA_CHECK_VERDICT_UNCOVERED,
                          CETTA_CHECK_CAUSE_RESOURCE, tc_outcomes_shortcuts_uncovered(o, (TcShortcutPoint)p));
    }
}

static bool no_memory(FILE *err) {
    fputs("error: out of memory\n", err);
    return false;
}

typedef struct {
    TcalcWork charges;
    uint64_t states;
} Allowance;

/* Preserve the original interpretation for display. All stores receive
 * the same policy with only its remaining execution allowance. */
static TcInterpretation remaining(const TcInterpretation *how, const Allowance *paid) {
    TcInterpretation h = *how;
    uint64_t spent = tcalc_work_spent(paid->charges);
    h.budget = spent < h.budget ? h.budget - spent : 0;
    return h;
}

/* Clients without a breakdown charge work as ordinary exploration. The
 * phase counts of a staged plan survive rejection of its result fields. */
static bool debit(Allowance *paid, const TcalcReport *r, uint64_t available) {
    TcalcWork c = r->charges;
    if (!tcalc_work_spent(c)) c.ordinary = r->work;
    uint64_t spent = 0;
    const uint64_t phases[] = {c.parallel, c.prefix, c.residual, c.ordinary};
    bool fits = true;
    for (size_t i = 0; i < sizeof(phases)/sizeof(*phases); ++i) {
        if (phases[i] > available - spent) { fits = false; break; }
        spent += phases[i];
    }
    bool ok = fits && spent == r->work && c.discarded <= spent;
    if (!fits) {
        c = (TcalcWork){.ordinary = available, .planning = c.planning};
    }
    TcalcWork *w = &paid->charges;
    w->planning = tcalc_work_add(w->planning, c.planning);
    w->indexed = tcalc_work_add(w->indexed, c.indexed);
    w->skipped = tcalc_work_add(w->skipped, c.skipped);
    w->parallel = tcalc_work_add(w->parallel, c.parallel);
    w->prefix = tcalc_work_add(w->prefix, c.prefix);
    w->residual = tcalc_work_add(w->residual, c.residual);
    w->ordinary = tcalc_work_add(w->ordinary, c.ordinary);
    w->discarded = tcalc_work_add(w->discarded, c.discarded);
    paid->states = tcalc_work_add(paid->states, r->states);
    return ok;
}

/* A terminal observation has a canonical presentation independent of
 * how many visits were needed to obtain it. */
static bool write_outcomes(TcProgram *program, const TcInterpretation *how, Rendering rendering,
                           const TcOutcomes *o, uint64_t work, FILE *out) {
    const TcTerms *terms = tc_program_terms(program);
    size_t n = tc_outcomes_count(o);
    char **text = calloc(n ? n : 1, sizeof *text);
    bool ok = text != NULL;
    bool printed = false;
    bool ranked = ok && how->observe == TC_OBSERVE_RUN &&
        how->shortcuts == TC_SHORTCUTS_TAKEN && rank_run_words(terms, o, rendering, n, text, out, &printed);
    for (size_t i = 0; ok && !ranked && i < n; i++) {
        size_t atoms;
        const TcTerm *atom = tc_outcome_atoms(o, i, &atoms);
        ok = (text[i] = atoms_text(terms, atom, atoms, rendering, tc_listed_spellings(terms, o, i, false))) != NULL;
    }
    if (ok) {
        if (how->observe == TC_OBSERVE_RUN) {   /* the run's states, in their order */
            if (!printed)
                for (size_t i = 0; i < n; i++) fprintf(out, "(state%s)\n", text[i]);
        } else {
            qsort(text, n, sizeof *text, text_order);   /* an order of printing only */
            for (size_t i = 0; i < n; i++) fprintf(out, "(outcome%s)\n", text[i]);
        }
        for (size_t i = 0; i < tc_outcomes_ambiguous(o); i++) {
            size_t atoms, matches;
            const TcTerm *atom = tc_ambiguous_atoms(o, i, &atoms, &matches);
            char *t = atoms_text(terms, atom, atoms, rendering, tc_listed_spellings(terms, o, i, true));
            if (!t) { ok = false; break; }
            fprintf(out, "(ambiguous (matches %zu)%s)\n", matches, t);
            free(t);
        }
        fprintf(out, "(explored (states %" PRIu64 ") (work %" PRIu64 ") (finished %s) (cycle %s)%s%s%s)\n",
                tc_outcomes_states(o), work,
                tc_outcomes_finished(o) ? "true" : "false",
                tc_outcomes_cyclic(o) ? "true" : "false",
                tc_outcomes_complete_memory(o) ? "" : " (memory exhausted)",
                tc_outcomes_decider_failed(o) ? " (decider gave no verdict)" : "",
                tc_outcomes_shortcuts_disagreed(o) ? " (shortcuts disagreed)" : "");
    }
    for (size_t i = 0; text && i < n; i++) free(text[i]);
    free(text);
    return ok && !ferror(out);
}

/* Runs one interpretation and prints it.  Returns false when memory ran out. */
static bool run_one(TcProgram *program, const TcInterpretation *how, Rendering rendering,
                    Allowance *paid, FILE *out, FILE *err) {
    print_interpretation(program, how, NULL, out);
    TcInterpretation next = remaining(how, paid);
    if (!next.budget) {
        fprintf(out, "(explored (states %" PRIu64 ") (work %" PRIu64 ") (finished false) (cycle false))\n",
                paid->states, tcalc_work_spent(paid->charges));
        return !ferror(out);
    }
    TcOutcomes *o = tc_explore(program, &next);
    if (!o) return no_memory(err);
    paid->charges.ordinary = tcalc_work_add(paid->charges.ordinary, tc_outcomes_work(o));
    if (cetta_tcalc_note_stored_atoms) cetta_tcalc_note_stored_atoms(tc_outcomes_atoms_stored(o));
    bool ok = write_outcomes(program, how, rendering, o, tcalc_work_spent(paid->charges), out);
    bool complete = tc_outcomes_complete_memory(o) && !tc_outcomes_decider_failed(o);
    shortcuts_counted(o);
    tc_outcomes_free(o);
    return ok ? complete : no_memory(err);
}

/* A staged report can own a separate table of terms. Both a selected
 * schedule and a store implementation use the same presentation. */
static bool print_report(TcProgram *program, const TcInterpretation *how, Rendering rendering,
                         TcalcReport r, FILE *out) {
    const TcTerms *terms = r.terms ? r.terms : tc_program_terms(program);
    size_t n = r.outcomes;
    char **text = calloc(n ? n : 1, sizeof *text);
    bool ok = text != NULL;
    for (size_t i = 0; ok && i < n; i++)
        ok = (text[i] = atoms_text(terms, r.outcome[i], r.atom_count[i], rendering,
            tc_spell_get(terms, r.spellings, (uint32_t)i, 0, 0))) != NULL;
    if (ok) {
        /* Until formatting succeeds there is still time to discard an
         * optional plan and run the configured explorer instead. */
        print_interpretation(program, how, NULL, out);
        qsort(text, n, sizeof *text, text_order);   /* an order of printing only */
        for (size_t i = 0; i < n; i++) fprintf(out, "(outcome%s)\n", text[i]);
        fprintf(out, "(explored (states %" PRIu64 ") (work %" PRIu64 ") (finished %s) (cycle %s)%s)\n",
                r.states, r.work, r.finished ? "true" : "false", r.cyclic ? "true" : "false",
                r.memory_ok ? "" : " (memory exhausted)");
    }
    for (size_t i = 0; text && i < n; i++) free(text[i]);
    free(text);
    return ok;
}

/* Runs one interpretation over another store (TcalcExplorer) and prints it
 * as run_one does.  A run that makes an atom the store does not hold prints
 * nothing there, and run_one explores the interpretation on tcalc's own
 * store.  Returns false when memory ran out. */
static bool run_one_with(const TcalcExplorer *explorer, TcProgram *program,
                         const TcInterpretation *how, Rendering rendering, Allowance *paid,
                         FILE *out, FILE *err) {
    TcInterpretation next = remaining(how, paid);
    if (!next.budget || !explorer->runs(explorer->env, program, &next))
        return run_one(program, how, rendering, paid, out, err);
    TcalcReport r = {0};
    bool declined = false;
    bool held = explorer->explore(explorer->env, program, &next, &r, &declined);
    if (!debit(paid, &r, next.budget)) { held = false; declined = true; }
    if (!held) {
        paid->charges.discarded = tcalc_work_spent(paid->charges);
        if (explorer->report_free) explorer->report_free(explorer->env, &r);
        return declined ? run_one(program, how, rendering, paid, out, err) : no_memory(err);
    }
    TcalcReport total = r;
    total.work = tcalc_work_spent(paid->charges);
    bool ok = print_report(program, how, rendering, total, out);
    bool complete = r.memory_ok;
    if (explorer->report_free) explorer->report_free(explorer->env, &r);
    return ok ? complete : no_memory(err);
}

/* Reads a program in its notation: tcalc's own is read directly; another is
 * first translated, and a fault the reader finds in the translation is
 * reported at the source line it came from, with the form it became. */
static TcProgram *read_in(TcNotation notation, TcTerms *terms, const char *text, size_t length,
                          TcDeclarations *d, FILE *err, int *status) {
    TcSyntaxError e;
    if (notation == TC_NOTATION_TCALC) {
        TcProgram *program = tc_read_program(terms, text, length, d, &e);
        if (!program && e.line) fprintf(err, "error: %zu:%zu: %s\n", e.line, e.column, e.message);
        *status = program ? 0 : e.line ? 2 : 1;
        return program;
    }
    TcCanonical c;
    if (!tc_notation_translate(notation, text, length, &c, &e)) {
        if (e.line) fprintf(err, "error: %zu:%zu: %s\n", e.line, e.column, e.message);
        *status = e.line ? 2 : 1;
        return NULL;
    }
    TcProgram *program = tc_read_program(terms, c.text, c.length, d, &e);
    if (!program && e.line) {
        const char *form = c.text;   /* line e.line of the translation */
        for (size_t k = 1; k < e.line && (form = strchr(form, '\n')); k++) form++;
        size_t source = e.line <= c.lines ? c.source_line[e.line - 1] : 0;
        int shown = form ? (int)strcspn(form, "\n") : 0;
        fprintf(err, "error: %zu: %s, in the %s form this becomes: %.*s\n", source, e.message,
                tc_notation_name(TC_NOTATION_TCALC), shown, form ? form : "");
    }
    *status = program ? 0 : e.line ? 2 : 1;
    tc_canonical_free(&c);
    return program;
}

/* A program read, with the interpretation its declarations and a profile
 * give: the profile's setting of an axis first, then the program's, then
 * Core.lean's choice. */
typedef struct {
    Rendering output;
    TcTerms *terms;
    TcProgram *program;
    TcDeclarations d;
    uint32_t *profile_region;
    TcInterpretation how;
    TcConditions conditions;
    Allowance paid;
    bool reference;
    bool commands;
    bool every_step;   /* no step named: every step, each in turn */
} Run;

static void run_close(Run *run) {
    free(run->profile_region);
    free(run->d.region);
    tc_judgments_free(run->d.judgments);
    tc_program_free(run->program);
    tc_terms_free(run->terms);
}

/* Reads the program and settles its interpretation.  0, or the exit status of
 * a refusal (2) or of memory running out (1) with the reason written to err,
 * the run then closed already. */
static int run_open(Run *run, const char *text, size_t length, const char *syntax,
                    const char *profile_text, const char *version, FILE *err) {
    memset(run, 0, sizeof *run);
    if (syntax && !tc_notation_from_name(syntax, &run->output.notation)) {
        fprintf(err, "error: tcalc reads the syntaxes tcalc, rho and chr, not %s\n", syntax);
        return 2;
    }
    Profile profile;
    if (!parse_profile(profile_text, &profile, err))
        return 2;
    if (profile.indexed && run->output.notation != TC_NOTATION_TCALC) {
        fputs("error: binders=indices requires tcalc notation\n", err);
        return 2;
    }
    run->output.indexed = profile.indexed;
    run->reference = profile.reference;
    if (version && *version && strcmp(version, TCALC_VERSION) != 0) {
        fprintf(err, "error: this core implements tcalc@%s, not tcalc@%s\n", TCALC_VERSION, version);
        return 2;
    }
    if (!(run->terms = tc_terms_new())) {
        fputs("error: out of memory\n", err);
        return 1;
    }
    int status;
    run->program = read_in(run->output.notation, run->terms, text, length, &run->d, err, &status);
    if (!run->program) {
        if (status == 1) fprintf(err, "error: out of memory\n");
        tc_terms_free(run->terms);
        return status;
    }
    const TcDeclarations *d = &run->d;
    if (profile.internal == TC_INTERNAL_PRESENTED && !d->presentations) {
        fputs("error: internal=presented needs a presentations declaration\n", err);
        status = 2;
    }
    if (d->has_version && strcmp(d->version, TCALC_VERSION) != 0) {
        fprintf(err, "error: the program is written for tcalc@%s; this core implements tcalc@%s\n",
                d->version, TCALC_VERSION);
        status = 2;
    }
    uint32_t *region = d->region, regions = d->regions;
    if (!status && profile.has_region) {
        uint32_t count;
        if (!resolve_region(run->program, &profile, &run->profile_region, &count, err)) status = 2;
        else { region = run->profile_region; regions = count; }
    }
    run->how = (TcInterpretation){
        .step = profile.has_step ? profile.step : d->step,
        /* Core.lean's choices, when neither the profile nor the program names one */
        .ask = profile.has_ask ? profile.ask : d->has_ask ? d->ask : TC_ASK_AFTER_TELLS,
        .store = profile.has_store ? profile.store : d->has_store ? d->store : TC_STORE_MULTISET,
        /* matches up to symmetry, so that every and unique do not read how a
         * rule is presented (with keys, every over a rule that takes two
         * identical atoms has no step at two such atoms) */
        .matches = profile.has_matches ? profile.matches
                 : d->has_matches ? d->matches : TC_MATCHES_SYMMETRIC,
        .backend = profile.has_backend ? profile.backend
                 : d->has_backend ? d->backend : TC_BACKEND_C,
        .observe = profile.has_observe ? profile.observe
                 : d->has_observe ? d->observe : TC_OBSERVE_OUTCOMES,
        .schedule = profile.has_schedule ? profile.schedule
                  : d->has_schedule ? d->schedule : RUN_SCHEDULE_CANONICAL,
        .budget = profile.has_budget ? profile.budget : d->has_budget ? d->budget : TCALC_DEFAULT_BUDGET,
        .again = profile.has_again ? profile.again : d->again,
        .region = region, .regions = regions,
        .internal = profile.internal,
        .presentations = d->presentations,
    };
    if (!status && d->judgments && !tc_state_conditions(&run->conditions, d->judgments, run->program,
                                                        &run->how, &run->commands)) {
        fputs("error: out of memory\n", err);
        status = 1;
    }
    shortcuts_chosen(&run->how);
    run->every_step = profile.all_steps || (!profile.has_step && !d->has_step);
    if (!status && tc_program_has_contexts(run->program)) {
        if (profile.all_steps || ((profile.has_step || d->has_step) && run->how.step != TC_STEP_ONE)) {
            fputs("error: a contextual program takes one firing per step\n", err);
            status = 2;
        } else {
            run->how.step = TC_STEP_ONE;
            run->every_step = false;
        }
    }
    if (!status && run->how.backend == TC_BACKEND_X86_FLAT) {   /* a flat decider decides single firings */
        char why[200];
        if (cetta_kernel_requested() != CETTA_KERNEL_C) {
            fprintf(err, "error: backend x86-flat and a non-C --kernel select different execution interfaces\n");
            status = 2;
        } else if (run->every_step || run->how.step != TC_STEP_ONE) {
            fprintf(err, "error: backend x86-flat decides step one; name it (step=one)\n");
            status = 2;
        } else if (!tc_program_flat(run->program, why, sizeof why)) {
            fprintf(err, "error: backend x86-flat: %s\n", why);
            status = 2;
        } else if (!tcalc_x86_available()) {
            fprintf(err, "error: backend x86-flat: this binary does not carry the flat_fire image\n");
            status = 2;
        }
        run->how.flat = tcalc_x86_decide;
    }
    if (status) run_close(run);
    return status;
}

/* Does `action` under the step named, or under every step in turn.  1 when an
 * action ran out of memory. */
static int each_step(Run *run, bool (*action)(Run *, void *, FILE *), void *env, FILE *out) {
    int first = run->every_step ? 0 : (int)run->how.step;
    int last = run->every_step ? TC_STEP_COUNT - 1 : (int)run->how.step;
    for (int s = first; s <= last; s++) {
        run->how.step = (TcStep)s;
        if (!action(run, env, out)) return 1;
    }
    return 0;
}

static bool outcomes_action(Run *run, void *err, FILE *out) {
    if (run->every_step) run->paid = (Allowance){0};
    return run_one(run->program, &run->how, run->output, &run->paid, out, err);
}

static ProgramView proof_program(Run *run) {
    TcGoal goal = run->d.goal;
    bool checking = goal.witness || run->d.proof_claim;
    ProgramView program = tc_program_view(run->program);
    program.proof_assumptions = run->d.proof_assumptions;
    program.proof_rank = run->d.proof_rank;
    program.proof_occurrences = run->d.proof_occurrences;
    program.proof_selections = run->d.proof_selections;
    program.proof_constructors = run->d.proof_constructors;
    if (!checking) program.proof_suggestions = run->d.proof_suggestions;
    program.binding_free = !tc_program_has_binding(run->program) &&
        !tc_has_binding(run->terms, goal.source) && !tc_has_binding(run->terms, goal.target) &&
        !tc_has_binding(run->terms, goal.witness) && !tc_has_binding(run->terms, run->d.proof_claim) &&
        !tc_has_binding(run->terms, program.proof_suggestions) &&
        !tc_has_binding(run->terms, program.proof_assumptions);
    return program;
}

static int prove_goal(Run *run, FILE *out, FILE *err) {
    uint64_t remaining = run->how.budget;
    TcGoal goal = run->d.goal;
    bool listing = tc_goal_listing(goal);
    bool canonical = !listing && !goal.step && !goal.target && !run->d.proof_claim;
    bool checking = goal.witness || run->d.proof_claim;
    ProgramView program = proof_program(run);
    TcDecision status;
    if (run->d.proof_claim) {
        TcTerm reading;
        status = tc_check_proof_claim(run->terms, &program, &run->how, run->d.proof_claim,
                                      &remaining, run->d.check_proof ? NULL : &reading,
                                      run->d.shared_proof_reading);
        if (status == TC_DECIDED_ADMITTED && !run->d.check_proof) {
            fputs(program.proof_assumptions ? "(conditional-proof-reading " : "(proof-reading ", out);
            tc_print(run->terms, reading, out);
            fputs(")\n", out);
            if (ferror(out)) status = TC_DECIDED_HOST_ERROR;
        }
    } else status = tc_prove_in_view(run->terms, &program, &run->how, goal, &remaining, out);
    const char *answer;
    switch (status) {
    case TC_DECIDED_ADMITTED: answer = listing ? "complete" : canonical || checking ? "checked" : "proved"; break;
    case TC_DECIDED_DECLINED: answer = checking ? "invalid-witness" : "refused"; break;
    case TC_DECIDED_INTERRUPTED: answer = "unfinished"; break;
    default:
        fputs(status == TC_DECIDED_NO_MEMORY ? "error: out of memory\n" : "error: the proof search failed\n", err);
        return 1;
    }
    tc_print_goal_status(out, goal, program.proof_assumptions != 0, canonical,
                         answer, run->how.budget - remaining);
    return ferror(out) ? 1 : 0;
}

/* An incoming edge and each reader own one reference. Discovery is
 * serialized, but another reader may be dropped by arena cleanup.
 * Within an expansion, most visits change just the three counters
 * advances, met and decided. Pack their deltas between full views. */
enum { PROBES_PER_BLOCK = 512 };
typedef struct ProofPoint {
    atomic_size_t refs;
    TcalcStreamView view;
    TcTerm incoming;
    uint16_t length;
    struct ProofPoint *next;
    unsigned char deltas[];
} ProofPoint;

static ProofPoint *new_point(bool probes) {
    return calloc(1, sizeof(ProofPoint) + (probes ? PROBES_PER_BLOCK / 4 : 0));
}

typedef struct {
    Run run;
    atomic_size_t readers;
    TcProofCursor *cursor;
    TcExploration *exploration;
    ProofPoint *spare;   /* reserve the next full view before advancing */
} ProofSource;

struct TcalcProofStream {
    ProofSource *source;
    ProofPoint *point;
    uint16_t offset, met, decided;
};

static void release_point(ProofPoint *p) {
    while (p && atomic_fetch_sub(&p->refs, 1) == 1) {
        ProofPoint *next = p->next;
        free(p);
        p = next;
    }
}

void tcalc_stream_close(TcalcProofStream *reader) {
    if (!reader) return;
    ProofSource *source = reader->source;
    release_point(reader->point);
    free(reader);
    if (atomic_fetch_sub(&source->readers, 1) == 1) {
        free(source->spare);
        tc_proof_cursor_free(source->cursor);
        if (source->exploration) {
            tc_exploration_release(source->exploration);
            free(source->exploration);
        }
        run_close(&source->run);
        free(source);
    }
}

static TcalcStreamState stream_state(TcDecision status) {
    switch (status) {
    case TC_DECIDED_ADMITTED: return TC_STREAM_ACTIVE;
    case TC_DECIDED_DECLINED: return TC_STREAM_DONE;
    case TC_DECIDED_INTERRUPTED: return TC_STREAM_INCOMPLETE;
    default: return TC_STREAM_FAILED;
    }
}

int tcalc_checked_listing(const char *text, size_t length, uint64_t budget, uint64_t check_allowance,
                           FILE *out, FILE *err) {
    int status;
    TcalcProofStream *reader = tcalc_stream_open(text, length, budget, err, &status);
    if (!reader) return status;
    Run *run = &reader->source->run;
    TcGoal goal = run->d.goal;
    ProgramView program = proof_program(run);
    if (!tc_goal_listing(goal) || !tc_lists_claims(goal)) {
        fputs("expected a listing of proof claims\n", err);
        status = 2;
    }
    TcalcStreamView view = tcalc_stream_view(reader);
    while (!status && view.state == TC_STREAM_ACTIVE) {
        TcTerm claim;
        if (!tcalc_stream_next(reader, &claim)) {
            status = 1;
            break;
        }
        view = tcalc_stream_view(reader);
        if (claim) {
            uint64_t left = check_allowance;
            TcDecision checked = tc_check_proof_claim(run->terms, &program, &run->how, claim, &left, NULL, false);
            if (checked != TC_DECIDED_ADMITTED) {
                fputs(checked == TC_DECIDED_INTERRUPTED ? "claim check ran out of work\n" :
                      "could not recheck a listed claim\n", err);
                status = 1;
                break;
            }
            fputs(goal.path ? "(reached " : "(edge ", out);
            tc_print(run->terms, claim, out);
            fputs(")\n", out);
        } else if (!view.remaining && view.state == TC_STREAM_ACTIVE) {
            view.state = TC_STREAM_INCOMPLETE;
        }
    }
    if (!status) {
        tc_print_goal_status(out, goal, false, false,
                             view.state == TC_STREAM_DONE ? "complete" : "unfinished", view.spent);
        status = ferror(out) ? 1 : 0;
    }
    tcalc_stream_close(reader);
    return status;
}

static TcalcProofStream *stream_open(const char *text, size_t length, uint64_t budget,
                                    bool outcomes, bool probes, FILE *err, int *status) {
    *status = 1;
    TcalcProofStream *reader = calloc(1, sizeof *reader);
    ProofSource *source = calloc(1, sizeof *source);
    ProofPoint *point = new_point(probes);
    if (!reader || !source || !point) {
        free(reader); free(source); free(point);
        return NULL;
    }
    Run *run = &source->run;
    char profile[48];
    snprintf(profile, sizeof profile, "budget=%" PRIu64 "%s", budget,
             outcomes ? ",binders=indices" : "");
    *status = run_open(run, text, length, "tcalc", profile, NULL, err);
    if (*status) {
        free(reader); free(source); free(point);
        return NULL;
    }
    reader->source = source;
    reader->point = point;
    atomic_init(&point->refs, 1);
    atomic_init(&source->readers, 1);
    TcGoal goal = run->d.goal;
    if (outcomes) {
        if (!budget || goal.sort || run->commands || run->d.proof_claim || run->every_step ||
            run->how.observe != TC_OBSERVE_OUTCOMES ||
            (run->how.step == TC_STEP_EVERY && run->how.store == TC_STORE_SET)) {
            fputs("expected one breadth-first outcome interpretation and positive budget", err);
            tcalc_stream_close(reader);
            *status = 2;
            return NULL;
        }
        if (probes && (run->how.step != TC_STEP_ONE || run->how.backend != TC_BACKEND_C)) {
            fputs("single probes require step one on the C backend", err);
            tcalc_stream_close(reader);
            *status = 2;
            return NULL;
        }
        source->exploration = tc_exploration_open(run->program, &run->how, probes, NULL);
        if (!source->exploration) {
            tcalc_stream_close(reader);
            *status = 1;
            return NULL;
        }
        const TcOutcomes *o = tc_exploration_view(source->exploration);
        uint64_t spent = tc_outcomes_work(o);
        point->view = (TcalcStreamView){.outcomes = true, .probes = probes, .state = TC_STREAM_ACTIVE,
            .spent = spent, .remaining = budget - spent, .reached = tc_outcomes_states(o)};
        return reader;
    }
    if (!goal.sort || goal.witness || goal.readback || run->d.proof_claim ||
        run->d.proof_assumptions || (!goal.target && !tc_goal_listing(goal)) ||
        !tc_ground(run->terms, goal.source) || (goal.target && !tc_ground(run->terms, goal.target))) {
        fputs("expected closed contextual proof discovery", err);
        tcalc_stream_close(reader);
        *status = 2;
        return NULL;
    }
    ProgramView program = proof_program(run);
    uint64_t left = budget;
    TcDecision start = tc_proof_cursor_open(run->terms, &program, &run->how, goal,
                                            (TcOpenScope){0}, &left, &source->cursor);
    point->view = (TcalcStreamView){.state = stream_state(start),
                                    .spent = budget - left, .remaining = left};
    if (point->view.state == TC_STREAM_FAILED || run->terms->failed) {
        tcalc_stream_close(reader);
        *status = 1;
        return NULL;
    }
    return reader;
}

TcalcProofStream *tcalc_stream_open(const char *text, size_t length, uint64_t budget,
                                  FILE *err, int *status) {
    return stream_open(text, length, budget, false, false, err, status);
}

TcalcProofStream *tcalc_outcomes_open(const char *text, size_t length, uint64_t budget,
                                    FILE *err, int *status) {
    return stream_open(text, length, budget, true, false, err, status);
}

TcalcProofStream *tcalc_probes_open(const char *text, size_t length, uint64_t budget,
                                  FILE *err, int *status) {
    return stream_open(text, length, budget, true, true, err, status);
}

TcalcProofStream *tcalc_stream_copy(const TcalcProofStream *reader) {
    if (!reader || reader->point->refs == SIZE_MAX || reader->source->readers == SIZE_MAX) return NULL;
    TcalcProofStream *copy = malloc(sizeof *copy);
    if (copy) {
        *copy = *reader;
        ++copy->source->readers;
        ++copy->point->refs;
    }
    return copy;
}

TcalcStreamView tcalc_stream_view(const TcalcProofStream *reader) {
    TcalcStreamView v = reader->point->view;
    v.advances += reader->offset;
    v.met += reader->met;
    v.decided += reader->decided;
    return v;
}

/* A change of charge, published state, claim or status always starts a
 * new block. A reader never observes the cumulative totals of its peers. */
static bool pack_probe(ProofPoint *block, TcalcStreamView prev, TcalcStreamView next) {
    if (!prev.probes || block->length == PROBES_PER_BLOCK || next.state != TC_STREAM_ACTIVE ||
        next.claims != prev.claims || next.spent != prev.spent || next.remaining != prev.remaining ||
        next.reached != prev.reached || next.terminals != prev.terminals ||
        next.met - prev.met > 1 || next.decided - prev.decided > 1) return false;
    unsigned delta = (unsigned)(next.met - prev.met) | ((unsigned)(next.decided - prev.decided) << 1);
    unsigned at = block->length++;
    block->deltas[at / 4] |= (unsigned char)(delta << (2 * (at % 4)));
    return true;
}

static void read_probe(TcalcProofStream *reader) {
    unsigned at = reader->offset++;
    unsigned delta = reader->point->deltas[at / 4] >> (2 * (at % 4));
    reader->met += delta & 1;
    reader->decided += (delta >> 1) & 1;
}

static bool stream_advance(TcalcProofStream *reader) {
    ProofPoint *here = reader->point;
    if (here->view.state != TC_STREAM_ACTIVE) return here->view.state != TC_STREAM_FAILED;
    if (reader->offset < here->length) {
        read_probe(reader);
        return true;
    }
    if (!here->next) {
        ProofSource *source = reader->source;
        TcalcStreamView prev = tcalc_stream_view(reader);
        if (prev.advances == UINT64_MAX || !tc_memory_reserve()) return false;
        ProofPoint *next = source->spare ? source->spare : new_point(prev.probes);
        if (!next) return false;
        next->view = prev;
        ++next->view.advances;
        if (source->exploration) {
            bool more = tc_exploration_visit(source->exploration);
            const TcOutcomes *o = tc_exploration_view(source->exploration);
            next->view.spent = tc_outcomes_work(o);
            next->view.remaining = source->run.how.budget - next->view.spent;
            next->view.reached = tc_outcomes_states(o);
            next->view.terminals = tc_outcomes_count(o);
            if (next->view.probes) {
                next->view.met = tc_outcomes_atoms_met(o);
                next->view.decided = tc_outcomes_matches(o);
            }
            if (!more) {
                next->view.state = tc_outcomes_finished(o) ? TC_STREAM_DONE : TC_STREAM_INCOMPLETE;
                if (!tc_outcomes_complete_memory(o) || tc_outcomes_decider_failed(o))
                    next->view.state = TC_STREAM_FAILED;
                next->view.claims = 1;
                shortcuts_counted(o);
            }
        } else {
            TcProofAnswer answer = tc_proof_cursor_next(source->cursor, &next->view.remaining);
            next->view.spent += prev.remaining - next->view.remaining;
            next->view.state = stream_state(answer.status);
            if (next->view.state == TC_STREAM_ACTIVE && !answer.more)
                next->view.state = TC_STREAM_DONE;
            if (answer.claim) {
                next->incoming = answer.claim;
                ++next->view.claims;
            }
        }
        if (source->run.terms->failed || tc_memory_short())
            next->view.state = TC_STREAM_FAILED;
        if (pack_probe(here, prev, next->view)) {
            source->spare = next;
            read_probe(reader);
            return true;
        }
        source->spare = NULL;
        atomic_init(&next->refs, 1);
        here->next = next;
    }
    ProofPoint *next = here->next;
    if (next->refs == SIZE_MAX || next->view.state == TC_STREAM_FAILED) return false;
    ++next->refs;
    reader->point = next;
    reader->offset = reader->met = reader->decided = 0;
    release_point(here);
    return true;
}

bool tcalc_stream_next(TcalcProofStream *reader, TcTerm *claim) {
    *claim = 0;
    if (reader->source->exploration) return false;
    uint64_t before = reader->point->view.claims;
    if (!stream_advance(reader)) return false;
    if (reader->point->view.claims != before) *claim = reader->point->incoming;
    return true;
}

bool tcalc_stream_visit(TcalcProofStream *reader, FILE *out, bool *emitted) {
    uint64_t before = reader->point->view.claims;
    *emitted = false;
    if (!stream_advance(reader)) return false;
    if (reader->point->view.claims == before) return true;
    *emitted = true;
    ProofSource *source = reader->source;
    if (!source->exploration) return tcalc_stream_write(reader, reader->point->incoming, out);
    Run *run = &source->run;
    print_interpretation(run->program, &run->how, NULL, out);
    return write_outcomes(run->program, &run->how, run->output,
                          tc_exploration_view(source->exploration), reader->point->view.spent, out);
}

bool tcalc_stream_write(const TcalcProofStream *reader, TcTerm claim, FILE *out) {
    if (!claim || claim != reader->point->incoming) return false;
    tc_print(reader->source->run.terms, claim, out);
    return fputc('\n', out) != EOF && !ferror(out);
}

int tcalc_run_text(const char *text, size_t length, const char *syntax, const char *profile_text,
                   const char *version, FILE *out, FILE *err) {
    return tcalc_run_text_options(text, length, syntax, profile_text, version, NULL, out, err);
}

/* A query file and an interactive batch use the same session and
 * prefix runner. The caller retains the file session across barriers.
 * Only background workers need another copy. */
struct TcalcSession {
    Run run;
    TcJudgmentSession *judgments;
};

static bool open_queries(TcalcSession *session, FILE *out, FILE *err, int *status) {
    Run *run = &session->run;
    session->judgments = tc_judgments_open_queries(run->d.judgments, run->program, &run->how,
                                                   out, err, status);
    if (!session->judgments && run->terms->failed) *status = 1;
    return session->judgments != NULL;
}

TcalcSession *tcalc_open_query_replica(const TcalcQueryFile *file, FILE *sink, int *status) {
    *status = 1;
    TcalcSession *copy = calloc(1, sizeof *copy);
    if (!copy) return NULL;
    *status = run_open(&copy->run, file->text, file->length, file->syntax,
                       file->profile, file->version, sink);
    if (!*status) {
        if (open_queries(copy, sink, sink, status)) return copy;
        run_close(&copy->run);
    }
    free(copy);
    return NULL;
}

typedef struct { bool (*stop)(void); } TcalcInterrupted;

static bool tcalc_query_interrupted(void *p) {
    return ((TcalcInterrupted *)p)->stop();
}

int tcalc_run_text_threads(const char *text, size_t length, const char *syntax, const char *profile,
                           const char *version, uint32_t threads, bool (*interrupted)(void),
                           FILE *out, FILE *err) {
    const TcalcRunOptions options = {.workers = threads, .interrupted = interrupted};
    return tcalc_run_text_options(text, length, syntax, profile, version, &options, out, err);
}

static int run_query_waves(TcalcSession *session, const char *text, size_t length, const char *syntax,
                           const char *profile_text, const char *version, uint32_t threads,
                           bool (*interrupted)(void), FILE *out, FILE *err) {
    Run *run = &session->run;
    int status = 0;
    if (open_queries(session, out, err, &status)) {
        const TcalcQueryFile file = {text, length, syntax, profile_text, version, run->d.judgments};
        TcalcInterrupted cancel = {interrupted};
        TcalcBatchOptions options = {
            .threads = threads > 64u ? 64u : threads, .max_wave = 256,
            .worker_stack_bytes = cetta_deep_call_stack(),
            .commit_mode = CETTA_MAM_COMMIT_PREFIX, .allow_serial_fallback = true,
            .stop_on_error = true, .interrupt_ctx = &cancel,
            .interrupt_fn = interrupted ? tcalc_query_interrupted : NULL
        };
        CettaMamPrefixReport rep = tcalc_run_query_batch(&file, session, options, out, err);
        tc_judgment_session_close(session->judgments);
        if (run->terms->failed || rep.status == CETTA_MAM_PREFIX_NO_MEMORY) {
            if (!ferror(out)) fputs("error: out of memory\n", err);
            status = 1;
        } else if (rep.status == CETTA_MAM_PREFIX_INTERRUPTED) {
            fputs("error: interrupted\n", err);
            status = 1;
        } else if (rep.status == CETTA_MAM_PREFIX_REFUSED) {
            status = rep.reason_code ? (int)rep.reason_code : 2;
        } else status = rep.status != CETTA_MAM_PREFIX_OK || ferror(out) || ferror(err);
    } else if (status == 1 && !ferror(out)) {
        fputs("error: out of memory\n", err);
    }
    return status;
}

/* So many bytes of terms are worth it that a session drops those that it does not need any more. Tests set another number:
 * with CETTA_TCALC_SESSION_ROOM=0 it does that before each operation. */
static size_t session_room(void) {
    const char *bytes = getenv("CETTA_TCALC_SESSION_ROOM");
    return bytes ? (size_t)strtoull(bytes, NULL, 10) : (size_t)1 << 24;
}

TcalcSession *tcalc_session_open(const char *text, size_t length, const char *profile, FILE *out, FILE *err, int *status) {
    TcalcSession *session = calloc(1, sizeof *session);
    *status = 1;
    if (!session) {
        fputs("error: out of memory\n", err);
        return NULL;
    }
    Run *run = &session->run;
    if ((*status = run_open(run, text, length, "tcalc", profile, NULL, err))) {
        free(session);
        return NULL;
    }
    if (!run->d.judgments || run->commands || run->d.goal.sort || run->d.proof_claim) {
        fputs("error: a session is opened on a program with judgments and without questions\n", err);
        *status = 2;
    } else session->judgments = tc_judgment_session_open(run->d.judgments, run->program, &run->how, NULL, out, err, status);
    if (session->judgments && !run->terms->failed) {
        tc_session_drops_terms(session->judgments, session_room());
        return session;
    }
    if (run->terms->failed) *status = 1;
    tc_judgment_session_close(session->judgments);
    if (*status == 1) fputs("error: out of memory\n", err);
    run_close(run);
    free(session);
    return NULL;
}

TcJudgmentSession *tcalc_session_judgments(TcalcSession *session) { return session->judgments; }

int tcalc_session_command(TcalcSession *session, const char *text, size_t length, FILE *out, FILE *err) {
    TcSyntaxError e;
    int status = tc_session_command(session->judgments, (TcText){text, length}, out, err, &e);
    if (e.line) fprintf(err, "error: %zu:%zu: %s\n", e.line, e.column, e.message);
    else if (status == 1) fputs("error: out of memory\n", err);
    return status;
}

void tcalc_session_close(TcalcSession *session) {
    if (!session) return;
    const TcTerms *terms = session->run.terms;
    if (!session->run.commands && getenv("CETTA_TCALC_POOL_STATS")) {
        TcRegionStats rs;
        tc_session_region_stats(session->judgments, &rs);
        if (rs.calls)
            fprintf(stderr, "(TransformPool live=%zu bytes=%zu collections=%" PRIu64
                    " region_calls=%zu region_resets=%zu region_nodes_dropped=%" PRIu64
                    " region_peak_nodes=%" PRIu64 " region_fallbacks=%zu)\n",
                    tc_terms_live(terms), tc_terms_size(terms), tc_terms_collections(terms),
                    rs.calls, rs.resets, rs.nodes_dropped, rs.peak_nodes, rs.fallbacks);
        else
            fprintf(stderr, "(TransformPool live=%zu bytes=%zu collections=%" PRIu64 ")\n", tc_terms_live(terms),
                    tc_terms_size(terms), tc_terms_collections(terms));
    }
    tc_judgment_session_close(session->judgments);
    run_close(&session->run);
    free(session);
}

int tcalc_inspect_text(const char *text, size_t length, TcalcInspect visit,
                       void *env, FILE *err) {
    if (!text || !visit || !err) return 2;
    Run run;
    int status = run_open(&run, text, length, "tcalc", NULL, NULL, err);
    if (status) return status;
    status = visit(env, run.program, run.terms, &run.how, run.every_step,
                   run.commands || run.d.goal.sort || run.d.proof_claim);
    run_close(&run);
    return status;
}

/* The selected schedule is advisory. Ask only after the actual source
 * has been elaborated and all profile overrides have been applied. No
 * output is committed until the report is complete and within budget. */
static bool planned_outcomes(Run *run, const TcalcPlanner *planner, uint32_t workers,
                             FILE *out, FILE *err, int *status) {
    const TcInterpretation *how = &run->how;
    if (run->reference || !planner || !planner->try_run || !planner->release || run->every_step ||
        run->output.notation != TC_NOTATION_TCALC || how->step != TC_STEP_ONE ||
        how->observe != TC_OBSERVE_OUTCOMES || how->backend != TC_BACKEND_C ||
        how->conditions || how->view || how->regions || how->presentations ||
        how->internal != TC_INTERNAL_PRESENTATION || tc_program_has_contexts(run->program) ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS) || cetta_kernel_requested() != CETTA_KERNEL_C)
        return false;
    TcalcPlan plan = {0};
    const TcalcReport *r = &plan.report;
    bool proposed = planner->try_run(run->program, how, workers, &plan, err);
    bool use = debit(&run->paid, r, how->budget) && proposed &&
        r->finished && r->memory_ok && r->states && r->work <= how->budget &&
        r->outcomes <= UINT32_MAX && r->outcomes <= r->states && (r->outcomes || r->cyclic) &&
        (!r->outcomes || (r->outcome && r->atom_count));
    for (size_t i = 0; use && i < r->outcomes; ++i)
        if (r->atom_count[i] && !r->outcome[i]) use = false;
    if (use) use = print_report(run->program, how, run->output, *r, out);
    if (use) *status = ferror(out) ? 1 : 0;
    else run->paid.charges.discarded = tcalc_work_spent(run->paid.charges);
    planner->release(&plan);
    return use;
}

static int ordinary_outcomes(Run *run, const TcalcExplorer *explorer, FILE *out, FILE *err) {
    if (!explorer || (explorer->single_policy && run->every_step) ||
        (explorer->automatic && (!tc_program_has_binding(run->program) || run->every_step)))
        return each_step(run, outcomes_action, err, out);
    int first = run->every_step ? 0 : (int)run->how.step;
    int last = run->every_step ? TC_STEP_COUNT - 1 : (int)run->how.step;
    for (int s = first; s <= last; s++) {
        run->how.step = (TcStep)s;
        if (run->every_step) run->paid = (Allowance){0};
        bool done = run_one_with(explorer, run->program, &run->how, run->output, &run->paid, out, err);
        if (!done) return 1;
    }
    return 0;
}

int tcalc_run_text_options(const char *text, size_t length, const char *syntax,
                           const char *profile, const char *version,
                           const TcalcRunOptions *options, FILE *out, FILE *err) {
    const TcalcExplorer *fallback = options ? options->fallback : NULL;
    if (options && options->receipt) *options->receipt = (TcalcWork){0};
    uint32_t workers = options && options->workers ? options->workers : 1;
    TcalcSession session = {0};
    Run *run = &session.run;
    int status = run_open(run, text, length, syntax, profile, version, err);
    if (status) return status;
    if (run->d.goal.sort || run->d.proof_claim) {
        status = prove_goal(run, out, err);
    } else if (run->commands) {
        if (fallback && fallback->judgments)
            status = fallback->judgments(fallback->env, run->d.judgments, run->program, &run->how, out, err);
        else if (workers > 1 && tc_judgments_query_count(run->d.judgments) > 1u)
            status = run_query_waves(&session, text, length, syntax, profile, version, workers,
                                     options->interrupted, out, err);
        else status = tc_judgments_run(run->d.judgments, run->program, &run->how, out, err);
    } else if (!planned_outcomes(run, options ? options->planner : NULL, workers, out, err, &status)) {
        status = ordinary_outcomes(run, fallback, out, err);
    }
    if (options && options->receipt && !run->every_step) *options->receipt = run->paid.charges;
    if (run->paid.charges.planning && options && options->planner && options->planner->account)
        options->planner->account(run->paid.charges, err);
    run_close(run);
    return status;
}

int tcalc_run_text_with(const char *text, size_t length, const char *syntax,
                        const char *profile, const char *version,
                        const TcalcExplorer *explorer, FILE *out, FILE *err) {
    const TcalcRunOptions options = {.fallback = explorer};
    return tcalc_run_text_options(text, length, syntax, profile, version, &options, out, err);
}

/* ---- One step, and a query, from MeTTa (native/tcalc/tcalc_cetta_module.c) -- */

/* Atoms read as a state: a text of atoms alone, into the run's terms. */
static TcProgram *read_state(Run *run, const char *text, size_t length, FILE *err, int *status) {
    TcDeclarations d;
    TcSyntaxError e;
    TcProgram *state = tc_read_program(run->terms, text, length, &d, &e);
    if (!state) {
        if (e.line) fprintf(err, "error: the state, %zu:%zu: %s\n", e.line, e.column, e.message);
        else fprintf(err, "error: out of memory\n");
        *status = e.line ? 2 : 1;
        return NULL;
    }
    bool declared = d.has_version || d.has_step || d.has_ask || d.has_store || d.has_matches ||
                    d.has_backend || d.has_observe || d.has_schedule || d.has_budget || d.has_region ||
                    d.judgments || d.goal.sort || d.proof_claim;
    free(d.region);
    tc_judgments_free(d.judgments);
    if (declared || tc_program_has_contexts(state) || tc_program_rules(state) > 0) {
        fprintf(err, "error: a state is atoms alone, with no rule or declaration\n");
        tc_program_free(state);
        *status = 2;
        return NULL;
    }
    *status = 0;
    return state;
}

static bool step_write(Run *run, const TcProgram *state, const TcOutcomes *o, FILE *out) {
    print_interpretation(run->program, &run->how, state, out);
    if (!o) return false;
    bool ok = true;
    size_t count = tc_outcomes_count(o);
    for (size_t i = 0; ok && i < count; i++) {
        size_t m;
        const TcTerm *next = tc_outcome_atoms(o, i, &m);
        char *t = atoms_text(run->terms, next, m, run->output, tc_listed_spellings(run->terms, o, i, false));
        if (!(ok = t != NULL)) break;
        fprintf(out, "(successor%s)\n", t);
        free(t);
    }
    for (size_t i = 0; ok && i < tc_outcomes_ambiguous(o); i++) {
        size_t m, matches;
        const TcTerm *at = tc_ambiguous_atoms(o, i, &m, &matches);
        char *t = atoms_text(run->terms, at, m, run->output, tc_listed_spellings(run->terms, o, i, true));
        if (!(ok = t != NULL)) break;
        fprintf(out, "(ambiguous (matches %zu)%s)\n", matches, t);
        free(t);
    }
    if (ok) fprintf(out, "(stepped (successors %zu) (finished %s)%s)\n", count,
                    tc_outcomes_finished(o) ? "true" : "false",
                    tc_outcomes_shortcuts_disagreed(o) ? " (shortcuts disagreed)" : "");
    ok = ok && tc_outcomes_complete_memory(o);
    shortcuts_counted(o);
    return ok;
}

static bool step_action(Run *run, void *env, FILE *out) {
    TcOutcomes *o = tc_successors_of(run->program, &run->how, env);
    bool ok = step_write(run, env, o, out);
    tc_outcomes_free(o);
    return ok;
}

struct TcalcStep {
    Run run;
    TcProgram *state;
    TcExploration *scan;
    bool ended;
};

static int step_read(TcalcStep *s, const char *program, size_t length, const char *state,
                     size_t state_length, const char *profile, FILE *err) {
    int status = run_open(&s->run, program, length, "tcalc", profile, NULL, err);
    if (status) return status;
    if (s->run.commands) {
        fputs("error: a premised program uses query and fire commands\n", err);
        status = 2;
    } else s->state = read_state(&s->run, state, state_length, err, &status);
    if (status) run_close(&s->run);
    return status;
}

static void step_release(TcalcStep *s) {
    if (s->scan) {
        tc_exploration_release(s->scan);
        free(s->scan);
    }
    tc_program_free(s->state);
    run_close(&s->run);
}

void tcalc_step_close(TcalcStep *s) {
    if (!s) return;
    step_release(s);
    free(s);
}

TcalcStep *tcalc_step_open(const char *program, size_t length, const char *state, size_t state_length,
                           const char *profile, FILE *err, int *status) {
    TcalcStep *s = calloc(1, sizeof *s);
    if (!s) { *status = 1; return NULL; }
    *status = step_read(s, program, length, state, state_length, profile, err);
    if (*status) { free(s); return NULL; }
    if (!s->run.every_step && s->run.how.step == TC_STEP_ONE && s->run.how.backend == TC_BACKEND_C) {
        s->scan = tc_exploration_open(s->run.program, &s->run.how, true, s->state);
        if (s->scan) return s;
        *status = 1;
    }
    tcalc_step_close(s);
    return NULL;
}

bool tcalc_step_visit(TcalcStep *s) {
    s->ended = !tc_exploration_visit(s->scan);
    return !s->ended;
}

bool tcalc_step_write(TcalcStep *s, FILE *out) {
    return s->ended && step_write(&s->run, s->state, tc_exploration_view(s->scan), out);
}

int tcalc_step_text(const char *program, size_t length, const char *state, size_t state_length,
                    const char *profile, FILE *out, FILE *err) {
    TcalcStep s = {0};
    int status = step_read(&s, program, length, state, state_length, profile, err);
    if (status) return status;
    status = each_step(&s.run, step_action, s.state, out);
    step_release(&s);
    return status;
}

/* query: in each outcome, the atoms a read of the pattern can select.  An atom
 * is selected when the rule (read PATTERN) has a step from the state of that
 * atom alone: the pattern and the atom unify.  The answers are finished when
 * the outcomes are and each atom's step was decided. */
static bool query_action(Run *run, void *env, FILE *out) {
    TcProgram *reader = env;
    print_interpretation(run->program, &run->how, NULL, out);
    TcOutcomes *o = tc_explore(run->program, &run->how);
    if (!o) return false;
    TcInterpretation one = {.step = TC_STEP_ONE, .ask = run->how.ask, .store = TC_STORE_MULTISET,
                            .matches = TC_MATCHES_SYMMETRIC, .budget = run->how.budget, .backend = TC_BACKEND_C,
                            .observe = TC_OBSERVE_OUTCOMES, .shortcuts = run->how.shortcuts,
                            .shortcut_period = run->how.shortcut_period, .internal = run->how.internal,
                            .presentations = run->how.presentations};
    size_t n = tc_outcomes_count(o);
    char **line = calloc(n ? n : 1, sizeof *line);
    bool ok = line != NULL, finished = tc_outcomes_finished(o);
    for (size_t i = 0; ok && i < n; i++) {   /* each outcome: its atoms, then those selected */
        size_t m;
        const TcTerm *atoms = tc_outcome_atoms(o, i, &m);
        TcTerm *chosen = malloc((m ? m : 1) * sizeof *chosen);
        size_t k = 0;
        ok = chosen != NULL;
        for (size_t j = 0; ok && j < m; j++) {
            TcOutcomes *s = tc_successors(reader, &one, &atoms[j], 1);
            ok = s != NULL && tc_outcomes_complete_memory(s);
            if (ok && tc_outcomes_count(s) > 0) chosen[k++] = atoms[j];
            if (ok && !tc_outcomes_finished(s)) finished = false;
            if (s) shortcuts_counted(s);
            tc_outcomes_free(s);
        }
        char *all = ok ? atoms_text(run->terms, atoms, m, run->output, 0) : NULL;
        char *picked = all ? atoms_text(run->terms, chosen, k, run->output, 0) : NULL;
        if (picked) {
            size_t size = strlen(all) + strlen(picked) + 32;
            if ((line[i] = malloc(size)))
                snprintf(line[i], size, "(answers (outcome%s)%s)", all, picked);
        }
        ok = line[i] != NULL;
        free(all); free(picked); free(chosen);
    }
    if (ok) {
        qsort(line, n, sizeof *line, text_order);   /* the order outcomes print in */
        for (size_t i = 0; i < n; i++) fprintf(out, "%s\n", line[i]);
        fprintf(out, "(explored (states %" PRIu64 ") (work %" PRIu64 ") (finished %s) (cycle %s))\n",
                tc_outcomes_states(o), tc_outcomes_work(o),
                finished ? "true" : "false", tc_outcomes_cyclic(o) ? "true" : "false");
    }
    for (size_t i = 0; line && i < n; i++) free(line[i]);
    free(line);
    ok = ok && tc_outcomes_complete_memory(o);
    shortcuts_counted(o);
    tc_outcomes_free(o);
    return ok;
}

int tcalc_query_text(const char *program, size_t length, const char *pattern, size_t pattern_length,
                     const char *profile, FILE *out, FILE *err) {
    Run run;
    int status = run_open(&run, program, length, "tcalc", profile, NULL, err);
    if (status) return status;
    if (run.commands) {
        fputs("error: query a premised judgment with (query J INPUT ...) in its program\n", err);
        run_close(&run);
        return 2;
    }
    /* the reading rule, in the run's terms: its unknowns are the pattern's */
    const char *head = "(rule tcalc-query (read ", *tail = "))";
    size_t size = strlen(head) + pattern_length + strlen(tail) + 1;
    char *text = malloc(size);
    TcProgram *reader = NULL;
    if (!text) status = 1;
    else {
        snprintf(text, size, "%s%.*s%s", head, (int)pattern_length, pattern, tail);
        TcDeclarations d;
        TcSyntaxError e;
        reader = tc_read_program(run.terms, text, strlen(text), &d, &e);
        if (reader) { free(d.region); tc_judgments_free(d.judgments); }
        else if (e.line) { fprintf(err, "error: the pattern: %s\n", e.message); status = 2; }
        else status = 1;
        free(text);
    }
    if (reader) {
        status = each_step(&run, query_action, reader, out);
        tc_program_free(reader);
    }
    run_close(&run);
    return status;
}
/* The whole of a file; NULL, with *status set, when it cannot be read. */
static char *read_file(const char *path, size_t *length, int *status) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "error: cannot open %s\n", path); *status = 2; return NULL; }
    char *text = NULL;
    size_t cap = 0;
    *length = 0;
    for (;;) {
        if (*length == cap) {
            cap = cap ? cap * 2 : 65536;
            char *g = realloc(text, cap);
            if (!g) { free(text); fclose(f); fputs("error: out of memory\n", stderr); *status = 1; return NULL; }
            text = g;
        }
        size_t got = fread(text + *length, 1, cap - *length, f);
        *length += got;
        if (got == 0) break;
    }
    bool bad = ferror(f) != 0;
    fclose(f);
    if (bad) { free(text); fprintf(stderr, "error: cannot read %s\n", path); *status = 2; return NULL; }
    return text;
}

int cetta_tcalc_run_file(const char *path, const char *profile, const char *version,
                         const char *syntax) {
    return cetta_tcalc_run_file_options(path, profile, version, syntax, NULL);
}

int cetta_tcalc_run_file_threads(const char *path, const char *profile, const char *version,
                                 const char *syntax, uint32_t threads, bool (*interrupted)(void)) {
    const TcalcRunOptions options = {.workers = threads, .interrupted = interrupted};
    return cetta_tcalc_run_file_options(path, profile, version, syntax, &options);
}

int cetta_tcalc_run_file_with(const char *path, const char *profile, const char *version,
                              const char *syntax, const TcalcExplorer *explorer) {
    const TcalcRunOptions options = {.fallback = explorer};
    return cetta_tcalc_run_file_options(path, profile, version, syntax, &options);
}

int cetta_tcalc_run_file_options(const char *path, const char *profile, const char *version,
                                const char *syntax, const TcalcRunOptions *options) {
    size_t length;
    int status;
    tc_out_of_memory_status(1);
    char *text = read_file(path, &length, &status);
    if (!text) return status;
    if (!syntax) syntax = tc_notation_name(tc_notation_of_path(path));
    status = tcalc_run_text_options(text, length, syntax, profile, version, options, stdout, stderr);
    free(text);
    if (!fflush(stdout) && !ferror(stdout)) return status;
    fputs("error: cannot write the answers\n", stderr);
    return 1;
}

/* ---- Printing join plans ---------------------------------------------------
 * The words of tc_program_plans (tcalc_core.h), read as any backend reads
 * them: the indexes, then each rule's plans, an op a line. */
static void plan_print_path(uint32_t path, FILE *out) {
    fprintf(out, "%u", path & 1023u);
    if (path >> 10 & 1023u) fprintf(out, ".%u", (path >> 10 & 1023u) - 1);
    if (path >> 20) fprintf(out, ".%u", (path >> 20) - 1);
}

static void plan_print_relation(const TcTerms *t, uint32_t head, uint32_t length, FILE *out) {
    fputs("(relation ", out);
    if (head) tc_print(t, head, out); else fputs("()", out);
    fprintf(out, " %u)", length);
}

static void plan_print_probe(const TcTerms *t, const uint32_t *w, uint32_t probe, FILE *out) {
    uint32_t head = w[probe + 1], index = w[probe + 3], level = w[probe + 4];
    if (head == TC_PLAN_OPEN) { fputs(" (open)", out); return; }
    fputc(' ', out);
    plan_print_relation(t, head, w[probe + 2], out);
    if (index == TC_PLAN_NONE) { fputs(" (atoms)", out); return; }
    fprintf(out, " (index %u %u) (keys", index, level);
    for (uint32_t l = 0; l < level; l++) { fputc(' ', out); tc_print(t, w[probe + 5 + l], out); }
    fputc(')', out);
}

static void plans_print(TcProgram *program, const uint32_t *w, FILE *out) {
    static const char *const names[] = {"probe", "unify", "check", "absent", "tell", "take", "make"};
    const TcTerms *t = tc_program_terms(program);
    uint32_t at = w[1], rules = w[0];
    for (uint32_t c = 0; c < w[at]; c++) {
        uint32_t index = w[at + 1 + c];
        fprintf(out, "(index %u ", c);
        plan_print_relation(t, w[index], w[index + 1], out);
        fputs(" (paths", out);
        for (uint32_t l = 0; l < w[index + 2]; l++) { fputc(' ', out); plan_print_path(w[index + 5 + l], out); }
        fputc(')', out);
        uint32_t domain = w[index + 3];
        if (domain) {
            fputs(" (domain", out);
            for (uint32_t i = 0; i < w[domain]; i++) { fputc(' ', out); tc_print(t, w[domain + 1 + i], out); }
            fputc(')', out);
        }
        fputs(")\n", out);
    }
    for (uint32_t r = 0; r < rules; r++) {
        fprintf(out, "(plans %s", tc_program_rule_name(program, r));
        uint32_t record = w[2 + r];
        if (!record) { fputs(" (as an earlier rule))\n", out); continue; }
        for (uint32_t e = 0; e < w[record]; e++) {
            if (e + 1 < w[record]) fprintf(out, "\n  (enter %u", e); else fputs("\n  (every", out);
            uint32_t plan = w[record + 1 + e];
            for (uint32_t k = 0; k < w[plan]; k++) {
                const uint32_t *op = w + plan + 1 + 4 * k;
                fprintf(out, "\n    (%s %u", names[op[0]], op[1]);
                if (op[0] == TC_PLAN_PROBE || op[0] == TC_PLAN_ABSENT) plan_print_probe(t, w, op[2], out);
                fputc(')', out);
            }
            fputc(')', out);
        }
        fputs(")\n", out);
    }
}

int cetta_tcalc_plans_file(const char *path, const char *syntax) {
    size_t length;
    int status;
    char *text = read_file(path, &length, &status);
    if (!text) return status;
    if (!syntax) syntax = tc_notation_name(tc_notation_of_path(path));
    Run run;
    status = run_open(&run, text, length, syntax, NULL, NULL, stderr);
    free(text);
    if (status) return status;
    size_t words = 0;
    const uint32_t *plans = tc_program_plans(run.program, &words);
    status = words ? 0 : 1;
    if (words) plans_print(run.program, plans, stdout);
    else fprintf(stderr, "error: out of memory\n");
    if (words && run.commands) status = tc_judgments_plans(run.d.judgments, run.program, &run.how, stdout, stderr);
    run_close(&run);
    return status;
}

int cetta_tcalc_translate_file(const char *path, const char *from, const char *to) {
    TcNotation source, target;
    if (!from) from = tc_notation_name(tc_notation_of_path(path));
    if (!tc_notation_from_name(from, &source) || !to || !tc_notation_from_name(to, &target)) {
        fprintf(stderr, "error: tcalc reads the syntaxes tcalc, rho and chr\n");
        return 2;
    }
    size_t length;
    int status;
    char *text = read_file(path, &length, &status);
    if (!text) return status;
    TcCanonical c = {0};
    TcSyntaxError e;
    if (source != TC_NOTATION_TCALC) {   /* first into the canonical form */
        bool ok = tc_notation_translate(source, text, length, &c, &e);
        free(text);
        if (!ok) {
            if (e.line) fprintf(stderr, "error: %zu:%zu: %s\n", e.line, e.column, e.message);
            else fprintf(stderr, "error: out of memory\n");
            return e.line ? 2 : 1;
        }
        text = c.text;
        length = c.length;
        c.text = NULL;
    }
    status = 0;
    if (target == TC_NOTATION_TCALC) {
        fwrite(text, 1, length, stdout);
    } else if (!tc_notation_write(target, text, length, stdout, &e)) {
        size_t line = e.line && source != TC_NOTATION_TCALC && e.line <= c.lines
                      ? c.source_line[e.line - 1] : e.line;
        if (e.line) fprintf(stderr, "error: %zu: %s\n", line, e.message);
        else fprintf(stderr, "error: out of memory\n");
        status = e.line ? 2 : 1;
    }
    free(text);
    tc_canonical_free(&c);
    return status;
}
