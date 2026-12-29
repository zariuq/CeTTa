/* Read the declarations once through Transform's own frontend. A rule is
 * observed at occurrence granularity. Possible dependencies overapproximate
 * the real ones. Only a checked proof can change how a state is explored. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include "evidence_io.h"
#include "internal.h"
#include "digest.h"
#include "tcalc_cli.h"
#include "tcalc_binder.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"
#include "../mam/cetta_mam_parallel_prefix.h"
#include "../../src/deep_call.h"
#include <inttypes.h>
#include <stdlib.h>
#include <unistd.h>

typedef struct {
    const TcProgram *program;
    const TcTerms *terms;
    const TcInterpretation *how;
    ProgramView view;
    bool all_steps, query;
    const TcTerm *seed;
    size_t count;
} System;

static System inspect(const TcProgram *program, const TcTerms *terms,
                      const TcInterpretation *how, bool all_steps, bool query) {
    System s = {.program=program, .terms=terms, .how=how, .view=tc_program_view(program),
                .all_steps=all_steps, .query=query};
    s.seed = tc_program_atoms(program, &s.count);
    return s;
}

static const TcTerm *takes(const System *s, const TcStoredRule *r) {
    return r->takes ? s->view.term + r->terms : NULL;
}
static const TcTerm *reads(const System *s, const TcStoredRule *r) {
    return r->reads ? s->view.term + r->terms + r->takes : NULL;
}
static const TcTerm *makes(const System *s, const TcStoredRule *r) {
    return r->makes ? s->view.term + r->terms + r->takes + r->reads + 2*(size_t)r->tells : NULL;
}
static TcCheck check_at(const System *s, const TcStoredRule *r, size_t i) {
    const uint64_t *words = s->view.check + ((size_t)r->checks + i) * 4;
    return (TcCheck){(TcCheckKind)words[0], (TcTerm)words[1], (TcTerm)words[2], words[3]};
}
static bool store_test(TcCheck c) {
    return c.kind == TC_CHECK_ABSENT || c.kind == TC_CHECK_QUERY || c.kind == TC_CHECK_COUNT;
}

/* A rigid disagreement proves non-overlap even after substitution.
 * Scoped applications and generated names can change shape. Treat them as
 * unknown and leave all binder matching to the machine. */
static bool dynamic(const TcTerms *t, TcTerm term) {
    TcKind kind = tc_kind(t, term);
    if (kind == TC_LOCAL || kind == TC_UNKNOWN) return true;
    return tc_binder_tag(t, term) != TC_SYNTAX;
}

static bool overlap_at(const TcTerms *t, TcTerm a, TcTerm b, size_t depth) {
    if (a == b || depth == TC_RULE_DEPTH || dynamic(t, a) || dynamic(t, b)) return true;
    TcKind ka = tc_kind(t, a), kb = tc_kind(t, b);
    if (ka != TC_EXPRESSION || kb != TC_EXPRESSION) return false;
    uint32_t n = tc_length(t, a);
    if (n != tc_length(t, b)) return false;
    for (uint32_t i = 0; i < n; ++i)
        if (!overlap_at(t, tc_item(t, a, i), tc_item(t, b, i), depth + 1)) return false;
    return true;
}

static bool may_meet(const TcTerms *t, TcTerm a, TcTerm b) {
    return overlap_at(t, a, b, 0);
}

static bool overlaps(const TcTerms *t, const TcTerm *a, size_t na, const TcTerm *b, size_t nb) {
    for (size_t i = 0; i < na; ++i) for (size_t j = 0; j < nb; ++j)
        if (may_meet(t, a[i], b[j])) return true;
    return false;
}

/* Updates can change a positive match or a negative/count/collection test.
 * A contextual rewrite may act arbitrarily far inside another rule's term. */
static bool changes(const System *s, const TcStoredRule *producer, const TcStoredRule *reader) {
    if (producer->contextual || reader->contextual || producer->tells || reader->tells ||
        s->how->conditions || s->query) return true;
    for (size_t side = 0; side < 2; ++side) {
        const TcTerm *terms = side ? makes(s, producer) : takes(s, producer);
        size_t n = side ? producer->makes : producer->takes;
        if (overlaps(s->terms, terms, n, takes(s, reader), reader->takes) ||
            overlaps(s->terms, terms, n, reads(s, reader), reader->reads)) return true;
        /* In a set, a step disappears when all of its effects are
         * already present and its taken atoms are restored. */
        if (s->how->store == TC_STORE_SET &&
            overlaps(s->terms, terms, n, makes(s, reader), reader->makes)) return true;
        for (size_t k = 0; k < reader->check_count; ++k) {
            TcCheck c = check_at(s, reader, k);
            if (store_test(c) && overlaps(s->terms, terms, n, &c.left, 1)) return true;
        }
    }
    return false;
}

static void print_term(FILE *out, const TcTerms *terms, TcTerm term) {
    char *text = NULL;
    size_t size = 0;
    FILE *buffer = open_memstream(&text, &size);
    if (!buffer) { fputs("null", out); return; }
    tc_print(terms, term, buffer);
    if (!fclose(buffer) && !memchr(text, 0, size)) oslf_json(out, text);
    else fputs("null", out);
    free(text);
}

static void head_fields(FILE *out, const TcTerms *terms, TcTerm head, uint32_t arity) {
    size_t n;
    const char *bytes = tc_bytes(terms, head, &n);
    char *label = malloc(n + 1);
    fputs(",\"head\":", out);
    if (label && !memchr(bytes, 0, n)) {
        memcpy(label, bytes, n);
        label[n] = 0;
        oslf_json(out, label);
    } else fputs("null", out);
    free(label);
    fprintf(out, ",\"head_kind\":\"%s\",\"arity\":%u",
            tc_kind(terms, head) == TC_STRING ? "string" : "symbol", arity);
}

static void pattern(FILE *out, const TcTerms *t, TcTerm term) {
    fputs("{\"pattern\":", out);
    print_term(out, t, term);
    uint32_t width = tc_length(t, term);
    if (width && tc_binder_tag(t, term) == TC_SYNTAX) {
        TcTerm head = tc_item(t, term, 0);
        TcKind kind = tc_kind(t, head);
        if (kind == TC_SYMBOL || kind == TC_STRING) head_fields(out, t, head, width - 1);
    }
    if (tc_has_binding(t, term)) fputs(",\"scoped\":true", out);
    fputc('}', out);
}

static void ports(FILE *out, const TcTerms *t, const char *role,
                  const TcTerm *terms, size_t count) {
    fprintf(out, ",\"%s\":[", role);
    for (size_t i = 0; i < count; ++i) {
        if (i) fputc(',', out);
        pattern(out, t, terms[i]);
    }
    fputc(']', out);
}

static bool determined_outputs(const System *s, const TcStoredRule *r);

static bool ground_effects(const System *s) {
    if (s->all_steps || s->how->step != TC_STEP_ONE || s->query ||
        s->view.contextual || s->view.halts || s->how->conditions) return false;
    for (size_t i = 0; i < s->count; ++i)
        if (!tc_ground(s->terms, s->seed[i])) return false;
    for (size_t i = 0; i < s->view.rules; ++i)
        if (!determined_outputs(s, s->view.rule + i)) return false;
    return true;
}

static void effects(const System *s, FILE *out) {
    static const char *const checks[] = {
        [TC_CHECK_EQUAL]="equal", [TC_CHECK_ABSENT]="absent", [TC_CHECK_COUNT]="count",
        [TC_CHECK_QUERY]="query", [TC_CHECK_DIFFERENT]="different",
        [TC_CHECK_LESS]="less", [TC_CHECK_LESS_EQUAL]="less-equal"
    };
    fputs("{\"scope\":", out);
    oslf_json(out, s->query ? "query" : s->view.contextual ? "contextual-roots" : "space");
    bool local = ground_effects(s);
    fprintf(out, ",\"dependency_scope\":\"%s\",\"rules\":[", local ? "closed-space" : "all");
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        if (i) fputc(',', out);
        fputs("{\"name\":", out);
        oslf_json(out, tc_program_rule_name(s->program, (uint32_t)i));
        fprintf(out, ",\"representative\":%u", r->same);
        ports(out, s->terms, "take", takes(s, r), r->takes);
        ports(out, s->terms, "read", reads(s, r), r->reads);
        ports(out, s->terms, "make", makes(s, r), r->makes);
        fprintf(out, ",\"tells\":%u,\"checks\":[", r->tells);
        for (size_t j = 0; j < r->check_count; ++j) {
            TcCheck c = check_at(s, r, j);
            if (j) fputc(',', out);
            fprintf(out, "{\"kind\":\"%s\",\"left\":", checks[c.kind]);
            print_term(out, s->terms, c.left);
            if (c.right) {
                fputs(",\"right\":", out);
                print_term(out, s->terms, c.right);
            }
            if (c.kind == TC_CHECK_COUNT) fprintf(out, ",\"count\":%" PRIu64, c.count);
            fputc('}', out);
        }
        if (!local) {
            fputs("],\"reconsider\":\"all\"}", out);
            continue;
        }
        fputs("],\"reconsider\":[", out);
        bool first = true;
        for (size_t j = 0; j < s->view.rules; ++j) if (changes(s, r, s->view.rule + j)) {
            fprintf(out, "%s%zu", first ? "" : ",", j);
            first = false;
        }
        fputs("]}", out);
    }
    fputs("]}", out);
}

static int module_effects(void *arg, const TcProgram *p, const TcTerms *t,
                          const TcInterpretation *how, bool all_steps, bool query) {
    System s = inspect(p, t, how, all_steps, query);
    effects(&s, arg);
    return 0;
}

void oslf_transform_facts(const char *text, FILE *out) {
    fputs(",\"effects\":", out);
    char *message = NULL;
    size_t n = 0;
    FILE *err = open_memstream(&message, &n);
    if (!err || tcalc_inspect_text(text, strlen(text), module_effects, out, err))
        fputs("{\"scope\":\"undetermined\"}", out);
    if (err) fclose(err);
    free(message);
}

static bool fingerprint(const char *text, size_t length, char digest[65]) {
    CeDigest state;
    ce_digest_init(&state);
    if (!ce_digest_update(&state, text, length)) return false;
    ce_digest_finish(&state, digest);
    return true;
}

static void header(const System *s, const char *digest, FILE *out) {
    const TcInterpretation *h = s->how;
    fprintf(out, "{\"format\":\"oslf-transform/1\",\"source_sha256\":\"%s\","
                 "\"step\":\"%s\",\"store\":\"%s\",\"matches\":\"%s\",\"ask\":\"%s\","
                 "\"backend\":\"%s\",\"observation\":\"%s\",\"budget\":%" PRIu64 ",\"effects\":",
            digest, s->all_steps ? "all" : tc_step_name(h->step), tc_store_name(h->store),
            tc_matches_name(h->matches), tc_ask_name(h->ask), tc_backend_name(h->backend),
            s->query ? "query" : tc_observe_name(h->observe), h->budget);
    effects(s, out);
}

#include "order.inc"

typedef struct {
    FILE *out, *err;
    char digest[65];
    const char *proof;
    size_t bytes;
    TcOutcomes *run;
    TcTerms *result_terms;
    uint32_t workers;
    Schedule plan;
    const TcTerm **outcomes;
    size_t *counts;
} Client;

static int emit(void *env, const TcProgram *p, const TcTerms *terms, const TcInterpretation *how,
                bool all_steps, bool query) {
    Client *c = env;
    System s = inspect(p, terms, how, all_steps, query);
    header(&s, c->digest, c->out);
    order_image(&s, c->out);
    fputs("}\n", c->out);
    return ferror(c->out) ? 1 : 0;
}

int cetta_oslf_transform_image(const char *text, size_t length, FILE *out, FILE *err) {
    Client c = {.out=out, .err=err};
    if (!text || !out || !err || length > PTRDIFF_MAX || !fingerprint(text, length, c.digest)) return 2;
    return evidence_status(out, tcalc_inspect_text(text, length, emit, &c, err));
}

static bool applicable(void *env, TcProgram *p, const TcInterpretation *how) {
    Client *c = env;
    System s = inspect(p, tc_program_terms(p), how, false, false);
    OslfEvidence source = { c->proof, c->proof + c->bytes };
    char *text = NULL;
    size_t n = 0;
    FILE *buffer = open_memstream(&text, &n);
    if (!buffer) return false;
    header(&s, c->digest, buffer);
    bool ok = !fclose(buffer) && evidence_prefix(&source, text, n) && order_check(&s, &source, &c->plan) &&
              evidence_char(&source, '}') && evidence_end(&source);
    free(text);
    if (!ok) {
        schedule_free(&c->plan);
        fputs("oslf: keeping ordinary search (no applicable order proof)\n", c->err);
    }
    return ok;
}

static TcSpelling occurrence_label(const TcTerms *t, TcSpelling names,
                                   const TcTerm *atoms, size_t count, size_t i) {
    TcTerm value = atoms[i];
    if (!names || !tc_has_binding(t, value)) return tc_spelling(t, value);
    uint32_t copy = 0;
    for (size_t j = i + 1; j < count; ++j) copy += atoms[j] == value;
    return tc_spell_get(t, names, value, copy, tc_spelling(t, value));
}

/* An occurrence and its label always cross the cut together. Equal atoms
 * share their key, hence all of their copies pass to the same side. */
static bool copy_atoms(TcProgram *q, const TcTerm *atoms, size_t count, TcSpelling names,
                       const bool *initial, bool first) {
    TcTerms *terms = tc_program_terms(q);
    if (count > UINT32_MAX) return false;
    for (size_t i = 0; i < count; ++i) {
        if (initial && initial[i] != first) continue;
        TcTerm value = atoms[i];
        if (names && tc_has_binding(terms, value)) {
            TcSpelling label = occurrence_label(terms, names, atoms, count, i);
            if (!tc_add_occurrence(q, value, label)) return false;
        } else if (!tc_program_add_atom(q, value)) return false;
    }
    return true;
}

/* Add an already admitted space declaration to a projection. With a
 * transfer, every term and product annotation changes pools together.
 * The program constructor copies the terms and checks before return. */
static bool add_rule(const System *s, size_t index, TcProgram *dest, TcTransfer *copy) {
    const TcStoredRule *r = s->view.rule + index;
    if (!r->takes || r->tells || r->contextual || r->sort || r->target_sort ||
        r->direction != TC_REWRITE) return false;
    size_t count = (size_t)r->takes + r->reads + r->makes;
    const TcTerm *source = s->view.term + r->terms;
    TcTerm *mapped = copy ? calloc(count, sizeof(*mapped)) : NULL;
    TcCheck *checks = r->check_count ? calloc(r->check_count, sizeof(*checks)) : NULL;
    bool ok = (!copy || mapped) && (!r->check_count || checks);
    if (copy) for (size_t i = 0; ok && i < count; ++i) ok = (mapped[i] = tc_transfer_term(copy, source[i])) != 0;
    for (size_t i = 0; ok && i < r->check_count; ++i) {
        TcCheck c = checks[i] = check_at(s, r, i);
        if (copy) {
            if (!(checks[i].left = tc_transfer_term(copy, c.left))) ok = false;
            if (c.right && !(checks[i].right = tc_transfer_term(copy, c.right))) ok = false;
        }
    }
    const TcTerm *ports = mapped ? mapped : source;
    TcRule rule = {.name=tc_program_rule_name(s->program, (uint32_t)index),
        .take=ports, .takes=r->takes, .read=ports+r->takes, .reads=r->reads,
        .check=checks, .checks=r->check_count,
        .make=ports+r->takes+r->reads, .makes=r->makes,
        .direction=r->direction, .locals=r->locals};
    if (ok) ok = tc_program_add_rule(dest, &rule);
    free(checks);
    free(mapped);
    if (!ok) return false;
    TcSpelling products = r->products;
    if (copy && products) {
        products = 0;
        for (uint32_t i = 0; i < r->makes; ++i) {
            TcSpelling old = tc_spell_get(s->terms, r->products, i, 0,
                                          tc_spelling(s->terms, makes(s,r)[i]));
            TcSpelling next = tc_transfer_spelling(copy, old);
            if ((old && !next) || !(products = tc_spell_cons(tc_program_terms(dest), products, i, next)))
                return false;
        }
    }
    tc_rule_spellings(dest, products);
    return true;
}

/* Either select rules over the full store, or keep all rules over a
 * union of complete keys. Immutable reads are present in the prefix
 * normal form and so reach the residual store exactly once. */
static TcProgram *projection(TcProgram *p, const TcInterpretation *how, const Schedule *plan, bool first,
                             const TcTerm *atoms, size_t count, TcSpelling names) {
    TcTerms *terms = tc_program_terms(p);
    System s = inspect(p, terms, how, false, false);
    TcProgram *q = tc_program_new(terms);
    if (!q) return NULL;
    for (size_t i = 0; i < s.view.rules; ++i)
        if ((plan->initial || plan->prefix[i] == first) && !add_rule(&s, i, q, NULL)) goto fail;
    if (!copy_atoms(q, atoms, count, names, first ? plan->initial : NULL, true)) goto fail;
    if (!first && plan->initial &&
        !copy_atoms(q, s.seed, s.count, tc_program_spellings(p), plan->initial, false)) goto fail;
    return q;
fail:
    tc_program_free(q);
    return NULL;
}

static bool finished(const TcOutcomes *r) {
    return r && tc_outcomes_finished(r) && tc_outcomes_complete_memory(r) &&
           !tc_outcomes_decider_failed(r) && !tc_outcomes_shortcuts_disagreed(r) &&
           !tc_outcomes_ambiguous(r);
}

/* Normal forms are semantic terms modulo alpha. The spelling of a
 * particular representative is a separate CLI observation. A single
 * chosen path may be used for printing only if equivalent occurrences
 * have compatible labels. In particular two equal set products may
 * have originated under different binders. */
static bool consistent_spelling(const TcTerms *terms, TcTermMemo *seen,
                                TcTerm value, TcSpelling spelling) {
    uint32_t previous = tc_memo_get(seen, value);
    if (!previous) return spelling != UINT32_MAX && tc_memo_put(seen, value, spelling+1);
    if (previous-1 == spelling) return true;
    char *text = NULL;
    size_t bytes = 0;
    FILE *out = open_memstream(&text, &bytes);
    if (!out) return false;
    tc_print_spelling(terms, value, previous-1, out);
    if (fflush(out)) { fclose(out); free(text); return false; }
    size_t split = bytes;
    tc_print_spelling(terms, value, spelling, out);
    bool same_text = !fclose(out) && bytes >= split && bytes - split == split && !memcmp(text, text+split, split);
    free(text);
    return same_text;
}

/* A residual race can yield alpha-equal products with different binder
 * names. After the explorer has merged two states only one of those
 * labels is observable. Compare the products before that merge. Existing
 * occurrences retain their own labels unless such a product meets them. */
typedef struct {
    TcTermMemo copies, labels;
    TcSpelling initial;
    uint64_t epoch;
    bool ok;
} ProductLabels;

static void check_product(void *context, const TcTerms *terms, TcTerm value, uint32_t spelling) {
    ProductLabels *watch = context;
    if (tc_terms_collections(terms) != watch->epoch) watch->ok = false;
    if (!watch->ok) return;
    bool first = !tc_memo_get(&watch->labels, value);
    watch->ok = consistent_spelling(terms, &watch->labels, value, spelling);
    if (!first) return;
    uint32_t copies = tc_memo_get(&watch->copies, value);
    for (uint32_t i = 0; watch->ok && i < copies; ++i) {
        TcSpelling old = tc_spell_get(terms, watch->initial, value, i, tc_spelling(terms, value));
        watch->ok = consistent_spelling(terms, &watch->labels, value, old);
    }
}

static TcOutcomes *checked_path(TcProgram *p, const TcInterpretation *how, FILE *err) {
    TcTerms *terms = tc_program_terms(p);
    if (!terms->spelling || !tc_program_has_binding(p)) return tc_explore(p, how);
    if (terms->product_observer) return NULL;
    ProductLabels watch = {.initial = tc_program_spellings(p),
                           .epoch = tc_terms_collections(terms), .ok = true};
    const TcProductObserver observer = {.context = &watch, .observe = check_product};
    size_t count;
    const TcTerm *seed = tc_program_atoms(p, &count);
    for (size_t i = 0; watch.ok && i < count; ++i) if (tc_has_binding(terms, seed[i])) {
        uint32_t previous = tc_memo_get(&watch.copies, seed[i]);
        watch.ok = previous < UINT32_MAX && tc_memo_put(&watch.copies, seed[i], previous+1);
    }
    TcOutcomes *result = NULL;
    if (watch.ok) {
        terms->product_observer = &observer;
        result = tc_explore(p, how);
        terms->product_observer = NULL;
    }
    free(watch.copies.slots);
    free(watch.labels.slots);
    if (watch.ok && watch.epoch == tc_terms_collections(terms)) return result;
    tc_outcomes_free(result);
    if (err) fputs("oslf: keeping ordinary search (observable binder spellings)\n", err);
    return NULL;
}

/* A residual consumer which can see newly arrived binders must pass
 * them as opaque values. Without this restriction its own applications
 * could create spelling collisions invisible in the prefix. */
static bool opaque(const TcTerms *t, TcTerm p, size_t depth) {
    if (depth >= TC_RULE_DEPTH || tc_has_binding(t, p)) return false;
    if (tc_kind(t, p) != TC_EXPRESSION) return true;
    if (!rigid_atom(t, p)) return false;
    for (uint32_t i = 1; i < tc_length(t, p); ++i)
        if (!opaque(t, tc_item(t, p, i), depth+1)) return false;
    return true;
}

static bool opaque_labels(const TcTerms *t, TcTermMemo *seen, TcTerm p, TcSpelling spelling,
                          size_t depth) {
    if (!tc_has_binding(t, p)) return true;
    if (depth >= TC_RULE_DEPTH) return false;
    if (tc_binder_tag(t, p) == TC_BINDER_LAMBDA) return consistent_spelling(t, seen, p, spelling);
    if (tc_binder_tag(t, p) != TC_SYNTAX) return false;
    for (uint32_t i = 0; i < tc_length(t, p); ++i)
        if (!opaque_labels(t, seen, tc_item(t, p, i), tc_spell_child(t, spelling, i), depth+1)) return false;
    return true;
}

static bool visible_feed(const System *s, const Schedule *plan) {
    if (!plan || plan->initial || plan->selected == s->view.rules) return false;
    for (size_t i = 0; i < s->view.rules; ++i) if (plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < s->view.rules; ++j) if (!plan->prefix[j]) {
            const TcStoredRule *q = s->view.rule + j;
            if (enables(s, r, q) || overlaps(s->terms, makes(s, r), r->makes, makes(s, q), q->makes))
                return true;
        }
    }
    return false;
}

static bool opaque_consumers(const System *s, const Schedule *plan) {
    for (size_t i = 0; i < s->view.rules; ++i) if (!plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        size_t used = (size_t)r->takes + r->reads + r->makes;
        for (size_t j = 0; j < used; ++j)
            if (!opaque(s->terms, s->view.term[r->terms+j], 0)) return false;
    }
    return true;
}

/* A selected set step consumes exactly one occurrence. If fewer new
 * occurrences arrived than the matching declaration makes, the store
 * can have suppressed an alternative display before it became visible. */
static bool unmerged(const System *s, const Schedule *plan, const TcTerm *before, size_t n,
                     const TcTerm *after, size_t m) {
    if (!n || m < n-1) return false;
    size_t arrived = m-(n-1);
    for (size_t i = 0; i < s->view.rules; ++i) if (!plan || plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        if (r->makes <= arrived) continue;
        for (size_t k = 0; k < n; ++k) if (may_meet(s->terms, before[k], takes(s, r)[0])) {
            size_t j = 0;
            while (j < m && after[j] != before[k]) ++j;
            if (j == m) return false;
        }
    }
    return true;
}

static bool preserves_spelling(TcProgram *p, const TcInterpretation *how, const Schedule *plan,
                               const TcOutcomes *path) {
    if (!tc_program_has_binding(p)) return true;
    const TcTerms *t = tc_program_terms(p);
    System s = inspect(p, t, how, false, false);
    bool flow = visible_feed(&s, plan);
    if (flow && !opaque_consumers(&s, plan)) return false;
    TcTermMemo seen = {0};
    bool ok = true;
    /* Initial set construction can merge two spellings before the first
     * listed state. Inspect every original occurrence in that case. */
    if (how->store == TC_STORE_SET) {
        TcSpelling names = tc_program_spellings(p);
        if (s.count > UINT32_MAX) return false;
        for (size_t i = 0; ok && names && i < s.count; ++i) {
            TcTerm a = s.seed[i];
            if ((plan && plan->initial && !plan->initial[i]) || !tc_has_binding(t, a)) continue;
            TcSpelling view = occurrence_label(t, names, s.seed, s.count, i);
            ok = consistent_spelling(t, &seen, a, view);
        }
    }
    const TcTerm *previous = NULL;
    size_t n = 0;
    for (size_t i = 0; ok && i < tc_outcomes_count(path); ++i) {
        size_t m;
        const TcTerm *atoms = tc_outcome_atoms(path, i, &m);
        TcSpelling names = tc_listed_spellings(t, path, i, false);
        if (i && how->store == TC_STORE_SET) ok = unmerged(&s, plan, previous, n, atoms, m);
        uint32_t copy = 0;
        for (size_t j = 0; ok && j < m; ++j) {
            TcTerm a = atoms[j];
            if (!tc_has_binding(t, a)) continue;
            copy = j && atoms[j-1] == a ? copy+1 : 0;
            TcSpelling view = tc_spell_get(t, names, a, copy, tc_spelling(t, a));
            ok = consistent_spelling(t, &seen, a, view);
            if (ok && flow && i+1 == tc_outcomes_count(path)) ok = opaque_labels(t, &seen, a, view, 0);
        }
        n = m;
        previous = atoms;
    }
    free(seen.slots);
    return ok;
}

/* No output or ownership transfer until every outcome can be published. */
static bool report_ready(Client *c, TcalcReport *report, TcTerms *terms, TcOutcomes *r,
                          size_t index, size_t count, uint64_t states, uint64_t work) {
    if (count > UINT32_MAX) return false;
    const TcTerm **outcomes = calloc(count ? count : 1, sizeof(*outcomes));
    size_t *counts = calloc(count ? count : 1, sizeof(*counts));
    bool ok = outcomes && counts;
    TcSpelling names = 0;
    for (size_t i = 0; ok && i < count; ++i) {
        outcomes[i] = tc_outcome_atoms(r, index + i, &counts[i]);
        TcSpelling one = tc_listed_spellings(terms, r, index + i, false);
        if (one && !(names = tc_spell_cons(terms, names, (uint32_t)i, one))) ok = false;
    }
    if (!ok) { free(outcomes); free(counts); return false; }
    c->outcomes = outcomes;
    c->counts = counts;
    *report = (TcalcReport){.outcomes=count, .outcome=outcomes, .atom_count=counts,
        .spellings=names, .states=states, .work=work, .cyclic=tc_outcomes_cyclic(r),
        .finished=true, .memory_ok=true, .terms=terms};
    return true;
}

#include "parallel_domains.inc"
#include "parallel_order.inc"

static bool explore(void *env, TcProgram *p, const TcInterpretation *how,
                    TcalcReport *report, bool *declined) {
    Client *c = env;
    *declined = true;
    if (c->workers > 1 && parallel_order(c, p, how, report)) {
        *declined = false;
        return true;
    }
    TcInterpretation path = *how;
    path.observe = TC_OBSERVE_RUN;
    path.schedule = RUN_SCHEDULE_CANONICAL;
    TcTerms *terms = tc_program_terms(p);
    bool mixed = c->plan.initial || c->plan.selected < tc_program_rules(p);
    TcProgram *start = p;
    if (mixed) {
        size_t count;
        const TcTerm *atoms = tc_program_atoms(p, &count);
        start = projection(p, how, &c->plan, true, atoms, count, tc_program_spellings(p));
        if (!start) return false;
    }
    TcOutcomes *r = c->run = checked_path(start, &path, c->err);
    if (mixed) tc_program_free(start);
    if (!finished(r) || !tc_outcomes_count(r) || tc_outcomes_cyclic(r)) return false;
    size_t index = tc_outcomes_count(r) - 1;
    uint64_t states = tc_outcomes_states(r), work = tc_outcomes_work(r);
    if (!states || work > how->budget) return false;
    if (!preserves_spelling(p, how, &c->plan, r)) {
        fputs("oslf: keeping ordinary search (observable binder spellings)\n", c->err);
        return false;
    }
    if (mixed) {
        /* Only the prefix has been normalized. The residual uses original
         * exploration, preserving races, cyclic executions and all outcomes.
         * A shortage in either phase discards both reports and declines. */
        if (work >= how->budget) return false;
        size_t count;
        const TcTerm *atoms = tc_outcome_atoms(r, index, &count);
        TcSpelling names = tc_listed_spellings(terms, r, index, false);
        TcProgram *rest = projection(p, how, &c->plan, false, atoms, count, names);
        if (!rest) return false;
        tc_outcomes_free(r);
        TcInterpretation search = *how;
        search.budget -= work;
        r = c->run = checked_path(rest, &search, c->err);
        tc_program_free(rest);
        if (!finished(r)) return false;
        if (!tc_outcomes_states(r) || tc_outcomes_states(r)-1 > UINT64_MAX - states ||
            tc_outcomes_work(r) > search.budget) return false;
        work += tc_outcomes_work(r);
        states += tc_outcomes_states(r) - 1; /* the shared boundary state */
        index = 0;
    }
    size_t count = mixed ? tc_outcomes_count(r) : 1;
    if (!report_ready(c, report, terms, r, index, count, states, work)) return false;
    if (c->plan.initial)
        fprintf(c->err, "oslf: checked terminating prefix for final outcomes (%zu of %zu keys)\n",
                c->plan.chosen_keys, c->plan.total_keys);
    else
        fprintf(c->err, "oslf: checked terminating prefix for final outcomes (%zu of %u rules)\n",
                c->plan.selected, tc_program_rules(p));
    *declined = false;
    return true;
}

static void release(void *env, TcalcReport *report) {
    (void)report;
    Client *c = env;
    if (c->run) tc_outcomes_free(c->run);
    tc_terms_free(c->result_terms);
    c->result_terms = NULL;
    schedule_free(&c->plan);
    free(c->outcomes);
    free(c->counts);
    c->run = NULL;
    c->outcomes = NULL;
    c->counts = NULL;
}

/* tc_explore can intern terms or perform a collection. A planner must
 * leave the borrowed program unchanged even when its run times out.
 * The parallel path already uses private pools. For one worker transfer
 * exactly the admitted declarations and labelled seed to its own pool. */
static TcProgram *private_program(const System *s, TcTerms *terms) {
    if (!terms || s->count > UINT32_MAX) return NULL;
    TcProgram *p = tc_program_new(terms);
    if (!p) return NULL;
    TcTransfer *copy = tc_transfer_open(s->terms, terms);
    bool ok = copy != NULL;
    for (size_t i = 0; ok && i < s->view.rules; ++i) ok = add_rule(s, i, p, copy);
    TcSpelling names = tc_program_spellings(s->program);
    for (size_t i = 0; ok && i < s->count; ++i) {
        TcTerm value;
        TcSpelling spelling;
        ok = transfer_occurrence(copy, s->terms, names, s->seed, s->count, i, &value, &spelling) &&
             tc_add_occurrence(p, value, spelling);
    }
    tc_transfer_close(copy);
    if (ok) return p;
    tc_program_free(p);
    return NULL;
}

static void release_plan(TcalcPlan *plan) {
    if (plan && plan->owner) {
        release(plan->owner, &plan->report);
        free(plan->owner);
        *plan = (TcalcPlan){0};
    }
}

static bool try_schedule(TcProgram *p, const TcInterpretation *how, uint32_t workers,
                         TcalcPlan *plan, FILE *err) {
    if (!p || !how || !plan || plan->owner || !err || !workers || !how->budget ||
        how->view || how->flat || how->shortcuts != TC_SHORTCUTS_TAKEN ||
        how->internal != TC_INTERNAL_PRESENTATION) return false;
    System s = inspect(p, tc_program_terms(p), how, false, false);
    Client *c = calloc(1, sizeof(*c));
    if (!c) return false;
    c->workers = workers;
    c->err = err;
    plan->owner = c;
    if (automatic_order(&s, &c->plan)) {
        if (workers > 1 && parallel_order(c, p, how, &plan->report)) return true;
        c->workers = 1;
        c->result_terms = tc_terms_new();
        TcProgram *isolated = private_program(&s, c->result_terms);
        if (isolated) {
            bool declined = false;
            bool ok = explore(c, isolated, how, &plan->report, &declined);
            tc_program_free(isolated);
            if (ok && !declined) return true;
        }
    }
    release_plan(plan);
    return false;
}

const TcalcPlanner *cetta_oslf_transform_planner(void) {
    static const TcalcPlanner planner = {.try_run=try_schedule, .release=release_plan};
    return &planner;
}

int cetta_oslf_transform_auto(const char *text, size_t length, const char *profile,
                             uint32_t workers, FILE *out, FILE *err) {
    if (!text || !workers || !out || !err || length > PTRDIFF_MAX) return 2;
    const TcalcRunOptions options = {.planner=cetta_oslf_transform_planner(), .workers=workers};
    return evidence_status(out, tcalc_run_text_options(text, length, "tcalc", profile, NULL,
                                                       &options, out, err));
}

int cetta_oslf_transform_run(const char *text, size_t length, const char *proof,
                             size_t bytes, FILE *out, FILE *err) {
    return cetta_oslf_transform_run_threads(text, length, proof, bytes, 1, out, err);
}

int cetta_oslf_transform_run_threads(const char *text, size_t length, const char *proof,
                                    size_t bytes, uint32_t workers, FILE *out, FILE *err) {
    if (!workers || !text || !out || !err || (!proof && bytes) ||
        length > PTRDIFF_MAX || bytes > PTRDIFF_MAX) return 2;
    if (!proof) return evidence_status(out, tcalc_run_text(text, length, "tcalc", NULL, NULL, out, err));
    Client c = {.out=out, .err=err, .proof=proof, .bytes=bytes, .workers=workers};
    if (!fingerprint(text, length, c.digest)) return 2;
    TcalcExplorer observer = {.env=&c, .runs=applicable, .explore=explore,
                              .report_free=release, .single_policy=true};
    return evidence_status(out, tcalc_run_text_with(text, length, "tcalc", NULL, NULL, &observer, out, err));
}

static bool tcalc_path(const char *file) {
    size_t n = strlen(file);
    return n >= 6 && !strcmp(file + n - 6, ".tcalc");
}

int oslf_evidence_main(int argc, char **argv) {
    if (!argv || argc < 2 || !argv[1]) return -1;
    bool image = argc >= 3 && same(argv[1], "--ntt") && tcalc_path(argv[2]);
    bool run = same(argv[1], "--run");
    bool quorum = same(argv[1], "--quorum");
    bool emit_relay = same(argv[1], "--quorum-relay");
    if (!image && !run && !quorum && !emit_relay) return -1;
    const char *evidence = NULL;
    size_t faults = 0, workers = 0;
    bool has_faults = false;
    if (argc < 3) goto bad;
    for (int i = 3; i < argc; ++i) {
        if (run && !strncmp(argv[i], "threads=", 8)) {
            OslfEvidence number = {argv[i] + 8, argv[i] + strlen(argv[i])};
            if (workers || !*number.at || *number.at < '1' || *number.at > '9' ||
                !evidence_nat(&number, &workers) || number.at != number.end || workers > UINT32_MAX) goto bad;
        } else if (!strncmp(argv[i], "faults=", 7) && (quorum || emit_relay) && !has_faults) {
            OslfEvidence number = {argv[i] + 7, argv[i] + strlen(argv[i])};
            if (!evidence_nat(&number, &faults) || !evidence_end(&number)) goto bad;
            has_faults = true;
        } else if ((run || emit_relay) && !evidence) evidence = argv[i];
        else goto bad;
    }
    CeArena arena = {0};
    CeError error = {0};
    CeText source = {0}, proof = {0};
    int status;
    if ((run || image) && !ce_read_file(&arena, argv[2], &source, &error)) {
        fprintf(stderr, "oslf: %s\n", error.message);
        status = 2;
    } else if (evidence && !ce_read_file(&arena, evidence, &proof, &error) && !run) {
        fprintf(stderr, "oslf: %s\n", error.message);
        status = 2;
    } else if (run) {
        if (evidence && !proof.data) fputs("oslf: missing order proof, keeping ordinary search\n", stderr);
        status = cetta_oslf_transform_run_threads((char *)source.data, source.len,
            (char *)proof.data, proof.len, workers ? (uint32_t)workers : 1, stdout, stderr);
    } else if (image) status = cetta_oslf_transform_image((char *)source.data, source.len, stdout, stderr);
    else status = cetta_oslf_quorum(argv[2], faults, emit_relay,
                                    (char *)proof.data, proof.len, stdout, stderr);
    ce_arena_free(&arena);
    return status;
bad:
    fputs("oslf: expected a program with optional evidence and threads=N, or a family with optional faults=N\n", stderr);
    return 2;
}
