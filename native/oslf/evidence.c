/* Read the declarations once through Transform's own frontend. A rule is
 * observed at occurrence granularity. Possible dependencies overapproximate
 * the real ones. Only a checked proof can change how a state is explored. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include "evidence_io.h"
#include "internal.h"
#include "digest.h"
#include "tcalc_cli.h"
#include "tcalc_actions.h"
#include "tcalc_binder.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"
#include "../mam/cetta_mam_parallel_prefix.h"
#include "../../src/deep_call.h"
#include <inttypes.h>
#include <stdlib.h>
#include <unistd.h>

/* One coordinator accounts for the complete request. Each reservation
 * covers a particular inspection or a traversal of a known-size table.
 * The first refused reservation stops the plan, even when a caller could
 * normally recover from a failed index lookup by trying a broader proof. */
typedef struct {
    uint64_t *spent, limit;
    bool stopped;
} Planning;

uint64_t cetta_oslf_transform_planning_limit(uint64_t execution_budget) {
    const uint64_t ratio = 96;
    return execution_budget > UINT64_MAX / ratio ? UINT64_MAX : execution_budget * ratio;
}

static bool charge_planning(void *context, uint64_t count) {
    Planning *p = context;
    if (!p) return true; /* explicit image */
    if (p->stopped) return false;
    if (!p->limit) { /* explicit replay */
        *p->spent = tcalc_work_add(*p->spent, count);
        return true;
    }
    if (*p->spent > p->limit || count > p->limit - *p->spent) {
        /* Checking the size costs one inspection if one remains.
         * No work from the refused traversal has been attempted. */
        if (*p->spent < p->limit) ++*p->spent;
        p->stopped = true;
        return false;
    }
    *p->spent += count;
    return true;
}

typedef struct {
    const TcProgram *program;
    const TcTerms *terms;
    const TcInterpretation *how;
    ProgramView view;
    bool all_steps, query, projected;
    const TcTerm *seed;
    size_t count;
    Planning *planning;
} System;

static bool stopped(const System *s) {
    return s->planning && s->planning->stopped;
}

static bool inspections(const System *s, uint64_t count) {
    return charge_planning(s->planning, count);
}

static bool inspection(const System *s) {
    return inspections(s, 1);
}

/* Reserve n ceil(log2 n) for sorting without forming the product. */
static bool sorting(const System *s, size_t n) {
    for (size_t span = n; span > 1; span = span / 2 + span % 2)
        if (!inspections(s, n)) return false;
    return true;
}

static TcTransfer *planned_transfer(Planning *planning, const TcTerms *source, TcTerms *target) {
    TcTransfer *copy = tc_transfer_open(source, target);
    if (planning) tc_transfer_meter(copy, charge_planning, planning);
    return copy;
}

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
    return tc_check_reads_space(c.kind);
}

/* The region matcher opens a bound pattern with a fresh query slot.
 * Its rigid fields survive. The bound index, applications and other
 * binder operations remain wildcards in overlap_at. This projection
 * is only for dependency tests. The matcher opens the original term. */
static TcTerm tested_port(const TcTerms *terms, TcCheck c) {
    if ((c.kind == TC_CHECK_COUNT || c.kind == TC_CHECK_ANY || c.kind == TC_CHECK_PROJECT) &&
        tc_binder_tag(terms, c.left) == TC_BINDER_LAMBDA &&
        tc_length(terms, c.left) == 2u)
        return tc_item(terms, c.left, 1u);
    return c.left;
}

/* A rigid disagreement proves non-overlap even after substitution.
 * Scoped applications and generated names can change shape. Treat them as
 * unknown and leave all binder matching to the machine. */
static bool dynamic(const TcTerms *t, TcTerm term) {
    TcKind kind = tc_kind(t, term);
    if (kind == TC_LOCAL || kind == TC_UNKNOWN || kind == TC_BINDING) return true;
    /* A supplied head can change the interpretation of the whole
     * expression, including whether it denotes a binding operation. */
    if (kind == TC_EXPRESSION && tc_length(t, term)) {
        TcKind head = tc_kind(t, tc_item(t, term, 0));
        if (head == TC_LOCAL || head == TC_UNKNOWN || head == TC_EXPRESSION) return true;
    }
    return tc_binder_tag(t, term) != TC_SYNTAX;
}

static bool overlap_at(const System *s, TcTerm a, TcTerm b, size_t depth) {
    if (!inspection(s)) return true;
    const TcTerms *t = s->terms;
    if (a == b || depth == TC_RULE_DEPTH || dynamic(t, a) || dynamic(t, b)) return true;
    TcKind ka = tc_kind(t, a), kb = tc_kind(t, b);
    if (ka != TC_EXPRESSION || kb != TC_EXPRESSION) return false;
    uint32_t n = tc_length(t, a);
    if (n != tc_length(t, b)) return false;
    for (uint32_t i = 0; !stopped(s) && i < n; ++i)
        if (!overlap_at(s, tc_item(t, a, i), tc_item(t, b, i), depth + 1)) return false;
    return true;
}

static bool may_meet(const System *s, TcTerm a, TcTerm b) {
    return overlap_at(s, a, b, 0);
}

static bool overlaps(const System *s, const TcTerm *a, size_t na, const TcTerm *b, size_t nb) {
    if (!nb) return false;
    for (size_t i = 0; i < na; ++i) for (size_t j = 0; j < nb; ++j)
        if (may_meet(s, a[i], b[j])) return true;
    return false;
}

/* In a count over (v. (row key v)) the opened slot matches any one
 * closed field. Only a single, direct use is a wildcard. In particular
 * (v. (row v v)) tests equality and (v. (row key (Some v))) tests shape.
 * Zero means no field may be forgotten. */
static uint32_t counted_field(const System *s, TcCheck c, TcTerm port) {
    const TcTerms *t = s->terms;
    if (port == c.left || tc_length(t, port) < 2u || dynamic(t, port)) return 0;
    if (!inspections(s, tc_length(t, port))) return 0;
    uint32_t field = 0;
    for (uint32_t i = 0; i < tc_length(t, port); ++i) {
        TcTerm item = tc_item(t, port, i);
        if (!tc_has_binding(t, item)) continue;
        if (field || !i || tc_binder_tag(t, item) != TC_BINDER_INDEX || tc_length(t, item) != 2u ||
            tc_value(t, tc_item(t, item, 1)) != 0) return 0;
        field = i;
    }
    return field;
}

/* Compare two operands of one writer, which share one substitution.
 * The retained fields must be written identically and must not perform
 * a binding operation when constructed. */
static bool same_slice(const System *s, TcTerm a, TcTerm b, uint32_t field) {
    const TcTerms *t = s->terms;
    if (!field) return a == b && !tc_has_binding(t, a);
    uint32_t n = tc_length(t, a);
    if (n <= field || n != tc_length(t, b) || !inspections(s, n)) return false;
    for (uint32_t i = 0; i < n; ++i) if (i != field) {
        TcTerm left = tc_item(t, a, i);
        if (left != tc_item(t, b, i) || tc_has_binding(t, left)) return false;
    }
    return true;
}

/* In a multiset a bijection of takes and products within every observed
 * slice preserves the count, including zero, under every common grounding.
 * Test both sides so a new slice or a new copy cannot evade the check.
 * A set can merge products, so retain every possible dependency there. */
static bool changes_test(const System *s, const TcStoredRule *writer, TcCheck test) {
    const TcTerms *t = s->terms;
    TcTerm port = tested_port(t, test);
    const TcTerm *in = takes(s, writer), *out = makes(s, writer);
    uint32_t field = counted_field(s, test, port);
    for (size_t k = 0; k < (size_t)writer->takes + writer->makes; ++k) {
        TcTerm atom = k < writer->takes ? in[k] : out[k-writer->takes];
        if (!may_meet(s, atom, port)) continue;
        if (s->how->store != TC_STORE_MULTISET ||
            !inspections(s, (uint64_t)writer->takes + writer->makes)) return true;
        size_t before = 0, after = 0;
        for (size_t i = 0; !stopped(s) && i < writer->takes; ++i)
            before += same_slice(s, atom, in[i], field);
        for (size_t i = 0; !stopped(s) && i < writer->makes; ++i)
            after += same_slice(s, atom, out[i], field);
        if (stopped(s) || !before || before != after) return true;
    }
    return false;
}

/* Updates can change a positive match or a negative/count/collection test.
 * A contextual rewrite may act arbitrarily far inside another rule's term. */
static bool changes(const System *s, const TcStoredRule *producer, const TcStoredRule *reader) {
    if (!inspection(s)) return true;
    if (producer->contextual || reader->contextual || producer->tells || reader->tells ||
        s->how->conditions || s->query) return true;
    for (size_t side = 0; side < 2; ++side) {
        const TcTerm *terms = side ? makes(s, producer) : takes(s, producer);
        size_t n = side ? producer->makes : producer->takes;
        if (overlaps(s, terms, n, takes(s, reader), reader->takes) ||
            overlaps(s, terms, n, reads(s, reader), reader->reads)) return true;
        /* In a set, a step disappears when all of its effects are
         * already present and its taken atoms are restored. */
        if (s->how->store == TC_STORE_SET &&
            overlaps(s, terms, n, makes(s, reader), reader->makes)) return true;
    }
    if (!inspections(s, reader->check_count)) return true;
    for (size_t k = 0; k < reader->check_count; ++k) {
        TcCheck c = check_at(s, reader, k);
        if (store_test(c) && changes_test(s, producer, c)) return true;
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

#include "dependencies.inc"

static bool determined_outputs(const System *s, const TcStoredRule *r);

/* The same dependency assumptions govern published facts, replay
 * and the worker's local activation mask. An alternate equality or
 * mutable context must not inherit a syntactic non-overlap argument. */
static const char *space_step_obstruction(const System *s) {
    const TcInterpretation *h = s->how;
    if (s->all_steps || h->step != TC_STEP_ONE ||
        (h->store != TC_STORE_MULTISET && h->store != TC_STORE_SET) ||
        h->backend != TC_BACKEND_C || h->conditions || h->presentations || h->regions ||
        h->view || h->flat || h->internal != TC_INTERNAL_PRESENTATION)
        return "requires single firings over a multiset or set";
    if (s->terms->digits) return "packed binary terms require ordinary exploration";
    if (tc_program_has_contexts(s->program) || s->view.equations ||
        s->view.halts || s->view.declarations)
        return "requires space rules without context, equations or early stop";
    /* A key projection borrows the already inspected source program.
     * Its rule view can be much smaller. Both callers still check each
     * visible rule's collection flags and argument sorts in determined_outputs. */
    if (!s->projected) {
        if (!inspections(s, s->view.rules)) return "planning limit";
        if (tc_program_needs_general_matching(s->program)) return "requires ordinary space matching";
    }
    return NULL;
}

static bool closed_seed(const TcTerms *t, TcTerm atom) {
    uint32_t range, used;
    return tc_ground(t, atom) && rigid_atom(t, atom) &&
        tc_loose_indices(t, atom, &range, &used) && !range;
}

static bool ground_effects(const System *s) {
    if (s->query || space_step_obstruction(s) || !inspections(s, s->count)) return false;
    for (size_t i = 0; i < s->count; ++i)
        if (!closed_seed(s->terms, s->seed[i]) || tc_action_atom(s->terms, s->seed[i])) return false;
    for (size_t i = 0; i < s->view.rules; ++i)
        if (!determined_outputs(s, s->view.rule + i)) return false;
    return true;
}

static void effects(const System *s, FILE *out) {
    static const char *const checks[] = {
        [TC_CHECK_EQUAL]="equal", [TC_CHECK_ABSENT]="absent", [TC_CHECK_COUNT]="count",
        [TC_CHECK_QUERY]="query", [TC_CHECK_DIFFERENT]="different",
        [TC_CHECK_LESS]="less", [TC_CHECK_LESS_EQUAL]="less-equal",
        [TC_CHECK_ANY]="any", [TC_CHECK_PROJECT]="collect", [TC_CHECK_ISSUE]="fresh",
        [TC_CHECK_FORMED]="formed"
    };
    fputs("{\"scope\":", out);
    oslf_json(out, s->query ? "query" : s->view.contextual ? "contextual-roots" : "space");
    bool local = ground_effects(s);
    RuleIds all = {NULL, s->view.rules};
    Dependencies *index = local ? dependencies_new(s, all, false) : NULL;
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
            const char *label = (size_t)c.kind < sizeof(checks)/sizeof(*checks) ? checks[c.kind] : NULL;
            fprintf(out, "{\"kind\":\"%s\",\"left\":", label ? label : "unknown");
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
        RuleIds readers = dep_readers(index, all, s, r);
        for (size_t k = 0; k < readers.count; ++k) {
            size_t j = rule_id(readers, k);
            if (!changes(s, r, s->view.rule + j)) continue;
            fprintf(out, "%s%zu", first ? "" : ",", j);
            first = false;
        }
        fputs("]}", out);
    }
    dependencies_free(index);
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
    TcalcWork charges;
    Planning planning;
    uint64_t attempted_states;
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
    s.planning = &c->planning;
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

/* An occurrence and its label always cross the cut together. Equal atoms
 * share their key, hence all of their copies pass to the same side. */
static bool copy_atoms(TcProgram *q, const TcTerm *atoms, size_t count, TcSpelling names,
                       const bool *initial, bool first) {
    TcTerms *terms = tc_program_terms(q);
    if (count > UINT32_MAX) return false;
    TcSpellingView view = tc_spelling_view(terms, names, atoms, count, TC_SPELL_SOURCE);
    bool ok = true;
    for (size_t i = 0; ok && i < count; ++i) {
        if (initial && initial[i] != first) continue;
        TcTerm value = atoms[i];
        if (names && tc_has_binding(terms, value))
            ok = tc_add_occurrence(q, value, tc_spelling_at(&view, i));
        else ok = tc_program_add_atom(q, value);
    }
    tc_spelling_close(&view);
    return ok;
}

/* The constructor validates locals in every occurrence of an open
 * operand. A shared subtree can occur many times even when its native
 * transfer is cheap. Ground subtrees are checked by metadata alone. */
static bool open_edges(const System *s, TcTerm term, size_t depth) {
    const TcTerms *t = s->terms;
    if (!term || tc_ground(t, term)) return true;
    uint32_t width = tc_length(t, term);
    if (width && (depth >= TC_RULE_DEPTH || !inspections(s, width))) return false;
    for (uint32_t j = 0; j < width; ++j)
        if (!open_edges(s, tc_item(t, term, j), depth+1)) return false;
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
    if (!inspections(s, 1 + (uint64_t)count + r->check_count + r->locals)) return false;
    const char *name = tc_program_rule_name(s->program, (uint32_t)index);
    for (const char *p = name; strnlen(p, 64) == 64; p += 64)
        if (!inspection(s)) return false;
    const TcTerm *source = s->view.term + r->terms;
    if (r->locals) for (size_t i = 0; i < count; ++i)
        if (!open_edges(s, source[i], 0)) return false;
    TcTerm *mapped = copy ? calloc(count, sizeof(*mapped)) : NULL;
    TcCheck *checks = r->check_count ? calloc(r->check_count, sizeof(*checks)) : NULL;
    bool ok = (!copy || mapped) && (!r->check_count || checks);
    if (copy) for (size_t i = 0; ok && i < count; ++i) ok = (mapped[i] = tc_transfer_term(copy, source[i])) != 0;
    for (size_t i = 0; ok && i < r->check_count; ++i) {
        TcCheck c = checks[i] = check_at(s, r, i);
        if (!open_edges(s, c.left, 0) || !open_edges(s, c.right, 0)) { ok = false; break; }
        if (copy) {
            if (!(checks[i].left = tc_transfer_term(copy, c.left))) ok = false;
            if (c.right && !(checks[i].right = tc_transfer_term(copy, c.right))) ok = false;
        }
    }
    const TcTerm *ports = mapped ? mapped : source;
    TcRule rule = {.name=name,
        .take=ports, .takes=r->takes, .read=ports+r->takes, .reads=r->reads,
        .check=checks, .checks=r->check_count,
        .make=ports+r->takes+r->reads, .makes=r->makes,
        .direction=r->direction, .locals=r->locals};
    /* A first representative is still first in every ordered projection.
     * Its handles are copied injectively and its locals are already
     * numbered. Recheck a duplicate against the surviving predecessors. */
    if (ok && r->same == index) ok = tc_program_add_ordered_rule(dest, &rule);
    else if (ok) {
        uint64_t row = UINT64_C(1) + count + UINT64_C(4)*r->check_count;
        uint64_t preceding = tc_program_rules(dest);
        uint64_t cost = preceding > UINT64_MAX/row ? UINT64_MAX : preceding*row;
        ok = inspections(s, cost) && tc_program_add_rule(dest, &rule);
    }
    free(checks);
    free(mapped);
    if (!ok) return false;
    TcSpelling products = r->products;
    if (copy && products) {
        /* There is at most one label record per product. Each lookup
         * can visit the whole list, including a failed lookup. */
        if (!inspections(s, (uint64_t)r->makes * r->makes)) return false;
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
                             const TcTerm *atoms, size_t count, TcSpelling names, Planning *planning) {
    TcTerms *terms = tc_program_terms(p);
    System s = inspect(p, terms, how, false, false);
    s.planning = planning;
    if (!inspections(&s, s.view.rules) || !inspections(&s, count) ||
        (!first && plan->initial && !inspections(&s, s.count))) return NULL;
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

/* Record Transform's charge before doing any validation or recycling.
 * The spelling observer can decline after a complete exploration. */
static TcOutcomes *attempt(TcProgram *p, const TcInterpretation *how, uint64_t *work, uint64_t *states) {
    TcOutcomes *result = tc_explore(p, how);
    if (result) {
        *work = tcalc_work_add(*work, tc_outcomes_work(result));
        *states = tcalc_work_add(*states, tc_outcomes_states(result));
    }
    return result;
}

static TcOutcomes *checked_path(TcProgram *p, const TcInterpretation *how, FILE *err,
                                uint64_t *work, uint64_t *states) {
    TcTerms *terms = tc_program_terms(p);
    if (!terms->spelling || !tc_program_has_binding(p)) return attempt(p, how, work, states);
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
        result = attempt(p, how, work, states);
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
static bool opaque(const System *s, TcTerm p, size_t depth) {
    if (!inspection(s)) return false;
    const TcTerms *t = s->terms;
    if (depth >= TC_RULE_DEPTH || tc_has_binding(t, p)) return false;
    if (tc_kind(t, p) != TC_EXPRESSION) return true;
    if (!rigid_atom(t, p)) return false;
    for (uint32_t i = 1; i < tc_length(t, p); ++i)
        if (!opaque(s, tc_item(t, p, i), depth+1)) return false;
    return true;
}

static bool opaque_labels(Planning *planning, const TcTerms *t, TcTermMemo *seen, TcTerm p,
                          TcSpelling spelling, size_t depth) {
    if (!charge_planning(planning, 1)) return false;
    if (!tc_has_binding(t, p)) return true;
    if (depth >= TC_RULE_DEPTH) return false;
    if (tc_binder_tag(t, p) == TC_BINDER_LAMBDA) return consistent_spelling(t, seen, p, spelling);
    if (tc_binder_tag(t, p) != TC_SYNTAX) return false;
    for (uint32_t i = 0; i < tc_length(t, p); ++i)
        if (!opaque_labels(planning, t, seen, tc_item(t, p, i), tc_spell_child(t, spelling, i), depth+1)) return false;
    return true;
}

static bool visible_feed(const System *s, const Schedule *plan) {
    if (!plan || plan->initial || plan->selected == s->view.rules) return false;
    if (!inspections(s, s->view.rules)) return true;
    for (size_t i = 0; i < s->view.rules; ++i) if (plan->prefix[i]) {
        if (!inspections(s, s->view.rules)) return true;
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < s->view.rules; ++j) if (!plan->prefix[j]) {
            const TcStoredRule *q = s->view.rule + j;
            if (enables(s, r, q) || overlaps(s, makes(s, r), r->makes, makes(s, q), q->makes))
                return true;
        }
    }
    return false;
}

static bool opaque_consumers(const System *s, const Schedule *plan) {
    if (!inspections(s, s->view.rules)) return false;
    for (size_t i = 0; i < s->view.rules; ++i) if (!plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        size_t used = (size_t)r->takes + r->reads + r->makes;
        for (size_t j = 0; j < used; ++j)
            if (!opaque(s, s->view.term[r->terms+j], 0)) return false;
    }
    return true;
}

/* A selected set step consumes exactly one occurrence. If fewer new
 * occurrences arrived than the matching declaration makes, the store
 * can have suppressed an alternative display before it became visible. */
static bool unmerged(const System *s, const Schedule *plan, const TcTerm *before, size_t n,
                     const TcTerm *after, size_t m) {
    if (!n || m < n-1 || !inspections(s, s->view.rules)) return false;
    size_t arrived = m-(n-1);
    for (size_t i = 0; i < s->view.rules; ++i) if (!plan || plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        if (r->makes <= arrived) continue;
        for (size_t k = 0; k < n; ++k) if (may_meet(s, before[k], takes(s, r)[0])) {
            size_t j = 0;
            while (j < m && after[j] != before[k]) {
                if (!inspection(s)) return false;
                ++j;
            }
            if (j == m) return false;
        }
    }
    return true;
}

static bool preserves_spelling(TcProgram *p, const TcInterpretation *how, const Schedule *plan,
                               const TcOutcomes *path, Planning *planning) {
    if (!tc_program_has_binding(p)) return true;
    const TcTerms *t = tc_program_terms(p);
    System s = inspect(p, t, how, false, false);
    s.planning = planning;
    bool flow = visible_feed(&s, plan);
    if (flow && !opaque_consumers(&s, plan)) return false;
    TcTermMemo seen = {0};
    bool ok = true;
    /* Initial set construction can merge two spellings before the first
     * listed state. Inspect every original occurrence in that case. */
    if (how->store == TC_STORE_SET) {
        TcSpelling names = tc_program_spellings(p);
        if (s.count > UINT32_MAX || !inspections(&s, s.count)) return false;
        TcSpellingView source = tc_spelling_view(t, names, s.seed, s.count, TC_SPELL_SOURCE);
        for (size_t i = 0; ok && names && i < s.count; ++i) {
            TcTerm a = s.seed[i];
            if ((plan && plan->initial && !plan->initial[i]) || !tc_has_binding(t, a)) continue;
            ok = consistent_spelling(t, &seen, a, tc_spelling_at(&source, i));
        }
        tc_spelling_close(&source);
    }
    const TcTerm *previous = NULL;
    size_t n = 0;
    for (size_t i = 0; ok && i < tc_outcomes_count(path); ++i) {
        size_t m;
        const TcTerm *atoms = tc_outcome_atoms(path, i, &m);
        if (!inspection(&s) || !inspections(&s, m)) { ok = false; break; }
        TcSpelling names = tc_listed_spellings(t, path, i, false);
        if (i && how->store == TC_STORE_SET) ok = unmerged(&s, plan, previous, n, atoms, m);
        TcSpellingView state = tc_spelling_view(t, names, atoms, m, TC_SPELL_RUNS);
        for (size_t j = 0; ok && j < m; ++j) {
            TcTerm a = atoms[j];
            if (!tc_has_binding(t, a)) continue;
            TcSpelling view = tc_spelling_at(&state, j);
            ok = consistent_spelling(t, &seen, a, view);
            if (ok && flow && i+1 == tc_outcomes_count(path)) ok = opaque_labels(planning, t, &seen, a, view, 0);
        }
        tc_spelling_close(&state);
        n = m;
        previous = atoms;
    }
    free(seen.slots);
    return ok && !stopped(&s);
}

/* No output or ownership transfer until every outcome can be published. */
static bool report_ready(Client *c, TcalcReport *report, TcTerms *terms, TcOutcomes *r,
                          size_t index, size_t count, uint64_t states) {
    if (count > UINT32_MAX || !charge_planning(&c->planning, count)) return false;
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
        .spellings=names, .states=states, .work=tcalc_work_spent(c->charges), .charges=c->charges,
        .cyclic=tc_outcomes_cyclic(r),
        .finished=true, .memory_ok=true, .terms=terms};
    return true;
}

/* Column handles refer to the current table. Transfer them alongside
 * the rule graph. No input-column claim authorizes dropping a copy. */
static bool transfer_slots(TcTransfer *copy, const Schedule *plan, Key *dest) {
    for (uint32_t i = 0; i < plan->nslots; ++i) {
        Key key = plan->slots[i];
        if (!(key.head = tc_transfer_term(copy, key.head))) return false;
        dest[i] = key;
    }
    return true;
}

/* Regenerate reconsider from the exact program a worker will execute.
 * The graph is advisory, never parsed from client-supplied bits.
 * Plain positive multisets already have a finer semi-naive agenda. */
static uint64_t *wake_after(const System *s) {
    size_t n = s->view.rules;
    if (n < 2 || n > UINT32_MAX || !inspections(s, n)) return NULL;
    bool useful = s->how->store == TC_STORE_SET || tc_program_has_binding(s->program);
    for (size_t i = 0; !useful && i < n; ++i) useful = s->view.rule[i].check_count != 0;
    if (!useful || !ground_effects(s) || !inspections(s, n)) return NULL;
    uint64_t *rows = calloc(n, sizeof(*rows));
    if (!rows) return NULL;
    uint32_t span = tc_reconsider_span((uint32_t)n);
    RuleIds all = {NULL, n};
    Dependencies *index = dependencies_new(s, all, false);
    for (size_t i = 0; !stopped(s) && i < n; ++i) {
        RuleIds readers = dep_readers(index, all, s, s->view.rule + i);
        for (size_t k = 0; !stopped(s) && k < readers.count; ++k) {
            size_t j = rule_id(readers, k);
            if (changes(s, s->view.rule+i, s->view.rule+j))
                rows[i] |= UINT64_C(1) << (j / span);
        }
    }
    dependencies_free(index);
    if (stopped(s)) { free(rows); return NULL; }
    return rows;
}

/* The calling coordinator prepares the mask and owns its allowance.
 * A worker can only execute against its own immutable local mask. */
static TcOutcomes *execute_prefix(TcProgram *p, const TcInterpretation *how, FILE *err,
                                  uint64_t *work, uint64_t *states, const Key *slots,
                                  uint32_t nslots, TcalcWork *charges, const uint64_t *activation) {
    TcTerms *terms = tc_program_terms(p);
    if (terms->slot_keys || terms->slot_columns || terms->reconsider) return NULL;
    terms->reconsider = activation;
    terms->reconsider_rules = activation ? tc_program_rules(p) : 0;
    terms->skipped_probes = 0;
    terms->slot_keys = slots;
    terms->slot_columns = nslots;
    terms->slot_probes = 0;
    TcOutcomes *result = checked_path(p, how, err, work, states);
    terms->slot_keys = NULL;
    terms->slot_columns = 0;
    terms->reconsider = NULL;
    terms->reconsider_rules = 0;
    charges->indexed = tcalc_work_add(charges->indexed, terms->slot_probes);
    charges->skipped = tcalc_work_add(charges->skipped, terms->skipped_probes);
    return result;
}

static TcOutcomes *checked_prefix(TcProgram *p, const TcInterpretation *how, FILE *err,
                                  uint64_t *work, uint64_t *states, const Key *slots,
                                  uint32_t nslots, TcalcWork *charges, Planning *planning) {
    System s = inspect(p, tc_program_terms(p), how, false, false);
    s.planning = planning;
    uint64_t *activation = wake_after(&s);
    TcOutcomes *r = stopped(&s) ? NULL :
        execute_prefix(p, how, err, work, states, slots, nslots, charges, activation);
    free(activation);
    return r;
}

#include "parallel_domains.inc"
#include "parallel_order.inc"

static bool serial_order(Client *c, TcProgram *p, const TcInterpretation *how, TcalcReport *report) {
    TcInterpretation path = *how;
    path.observe = TC_OBSERVE_RUN;
    path.schedule = RUN_SCHEDULE_CANONICAL;
    TcTerms *terms = tc_program_terms(p);
    bool mixed = c->plan.initial || c->plan.selected < tc_program_rules(p);
    TcProgram *start = p;
    if (mixed) {
        size_t count;
        const TcTerm *atoms = tc_program_atoms(p, &count);
        start = projection(p, how, &c->plan, true, atoms, count, tc_program_spellings(p), &c->planning);
        if (!start) return false;
    }
    TcOutcomes *r = c->run = checked_prefix(start, &path, c->err, &c->charges.prefix, &c->attempted_states,
                                            c->plan.slots, c->plan.nslots, &c->charges, &c->planning);
    if (mixed) tc_program_free(start);
    if (!finished(r) || !tc_outcomes_count(r) || tc_outcomes_cyclic(r)) return false;
    size_t index = tc_outcomes_count(r) - 1;
    uint64_t states = tc_outcomes_states(r), work = tc_outcomes_work(r);
    if (!states || work > how->budget) return false;
    if (!preserves_spelling(p, how, &c->plan, r, &c->planning)) {
        if (c->err && !c->planning.stopped) fputs("oslf: keeping ordinary search (observable binder spellings)\n", c->err);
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
        TcProgram *rest = projection(p, how, &c->plan, false, atoms, count, names, &c->planning);
        if (!rest) return false;
        tc_outcomes_free(r);
        TcInterpretation search = *how;
        search.budget -= work;
        r = c->run = checked_path(rest, &search, c->err, &c->charges.residual, &c->attempted_states);
        tc_program_free(rest);
        if (!finished(r)) return false;
        if (!tc_outcomes_states(r) || tc_outcomes_states(r)-1 > UINT64_MAX - states ||
            tc_outcomes_work(r) > search.budget) return false;
        states += tc_outcomes_states(r) - 1; /* the shared boundary state */
        index = 0;
    }
    size_t count = mixed ? tc_outcomes_count(r) : 1;
    if (!report_ready(c, report, terms, r, index, count, states)) return false;
    if (!c->err) return true;
    if (!c->plan.nactive)
        fputs("oslf: checked terminating prefix for final outcomes (all rules unreachable)\n", c->err);
    else if (c->plan.initial)
        fprintf(c->err, "oslf: checked terminating prefix for final outcomes (%zu of %zu keys)\n",
                c->plan.chosen_keys, c->plan.total_keys);
    else
        fprintf(c->err, "oslf: checked terminating prefix for final outcomes (%zu of %u rules)\n",
                c->plan.selected, tc_program_rules(p));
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
static TcProgram *private_program(const System *s, const Schedule *plan, TcTerms *terms) {
    if (!terms || s->count > UINT32_MAX || !inspections(s, s->count) ||
        !inspections(s, plan->nslots) || !inspections(s, plan->width)) return NULL;
    TcProgram *p = tc_program_new(terms);
    if (!p) return NULL;
    TcTransfer *copy = planned_transfer(s->planning, s->terms, terms);
    bool ok = copy != NULL;
    for (size_t i = 0; ok && i < plan->nactive; ++i)
        ok = add_rule(s, plan->active ? plan->active[i] : i, p, copy);
    if (ok) ok = transfer_slots(copy, plan, plan->slots);
    for (size_t i = 0; ok && i < plan->width; ++i)
        ok = (plan->columns[i].head = tc_transfer_term(copy, plan->columns[i].head)) != 0;
    TcSpellingView names = tc_spelling_view(s->terms, tc_program_spellings(s->program),
                                             s->seed, s->count, TC_SPELL_SOURCE);
    for (size_t i = 0; ok && i < s->count; ++i) {
        TcTerm value;
        TcSpelling spelling;
        ok = transfer_occurrence(copy, &names, i, &value, &spelling) &&
             tc_add_occurrence(p, value, spelling);
    }
    tc_spelling_close(&names);
    tc_transfer_close(copy);
    if (ok) return p;
    tc_program_free(p);
    return NULL;
}

/* Manual replay and in-memory planning spend the same single allowance.
 * A declined plan leaves the source table untouched and carries a receipt
 * even when no execution remains for the ordinary explorer. */
static bool explore(void *env, TcProgram *p, const TcInterpretation *how,
                    TcalcReport *report, bool *declined) {
    Client *c = env;
    *declined = false;
    if (!c->plan.active && c->workers > 1 && parallel_order(c, p, how, report)) return true;
    if (!c->planning.stopped && tcalc_work_spent(c->charges) < how->budget) {
        System s = inspect(p, tc_program_terms(p), how, false, false);
        s.planning = &c->planning;
        TcTerms *terms = tc_terms_new();
        TcProgram *isolated = private_program(&s, &c->plan, terms);
        if (isolated) {
            /* A proven closed set of declarations is a program in its
             * own right. Both schedules and the residual see this same
             * projection, with declaration order and spellings intact. */
            if (c->plan.active && c->err)
                fprintf(c->err, "oslf: positive inputs reach %zu of %zu declarations\n",
                        c->plan.nactive, s.view.rules);
            bool ok = c->plan.active && c->plan.selected && c->workers > 1 &&
                      parallel_order(c, isolated, how, report);
            if (!ok) {
                c->charges.discarded = tcalc_work_spent(c->charges);
                c->result_terms = terms;
                terms = NULL;
                TcInterpretation next = *how;
                next.budget = c->charges.discarded < how->budget ? how->budget - c->charges.discarded : 0;
                ok = !c->planning.stopped && next.budget && serial_order(c, isolated, &next, report);
            }
            tc_program_free(isolated);
            tc_terms_free(terms);
            if (ok) return true;
        } else tc_terms_free(terms);
    }
    *declined = true;
    c->charges.discarded = tcalc_work_spent(c->charges);
    *report = (TcalcReport){.charges=c->charges, .work=c->charges.discarded, .states=c->attempted_states};
    return false;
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
    if (!p || !how || !plan || plan->owner || !workers || !how->budget ||
        how->view || how->flat || how->shortcuts != TC_SHORTCUTS_TAKEN ||
        how->internal != TC_INTERNAL_PRESENTATION) return false;
    System s = inspect(p, tc_program_terms(p), how, false, false);
    plan->report.charges.planning = 1;
    Client *c = calloc(1, sizeof(*c));
    if (!c) return false;
    c->workers = workers;
    c->err = err;
    plan->owner = c;
    c->charges.planning = 1;
    c->planning = (Planning){.spent=&c->charges.planning,
                              .limit=cetta_oslf_transform_planning_limit(how->budget)};
    s.planning = &c->planning;
    bool accepted = false;
    if (automatic_order(&s, &c->plan) && !stopped(&s)) {
        bool declined;
        accepted = explore(c, p, how, &plan->report, &declined);
    }
    if (stopped(&s) && err)
        fprintf(err, "oslf: keeping ordinary search (planning limit=%" PRIu64 ")\n", c->planning.limit);
    plan->report.charges = c->charges;
    return accepted;
}

static bool try_quiet(TcProgram *p, const TcInterpretation *how, uint32_t workers,
                      TcalcPlan *plan, FILE *err) {
    (void)err;
    return try_schedule(p, how, workers, plan, NULL);
}

static void account(TcalcWork charges, FILE *err) {
    if (err) fprintf(err, "oslf: planning=%" PRIu64 " execution=%" PRIu64
                     " parallel=%" PRIu64 " prefix=%" PRIu64 " residual=%" PRIu64
                     " ordinary=%" PRIu64 " discarded=%" PRIu64 " indexed=%" PRIu64
                     " skipped=%" PRIu64 "\n",
                     charges.planning, tcalc_work_spent(charges), charges.parallel, charges.prefix,
                     charges.residual, charges.ordinary, charges.discarded, charges.indexed, charges.skipped);
}

const TcalcPlanner *cetta_oslf_transform_default(void) {
    static const TcalcPlanner planner = {.try_run=try_quiet, .release=release_plan};
    return &planner;
}

const TcalcPlanner *cetta_oslf_transform_planner(void) {
    static const TcalcPlanner planner = {.try_run=try_schedule, .release=release_plan, .account=account};
    return &planner;
}

int cetta_oslf_transform_auto(const char *text, size_t length, const char *profile,
                             uint32_t workers, FILE *out, FILE *err) {
    if (!text || !workers || !out || !err || length > PTRDIFF_MAX) return 2;
    const TcalcRunOptions options = {.planner=cetta_oslf_transform_planner(), .workers=workers};
    return evidence_status(out, tcalc_run_text_options(text, length, "tcalc", profile,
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
    if (!proof) return evidence_status(out, tcalc_run_text(text, length, "tcalc", NULL, out, err));
    Client c = {.out=out, .err=err, .proof=proof, .bytes=bytes, .workers=workers};
    c.planning.spent = &c.charges.planning;
    if (!fingerprint(text, length, c.digest)) return 2;
    TcalcExplorer observer = {.env=&c, .runs=applicable, .explore=explore,
                              .report_free=release, .single_policy=true};
    TcalcWork paid;
    const TcalcRunOptions options = {.fallback=&observer, .receipt=&paid};
    int status = tcalc_run_text_options(text, length, "tcalc", NULL, &options, out, err);
    if (c.charges.planning) {
        paid.planning = c.charges.planning;
        account(paid, err);
    }
    return evidence_status(out, status);
}

static bool tcalc_path(const char *file) {
    size_t n = strlen(file);
    return n >= 6 && !strcmp(file + n - 6, ".tcalc");
}

int oslf_evidence_main(int argc, char **argv) {
    if (!argv || argc < 2 || !argv[1]) return -1;
    bool image = argc >= 3 && same(argv[1], "--ntt") && tcalc_path(argv[2]);
    bool run = same(argv[1], "--run");
    if (!image && !run) return -1;
    const char *evidence = NULL;
    size_t workers = 0;
    if (argc < 3) goto bad;
    for (int i = 3; i < argc; ++i) {
        if (run && !strncmp(argv[i], "threads=", 8)) {
            OslfEvidence number = {argv[i] + 8, argv[i] + strlen(argv[i])};
            if (workers || !*number.at || *number.at < '1' || *number.at > '9' ||
                !evidence_nat(&number, &workers) || number.at != number.end || workers > UINT32_MAX) goto bad;
        } else if (run && !evidence) evidence = argv[i];
        else goto bad;
    }
    CeArena arena = {0};
    CeError error = {0};
    CeText source = {0}, proof = {0};
    int status;
    if (!ce_read_file(&arena, argv[2], &source, &error)) {
        fprintf(stderr, "oslf: %s\n", error.message);
        status = 2;
    } else if (run) {
        if (evidence && !ce_read_file(&arena, evidence, &proof, &error))
            fputs("oslf: missing order proof, keeping ordinary search\n", stderr);
        status = cetta_oslf_transform_run_threads((char *)source.data, source.len,
            (char *)proof.data, proof.len, workers ? (uint32_t)workers : 1, stdout, stderr);
    } else status = cetta_oslf_transform_image((char *)source.data, source.len, stdout, stderr);
    ce_arena_free(&arena);
    return status;
bad:
    fputs("oslf: expected a program with optional evidence and threads=N\n", stderr);
    return 2;
}
