#define _POSIX_C_SOURCE 200809L
#include "lean_compiled.h"
#include "lean_ndjson_facts.h"
#include "../tcalc/tcalc_compiled.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { LEAN_WORK = 0, LEAN_ENV = 1, LEAN_OUT = 4, LEAN_SPACES = 6 };

extern bool cetta_lean_rules(TcCompiled *);
extern const char cetta_lean_rules_sha256[];

typedef struct {
    uint32_t source, head, children, next;
    bool lambda;
} TransferFrame;

typedef struct {
    TransferFrame *walk;
    size_t walk_capacity;
    uint32_t *arguments;
    size_t argument_capacity;
    tr_ctx *context;
    TcCompiled *session;
    TcTerm *imported;
    size_t import_capacity;
    tr_term *exported;
    size_t export_capacity;
    uint64_t epoch;
    bool measure;
    uint64_t imports, exports, reimports;
    uint32_t *ever_imported;
    size_t ever_capacity;
    FILE *trace;
} LeanCompiled;

static void refresh_caches(LeanCompiled *c) {
    uint64_t epoch = tc_compiled_epoch(c->session);
    if (epoch == c->epoch) return;
    if (c->import_capacity) memset(c->imported, 0, c->import_capacity * sizeof *c->imported);
    if (c->export_capacity) memset(c->exported, 0, c->export_capacity * sizeof *c->exported);
    c->epoch = epoch;
}

static bool grow_ids(uint32_t **ids, size_t *capacity, uint32_t id) {
    if (id < *capacity) return true;
    size_t cap = *capacity ? *capacity : 256;
    while (cap <= id && cap <= SIZE_MAX / 2) cap *= 2;
    if (cap <= id || cap > SIZE_MAX / sizeof **ids) return false;
    uint32_t *p = realloc(*ids, cap * sizeof *p);
    if (!p) return false;
    memset(p + *capacity, 0, (cap - *capacity) * sizeof *p);
    *ids = p;
    *capacity = cap;
    return true;
}

static uint32_t converted(const LeanCompiled *c, bool importing, uint32_t id) {
    if (importing) return id < c->import_capacity ? c->imported[id] : 0;
    return id < c->export_capacity ? c->exported[id] : 0;
}

static bool remember_conversion(LeanCompiled *c, bool importing, uint32_t source, uint32_t result) {
    tr_term input = importing ? source : result;
    TcTerm shared = importing ? result : source;
    if (!grow_ids(&c->imported, &c->import_capacity, input) ||
        !grow_ids(&c->exported, &c->export_capacity, shared)) return false;
    if (c->measure && importing) {
        if (!grow_ids(&c->ever_imported, &c->ever_capacity, input / 32)) return false;
        uint32_t bit = UINT32_C(1) << (input % 32);
        if (c->ever_imported[input / 32] & bit) ++c->reimports;
        c->ever_imported[input / 32] |= bit;
        ++c->imports;
    } else if (c->measure) ++c->exports;
    c->imported[input] = shared;
    c->exported[shared] = input;
    return true;
}

/* Visit constructor heads before their children. This also preserves the
 * allocation order used in committed firing receipts. */
static bool start_import(LeanCompiled *c, TransferFrame *f, uint32_t *leaf) {
    TcTerms *terms = tc_compiled_terms(c->session);
    tr_ctx *ctx = c->context;
    tr_kind kind = tr_term_kind(ctx, f->source);
    switch (kind) {
    case TR_APP: {
        const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, f->source));
        f->children = tr_term_arity(ctx, f->source);
        if (f->children == UINT32_MAX) return false;
        f->head = f->children && !strcmp(name, "@apply") ? tc_integer(terms, TC_BINDER_APPLY)
                  : tc_symbol(terms, name, strlen(name));
        if (!f->children) *leaf = f->head;
        return f->head != 0;
    }
    case TR_LAM:
        f->lambda = true;
        f->children = 1;
        return true;
    case TR_CODE:
        *leaf = tc_integer(terms, tr_term_code(ctx, f->source));
        break;
    case TR_STRING: {
        size_t n;
        const char *data = tr_term_string(ctx, f->source, &n);
        *leaf = tc_string(terms, data, n);
        break;
    }
    case TR_NAME:
    case TR_BVAR: {
        TcTerm index = tc_integer(terms, tr_term_index(ctx, f->source));
        if (!index) return false;
        *leaf = tc_binder_term(terms, kind == TR_NAME ? TC_BINDER_NAME : TC_BINDER_INDEX, &index, 1);
        break;
    }
    default:
        return false;
    }
    return *leaf != 0;
}

static bool start_export(LeanCompiled *c, TransferFrame *f, uint32_t *leaf) {
    TcTerms *terms = tc_compiled_terms(c->session);
    tr_ctx *ctx = c->context;
    TcTerm term = f->source;
    TcBinderTag tag = tc_binder_tag(terms, term);
    TcKind kind = tc_kind(terms, term);
    if (tag == TC_BINDER_NAME || tag == TC_BINDER_INDEX) {
        int64_t n = tc_value(terms, tc_item(terms, term, 1));
        if (n < 0 || (uint64_t)n > UINT32_MAX) return false;
        *leaf = tag == TC_BINDER_NAME ? tr_name(ctx, (uint32_t)n) : tr_bvar(ctx, (uint32_t)n);
    } else if (tag == TC_BINDER_LAMBDA) {
        f->lambda = true;
        f->children = 1;
        return true;
    } else if (kind == TC_INTEGER) {
        *leaf = tr_code(ctx, tc_value(terms, term));
    } else if (kind == TC_STRING) {
        size_t n;
        const char *data = tc_bytes(terms, term, &n);
        *leaf = tr_string(ctx, data, n);
    } else if (kind == TC_SYMBOL || kind == TC_EXPRESSION) {
        uint32_t length = kind == TC_SYMBOL ? 1 : tc_length(terms, term);
        if (!length) return false;
        TcTerm head = kind == TC_SYMBOL ? term : tc_item(terms, term, 0);
        size_t n = 0;
        const char *text = tag == TC_BINDER_APPLY ? "@apply" : tc_bytes(terms, head, &n);
        if (!text) return false;
        if (tag == TC_BINDER_APPLY) n = strlen(text);
        char *name = strndup(text, n);
        if (!name) return false;
        f->children = length - 1;
        f->head = tr_symbol(ctx, name, f->children);
        free(name);
        if (f->children) return true;
        *leaf = tr_app(ctx, f->head, NULL);
    }
    return *leaf != 0;
}

static uint32_t child_of(LeanCompiled *c, bool importing, uint32_t source, uint32_t i) {
    return importing ? tr_term_arg(c->context, source, i)
                     : tc_item(tc_compiled_terms(c->session), source, i + 1);
}

static uint32_t finish_transfer(LeanCompiled *c, bool importing, const TransferFrame *f) {
    if (!grow_ids(&c->arguments, &c->argument_capacity, f->children)) return 0;
    uint32_t *args = c->arguments + 1;
    for (uint32_t i = 0; i < f->children; ++i)
        args[i] = converted(c, importing, child_of(c, importing, f->source, i));
    TcTerms *terms = tc_compiled_terms(c->session);
    if (f->lambda) return importing ? tc_binder_term(terms, TC_BINDER_LAMBDA, args, 1)
                                     : tr_lam(c->context, args[0]);
    c->arguments[0] = f->head;
    return importing ? tc_expression(terms, c->arguments, f->children + 1)
                     : tr_app(c->context, f->head, args);
}

static uint32_t transfer(LeanCompiled *c, uint32_t root, bool importing) {
    if (!root) return 0;
    refresh_caches(c);
    size_t depth = 0;
    uint32_t visit = root;
    for (;;) {
        if (visit && !converted(c, importing, visit)) {
            TransferFrame frame = {.source = visit};
            uint32_t leaf = 0;
            if (!(importing ? start_import(c, &frame, &leaf) : start_export(c, &frame, &leaf))) return 0;
            if (leaf) {
                if (!remember_conversion(c, importing, visit, leaf)) return 0;
            } else {
                if (depth == c->walk_capacity) {
                    if (depth > SIZE_MAX / 2 / sizeof *c->walk) return 0;
                    size_t cap = depth ? 2 * depth : 32;
                    TransferFrame *walk = realloc(c->walk, cap * sizeof *walk);
                    if (!walk) return 0;
                    c->walk = walk;
                    c->walk_capacity = cap;
                }
                c->walk[depth++] = frame;
            }
        }
        if (!depth) return converted(c, importing, root);
        TransferFrame *top = &c->walk[depth - 1];
        if (top->next < top->children) {
            visit = child_of(c, importing, top->source, top->next++);
            if (!visit) return 0;
        } else {
            uint32_t result = finish_transfer(c, importing, top);
            if (!result || !remember_conversion(c, importing, top->source, result)) return 0;
            --depth;
            visit = 0;
        }
    }
}

static TcTerm import_term(LeanCompiled *c, tr_term term) { return transfer(c, term, true); }
static tr_term export_term(LeanCompiled *c, TcTerm term) { return transfer(c, term, false); }

static void destroy(void *state) {
    LeanCompiled *c = state;
    if (c->measure && c->session) {
        uint64_t regions, firings;
        tc_compiled_product_stats(c->session, &regions, &firings);
        fprintf(stderr, "(TransformBinaryProducts regions=%" PRIu64 " firings=%" PRIu64 ")\n",
                regions, firings);
    }
    tc_compiled_free(c->session);
    if (c->trace && fclose(c->trace)) fputs("Transform trace write failed\n", stderr);
    if (c->measure)
        fprintf(stderr, "(LeanTermCopies imports=%" PRIu64 " exports=%" PRIu64
                " reimports=%" PRIu64 ")\n", c->imports, c->exports, c->reimports);
    free(c->walk);
    free(c->arguments);
    free(c->ever_imported);
    free(c->imported);
    free(c->exported);
    free(c);
}

static bool put(void *state, uint32_t space, tr_term value) {
    LeanCompiled *c = state;
    return tc_compiled_put(c->session, space, import_term(c, value));
}

static bool trace_run(LeanCompiled *c, tr_term goal, size_t budget, size_t *steps) {
    uint64_t begin[] = {0, goal};
    if (fwrite(begin, sizeof *begin, 2, c->trace) != 2) return false;
    *steps = 0;
    while (*steps < budget) {
        size_t one;
        if (!tc_compiled_run(c->session, 1, &one)) return false;
        if (!one) break;
        ++*steps;
        if (!tc_compiled_write_firing(c->session, c->trace)) return false;
    }
    return true;
}

static bool evaluate(void *state, tr_term goal, size_t budget, size_t *steps, tr_term *out) {
    LeanCompiled *c = state;
    if (!tc_compiled_begin(c->session) || !put(c, LEAN_WORK, goal)) return false;
    if (c->trace) {
        if (!trace_run(c, goal, budget, steps)) return false;
    } else if (!tc_compiled_run_result(c->session, budget, steps)) return false;
    size_t outputs = tc_compiled_count(c->session, LEAN_OUT);
    if (!outputs) return true;
    if (outputs != 1 || tc_compiled_count(c->session, LEAN_WORK)) return false;
    *out = export_term(c, tc_compiled_at(c->session, LEAN_OUT, 0));
    return *out != TR_NONE;
}

static void finish(void *state, bool accepted) {
    LeanCompiled *c = state;
    tc_compiled_end(c->session, accepted);
    if (c->trace) {
        uint64_t end[] = {2, accepted};
        (void)fwrite(end, sizeof *end, 2, c->trace);
    }
}

static TcTerm symbol_key(LeanCompiled *c, uint32_t symbol) {
    const char *name = tr_symbol_name(c->context, symbol);
    return name ? tc_symbol(tc_compiled_terms(c->session), name, strlen(name)) : 0;
}

static bool find(void *state, uint32_t space, uint32_t head, tr_term key, tr_term *atom) {
    LeanCompiled *c = state;
    TcTerm first = import_term(c, key);
    TcTerm symbol = symbol_key(c, head);
    if ((!first && key) || !symbol) return false;
    TcTerm term = tc_compiled_find(c->session, space, symbol, first);
    *atom = term ? export_term(c, term) : TR_NONE;
    return !term || *atom != TR_NONE;
}

static bool list(void *state, uint32_t space, uint32_t head, tr_term **atoms, size_t *count) {
    LeanCompiled *c = state;
    TcTerm key = symbol_key(c, head);
    if (!key) return false;
    size_t n = tc_compiled_count_head(c->session, space, key);
    *atoms = NULL;
    *count = n;
    if (!n) return true;
    tr_term *found = malloc(n * sizeof *found);
    if (!found) return false;
    for (size_t i = 0; i < n; ++i) {
        found[i] = export_term(c, tc_compiled_at_head(c->session, space, key, i));
        if (!found[i]) {
            free(found);
            return false;
        }
    }
    *atoms = found;
    return true;
}

static bool rules_match(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) return false;
    nd_sha256 hash;
    nd_sha256_init(&hash);
    uint8_t buffer[16384];
    size_t n;
    while ((n = fread(buffer, 1, sizeof buffer, file)) != 0)
        nd_sha256_update(&hash, buffer, n);
    bool ok = !ferror(file);
    fclose(file);
    char hex[65];
    nd_sha256_final_hex(&hash, hex);
    return ok && !strcmp(hex, cetta_lean_rules_sha256);
}

static double elapsed_ms(struct timespec begin, struct timespec end) {
    return 1e3 * (double)(end.tv_sec - begin.tv_sec) + 1e-6 * (double)(end.tv_nsec - begin.tv_nsec);
}

static bool write_plan(const TcCompiled *session, const char *path) {
    FILE *out = fopen(path, "wb");
    if (!out) return false;
    bool written = tc_compiled_write_plan(session, out);
    return fclose(out) == 0 && written;
}

bool cetta_lean_execution(tr_ctx *context, const char *rules, lean_tcalc_execution *out,
                          char *error, size_t error_size) {
    if (rules && !rules_match(rules)) {
        snprintf(error, error_size, "Lean rule file differs from the compiled catalogue");
        return false;
    }
    LeanCompiled *c = calloc(1, sizeof *c);
    if (c) {
        c->context = context;
        c->measure = getenv("CETTA_TCALC_POOL_STATS") != NULL;
        struct timespec begin, seal, done;
        bool timing = getenv("CETTA_TCALC_MATCHER_STATS") && !clock_gettime(CLOCK_MONOTONIC, &begin);
        c->session = tc_compiled_new(LEAN_SPACES, LEAN_WORK, LEAN_ENV);
        if (c->session && cetta_lean_rules(c->session)) {
            timing = timing && !clock_gettime(CLOCK_MONOTONIC, &seal);
            const char *matcher = getenv("CETTA_TCALC_MATCHER");
            bool staged = (!matcher || strcmp(matcher, "interpreted")) &&
                tc_compiled_prepare(c->session);
            if (timing && !clock_gettime(CLOCK_MONOTONIC, &done))
                fprintf(stderr, "(TransformMatcherStats catalogue=%s staged=%d load-ms=%.3f prepare-ms=%.3f nodes=%zu)\n",
                        cetta_lean_rules_sha256, staged, elapsed_ms(begin, seal), elapsed_ms(seal, done),
                        tc_compiled_residual_nodes(c->session));
            const char *plan = getenv("CETTA_TCALC_PLAN_FILE");
            if (plan && !write_plan(c->session, plan)) {
                snprintf(error, error_size, "cannot write Transform plan");
                destroy(c);
                return false;
            }
            const char *trace = getenv("CETTA_TCALC_TRACE_FILE");
            if (trace && !(c->trace = fopen(trace, "wb"))) {
                snprintf(error, error_size, "cannot open Transform trace");
                destroy(c);
                return false;
            }
            if (c->trace) tc_compiled_capture_firings(c->session);
            *out = (lean_tcalc_execution){c, destroy, put, evaluate, finish, find, list,
                                          tc_compiled_rule_count(c->session)};
            return true;
        }
        destroy(c);
    }
    snprintf(error, error_size, "cannot install the compiled Lean catalogue");
    return false;
}

const lean_tcalc_driver lean_tcalc_default_driver = {LEAN_TCALC_BACKEND_COMPILED, cetta_lean_execution};
