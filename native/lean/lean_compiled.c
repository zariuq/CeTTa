#define _POSIX_C_SOURCE 200809L
#include "lean_tcalc_execution.h"
#include "lean_ndjson_facts.h"
#include "../tcalc/tcalc_compiled.h"

#include <stdlib.h>
#include <string.h>

enum { LEAN_WORK = 0, LEAN_ENV = 1, LEAN_OUT = 4, LEAN_SPACES = 6 };

extern bool cetta_lean_rules(TcCompiled *);
extern const char cetta_lean_rules_sha256[];

typedef struct {
    tr_ctx *context;
    TcCompiled *session;
    TcTerm *imported;
    size_t import_capacity;
    tr_term *exported;
    size_t export_capacity;
    uint64_t epoch;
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

static TcTerm import_term(LeanCompiled *c, tr_term value) {
    if (!value) return 0;
    refresh_caches(c);
    if (value < c->import_capacity && c->imported[value]) return c->imported[value];
    TcTerms *terms = tc_compiled_terms(c->session);
    tr_ctx *ctx = c->context;
    TcTerm result = 0;
    switch (tr_term_kind(ctx, value)) {
    case TR_APP: {
        const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, value));
        uint32_t n = tr_term_arity(ctx, value);
        bool apply = !strcmp(name, "@apply");
        if (!n) {
            result = tc_symbol(terms, name, strlen(name));
            break;
        }
        TcTerm small[16];
        TcTerm *items = n < 16 ? small : malloc(((size_t)n + 1) * sizeof *items);
        if (!items) return 0;
        items[0] = apply ? tc_integer(terms, TC_BINDER_APPLY) : tc_symbol(terms, name, strlen(name));
        bool ok = items[0] != 0;
        for (uint32_t i = 0; i < n && ok; ++i) {
            items[i + 1] = import_term(c, tr_term_arg(ctx, value, i));
            ok = items[i + 1] != 0;
        }
        if (ok) result = tc_expression(terms, items, n + 1);
        if (items != small) free(items);
        break;
    }
    case TR_CODE:
        result = tc_integer(terms, tr_term_code(ctx, value));
        break;
    case TR_STRING: {
        size_t n = 0;
        const char *data = tr_term_string(ctx, value, &n);
        result = tc_string(terms, data, n);
        break;
    }
    case TR_LAM: {
        TcTerm body = import_term(c, tr_term_arg(ctx, value, 0));
        if (body) result = tc_binder_term(terms, TC_BINDER_LAMBDA, &body, 1);
        break;
    }
    case TR_NAME:
    case TR_BVAR: {
        TcBinderTag tag = tr_term_kind(ctx, value) == TR_NAME ? TC_BINDER_NAME : TC_BINDER_INDEX;
        TcTerm index = tc_integer(terms, tr_term_index(ctx, value));
        if (index) result = tc_binder_term(terms, tag, &index, 1);
        break;
    }
    default:
        return 0;
    }
    if (!result || !grow_ids(&c->imported, &c->import_capacity, value) ||
        !grow_ids(&c->exported, &c->export_capacity, result)) return 0;
    c->imported[value] = result;
    c->exported[result] = value;
    return result;
}

static tr_term export_term(LeanCompiled *c, TcTerm term) {
    if (!term) return TR_NONE;
    refresh_caches(c);
    if (term < c->export_capacity && c->exported[term]) return c->exported[term];
    TcTerms *terms = tc_compiled_terms(c->session);
    tr_ctx *ctx = c->context;
    TcBinderTag tag = tc_binder_tag(terms, term);
    tr_term result = TR_NONE;
    if (tag == TC_BINDER_NAME || tag == TC_BINDER_INDEX) {
        int64_t n = tc_value(terms, tc_item(terms, term, 1));
        if (n < 0 || (uint64_t)n > UINT32_MAX) return TR_NONE;
        result = tag == TC_BINDER_NAME ? tr_name(ctx, (uint32_t)n) : tr_bvar(ctx, (uint32_t)n);
    } else if (tag == TC_BINDER_LAMBDA) {
        tr_term body = export_term(c, tc_item(terms, term, 1));
        if (body) result = tr_lam(ctx, body);
    } else if (tc_kind(terms, term) == TC_INTEGER) {
        result = tr_code(ctx, tc_value(terms, term));
    } else if (tc_kind(terms, term) == TC_STRING) {
        size_t n = 0;
        const char *data = tc_bytes(terms, term, &n);
        result = tr_string(ctx, data, n);
    } else if (tc_kind(terms, term) == TC_SYMBOL || tc_kind(terms, term) == TC_EXPRESSION) {
        uint32_t length = tc_kind(terms, term) == TC_SYMBOL ? 1 : tc_length(terms, term);
        if (!length) return TR_NONE;
        TcTerm head = tc_kind(terms, term) == TC_SYMBOL ? term : tc_item(terms, term, 0);
        size_t n = 0;
        const char *text = tag == TC_BINDER_APPLY ? "@apply" : tc_bytes(terms, head, &n);
        if (!text) return TR_NONE;
        if (tag == TC_BINDER_APPLY) n = strlen(text);
        char *name = strndup(text, n);
        if (!name) return TR_NONE;
        uint32_t symbol = tr_symbol(ctx, name, length - 1);
        free(name);
        tr_term small[16];
        tr_term *args = length <= 16 ? small : malloc((size_t)length * sizeof *args);
        if (!args) return TR_NONE;
        bool ok = true;
        for (uint32_t i = 1; i < length && ok; ++i) {
            args[i - 1] = export_term(c, tc_item(terms, term, i));
            ok = args[i - 1] != TR_NONE;
        }
        if (ok) result = tr_app(ctx, symbol, args);
        if (args != small) free(args);
    }
    if (!result || !grow_ids(&c->exported, &c->export_capacity, term) ||
        !grow_ids(&c->imported, &c->import_capacity, result)) return TR_NONE;
    c->exported[term] = result;
    c->imported[result] = term;
    return result;
}

static void destroy(void *state) {
    LeanCompiled *c = state;
    tc_compiled_free(c->session);
    free(c->imported);
    free(c->exported);
    free(c);
}

static bool put(void *state, uint32_t space, tr_term value) {
    LeanCompiled *c = state;
    return tc_compiled_put(c->session, space, import_term(c, value));
}

static bool evaluate(void *state, tr_term goal, size_t budget, size_t *steps, tr_term *out) {
    LeanCompiled *c = state;
    if (!tc_compiled_begin(c->session) || !put(c, LEAN_WORK, goal)) return false;
    if (!tc_compiled_run(c->session, budget, steps)) return false;
    size_t outputs = tc_compiled_count(c->session, LEAN_OUT);
    if (!outputs) return true;
    if (outputs != 1 || tc_compiled_count(c->session, LEAN_WORK)) return false;
    *out = export_term(c, tc_compiled_at(c->session, LEAN_OUT, 0));
    return *out != TR_NONE;
}

static void finish(void *state, bool accepted) {
    LeanCompiled *c = state;
    tc_compiled_end(c->session, accepted);
}

static TcTerm symbol_key(LeanCompiled *c, uint32_t symbol) {
    const char *name = tr_symbol_name(c->context, symbol);
    return name ? tc_symbol(tc_compiled_terms(c->session), name, strlen(name)) : 0;
}

static bool find(void *state, uint32_t space, uint32_t head, tr_term key, tr_term *row) {
    LeanCompiled *c = state;
    TcTerm first = import_term(c, key);
    TcTerm symbol = symbol_key(c, head);
    if ((!first && key) || !symbol) return false;
    TcTerm term = tc_compiled_find(c->session, space, symbol, first);
    *row = term ? export_term(c, term) : TR_NONE;
    return !term || *row != TR_NONE;
}

static bool list(void *state, uint32_t space, uint32_t head, tr_term **rows, size_t *count) {
    LeanCompiled *c = state;
    TcTerm key = symbol_key(c, head);
    if (!key) return false;
    size_t n = tc_compiled_count_head(c->session, space, key);
    *rows = NULL;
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
    *rows = found;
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

bool cetta_lean_execution(tr_ctx *context, const char *rules, lean_tcalc_execution *out,
                          char *error, size_t error_size) {
    if (rules && !rules_match(rules)) {
        snprintf(error, error_size, "Lean rule file differs from the compiled catalogue");
        return false;
    }
    LeanCompiled *c = calloc(1, sizeof *c);
    if (c) {
        c->context = context;
        c->session = tc_compiled_new(LEAN_SPACES, LEAN_WORK, LEAN_ENV);
        if (c->session && cetta_lean_rules(c->session)) {
            *out = (lean_tcalc_execution){c, destroy, put, evaluate, finish, find, list,
                                          tc_compiled_rule_count(c->session)};
            return true;
        }
        destroy(c);
    }
    snprintf(error, error_size, "cannot install the compiled Lean catalogue");
    return false;
}
