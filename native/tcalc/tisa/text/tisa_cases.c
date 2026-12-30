/* Development comparison for frame-only t-ISA programs. Each run starts
 * with two independent copies of the input and a separate list of results
 * required by the author of the test. */
#define _POSIX_C_SOURCE 200809L
#include "tisa_cases.h"

#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    unsigned char *data[2];
    size_t bytes;
} Region;

typedef struct {
    unsigned region;
    size_t offset;
    uint64_t value;
} Want;

typedef struct {
    char *name;
    Region regions[TISA_MAX_REGIONS];
    TcIsaRuntimeFrame initial;
    const char *expected;
    uint64_t value;
    Want *want;
    size_t count, capacity;
} Fixture;

static const char *const outcomes[] = {
    [TISA_OUTCOME_REFUSED] = "REFUSED", [TISA_OUTCOME_FIRED] = "FIRED",
    [TISA_OUTCOME_UNSUPPORTED] = "UNSUPPORTED", [TISA_OUTCOME_INVALID_INPUT] = "INVALID",
    [TISA_OUTCOME_EXHAUSTED] = "EXHAUSTED", [TISA_OUTCOME_OVERFLOW] = "OVERFLOW",
};

static void clear(Fixture *c) {
    for (size_t i = 0; i < TISA_MAX_REGIONS; ++i) {
        free(c->regions[i].data[0]);
        free(c->regions[i].data[1]);
    }
    free(c->name);
    free(c->want);
    *c = (Fixture){0};
}

static const char spaces[] = " \t\r\n";

static char *token(char **rest) {
    return strtok_r(NULL, spaces, rest);
}

static bool parse_number(const char *s, uint64_t *value) {
    char *end;
    if (!s || *s < '0' || *s > '9') return false;
    errno = 0;
    uintmax_t n = strtoumax(s, &end, 10);
    if (*end || errno || n > UINT64_MAX) return false;
    *value = (uint64_t)n;
    return true;
}

static bool number(char **rest, uint64_t *value) {
    return parse_number(token(rest), value);
}

static bool field(Fixture *c, const TcIsaProgram *p, const char *key, char **rest) {
    if (!strcmp(key, "arg0")) return number(rest, &c->initial.arg0);
    if (!strcmp(key, "arg1")) return number(rest, &c->initial.arg1);
    if (!strcmp(key, "budget")) return number(rest, &c->initial.fuel_budget);
    if (!strcmp(key, "used")) return number(rest, &c->initial.fuel_used);
    if (!strcmp(key, "expect")) {
        const char *name = token(rest);
        if (!name || c->expected) return false;
        for (size_t i = 0; i < sizeof outcomes / sizeof *outcomes; ++i)
            if (!strcmp(name, outcomes[i])) c->expected = outcomes[i];
        return c->expected && number(rest, &c->value);
    }
    uint64_t id, n, value;
    if (!number(rest, &id) || id >= p->nregions || !number(rest, &n)) return false;
    Region *r = &c->regions[id];
    if (!strcmp(key, "region")) {
        if (r->data[0] || n > SIZE_MAX) return false;
        r->bytes = (size_t)n;
        size_t align = p->regions[id].align_bytes;
        if (align < sizeof(void *)) align = sizeof(void *);
        for (unsigned j = 0; j < 2; ++j) {
            void *data;
            if (posix_memalign(&data, align, n ? n : 1)) return false;
            r->data[j] = data;
        }
        memset(r->data[0], 0, r->bytes);
        return true;
    }
    if (!r->data[0]) return false;
    if (!strcmp(key, "fill")) {
        if (n > UINT8_MAX) return false;
        memset(r->data[0], (int)n, r->bytes);
        return true;
    }
    if (n > r->bytes || !number(rest, &value) || sizeof value > r->bytes - n)
        return false;
    if (!strcmp(key, "want")) {
        if (c->count == c->capacity) {
            if (c->capacity > SIZE_MAX / 2 / sizeof *c->want) return false;
            size_t cap = c->capacity ? c->capacity * 2 : 16;
            Want *want = realloc(c->want, cap * sizeof *want);
            if (!want) return false;
            c->want = want;
            c->capacity = cap;
        }
        c->want[c->count++] = (Want){(unsigned)id, (size_t)n, value};
        return true;
    }
    if (strcmp(key, "words")) return false;
    for (;;) {
        if (sizeof value > r->bytes - n) return false;
        memcpy(r->data[0] + n, &value, sizeof value);
        n += sizeof value;
        const char *next = token(rest);
        if (!next) return true;
        if (!parse_number(next, &value)) return false;
    }
}

/* A valid comparison can disagree. Count that separately from a bad fixture. */
static bool compare(const TcIsaProgram *p, const TcIsaX86 *image, const Fixture *c,
                   bool quiet, size_t *diff, size_t *missed) {
    if (!c->expected) return false;
    TcIsaRuntimeFrame f[] = {c->initial, c->initial};
    for (unsigned i = 0; i < p->nregions; ++i) {
        const Region *r = &c->regions[i];
        if (!r->data[0]) return false;
        memcpy(r->data[1], r->data[0], r->bytes);
        for (unsigned j = 0; j < 2; ++j) {
            uint64_t words[] = {(uintptr_t)r->data[j], r->bytes};
            memcpy((unsigned char *)&f[j] + i * sizeof words, words, sizeof words);
        }
    }
    uint64_t a[TISA_NUM_VREGS] = {(uintptr_t)&f[0]};
    uint64_t b[TISA_NUM_VREGS] = {(uintptr_t)&f[1]};
    TcIsaOutcome ref = tisa_run(p, &f[0], a);
    TcIsaOutcome native = tisa_x86_run(p, image, &f[1], b);
    bool same = ref == native && f[0].status == ref && f[1].status == native &&
                f[0].ret_val == f[1].ret_val && f[0].fuel_used == f[1].fuel_used;
    for (unsigned i = 0; i < p->nregions; ++i) {
        const Region *r = &c->regions[i];
        if (memcmp(r->data[0], r->data[1], r->bytes)) same = false;
    }
    const char *out = (unsigned)ref < sizeof outcomes / sizeof *outcomes ? outcomes[ref] : "?";
    bool expected = !strcmp(out, c->expected) && f[0].ret_val == c->value;
    for (size_t k = 0; k < c->count; ++k) {
        const Want *w = &c->want[k];
        const unsigned char *at = c->regions[w->region].data[0] + w->offset;
        if (memcmp(at, &w->value, sizeof w->value)) expected = false;
    }
    *diff += !same;
    *missed += !expected;
    if (!quiet || !same || !expected)
        printf("%s/1 %s %s %s ret=%" PRIu64 " used=%" PRIu64 "\n", c->name,
               same ? "SAME" : "DIFF", expected ? "expected" : "unexpected",
               out, f[0].ret_val, f[0].fuel_used);
    return true;
}

int tisa_compare_cases(const char *path, const TcIsaProgram *p, const TcIsaX86 *image,
                       bool quiet) {
    if (p->init_reg_mask & ~1u) {
        fputs("tisa: these fixtures supply only the frame on entry\n", stderr);
        return 2;
    }
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return 2; }
    Fixture c = {0};
    char *line = NULL;
    size_t cap = 0, lineno = 0, runs = 0, diff = 0, missed = 0;
    bool ok = true;
    ssize_t len;
    while ((len = getline(&line, &cap, f)) >= 0) {
        ++lineno;
        if (memchr(line, '\0', (size_t)len)) { ok = false; break; }
        char *rest;
        const char *key = strtok_r(line, spaces, &rest);
        if (!key || key[0] == '#') continue;
        if (!c.name) {
            const char *name = token(&rest);
            ok = !strcmp(key, "case") && name && (c.name = strdup(name));
        } else if (!strcmp(key, "run")) {
            ok = compare(p, image, &c, quiet, &diff, &missed);
            clear(&c);
            ++runs;
        } else {
            ok = field(&c, p, key, &rest);
        }
        if (!ok || token(&rest)) { ok = false; break; }
    }
    ok = ok && feof(f) && !ferror(f) && !c.name && runs;
    clear(&c);
    free(line);
    fclose(f);
    if (!ok) {
        fprintf(stderr, "%s:%zu: invalid or incomplete t-ISA fixture\n", path, lineno);
        return 2;
    }
    printf("%zu SAME, %zu DIFF, %zu missed\n", runs - diff, diff, missed);
    return diff || missed ? 1 : 0;
}
