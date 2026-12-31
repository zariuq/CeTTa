/* Select declarations in an exported Lean library, for diagnostics.
 * One syntax pass serves every selection. The graph has one vertex per
 * physical line, including metadata. A name occurrence retains its spelling.
 * A constant, projection or inductive member also needs the defining block.
 * Copy the original bytes, including every proof, for the actual checker.
 *
 *   make lean-closure
 *   runtime/lean/lean-closure --table library.ndjson \
 *       thm:fresh largest.ndjson group mutual.ndjson 12345 chosen.ndjson > declarations.tsv
 *   cetta --no-results --lang petta tools/check_lean_export.metta \
 *       --reader json --compact-input runtime/checkers/lean.inferences.tcalc largest.ndjson
 */
#define _POSIX_C_SOURCE 200809L
#include "native/lean/lean_record.h"
#include "symbol.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Zero is absent. Line 1 is the header and supplies anonymous and zero.
 * Mark a name edge when it also asks for the defining block. */
#define DECLARED UINT32_C(0x80000000)
enum { NEED_NAT = INT32_MAX, NEED_STRING = INT32_MAX-1, NEED_BYTES = INT32_MAX-2,
       NEED_QUOT = INT32_MAX-3 };

typedef struct {
    uint32_t end;                   /* exclusive, in the shared edge vector */
    union { LeanTerm name; uint32_t depth; };
    uint32_t spine;
} Row;

enum { FRESH, BINDERS, SPINE, LEVELS, PARAMS, GROUP, RECURSORS, RULES, PROJECTIONS,
       NUMBERS, TEXTS, BYTES, METRICS };
static const char *const metrics[METRICS] = {
    "fresh", "binders", "spine", "levels", "params", "group", "recursors", "rules",
    "projections", "numbers", "texts", "bytes"
};

typedef struct {
    const char *path;
    int metric;
    bool theorem;
    uint32_t line, next;
    uint64_t score;
    LeanTerm name;
    LeanDeclKind kind;
    uint8_t *keep;
    uint32_t kept;
    FILE *out;
} Selection;

typedef struct {
    LeanHistory history;           /* term store for names, no admission */
    Row *rows;
    size_t room;
    uint32_t *edges;
    size_t used, capacity;
    TcTermMemo owners;
    uint32_t quotient[4], edition;
    uint64_t stats[METRICS];
    Selection *wants;
    size_t count;
    bool table, header, started, string_proof;
} Library;

static char *display(Library *lib, LeanTerm name) {
    lib->history.attempted = name;
    return lean_history_name(&lib->history, 0);
}

static Row *begin_row(Library *lib) {
    LeanKernel *k = &lib->history.kernel;
    if (k->line >= NEED_QUOT) {
        lean_fail(k, LEAN_RESOURCE, "too many export records");
        return NULL;
    }
    if (k->line >= lib->room &&
        !lean_reserve(k, (void **)&lib->rows, &lib->room, k->line+1, sizeof(Row))) return NULL;
    Row *r = &lib->rows[k->line];
    *r = (Row){0};
    return r;
}

static bool edge(Library *lib, uint32_t x) {
    if (!x || !lib->count) return true;
    if (lib->used == lib->capacity &&
        !lean_reserve(&lib->history.kernel, (void **)&lib->edges, &lib->capacity,
                      lib->used+1, sizeof(uint32_t))) return false;
    lib->edges[lib->used++] = x;
    return true;
}

static bool header(void *to, const char *format, const char *release, const LeanVersion *v) {
    Library *lib = to;
    LeanKernel *k = &lib->history.kernel;
    (void)format;
    (void)release;
    if (k->line != 1 || !begin_row(lib)) return lean_malformed(k);
    lib->rows[0] = (Row){0};
    lib->rows[1].name = k->anonymous;
    lib->header = true;
    k->version = v;
    return true;
}

static void maximum(uint64_t *n, uint64_t x) {
    if (*n < x) *n = x;
}

static LeanRef entry(void *to, const LeanEntry *e) {
    Library *lib = to;
    LeanKernel *k = &lib->history.kernel;
    Row *r = begin_row(lib);
    if (!r) return 0;
    LeanRef name = e->name;
    if (e->tag == L_NAME || e->tag == L_NUMBER) {
        r->name = lean_longer_name(k, lib->rows[e->left].name, e);
        if (!r->name) return 0;
    } else if (e->alias || (e->tag >= L_VAR && e->tag <= L_BYTES)) {
        uint64_t *m = lib->stats;
        ++m[FRESH];
        /* Binding height and the uninterrupted application spine ignore
         * metadata. A binder is in scope only over its body. */
        const Row *a = &lib->rows[e->left], *b = &lib->rows[e->right];
        if (e->alias) {
            r->depth = a->depth;
            r->spine = a->spine;
        } else if (e->tag == L_APP) {
            r->depth = a->depth > b->depth ? a->depth : b->depth;
            r->spine = a->spine+1;
        } else if (e->tag == L_LAM || e->tag == L_PI || e->tag == L_LET) {
            r->depth = a->depth > b->depth+1 ? a->depth : b->depth+1;
            if (lib->rows[e->value].depth > r->depth) r->depth = lib->rows[e->value].depth;
        } else if (e->tag == L_PROJ) {
            r->depth = a->depth;
            ++m[PROJECTIONS];
            name |= DECLARED;
        } else if (e->tag == L_CONST) {
            m[LEVELS] += e->count;
            name |= DECLARED;
        } else if (e->tag >= L_NAT && e->tag <= L_BYTES) {
            ++m[NUMBERS + e->tag-L_NAT];
            if (!edge(lib, NEED_NAT - (e->tag-L_NAT))) return 0;
        }
        maximum(&m[BINDERS], r->depth);
        maximum(&m[SPINE], r->spine);
    }
    if (!edge(lib, name) || !edge(lib, e->left) || !edge(lib, e->right) || !edge(lib, e->value))
        return 0;
    for (uint32_t j = 0; j < e->count; ++j)
        if (!edge(lib, e->levels[j])) return 0;
    r->end = (uint32_t)lib->used;
    return (uint32_t)k->line;
}

static bool span(Library *lib, const LeanBlockForm *b, LeanSpan range, uint32_t flag) {
    for (uint32_t j = 0; j < range.count; ++j)
        if (!edge(lib, b->refs[range.at+j] | flag)) return false;
    return true;
}

static bool block(void *to, const LeanBlockForm *b) {
    Library *lib = to;
    LeanKernel *k = &lib->history.kernel;
    Row *r = begin_row(lib);
    if (!r) return false;
    uint32_t line = (uint32_t)k->line;
    uint64_t *m = lib->stats;
    /* A transitional 3.1 header may select the 4.38 syntax by its first
     * block. Dropping that block could change the reading of a later row. */
    if (!lib->started && b->decls[0].declares && !k->version->declares_features) {
        lib->edition = line;
        k->version = lean_version("3.2.0");
    }
    lib->started = true;
    m[GROUP] = b->size;
    m[RECURSORS] = b->recursors;
    for (uint32_t j = 0; j < b->size; ++j) {
        const LeanDeclForm *d = &b->decls[j];
        LeanTerm name = lib->rows[d->name].name;
        if (tc_memo_get(&lib->owners, name))
            return lean_fail(k, LEAN_REFUSE, "ambiguous declaration name");
        if (!lean_put(k, &lib->owners, name, line)) return false;
        if (d->kind == LD_QUOT) {
            if (d->name == 1 || name != k->quot[d->ordinal] || lib->quotient[d->ordinal])
                return lean_fail(k, LEAN_REFUSE, "ambiguous quotient package");
            lib->quotient[d->ordinal] = line;
            if (!edge(lib, NEED_QUOT)) return false;
        }
        if (d->kind == LD_CTOR && lib->rows[d->family].name == k->string && d->fields > 1)
            lib->string_proof = true;
        /* For definitions 'all' lists source names, some of which need
         * not have been exported. The inductive block is indivisible. */
        if (!edge(lib, d->name) || !edge(lib, d->type) || !edge(lib, d->value) ||
            !edge(lib, d->family ? d->family | DECLARED : 0) ||
            !span(lib, b, d->params, 0) ||
            !span(lib, b, d->members, b->families ? DECLARED : 0) ||
            !span(lib, b, d->ctors, DECLARED)) return false;
        for (uint32_t i = 0; i < d->rules.count; ++i) {
            const LeanRef *rule = b->refs + d->rules.at + 3*(size_t)i;
            if (!edge(lib, rule[0] | DECLARED) || !edge(lib, rule[2])) return false;
        }
        maximum(&m[PARAMS], d->params.count);
        maximum(&m[BINDERS], lib->rows[d->type].depth);
        maximum(&m[BINDERS], lib->rows[d->value].depth);
        maximum(&m[SPINE], lib->rows[d->type].spine);
        maximum(&m[SPINE], lib->rows[d->value].spine);
        m[RULES] += d->rules.count;
    }
    r->end = (uint32_t)lib->used;
    LeanTerm name = lib->rows[b->decls[0].name].name;
    LeanDeclKind kind = b->decls[0].kind;
    if (lib->table) {
        char *label = display(lib, name);
        if (!label) return lean_fail(k, LEAN_RESOURCE, "render name");
        printf("%u\t%s", line, lean_decl_kind(kind));
        for (int i = 0; i < METRICS; ++i) printf("\t%" PRIu64, m[i]);
        printf("\t%s\n", label);
        free(label);
    }
    for (size_t j = 0; j < lib->count; ++j) {
        Selection *s = &lib->wants[j];
        if (s->metric < 0) {
            if (s->line < line && !s->name && !s->next) s->next = line;
            if (s->line != line) continue;
        } else {
            if ((s->theorem && kind != LD_THM) || m[s->metric] <= s->score) continue;
            s->score = m[s->metric];
        }
        s->line = line;
        s->name = name;
        s->kind = kind;
    }
    memset(m, 0, sizeof lib->stats);
    return true;
}

typedef struct {
    Library *lib;
    Selection *selection;
    uint32_t *todo;
    size_t count, capacity;
    uint32_t at;
} Walk;

static bool kept(const Selection *s, uint32_t line) {
    return (s->keep[line/8] >> (line%8)) & 1;
}

static bool push(Walk *w, uint32_t line) {
    Selection *s = w->selection;
    if (kept(s, line)) return true;
    if (w->count == w->capacity &&
        !lean_reserve(&w->lib->history.kernel, (void **)&w->todo, &w->capacity,
                      w->count+1, sizeof(uint32_t))) return false;
    s->keep[line/8] |= 1u << (line%8);
    ++s->kept;
    w->todo[w->count++] = line;
    return true;
}

static bool owner(Walk *w, LeanTerm name) {
    Library *lib = w->lib;
    LeanKernel *k = &lib->history.kernel;
    /* The type descriptor publishes all four constants. Secondary
     * descriptors may precede it, or be absent altogether. */
    for (unsigned j = 0; j < 4; ++j)
        if (name == k->quot[j]) name = k->quot[0];
    uint32_t at = tc_memo_get(&lib->owners, name);
    if (at) return push(w, at);
    char *label = display(lib, name);
    fprintf(stderr, "line %u requires absent declaration %s\n", w->at, label ? label : "?");
    free(label);
    return false;
}

static bool visit(Walk *w, uint32_t x) {
    Library *lib = w->lib;
    LeanKernel *k = &lib->history.kernel;
    if (x & DECLARED) {
        uint32_t line = x & ~DECLARED;
        return push(w, line) && owner(w, lib->rows[line].name);
    }
    if (x < NEED_QUOT) return push(w, x);
    if (x == NEED_QUOT) {
        if (!owner(w, k->quot[0]) || !owner(w, k->eq)) return false;
        for (unsigned i = 1; i < 4; ++i)
            if (lib->quotient[i] && !push(w, lib->quotient[i])) return false;
        return true;
    }
    if (!owner(w, k->nat) || !owner(w, k->nat_zero) || !owner(w, k->nat_succ)) return false;
    if (x == NEED_NAT) return true;
    if (!owner(w, k->list) || !owner(w, k->cons) || !owner(w, k->nil_ctor)) return false;
    if (x == NEED_STRING) {
        if (!owner(w, k->string)) return false;
        /* A two-field UTF-8 wrapper also needs the validity witness
         * obtained by projecting String.ofList of the actual characters.
         * A one-field wrapper can use that function as a sample if present. */
        uint32_t of_list = tc_memo_get(&lib->owners, k->string_of_list);
        uint32_t of_nat = tc_memo_get(&lib->owners, k->char_of_nat);
        if (!k->version->has_byte_arrays || lib->string_proof ||
            (of_list && of_list < w->at && of_nat && of_nat < w->at)) {
            if (!owner(w, k->character) || !owner(w, k->char_of_nat) || !owner(w, k->string_of_list))
                return false;
        }
        if (!k->version->has_byte_arrays) return true;
    }
    return owner(w, k->byte_array) && owner(w, k->array_of_list) &&
           owner(w, k->byte) && owner(w, k->byte_of_nat);
}

static bool close_selection(Library *lib, Selection *s) {
    if (!s->name) {
        if (s->metric >= 0)
            fprintf(stderr, "no positive %s score for %s\n", metrics[s->metric], s->path);
        else {
            fprintf(stderr, "line %u is not a declaration", s->line);
            if (s->next) fprintf(stderr, ", next declaration at %u", s->next);
            fputc('\n', stderr);
        }
        return false;
    }
    s->keep = calloc(lib->history.kernel.line/8 + 1, 1);
    if (!s->keep) return lean_fail(&lib->history.kernel, LEAN_RESOURCE, "selection");
    Walk w = {.lib=lib, .selection=s};
    bool ok = push(&w, 1) && push(&w, s->line) && (!lib->edition || push(&w, lib->edition));
    while (ok && w.count) {
        w.at = w.todo[--w.count];
        uint32_t end = lib->rows[w.at].end;
        for (uint32_t j = lib->rows[w.at-1].end; ok && j < end; ++j)
            ok = visit(&w, lib->edges[j]);
    }
    free(w.todo);
    return ok;
}

/* The parser and the byte copier see the same input or the whole operation
 * fails. Copy all selections together without another syntax pass. */
static bool emit(Library *lib, FILE *file, const uint8_t expected[32]) {
    Selection *wants = lib->wants;
    if (fseeko(file, 0, SEEK_SET)) { perror("rewind export"); return false; }
    for (size_t j = 0; j < lib->count; ++j) {
        wants[j].out = fopen(wants[j].path, "wbx");
        if (!wants[j].out) { perror(wants[j].path); return false; }
    }
    CettaNativeSha256 hash;
    cetta_native_sha256_init(&hash);
    char *buf = NULL;
    size_t cap = 0, lines = 0;
    bool ok = true;
    ssize_t n;
    while ((n = getline(&buf, &cap, file)) >= 0) {
        if (++lines > lib->history.kernel.line) break;
        cetta_native_sha256_update(&hash, (const uint8_t *)buf, (size_t)n);
        for (size_t j = 0; j < lib->count; ++j) {
            if (kept(&wants[j], (uint32_t)lines) && fwrite(buf, 1, (size_t)n, wants[j].out) != (size_t)n) {
                perror(wants[j].path);
                ok = false;
                break;
            }
        }
        if (!ok) break;
    }
    free(buf);
    uint8_t actual[32];
    cetta_native_sha256_finish(&hash, actual);
    if (ok && (!feof(file) || ferror(file) || lines != lib->history.kernel.line || memcmp(expected, actual, 32))) {
        fputs("input changed or could not be reread\n", stderr);
        return false;
    }
    return ok;
}

static bool run(Library *lib, FILE *file) {
    LeanKernel *k = &lib->history.kernel;
    LeanReceiver receiver = {.to=lib, .anonymous=1, .zero=1,
                             .header=header, .entry=entry, .block=block};
    LeanSource *source = lean_ndjson_open(k, file, &receiver, false);
    if (!source) return lean_fail(k, LEAN_RESOURCE, "input");
    CettaNativeSha256 hash;
    cetta_native_sha256_init(&hash);
    if (lib->count) source->digest = &hash;
    if (lib->table) {
        printf("line\tkind");
        for (int i = 0; i < METRICS; ++i) printf("\t%s", metrics[i]);
        puts("\tname");
    }
    bool ok = !k->status && source->read(source) && !k->status;
    lean_source_close(source);
    if (!ok) return false;
    if (!lib->header) return lean_malformed(k);
    if (lib->table && (fflush(stdout) || ferror(stdout))) { perror("write table"); return false; }
    if (!lib->count) return true;
    for (size_t i = 0; i < lib->count; ++i)
        if (!close_selection(lib, &lib->wants[i])) return false;
    /* Only the per-output bit sets survive the graph walk. Release the
     * large columns before copying any source bytes. */
    free(lib->rows);
    lib->rows = NULL;
    free(lib->edges);
    lib->edges = NULL;
    uint8_t digest[32];
    cetta_native_sha256_finish(&hash, digest);
    return emit(lib, file, digest);
}

static bool select_root(Selection *s, const char *key, const char *path) {
    *s = (Selection){.metric=-1, .path=path};
    if (*key && strspn(key, "0123456789") == strlen(key)) {
        uintmax_t line = strtoumax(key, NULL, 10);
        if (!line || line >= NEED_QUOT) return false;
        s->line = (uint32_t)line;
        return true;
    }
    if (!strncmp(key, "thm:", 4)) { key += 4; s->theorem = true; }
    for (int i = 0; i < METRICS; ++i)
        if (!strcmp(key, metrics[i])) { s->metric = i; return true; }
    return false;
}

int main(int argc, char **argv) {
    bool table = argc > 1 && !strcmp(argv[1], "--table");
    int at = table ? 2 : 1;
    if (argc <= at || (argc-at-1)%2 || !strcmp(argv[at], "--help")) {
        fputs("usage: lean-closure [--table] EXPORT [LINE|METRIC|thm:METRIC NEW-FILE]...\n"
              "Without selections, print the table. Each metric selects its earliest positive maximum.\n"
              "Metrics are", stderr);
        for (int i = 0; i < METRICS; ++i) fprintf(stderr, " %s", metrics[i]);
        fputs("\n\n"
              "LINE is the physical declaration line (header = 1). The tabular report covers\n"
              "one row per declaration block. fresh counts expression entries since the\n"
              "previous declaration. binders and spine measure nesting and left-associated\n"
              "applications, following shared operands. levels counts universe arguments on\n"
              "fresh constants, params the largest parameter list. group counts declarations\n"
              "in the block. The last four metrics count fresh projections and literals.\n"
              "Output files must be new. Their original sparse IDs, order, metadata and\n"
              "proof bodies are unchanged. Replay each file independently with\n"
              "tools/check_lean_export.metta. Extraction alone gives no verdict.\n", stderr);
        return argc == 2 && !strcmp(argv[1], "--help") ? 0 : 2;
    }
    size_t count = (size_t)(argc-at-1)/2;
    Library lib = {.table=table || !count, .count=count};
    lib.wants = calloc(count+1, sizeof(Selection));
    if (!lib.wants) return 1;
    for (size_t i = 0; i < count; ++i) {
        const char *key = argv[at+1+2*i];
        if (!select_root(&lib.wants[i], key, argv[at+2+2*i])) {
            fprintf(stderr, "invalid line or metric: %s\n", key);
            free(lib.wants);
            return 2;
        }
    }
    FILE *file = fopen(argv[at], "rb");
    if (!file) { perror(argv[at]); free(lib.wants); return 1; }
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX};
    bool ok = lean_history_open(&lib.history, &opts) && run(&lib, file);
    if (fclose(file)) { perror(argv[at]); ok = false; }
    for (size_t i = 0; i < count; ++i) {
        Selection *s = &lib.wants[i];
        if (s->out && fclose(s->out)) { perror(s->path); ok = false; }
    }
    if (lib.history.kernel.reason)
        fprintf(stderr, "line %zu: %s\n", lib.history.kernel.line, lib.history.kernel.reason);
    for (size_t i = 0; i < count; ++i) {
        Selection *s = &lib.wants[i];
        if (ok) {
            char *label = display(&lib, s->name);
            fprintf(stderr, "%s: line %u, %s %s, %u records\n",
                    s->path, s->line, lean_decl_kind(s->kind), label ? label : "?", s->kept);
            free(label);
        } else if (s->out && remove(s->path)) perror(s->path);
        free(s->keep);
    }
    free(lib.wants);
    free(lib.rows);
    free(lib.edges);
    free(lib.owners.slots);
    lean_history_close(&lib.history);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    return ok ? 0 : 1;
}
