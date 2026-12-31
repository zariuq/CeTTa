/* The same declarations from Lean's memory and as text. Both forms have to give the kernel the same records.
 * Nothing is checked here: a term is what it is made of, in one store for both. */
#include "native/lean/frontend/objects.h"
#include "examples/frontend.h"

#include <stdlib.h>
#include <string.h>

typedef struct { LeanDeclForm *decls; LeanRef *refs; uint32_t families, constructors, recursors, size; size_t used; } Copy;
typedef struct { LeanKernel *kernel; LeanSource *source; Copy *blocks; size_t count, room; } Record;

static bool header(void *to, const char *format, const char *release, const LeanVersion *version) {
    (void)format; (void)release;
    ((Record *)to)->kernel->version = version;
    return true;
}
static LeanRef entry(void *to, const LeanEntry *e) { return lean_entry_term(((Record *)to)->kernel, e); }

static bool block(void *to, const LeanBlockForm *form) {
    Record *r = to;
    const size_t used = r->source->used;
    if (!lean_reserve(r->kernel, (void **)&r->blocks, &r->room, r->count + 1, sizeof *r->blocks)) return false;
    Copy *c = &r->blocks[r->count];
    *c = (Copy){malloc(form->size * sizeof *c->decls), malloc((used + 1) * sizeof *c->refs),
        form->families, form->constructors, form->recursors, form->size, used};
    ++r->count;
    if (!c->decls || !c->refs) return lean_fail(r->kernel, LEAN_RESOURCE, "comparison");
    memcpy(c->decls, form->decls, form->size * sizeof *c->decls);
    if (used) memcpy(c->refs, form->refs, used * sizeof *c->refs);
    return true;
}

static bool read_all(Record *r, LeanKernel *k, LeanOpenSource *open, void *input) {
    *r = (Record){.kernel = k};
    LeanReceiver receiver = {.to = r, .anonymous = k->anonymous, .zero = k->zero, .header = header, .entry = entry, .block = block};
    r->source = open(k, input, &receiver);
    bool good = r->source && r->source->read(r->source);
    lean_source_close(r->source);
    return good;
}
static void forget(Record *r) {
    for (size_t i = 0; i < r->count; ++i) { free(r->blocks[i].decls); free(r->blocks[i].refs); }
    free(r->blocks);
}
static LeanSource *open_text(LeanKernel *k, void *input, const LeanReceiver *receiver) {
    return lean_ndjson_open(k, input, receiver, false);
}

static bool same_span(const Copy *a, LeanSpan x, const Copy *b, LeanSpan y, uint32_t width) {
    return x.count == y.count && (!x.count || !memcmp(a->refs + x.at, b->refs + y.at, (size_t)x.count * width * sizeof *a->refs));
}
/* The first part of the declaration in which they differ. */
static const char *difference(const Copy *a, const LeanDeclForm *x, const Copy *b, const LeanDeclForm *y) {
    return x->kind != y->kind ? "kind" : x->safety != y->safety ? "safety" : x->name != y->name ? "name" :
        x->type != y->type ? "type" : x->value != y->value ? "value" : x->family != y->family ? "family" :
        !same_span(a, x->params, b, y->params, 1) ? "universe parameters" :
        !same_span(a, x->members, b, y->members, 1) ? "members" :
        !same_span(a, x->ctors, b, y->ctors, 1) ? "constructors" :
        !same_span(a, x->rules, b, y->rules, 3) ? "equations" :
        x->num_params != y->num_params || x->indices != y->indices || x->fields != y->fields || x->ordinal != y->ordinal ||
        x->nested != y->nested || x->motives != y->motives || x->minors != y->minors ? "numbers" :
        x->height != y->height || x->regular != y->regular ? "height" :
        x->features != y->features || x->declares != y->declares || x->recursive != y->recursive ||
        x->reflexive != y->reflexive || x->singleton != y->singleton ? "marks" : NULL;
}

/* What differs, or nothing. */
const char *cetta_lean_compare(b_lean_obj_arg blocks, const char *text, size_t length) {
    static const CettaLeanCliOpts options = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = UINT64_MAX};
    LeanKernel k;
    Record a = {0}, b = {0};
    const char *what = NULL;
    FILE *input = fmemopen((void *)(uintptr_t)text, length, "rb");
    if (!input) return "memory";
    lean_judge_symbols();
    if (!lean_init(&k, &options)) what = "memory";
    else {
        k.remaining = UINT64_MAX;
        if (!read_all(&a, &k, lean_objects_open, blocks) || !read_all(&b, &k, open_text, input))
            what = k.reason ? k.reason : "one of the forms cannot be read";
        else if (a.count != b.count) what = "the number of blocks";
        for (size_t i = 0; !what && i < a.count; ++i) {
            const Copy *x = &a.blocks[i], *y = &b.blocks[i];
            if (x->families != y->families || x->constructors != y->constructors || x->recursors != y->recursors || x->size != y->size)
                what = "the shape of a block";
            /* The recursors of a block stand in any order. */
            for (uint32_t j = 0; !what && j < x->size; ++j) {
                uint32_t other = j;
                if (x->decls[j].kind == LD_REC) for (other = x->size - x->recursors; other + 1 < x->size && y->decls[other].name != x->decls[j].name;) ++other;
                what = difference(x, &x->decls[j], y, &y->decls[other]);
            }
        }
        forget(&a);
        forget(&b);
        lean_destroy(&k);
    }
    fclose(input);
    return what;
}
