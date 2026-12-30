/* Compiled functions own their executable and run state. Constructing a
 * longer scalar expression needs more temporary storage, but must leave
 * the same run state when register and argument counts do not change. */
#include "prepared_pure_native.h"

#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Count requested heap bytes separately from mapped executable pages.
 * Inject failure at each allocation in a compilation. */
typedef union { max_align_t alignment; size_t bytes; } Header;
static size_t live, peak, requests, fail_at;

void *__real_malloc(size_t);
void *__real_realloc(void *, size_t);
void __real_free(void *);

static void *allocate(Header *old, size_t n) {
    if (++requests == fail_at || n > SIZE_MAX - sizeof(Header)) return NULL;
    size_t before = old ? old->bytes : 0;
    Header *h = old ? __real_realloc(old, sizeof *h + n) : __real_malloc(sizeof *h + n);
    if (!h) return NULL;
    h->bytes = n;
    live = live - before + n;
    if (live > peak) peak = live;
    return h + 1;
}

void *__wrap_malloc(size_t n) { return allocate(NULL, n); }
void *__wrap_calloc(size_t count, size_t size) {
    if (count && size > SIZE_MAX / count) return NULL;
    void *p = allocate(NULL, count * size);
    if (p) memset(p, 0, count * size);
    return p;
}
void *__wrap_realloc(void *p, size_t n) {
    return allocate(p ? (Header *)p - 1 : NULL, n);
}
void __wrap_free(void *p) {
    if (!p) return;
    Header *h = (Header *)p - 1;
    assert(live >= h->bytes);
    live -= h->bytes;
    __real_free(h);
}

enum { LONG = 192 };
static PpnImage *compile_chain(unsigned n) {
    PpnCode code[LONG];
    for (unsigned i = 0; i < n; ++i)
        code[i] = (PpnCode){.kind = PPN_BINARY, .op = PPN_ADD, .returns = i + 1 == n,
                            .dst = 0, .a = {.reg = 0},
                            .b = {.literal = true, .literal_type = PPN_TYPE_INT, .value = 1}};
    PpnView view = {.code = code, .code_len = n, .root_end = n, .root_registers = 1,
                    .root_arguments = 1, .root_argument_types = {PPN_TYPE_INT}};
    char why[160] = {0};
    PpnImage *im = ppn_compile(&view, why, sizeof why);
    if (!im && !fail_at) fprintf(stderr, "compilation failed: %s\n", why);
    return im;
}

static void exercise(PpnImage *im, unsigned n) {
    uint64_t xs[] = {7, INT64_MAX, (uint64_t)-42};
    for (size_t i = 0; i < sizeof xs / sizeof *xs; ++i) {
        uint64_t value = 0;
        PpnType type = PPN_TYPE_UNKNOWN;
        PpnHeap *heap = ppn_begin(im);
        assert(heap && !heap->len && !heap->cap);
        PpnRunResult r = ppn_run(im, xs + i, 1, NULL, NULL, &value, &type);
        assert(!heap->len && !heap->cap);
        if (xs[i] == INT64_MAX) assert(r == PPN_RUN_DECLINED);
        else assert(r == PPN_RUN_ANSWER && type == PPN_TYPE_INT && value == xs[i] + n);
    }
}

static size_t retained(unsigned n, size_t *calls) {
    assert(!live);
    peak = requests = 0;
    PpnImage *im = compile_chain(n);
    assert(im);
    *calls = requests;
    size_t kept = live;
    printf("%u addition%s: %zu heap bytes retained, %zu peak, %zu allocation requests\n",
           n, n == 1 ? "" : "s", kept, peak, requests);
    exercise(im, n);
    ppn_free(im);
    assert(!live);
    return kept;
}

static void build_record(void) {
    PpnOperand args[] = {
        {.literal = true, .literal_type = PPN_TYPE_TERM, .value = (int64_t)ppn_word_from_symbol(11)},
        {.reg = 0}
    };
    PpnCode code = {.kind = PPN_BUILD, .returns = true, .argc = 2};
    PpnView view = {.code = &code, .code_len = 1, .root_end = 1, .root_registers = 1,
                    .root_arguments = 1, .root_argument_types = {PPN_TYPE_INT},
                    .args = args, .arg_len = 2};
    char why[160] = {0};
    PpnImage *im = ppn_compile(&view, why, sizeof why);
    assert(im);
    PpnHeap *heap = ppn_begin(im);
    uint64_t input = 42, value;
    PpnType type;
    assert(ppn_run(im, &input, 1, NULL, NULL, &value, &type) == PPN_RUN_ANSWER);
    const uint64_t *fields;
    uint32_t length;
    assert(type == PPN_TYPE_TERM && ppn_heap_read(heap, value, &length, &fields));
    assert(length == 2 && fields[0] == ppn_word_from_symbol(11));
    assert(ppn_word_is_int(fields[1]) && ppn_word_int(fields[1]) == 42);
    ppn_free(im);
    assert(!live);
}

int main(void) {
    build_record();
    size_t calls;
    size_t short_bytes = retained(1, &calls);
    size_t long_bytes = retained(LONG, &calls);
    assert(short_bytes == long_bytes);
    for (size_t i = 1; i <= calls; ++i) {
        requests = 0;
        fail_at = i;
        PpnImage *im = compile_chain(LONG);
        assert(requests >= i);
        fail_at = 0;
        if (im) exercise(im, LONG);
        ppn_free(im);
        assert(!live);
    }
    puts("PASS: scalar images retain only run state and release every failed compilation");
    return 0;
}
