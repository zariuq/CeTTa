/* Compare the space occupied by complete integer spines in a single
 * preallocated buffer. This is a measurement of payload and traversal.
 * No global intern table, garbage collector or query activation is used.
 * All alternatives use the shared pure machine's integer encoding. */
#define _POSIX_C_SOURCE 200809L
#include "prepared_pure_native.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef enum { EXPRESSION, PAIR, BLOCK } Shape;
enum { WIDTH = 256, NIL = 1, CONS = 2 };

static double cpu_ms(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t))
        exit(2);
    return 1000. * t.tv_sec + t.tv_nsec / 1000000.;
}
static size_t words(Shape shape, size_t n) {
    switch (shape) {
    case EXPRESSION: return n * 4;
    case PAIR: return n * 2;
    case BLOCK: return n + 2 * ((n + WIDTH - 1) / WIDTH);
    }
    abort();
}
static uint64_t link_to(size_t i) {
    return (uint64_t)i * sizeof(uint64_t) | PPN_WORD_EXPRESSION;
}

/* Insert from the end. In an expression the three coordinates are the
 * constructor, the head and the tail. A pair has an implicit constructor.
 * Each block has a length, a tail and the elements in traversal order. */
static uint64_t build(Shape shape, uint64_t *data, size_t n) {
    size_t i = 0;
    uint64_t tail = ppn_word_from_symbol(NIL);
    while (n) {
        size_t start = i;
        size_t count = shape == BLOCK ? (n < WIDTH ? n : WIDTH) : 1;
        if (shape == EXPRESSION) {
            data[i++] = 3;
            data[i++] = ppn_word_from_symbol(CONS);
        } else if (shape == BLOCK) {
            data[i++] = count;
            data[i++] = tail;
        }
        n -= count;
        for (size_t j = 0; j < count; ++j)
            if (!ppn_word_from_int((int64_t)(n+j+1), &data[i++]))
                abort();
        if (shape != BLOCK)
            data[i++] = tail;
        tail = link_to(start);
    }
    return tail;
}

/* The checksum alone cannot distinguish a permutation. Check every
 * coordinate, stopping also on a missing or surplus tail. */
static bool verify(Shape shape, const uint64_t *data, size_t size,
                   uint64_t link, size_t n, uint64_t *sum) {
    size_t seen = 0;
    *sum = 0;
    while (link != ppn_word_from_symbol(NIL)) {
        if (!ppn_word_is_expression(link))
            return false;
        size_t i = link / sizeof(uint64_t);
        if (i >= size || size-i < (shape == EXPRESSION ? 4u : 2u))
            return false;
        if (shape == EXPRESSION) {
            if (data[i] != 3 || data[i+1] != ppn_word_from_symbol(CONS))
                return false;
            i += 2;
        }
        size_t count = 1;
        if (shape == BLOCK) {
            count = data[i++];
            link = data[i++];
            if (!count || count > WIDTH || count > size-i)
                return false;
        } else
            link = data[i+1];
        for (size_t j = 0; j < count; ++j) {
            uint64_t v = data[i+j];
            if (seen >= n || !ppn_word_is_int(v) || ppn_word_int(v) != (int64_t)(seen+1))
                return false;
            ++seen;
            *sum += (uint64_t)ppn_word_int(v);
        }
    }
    return seen == n;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: list_layouts expression|pair|block COUNT\n", stderr);
        return 2;
    }
    Shape shape;
    if (!strcmp(argv[1], "expression")) shape = EXPRESSION;
    else if (!strcmp(argv[1], "pair")) shape = PAIR;
    else if (!strcmp(argv[1], "block")) shape = BLOCK;
    else return 2;
    char *end;
    uint64_t count = strtoull(argv[2], &end, 10);
    if (!count || *end || count > PPN_INT_WORD_MAX || count > SIZE_MAX / 32)
        return 2;
    size_t n = (size_t)count, size = words(shape, n);
    uint64_t *data = malloc(size * sizeof(*data));
    if (!data) return 2;
    double start = cpu_ms();
    uint64_t root = build(shape, data, n), sum;
    double made = cpu_ms();
    if (!verify(shape, data, size, root, n, &sum)) return 1;
    double checked = cpu_ms();
    /* The independent check must reject a changed first element. */
    size_t first = root / sizeof(uint64_t) + (shape == PAIR ? 0 : 2);
    data[first] = ppn_word_from_symbol(NIL);
    uint64_t unused;
    if (verify(shape, data, size, root, n, &unused)) return 1;
    printf("%s %zu %zu %.3f %.3f %" PRIu64 "\n", argv[1], n,
           size * sizeof(*data), made-start, checked-made, sum);
    free(data);
    return 0;
}
