/* Run MeTTa-authored leaves from checked Cesta code. The C boundary
 * supplies the work allowance and validates the input profile. */
#include "lengths.h"
#include "tisa_load.h"
#include "tisa_x86.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    TcIsaProgram entry;
    TcIsaX86 image;
} Leaf;

static Leaf wide, narrow;

void lengths_failure(void) { abort(); }

static void prepare(Leaf *leaf, const char *path, TcIsaValType type) {
    TisaProgram source;
    TcIsaTextStyle style;
    TisaTextError error;
    if (!tisa_load_file(path, &source, &style, &error)) {
        tisa_print_text_error(stderr, path, &error);
        exit(1);
    }
    const TcIsaProgram *p = &source.prog;
    assert(!p->nregions && p->init_reg_mask == 6);
    assert(p->init_reg_types[1] == type && p->init_reg_types[2] == type);
    char why[160] = {0};
    assert(tisa_x86_compile(p, &leaf->image, why, sizeof why));
    leaf->entry = *p;
    leaf->entry.root = NULL;
    tisa_program_free(&source);
}

static uint64_t count(const Leaf *leaf, uint64_t left, uint64_t right) {
    TcIsaRuntimeFrame f = {.fuel_budget = 2};
    uint64_t regs[TISA_NUM_VREGS] = {(uintptr_t)&f, left, right};
    assert(tisa_x86_run(&leaf->entry, &leaf->image, &f, regs) == TISA_OUTCOME_FIRED);
    assert(f.fuel_used == 2);
    return f.ret_val;
}

size_t tisa_count(size_t left, size_t right) {
    return count(&wide, left, right);
}

uint32_t tisa_count32(uint32_t left, uint32_t right) {
    uint64_t result = count(&narrow, left, right);
    assert(result <= UINT32_MAX);
    return (uint32_t)result;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    prepare(&wide, argv[1], TISA_TYPE_U64);
    prepare(&narrow, argv[2], TISA_TYPE_U32Z);
    static const uint64_t edge[] = {0, 1, 2, INT32_MAX, UINT32_MAX, UINT64_C(1) << 32,
                                    INT64_MAX, UINT64_C(1) << 63, UINT64_MAX};
    size_t n = sizeof edge / sizeof *edge;
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) {
            assert(lengths_check(edge[i], edge[j]));
            assert(lengths_check32((uint32_t)edge[i], (uint32_t)edge[j]));
        }
    tisa_x86_free(&narrow.image);
    tisa_x86_free(&wide.image);
    printf("PASS: checked Cesta calls MeTTa through t-ISA on %zu unsigned length pairs\n", 2*n*n);
    return 0;
}
