/* Bind an inferred region by its source name. Its element width is fixed
 * by the grammar, its extent is dynamic. Empty spans may have no address. */
#ifndef TCALC_WORDS_ENTRY_H
#define TCALC_WORDS_ENTRY_H
#include "tisa_ref.h"
#include <string.h>

typedef struct { uint64_t words[2*TISA_MAX_REGIONS]; } TcWordSpans;

#define TC_WORD_SPAN(spans,kernel,name,ptr,len) do { \
    _Static_assert(kernel##_width_##name==sizeof(*(ptr)),"region width " #name); \
    (spans).words[2*kernel##_region_##name]=(uintptr_t)(ptr); \
    (spans).words[2*kernel##_region_##name+1]=(len)*sizeof(*(ptr)); \
} while (0)

static inline bool tc_word_invoke(const TcIsaProgram *contract, TcIsaNativeFn native,
        const TcWordSpans *spans, TcIsaRuntimeFrame *f, uint64_t used, uint64_t limit,
        const TcIsaProgram *reference) {
    *f=(TcIsaRuntimeFrame){.fuel_budget=limit,.fuel_used=used};
    memcpy(f,spans->words,sizeof spans->words);
    uint64_t regs[TISA_NUM_VREGS]={(uintptr_t)f};
    if (!tisa_entry_valid(contract,f,regs)) return false;
#if TISA_DEV_REFERENCE
    if (reference) tisa_run(reference,f,regs);
    else
#else
    (void)reference;
#endif
    native(f,0,0,0,0,0);
    return f->status==TISA_OUTCOME_FIRED && f->fuel_used>=used && f->fuel_used<=limit;
}
#endif
