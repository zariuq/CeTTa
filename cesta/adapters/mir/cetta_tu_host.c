/* Host-side read-only TermUniverse ABI symbol table and exact-layout builder
   for CeTTa MIR Tier-1 region qualification and benchmarking. */
#define CETTA_TU_HOST_IMPL
#include "cetta_tu_host.h"

#include <stdlib.h>

static const CettaTermHdr *snap_hdr(const CettaTuSnapshot *snap, CettaAtomId id) {
    if (!snap || snap->abi_version != CETTA_TU_HOST_ABI_VERSION ||
        !snap->entries || !snap->blob_pool || id >= snap->len)
        return NULL;
    uint32_t rec = snap->entries[id].record;
    if (rec == CETTA_TERM_ENTRY_BLOB_NONE) return NULL;
    size_t off = (size_t)rec * CETTA_TERM_ENTRY_ALIGN;
    if (off + sizeof(CettaTermHdr) > snap->blob_bytes) return NULL;
    return (const CettaTermHdr *)(snap->blob_pool + off);
}

uint32_t cetta_tu_host_abi_version(void) {
    return CETTA_TU_HOST_ABI_VERSION;
}

int64_t cetta_tu_host_int(const CettaTuSnapshot *snap, CettaAtomId id) {
    const CettaTermHdr *h = snap_hdr(snap,id);
    if (!h || h->tag != CETTA_ATOM_GROUNDED || h->subtag != CETTA_GV_INT) return 0;
    size_t off = (size_t)snap->entries[id].record * CETTA_TERM_ENTRY_ALIGN + sizeof(CettaTermHdr);
    if (off + sizeof(int64_t) > snap->blob_bytes) return 0;
    int64_t v = 0;
    memcpy(&v,snap->blob_pool + off,sizeof(v));
    return v;
}

double cetta_tu_host_float(const CettaTuSnapshot *snap, CettaAtomId id) {
    const CettaTermHdr *h = snap_hdr(snap,id);
    if (!h || h->tag != CETTA_ATOM_GROUNDED || h->subtag != CETTA_GV_FLOAT) return 0.0;
    size_t off = (size_t)snap->entries[id].record * CETTA_TERM_ENTRY_ALIGN + sizeof(CettaTermHdr);
    if (off + sizeof(double) > snap->blob_bytes) return 0.0;
    double v = 0.0;
    memcpy(&v,snap->blob_pool + off,sizeof(v));
    return v;
}

int64_t cetta_tu_host_internal_tag(const CettaTuSnapshot *snap, CettaAtomId id) {
    const CettaTermHdr *h = snap_hdr(snap,id);
    if (!h || h->tag != CETTA_ATOM_GROUNDED || h->subtag != CETTA_GV_INTERNAL_TAG) return 0;
    return (int64_t)(h->aux32 & CETTA_TERM_HDR_DATA_MASK);
}

/* Matches opt's native_query_id_exact (opt/src/native_query.c:308-324):
   symbols, ints, bools, strings, and var-free recorded expressions whose
   subterms are all exact values. Stored variables, floats, internal tags,
   expressions with HAS_VARS, and unrecorded terms return 0 (decline). */
int32_t cetta_tu_host_exact_value(const CettaTuSnapshot *snap, CettaAtomId id) {
    const CettaTermHdr *h = snap_hdr(snap,id);
    if (!h) return 0;
    if (h->tag == CETTA_ATOM_SYMBOL) return 1;
    if (h->tag == CETTA_ATOM_GROUNDED)
        return (h->subtag == CETTA_GV_INT || h->subtag == CETTA_GV_BOOL ||
                h->subtag == CETTA_GV_STRING) ? 1 : 0;
    if (h->tag != CETTA_ATOM_EXPR || (h->aux32 & CETTA_TERM_HDR_HAS_VARS)) return 0;
    uint32_t arity = h->aux32 & CETTA_TERM_HDR_DATA_MASK;
    size_t child_sz = snap->store_format == CETTA_STORE_COMPACT32_V1 ? sizeof(uint32_t) : sizeof(uint64_t);
    size_t off = (size_t)snap->entries[id].record * CETTA_TERM_ENTRY_ALIGN + sizeof(CettaTermHdr);
    if ((size_t)arity > (snap->blob_bytes - off) / child_sz) return 0;
    const uint8_t *payload = snap->blob_pool + off;
    for (uint32_t i = 0; i < arity; ++i) {
        CettaAtomId child = CETTA_ATOM_ID_NONE;
        if (snap->store_format == CETTA_STORE_COMPACT32_V1) {
            uint32_t c32 = 0;
            memcpy(&c32,payload + (size_t)i * sizeof(uint32_t),sizeof(c32));
            child = (CettaAtomId)c32;
        } else {
            memcpy(&child,payload + (size_t)i * sizeof(uint64_t),sizeof(child));
        }
        if (!cetta_tu_host_exact_value(snap,child)) return 0;
    }
    return 1;
}

static const CeMirSymbol g_tu_symbols[] = {
    { "cetta_tu_host_abi_version", (void *)(uintptr_t)cetta_tu_host_abi_version },
    { "cetta_tu_host_int", (void *)(uintptr_t)cetta_tu_host_int },
    { "cetta_tu_host_float", (void *)(uintptr_t)cetta_tu_host_float },
    { "cetta_tu_host_internal_tag", (void *)(uintptr_t)cetta_tu_host_internal_tag },
    { "cetta_tu_host_exact_value", (void *)(uintptr_t)cetta_tu_host_exact_value },
};

static const char *const g_tu_allow[] = {
    "cetta_tu_host_abi_version",
    "cetta_tu_host_int",
    "cetta_tu_host_float",
    "cetta_tu_host_internal_tag",
    "cetta_tu_host_exact_value",
};

const CeMirSymbol *ce_mir_cetta_tu_symbols(size_t *out_count) {
    if (out_count) *out_count = sizeof(g_tu_symbols) / sizeof(g_tu_symbols[0]);
    return g_tu_symbols;
}

size_t ce_mir_cetta_tu_fill_symbols(CeMirSymbol *out_syms, size_t cap, CettaTuExactValueFn exact_fn) {
    size_t n = sizeof(g_tu_symbols) / sizeof(g_tu_symbols[0]);
    if (!out_syms || cap < n) return 0;
    for (size_t i = 0; i < n; ++i) {
        out_syms[i] = g_tu_symbols[i];
        if (exact_fn && !strcmp(out_syms[i].name,"cetta_tu_host_exact_value"))
            out_syms[i].addr = (void *)(uintptr_t)exact_fn;
    }
    return n;
}

const char *const *ce_mir_cetta_tu_allow_foreign(size_t *out_count) {
    if (out_count) *out_count = sizeof(g_tu_allow) / sizeof(g_tu_allow[0]);
    return g_tu_allow;
}

bool ce_mir_cetta_tu_abi_verify(uint32_t expected_version) {
    return cetta_tu_host_abi_version() == expected_version;
}

/* ---- Exact-layout TermUniverse builder ----------------------------------- */

void cetta_tu_builder_init(CettaTuBuilder *b, uint32_t store_format) {
    *b = (CettaTuBuilder){.store_format = store_format};
}

void cetta_tu_builder_free(CettaTuBuilder *b) {
    if (!b) return;
    free(b->entries);
    free(b->blob);
    *b = (CettaTuBuilder){0};
}

CettaTuSnapshot cetta_tu_builder_snapshot(const CettaTuBuilder *b) {
    return (CettaTuSnapshot){
        .abi_version = CETTA_TU_HOST_ABI_VERSION,
        .store_format = b->store_format,
        .len = (uint64_t)b->len,
        .entries = b->entries,
        .blob_pool = b->blob,
        .blob_u32 = (const uint32_t *)(const void *)b->blob,
        .blob_bytes = b->blob_len,
        .blob_words = b->blob_len / sizeof(uint32_t),
        .host_universe = b
    };
}

static uint32_t alloc_blob(CettaTuBuilder *b, size_t bytes) {
    size_t aligned = (bytes + (CETTA_TERM_ENTRY_ALIGN - 1u)) & ~(size_t)(CETTA_TERM_ENTRY_ALIGN - 1u);
    if (b->blob_len + aligned > b->blob_cap) {
        size_t next = b->blob_cap ? b->blob_cap * 2u : 4096u;
        while (next < b->blob_len + aligned) next *= 2u;
        uint8_t *nb = realloc(b->blob,next);
        if (!nb) abort();
        b->blob = nb;
        b->blob_cap = next;
    }
    size_t off = b->blob_len;
    memset(b->blob + off,0,aligned);
    b->blob_len += aligned;
    return (uint32_t)(off / CETTA_TERM_ENTRY_ALIGN);
}

static CettaAtomId push_entry(CettaTuBuilder *b, uint32_t rec) {
    if (b->len == b->cap) {
        size_t next = b->cap ? b->cap * 2u : 256u;
        CettaTermEntry *ne = realloc(b->entries,next * sizeof(*ne));
        if (!ne) abort();
        b->entries = ne;
        b->cap = next;
    }
    CettaAtomId id = (CettaAtomId)b->len;
    b->entries[b->len++] = (CettaTermEntry){.record = rec,.coordinate = (uint32_t)(id + 1u)};
    return id;
}

static CettaAtomId add_record(CettaTuBuilder *b, CettaTermHdr hdr, const void *payload, size_t payload_bytes) {
    uint32_t rec = alloc_blob(b,sizeof(CettaTermHdr) + payload_bytes);
    size_t off = (size_t)rec * CETTA_TERM_ENTRY_ALIGN;
    memcpy(b->blob + off,&hdr,sizeof(hdr));
    if (payload && payload_bytes) memcpy(b->blob + off + sizeof(hdr),payload,payload_bytes);
    return push_entry(b,rec);
}

CettaAtomId cetta_tu_add_symbol(CettaTuBuilder *b, uint32_t sym_id) {
    CettaTermHdr h = {.tag = CETTA_ATOM_SYMBOL,.sym_or_head = sym_id,.hash32 = sym_id * 2654435761u};
    return add_record(b,h,NULL,0);
}

CettaAtomId cetta_tu_add_var(CettaTuBuilder *b, uint32_t var_id) {
    CettaTermHdr h = {.tag = CETTA_ATOM_VAR,.sym_or_head = var_id,.aux32 = CETTA_TERM_HDR_HAS_VARS,.hash32 = var_id ^ 0x5a5a5a5au};
    return add_record(b,h,NULL,0);
}

CettaAtomId cetta_tu_add_int(CettaTuBuilder *b, int64_t val) {
    CettaTermHdr h = {.tag = CETTA_ATOM_GROUNDED,.subtag = CETTA_GV_INT,.hash32 = (uint32_t)val};
    return add_record(b,h,&val,sizeof(val));
}

CettaAtomId cetta_tu_add_float(CettaTuBuilder *b, double val) {
    uint64_t bits = 0;
    memcpy(&bits,&val,sizeof(bits));
    CettaTermHdr h = {.tag = CETTA_ATOM_GROUNDED,.subtag = CETTA_GV_FLOAT,.hash32 = (uint32_t)(bits ^ (bits >> 32))};
    return add_record(b,h,&val,sizeof(val));
}

CettaAtomId cetta_tu_add_bool(CettaTuBuilder *b, bool val) {
    uint32_t v = val ? 1u : 0u;
    CettaTermHdr h = {.tag = CETTA_ATOM_GROUNDED,.subtag = CETTA_GV_BOOL,.aux32 = v,.hash32 = v};
    return add_record(b,h,NULL,0);
}

CettaAtomId cetta_tu_add_string(CettaTuBuilder *b, const char *s) {
    const char *text = s ? s : "";
    size_t n = strlen(text);
    CettaTermHdr h = {
        .tag = CETTA_ATOM_GROUNDED,
        .subtag = CETTA_GV_STRING,
        .arity_or_len = (uint16_t)(n > 0xffffu ? 0xffffu : n),
        .aux32 = (uint32_t)(n & CETTA_TERM_HDR_DATA_MASK),
        .hash32 = (uint32_t)(n * 131u)
    };
    return add_record(b,h,text,n + 1u);
}

CettaAtomId cetta_tu_add_internal_tag(CettaTuBuilder *b, int64_t tag_val) {
    uint32_t tv = (uint32_t)tag_val & CETTA_TERM_HDR_DATA_MASK;
    CettaTermHdr h = {.tag = CETTA_ATOM_GROUNDED,.subtag = CETTA_GV_INTERNAL_TAG,.aux32 = tv,.hash32 = tv};
    return add_record(b,h,NULL,0);
}

CettaAtomId cetta_tu_add_unrecorded(CettaTuBuilder *b) {
    return push_entry(b,CETTA_TERM_ENTRY_BLOB_NONE);
}

CettaAtomId cetta_tu_add_expr(CettaTuBuilder *b, uint32_t head_sym,
                              const CettaAtomId *children, uint32_t arity, bool has_vars) {
    CettaTermHdr h = {
        .tag = CETTA_ATOM_EXPR,
        .arity_or_len = (uint16_t)(arity > 0xffffu ? 0xffffu : arity),
        .sym_or_head = head_sym,
        .aux32 = (arity & CETTA_TERM_HDR_DATA_MASK) | (has_vars ? CETTA_TERM_HDR_HAS_VARS : 0u),
        .hash32 = head_sym ^ (arity * 31u)
    };
    if (b->store_format == CETTA_STORE_COMPACT32_V1) {
        uint32_t *c32 = arity ? malloc(arity * sizeof(uint32_t)) : NULL;
        for (uint32_t i = 0; i < arity; ++i) c32[i] = (uint32_t)children[i];
        CettaAtomId id = add_record(b,h,c32,(size_t)arity * sizeof(uint32_t));
        free(c32);
        return id;
    }
    return add_record(b,h,children,(size_t)arity * sizeof(CettaAtomId));
}
