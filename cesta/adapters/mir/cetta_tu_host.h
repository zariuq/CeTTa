/* Slim, versioned, zero-atomic, zero-builtin C11 read-only TermUniverse host ABI
   for Cesta-admitted MIR Tier-1 JIT regions. Layout matches CeTTa's CettaTermHdr
   and TermEntry (opt/src/term_universe.h:490-507) byte-for-byte. */
#ifndef CETTA_TU_HOST_H
#define CETTA_TU_HOST_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define CETTA_TU_HOST_ABI_VERSION 1u

#define CETTA_ATOM_ID_NONE UINT64_MAX
#define CETTA_TERM_ENTRY_BLOB_NONE UINT32_MAX
#define CETTA_TERM_ENTRY_ALIGN 8u
#define CETTA_TERM_HDR_HAS_VARS 0x80000000u
#define CETTA_TERM_HDR_DATA_MASK 0x7fffffffu
#define CETTA_SYMBOL_ID_NONE UINT32_MAX

#define CETTA_ATOM_SYMBOL 0u
#define CETTA_ATOM_VAR 1u
#define CETTA_ATOM_GROUNDED 2u
#define CETTA_ATOM_EXPR 3u

#define CETTA_GV_INT 0u
#define CETTA_GV_FLOAT 1u
#define CETTA_GV_BOOL 2u
#define CETTA_GV_STRING 3u
#define CETTA_GV_INTERNAL_TAG 12u

#define CETTA_STORE_COMPACT32_V1 1u
#define CETTA_STORE_WIDE64_V1 2u

#define CETTA_EQ_HE 0
#define CETTA_EQ_PETTA 1
#define CETTA_EQ_TCALC 2

#define CETTA_NQ_NODE_CONSTANT 0u
#define CETTA_NQ_NODE_VARIABLE 1u
#define CETTA_NQ_NODE_EXPRESSION 2u
#define CETTA_NQ_NODE_VAR_REPEAT 3u

typedef uint64_t CettaAtomId;

/* Register-compact I/O bundle for native_query_nested_match regions (3-arg ABI). */
typedef struct CettaNestedMatchCall {
    const uint64_t *in_values;
    uint64_t *out_values;
    uint8_t *out_fresh;
    uint32_t slot_cap;
    uint32_t in_bound_mask;
    uint32_t out_bound_mask;
    uint32_t out_fresh_len;
} CettaNestedMatchCall;

typedef struct CettaTermHdr {
    uint8_t tag;
    uint8_t subtag;
    uint16_t arity_or_len;
    uint32_t sym_or_head;
    uint32_t aux32;
    uint32_t hash32;
} CettaTermHdr;

typedef struct CettaTermEntry {
    uint32_t record;
    uint32_t coordinate;
} CettaTermEntry;

_Static_assert(sizeof(CettaTermHdr) == 16u, "CettaTermHdr ABI size mismatch");
_Static_assert(sizeof(CettaTermEntry) == 8u, "CettaTermEntry ABI size mismatch");

/* Immutable TU_SECTION-pinned snapshot of a TermUniverse.
   Valid strictly while the caller holds the read-only snapshot section. */
typedef struct CettaTuSnapshot {
    uint32_t abi_version;
    uint32_t store_format;
    uint64_t len;
    const CettaTermEntry *entries;
    const uint8_t *blob_pool;
    const uint32_t *blob_u32;
    size_t blob_bytes;
    size_t blob_words;
    const void *host_universe;
} CettaTuSnapshot;

/* Explicit read-only host symbols registered into MIR (never dlsym). */
extern uint32_t cetta_tu_host_abi_version(void);
extern int64_t cetta_tu_host_int(const CettaTuSnapshot *snap, CettaAtomId id);
extern double cetta_tu_host_float(const CettaTuSnapshot *snap, CettaAtomId id);
extern int64_t cetta_tu_host_internal_tag(const CettaTuSnapshot *snap, CettaAtomId id);
extern int32_t cetta_tu_host_exact_value(const CettaTuSnapshot *snap, CettaAtomId id);

#ifdef CETTA_TU_HOST_IMPL
#include <string.h>
#include "cesta_mir.h"

_Static_assert(offsetof(CettaTermHdr, aux32) == 8u, "CettaTermHdr aux32 offset mismatch");

/* Versioned explicit read-only host symbol table for CeMirOptions.
   Host callers (e.g. CeTTa opt) may supply their own native_query_id_exact
   callback wrapper via ce_mir_cetta_tu_fill_symbols so no second copy of the
   exactness predicate exists at runtime. */
typedef int32_t (*CettaTuExactValueFn)(const CettaTuSnapshot *snap, CettaAtomId id);
const CeMirSymbol *ce_mir_cetta_tu_symbols(size_t *out_count);
size_t ce_mir_cetta_tu_fill_symbols(CeMirSymbol *out_syms, size_t cap, CettaTuExactValueFn exact_fn);
const char *const *ce_mir_cetta_tu_allow_foreign(size_t *out_count);
bool ce_mir_cetta_tu_abi_verify(uint32_t expected_version);

/* Lightweight TermUniverse test/benchmark builder matching CeTTa's blob encoding. */
typedef struct CettaTuBuilder {
    uint32_t store_format;
    CettaTermEntry *entries;
    size_t len, cap;
    uint8_t *blob;
    size_t blob_len, blob_cap;
} CettaTuBuilder;

void cetta_tu_builder_init(CettaTuBuilder *b, uint32_t store_format);
void cetta_tu_builder_free(CettaTuBuilder *b);
CettaTuSnapshot cetta_tu_builder_snapshot(const CettaTuBuilder *b);
CettaAtomId cetta_tu_add_symbol(CettaTuBuilder *b, uint32_t sym_id);
CettaAtomId cetta_tu_add_var(CettaTuBuilder *b, uint32_t var_id);
CettaAtomId cetta_tu_add_int(CettaTuBuilder *b, int64_t val);
CettaAtomId cetta_tu_add_float(CettaTuBuilder *b, double val);
CettaAtomId cetta_tu_add_bool(CettaTuBuilder *b, bool val);
CettaAtomId cetta_tu_add_string(CettaTuBuilder *b, const char *s);
CettaAtomId cetta_tu_add_internal_tag(CettaTuBuilder *b, int64_t tag_val);
CettaAtomId cetta_tu_add_unrecorded(CettaTuBuilder *b);
CettaAtomId cetta_tu_add_expr(CettaTuBuilder *b, uint32_t head_sym,
                              const CettaAtomId *children, uint32_t arity, bool has_vars);
#endif

#endif
