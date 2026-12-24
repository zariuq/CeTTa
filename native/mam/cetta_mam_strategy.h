/* cetta_mam_strategy.h - shared CeTTa Memory-Aware Abstract Machine (MAM) strategy.
 *
 * Portable ISO C11 configuration for memory layout, cache-budgeted collection,
 * hash-consing scope, and optional hugepage backing across CeTTa engines
 * (HOL Light, Lean, MM0, Megalodon, Transform).
 */
#ifndef CETTA_MAM_STRATEGY_H
#define CETTA_MAM_STRATEGY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    CETTA_MAM_HC_ALWAYS = 0,      /* Intern every node (O(1) pointer identity). */
    CETTA_MAM_HC_ESCAPE_ONLY = 1, /* Linear nursery; intern only on escape/demand. */
    CETTA_MAM_HC_OFF = 2          /* Uninterned value objects; structural equality. */
} CettaMamHashScope;

typedef enum {
    CETTA_MAM_IDX_AUTO32 = 0, /* 32-bit slab indices up to 2^30 live nodes. */
    CETTA_MAM_IDX_U64 = 1     /* Full 64-bit native pointers. */
} CettaMamIndexWidth;

typedef enum {
    CETTA_MAM_BUCKET_AUTO = 0, /* B12 (8-bit tag) while nodes <= cache_budget; B10 (16-bit tag) in DRAM. */
    CETTA_MAM_BUCKET_B12 = 1,  /* Force 12-way 8-bit tag 64B bucket (L3-hot density). */
    CETTA_MAM_BUCKET_B10 = 2   /* Force 10-way 16-bit tag 64B bucket (DRAM false-probe immunity). */
} CettaMamBucketRegime;

typedef struct {
    size_t cache_budget_bytes;    /* Target hot working set (e.g. L3 V-Cache slice). */
    size_t nursery_bytes;         /* DAG-Gen nursery budget (0 = disabled). */
    size_t gc_min_threshold;      /* Floor on allocation bytes between collections. */
    uint8_t hugepages;            /* 0 = off, 1 = opt-in >= 2 MiB chunks. */
    uint8_t term_hash_scope;      /* CettaMamHashScope for syntax/term nodes. */
    uint8_t thm_hash_scope;       /* CettaMamHashScope for proof/theorem nodes. */
    uint8_t index_width;          /* CettaMamIndexWidth for compact tables/slabs. */
    uint8_t bucket_regime;        /* CettaMamBucketRegime for 64B SWAR hash tables. */
    uint8_t diag;                 /* Nonzero: emit GC working-set diagnostics to stderr. */
} CettaMamStrategy;

static inline size_t cetta_mam_parse_mb_env_allow0(const char *name, size_t fallback_mb) {
    const char *s = getenv(name);
    if (!s || !*s) return fallback_mb;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (end == s || *end != '\0' || v > 16384ULL) return fallback_mb;
    return (size_t)v;
}

static inline size_t cetta_mam_parse_mb_env(const char *name, size_t fallback_mb) {
    const char *s = getenv(name);
    if (!s || !*s) return fallback_mb;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (end == s || v == 0 || v > 16384ULL) return fallback_mb;
    return (size_t)v;
}

static inline uint8_t cetta_mam_parse_bool_env(const char *name, uint8_t fallback) {
    const char *s = getenv(name);
    if (!s || !*s) return fallback;
    if (s[0] == '0' && s[1] == '\0') return 0u;
    if (s[0] == '1' && s[1] == '\0') return 1u;
    return fallback;
}

static inline uint8_t cetta_mam_parse_hc_env(const char *name, uint8_t fallback) {
    const char *s = getenv(name);
    if (!s || !*s) return fallback;
    if ((s[0] == '0' && s[1] == '\0') || strcmp(s, "off") == 0)
        return (uint8_t)CETTA_MAM_HC_OFF;
    if ((s[0] == '1' && s[1] == '\0') || strcmp(s, "always") == 0)
        return (uint8_t)CETTA_MAM_HC_ALWAYS;
    if ((s[0] == '2' && s[1] == '\0') || strcmp(s, "escape") == 0)
        return (uint8_t)CETTA_MAM_HC_ESCAPE_ONLY;
    return fallback;
}

static inline uint8_t cetta_mam_parse_bucket_env(const char *name, uint8_t fallback) {
    const char *s = getenv(name);
    if (!s || !*s) return fallback;
    if (strcmp(s, "auto") == 0) return (uint8_t)CETTA_MAM_BUCKET_AUTO;
    if (strcmp(s, "b12") == 0 || strcmp(s, "8") == 0) return (uint8_t)CETTA_MAM_BUCKET_B12;
    if (strcmp(s, "b10") == 0 || strcmp(s, "16") == 0) return (uint8_t)CETTA_MAM_BUCKET_B10;
    return fallback;
}

static inline CettaMamStrategy cetta_mam_strategy_default(void) {
    CettaMamStrategy st;
    size_t cache_mb = cetta_mam_parse_mb_env("CETTA_MAM_CACHE_MB", 64u);
    st.cache_budget_bytes = cache_mb << 20;
    size_t default_nursery_mb = (cache_mb * 3u) / 4u;
    if (default_nursery_mb < 4u) default_nursery_mb = 4u;
    size_t nursery_mb = cetta_mam_parse_mb_env_allow0("CETTA_MAM_NURSERY_MB", default_nursery_mb);
    st.nursery_bytes = nursery_mb << 20;
    st.gc_min_threshold = (size_t)4u << 20;
    st.hugepages = cetta_mam_parse_bool_env("CETTA_MAM_HUGEPAGES", 0u);
    st.term_hash_scope = cetta_mam_parse_hc_env("CETTA_MAM_TERM_HC", (uint8_t)CETTA_MAM_HC_OFF);
    st.thm_hash_scope = (uint8_t)CETTA_MAM_HC_OFF;
    st.index_width = (uint8_t)CETTA_MAM_IDX_AUTO32;
    st.bucket_regime = cetta_mam_parse_bucket_env("CETTA_MAM_BUCKET", (uint8_t)CETTA_MAM_BUCKET_AUTO);
    st.diag = cetta_mam_parse_bool_env("CETTA_MAM_DIAG", 0u);
    if (!st.diag) st.diag = cetta_mam_parse_bool_env("HOL_GC_DIAG", 0u);
    return st;
}

#endif /* CETTA_MAM_STRATEGY_H */
