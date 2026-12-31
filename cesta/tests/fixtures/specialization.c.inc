
uint64_t match_specialized(const uint64_t *row, size_t n) {
    if (n != TARGET_ARITY) return 0u;
    if (REQUIRE_GROUND && DIALECT == 1) {
        uint64_t acc = 0u;
        for (size_t i = 0u; i < PAT_IDS_LEN && i < n; ++i) {
            if (row[i] != PAT_IDS[i]) return 0u;
            acc += row[i];
        }
        return acc + (uint64_t)(BIAS + 10);
    }
    return 1u;
}
