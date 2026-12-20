#ifndef CETTA_NATIVE_DISK_POSTINGS_H
#define CETTA_NATIVE_DISK_POSTINGS_H

#include "native_disk_store.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Packed lists of increasing numbers, and BM25 search over lists kept in a
 * store. A search matches every word each term begins, and reads their lists
 * together in document order, so no match is left out.
 *
 * PV01 binary layout:
 *   byte 0: flags
 *     0 = sorted uint32 IDs only:      [varint count][varint d0][varint d1]...
 *     1 = sorted (uint32 id, 1-bit t): [varint count][varint ((d0<<1)|t0)]...
 *     2 = sorted (uint32 id, uint32 p):[varint count][varint d0][varint p0]...
 *     3 = strictly increasing distinct (uint32 id, 2-bit mask m in 0..3):
 *         [varint count][varint ((d0<<2)|m0)][varint ((d1<<2)|m1)]...
 *         (distinct IDs enforced on pack and unpack so cetta_delta_count is
 *         exact COUNT(DISTINCT); e.g. Lean decl_refs 1=type, 2=value, 3=both).
 *   where d0 = id[0], di = id[i] - id[i-1] (non-decreasing for flags 0..2;
 *   strictly increasing for flags == 3).
 *
 * For BM25 postings (flags == 2), payload packs 4 field counts + quantized doclen:
 *   bits 0..1: tf0 (0..3)   bits 2..3: tf1 (0..3)
 *   bits 4..5: tf2 (0..3)   bits 6..7: tf3 (0..3)
 *   bits 8..15: dl_q (1..255, representing dl / avg_dl ~= dl_q / 16.0)
 */

bool cetta_delta_count(const unsigned char *bytes, size_t len, uint32_t *count_out);

bool cetta_delta_pack(uint8_t flags, const uint32_t *ids, const uint32_t *payloads,
                      size_t count, unsigned char **out_bytes, size_t *out_len);

bool cetta_delta_unpack(const unsigned char *bytes, size_t len, size_t limit,
                        uint32_t **ids_out, uint32_t **payloads_out,
                        uint32_t *total_count_out, size_t *decoded_out);

typedef struct {
    uint32_t doc_id;
    double score;
} CettaBm25Hit;

CettaDiskStatus cetta_disk_postings_bm25(
    const CettaDiskStoreView *view,
    CettaDiskBytes prefix,
    const CettaDiskBytes *texts,
    size_t text_count,
    const double weights[4],
    uint64_t total_docs,
    size_t limit,
    CettaBm25Hit **hits_out,
    size_t *hits_len_out,
    size_t *total_matched_out);

#endif
