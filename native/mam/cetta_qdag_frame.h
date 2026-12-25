/* cetta_qdag_frame.h - Layer 0 of Q-DAG: framed integrity envelope.
 *
 * Language-agnostic, portable ISO C11 framing for proof and term-graph
 * bytecodes (HOLR v2, LEANB v1, MMB-Q, MGB v1, TCB v1).
 *
 * Wire layout:
 *   stream  := header frame* trailer
 *   header  := magic[8] ("QDAG0001")
 *              profile_id[32]
 *              version:u32_le (= 2)
 *              flags:u32_le
 *              policy:u32_le
 *              nsorts:u32_le (<= CETTA_QDAG_MAX_SORTS)
 *              max_stack[nsorts]:u32_le
 *              max_slots[nsorts]:u32_le
 *              header_hash:u64_le  (XXH64 of all preceding header bytes)
 *
 *   frame   := raw_len:u32_le (> 0, <= CETTA_QDAG_MAX_FRAME_BYTES)
 *              wire_len:u32_le (= raw_len when uncompressed)
 *              payload[wire_len]
 *              frame_hash:u64_le   (XXH64 chained with prev_chain + raw_len)
 *
 *   trailer := 0x00000000 (u32_le)
 *              record_count:u64_le
 *              root_hash:u64_le    (XXH64 of prev_chain || record_count)
 *
 * Properties:
 *   - Prefix integrity: any single-bit flip is caught within one frame.
 *   - Chunk-split invariance: feeding arbitrary byte splits produces the
 *     exact same verified payload stream.
 *   - 4-lane parallel XXH64 eliminates FNV-1a's serial per-byte multiply
 *     latency chain in pure portable ISO C11. */
#ifndef CETTA_QDAG_FRAME_H
#define CETTA_QDAG_FRAME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CETTA_QDAG_MAGIC "QDAG0001"
#define CETTA_QDAG_VERSION 2u
#define CETTA_QDAG_MAX_SORTS 16u
#define CETTA_QDAG_DEFAULT_FRAME_BYTES (256u * 1024u)
#define CETTA_QDAG_MAX_FRAME_BYTES (4u * 1024u * 1024u)

/* Header flags */
#define CETTA_QDAG_FLAG_PROBE         0x01u
#define CETTA_QDAG_FLAG_ZSTD_FRAMES   0x02u /* reserved for optional independent zstd frames */
#define CETTA_QDAG_FLAG_BLAKE3        0x04u /* reserved for optional BLAKE3-256 */
#define CETTA_QDAG_FLAG_MRU32         0x08u
#define CETTA_QDAG_FLAG_EXACT_ORDER   0x10u
#define CETTA_QDAG_FLAG_METAGRAPH_FIX 0x20u /* reserved for scoped QMetagraph FIX blocks */
#define CETTA_QDAG_FLAG_SEEK_DIR      0x40u /* reserved for optional frame/module seek directory */
#define CETTA_QDAG_FLAGS_SUPPORTED    (CETTA_QDAG_FLAG_PROBE | CETTA_QDAG_FLAG_MRU32 | CETTA_QDAG_FLAG_EXACT_ORDER)

/* ------------------------------------------------------------------------ */
/* Portable little-endian helpers                                            */
/* ------------------------------------------------------------------------ */

static inline uint32_t cetta_qdag_get_u32le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline uint64_t cetta_qdag_get_u64le(const uint8_t *p) {
    return (uint64_t)cetta_qdag_get_u32le(p) |
           ((uint64_t)cetta_qdag_get_u32le(p + 4) << 32);
}

static inline void cetta_qdag_put_u32le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

static inline void cetta_qdag_put_u64le(uint8_t *p, uint64_t v) {
    cetta_qdag_put_u32le(p, (uint32_t)(v & 0xffffffffu));
    cetta_qdag_put_u32le(p + 4, (uint32_t)(v >> 32));
}

/* ------------------------------------------------------------------------ */
/* Standard 4-lane portable XXH64 (Yann Collet specification)                */
/* ------------------------------------------------------------------------ */

#define CETTA_XXH64_P1 0x9E3779B185EBCA87ULL
#define CETTA_XXH64_P2 0xC2B2AE3D27D4EB4FULL
#define CETTA_XXH64_P3 0x165667B19E3779F9ULL
#define CETTA_XXH64_P4 0x85EBCA77C2B2AE63ULL
#define CETTA_XXH64_P5 0x27D4EB2F165667C5ULL

static inline uint64_t cetta_xxh64_rotl(uint64_t x, unsigned r) {
    return (x << r) | (x >> (64u - r));
}

static inline uint64_t cetta_xxh64_round(uint64_t acc, uint64_t input) {
    acc += input * CETTA_XXH64_P2;
    acc = cetta_xxh64_rotl(acc, 31u);
    acc *= CETTA_XXH64_P1;
    return acc;
}

static inline uint64_t cetta_xxh64_merge(uint64_t acc, uint64_t val) {
    val = cetta_xxh64_round(0, val);
    acc ^= val;
    acc = acc * CETTA_XXH64_P1 + CETTA_XXH64_P4;
    return acc;
}

static inline uint64_t cetta_xxh64(const void *data, size_t len, uint64_t seed) {
    const uint8_t *p = (const uint8_t *)data;
    const uint8_t *end = p + len;
    uint64_t h64;

    if (len >= 32u) {
        const uint8_t *limit = end - 32u;
        uint64_t v1 = seed + CETTA_XXH64_P1 + CETTA_XXH64_P2;
        uint64_t v2 = seed + CETTA_XXH64_P2;
        uint64_t v3 = seed;
        uint64_t v4 = seed - CETTA_XXH64_P1;
        do {
            v1 = cetta_xxh64_round(v1, cetta_qdag_get_u64le(p));
            v2 = cetta_xxh64_round(v2, cetta_qdag_get_u64le(p + 8));
            v3 = cetta_xxh64_round(v3, cetta_qdag_get_u64le(p + 16));
            v4 = cetta_xxh64_round(v4, cetta_qdag_get_u64le(p + 24));
            p += 32;
        } while (p <= limit);
        h64 = cetta_xxh64_rotl(v1, 1u) + cetta_xxh64_rotl(v2, 7u) +
              cetta_xxh64_rotl(v3, 12u) + cetta_xxh64_rotl(v4, 18u);
        h64 = cetta_xxh64_merge(h64, v1);
        h64 = cetta_xxh64_merge(h64, v2);
        h64 = cetta_xxh64_merge(h64, v3);
        h64 = cetta_xxh64_merge(h64, v4);
    } else {
        h64 = seed + CETTA_XXH64_P5;
    }

    h64 += (uint64_t)len;

    while (p + 8u <= end) {
        uint64_t k1 = cetta_xxh64_round(0, cetta_qdag_get_u64le(p));
        h64 ^= k1;
        h64 = cetta_xxh64_rotl(h64, 27u) * CETTA_XXH64_P1 + CETTA_XXH64_P4;
        p += 8;
    }
    if (p + 4u <= end) {
        h64 ^= (uint64_t)cetta_qdag_get_u32le(p) * CETTA_XXH64_P1;
        h64 = cetta_xxh64_rotl(h64, 23u) * CETTA_XXH64_P2 + CETTA_XXH64_P3;
        p += 4;
    }
    while (p < end) {
        h64 ^= (uint64_t)(*p++) * CETTA_XXH64_P5;
        h64 = cetta_xxh64_rotl(h64, 11u) * CETTA_XXH64_P1;
    }

    h64 ^= h64 >> 33;
    h64 *= CETTA_XXH64_P2;
    h64 ^= h64 >> 29;
    h64 *= CETTA_XXH64_P3;
    h64 ^= h64 >> 32;
    return h64;
}

/* Chained frame hash: binds prev_chain, raw_len, and uncompressed payload. */
static inline uint64_t cetta_qdag_frame_hash(uint64_t prev_chain, uint32_t raw_len,
                                             const uint8_t *payload) {
    uint64_t seed = prev_chain ^ ((uint64_t)raw_len * CETTA_XXH64_P1);
    return cetta_xxh64(payload, raw_len, seed);
}

static inline uint64_t cetta_qdag_trailer_hash(uint64_t prev_chain, uint64_t record_count) {
    uint8_t tmp[16];
    cetta_qdag_put_u64le(tmp, prev_chain);
    cetta_qdag_put_u64le(tmp + 8, record_count);
    return cetta_xxh64(tmp, sizeof tmp, CETTA_XXH64_P3);
}

/* ------------------------------------------------------------------------ */
/* Header structure & encoding                                               */
/* ------------------------------------------------------------------------ */

typedef struct {
    uint8_t profile_id[32];
    uint32_t version;
    uint32_t flags;
    uint32_t policy;
    uint32_t nsorts;
    uint32_t max_stack[CETTA_QDAG_MAX_SORTS];
    uint32_t max_slots[CETTA_QDAG_MAX_SORTS];
    uint64_t header_hash;
} CettaQdagHeader;

static inline size_t cetta_qdag_header_bytes(uint32_t nsorts) {
    /* magic(8) + profile(32) + 4*u32(16) + 2*nsorts*u32 + hash(8) */
    return 8u + 32u + 16u + (size_t)nsorts * 8u + 8u;
}

static inline size_t cetta_qdag_write_header(uint8_t *out, size_t cap,
                                             const CettaQdagHeader *h,
                                             uint64_t *out_chain) {
    if (!h || h->nsorts > CETTA_QDAG_MAX_SORTS) return 0;
    size_t need = cetta_qdag_header_bytes(h->nsorts);
    if (cap < need) return 0;
    memcpy(out, CETTA_QDAG_MAGIC, 8u);
    memcpy(out + 8u, h->profile_id, 32u);
    cetta_qdag_put_u32le(out + 40u, h->version);
    cetta_qdag_put_u32le(out + 44u, h->flags);
    cetta_qdag_put_u32le(out + 48u, h->policy);
    cetta_qdag_put_u32le(out + 52u, h->nsorts);
    size_t off = 56u;
    for (uint32_t i = 0; i < h->nsorts; i++) {
        cetta_qdag_put_u32le(out + off, h->max_stack[i]);
        off += 4u;
    }
    for (uint32_t i = 0; i < h->nsorts; i++) {
        cetta_qdag_put_u32le(out + off, h->max_slots[i]);
        off += 4u;
    }
    uint64_t hh = cetta_xxh64(out, off, 0);
    cetta_qdag_put_u64le(out + off, hh);
    if (out_chain) *out_chain = hh;
    return need;
}

typedef enum {
    CETTA_QDAG_FR_OK = 0,
    CETTA_QDAG_FR_NEED_INPUT = 1,
    CETTA_QDAG_FR_DONE = 2,
    CETTA_QDAG_FR_ERR_MAGIC = 3,
    CETTA_QDAG_FR_ERR_VERSION = 4,
    CETTA_QDAG_FR_ERR_HEADER = 5,
    CETTA_QDAG_FR_ERR_HASH = 6,
    CETTA_QDAG_FR_ERR_TRUNCATED = 7,
    CETTA_QDAG_FR_ERR_TRAILING = 8,
    CETTA_QDAG_FR_ERR_LIMIT = 9,
    CETTA_QDAG_FR_ERR_NOMEM = 10,
    CETTA_QDAG_FR_ERR_OPTIONS = 11 /* a right header with flags that are not known here */
} CettaQdagFrameStatus;

/* Streaming frame reader: accepts arbitrary byte chunks and emits verified
 * uncompressed payload bytes into an appendable payload buffer. */
typedef struct {
    uint8_t *in_buf;
    size_t in_pos, in_len, in_cap;
    uint8_t *pay_buf;
    size_t pay_pos, pay_len, pay_cap;
    bool input_final;
    bool header_done;
    bool trailer_done;
    CettaQdagHeader hdr;
    uint64_t chain_hash;
    uint64_t trailer_records;
    uint64_t frames_verified;
    size_t max_buffered;
} CettaQdagFrameReader;

static inline void cetta_qdag_fr_init(CettaQdagFrameReader *fr, size_t max_buffered) {
    memset(fr, 0, sizeof *fr);
    fr->max_buffered = max_buffered ? max_buffered : (size_t)64u * 1024u * 1024u;
}

static inline void cetta_qdag_fr_free(CettaQdagFrameReader *fr) {
    if (!fr) return;
    free(fr->in_buf);
    free(fr->pay_buf);
    memset(fr, 0, sizeof *fr);
}

static inline bool cetta_qdag_fr_reserve_in(CettaQdagFrameReader *fr, size_t add) {
    if (fr->in_pos > 0) {
        size_t rem = fr->in_len - fr->in_pos;
        if (rem) memmove(fr->in_buf, fr->in_buf + fr->in_pos, rem);
        fr->in_len = rem;
        fr->in_pos = 0;
    }
    if (fr->in_len + add > fr->max_buffered) return false;
    if (fr->in_len + add <= fr->in_cap) return true;
    size_t nc = fr->in_cap ? fr->in_cap : 65536u;
    while (nc < fr->in_len + add) nc *= 2u;
    uint8_t *nb = (uint8_t *)realloc(fr->in_buf, nc);
    if (!nb) return false;
    fr->in_buf = nb;
    fr->in_cap = nc;
    return true;
}

static inline bool cetta_qdag_fr_append_pay(CettaQdagFrameReader *fr,
                                            const uint8_t *src, size_t n) {
    if (fr->pay_pos > 0 && fr->pay_pos == fr->pay_len) {
        fr->pay_pos = 0;
        fr->pay_len = 0;
    } else if (fr->pay_pos > 65536u) {
        size_t rem = fr->pay_len - fr->pay_pos;
        if (rem) memmove(fr->pay_buf, fr->pay_buf + fr->pay_pos, rem);
        fr->pay_len = rem;
        fr->pay_pos = 0;
    }
    if (fr->pay_len + n > fr->pay_cap) {
        size_t nc = fr->pay_cap ? fr->pay_cap : (256u * 1024u);
        while (nc < fr->pay_len + n) nc *= 2u;
        uint8_t *nb = (uint8_t *)realloc(fr->pay_buf, nc);
        if (!nb) return false;
        fr->pay_buf = nb;
        fr->pay_cap = nc;
    }
    if (n) memcpy(fr->pay_buf + fr->pay_len, src, n);
    fr->pay_len += n;
    return true;
}

static inline CettaQdagFrameStatus cetta_qdag_fr_feed(CettaQdagFrameReader *fr,
                                                      const void *bytes, size_t n,
                                                      bool final) {
    if (fr->input_final && n) return CETTA_QDAG_FR_ERR_TRAILING;
    if (fr->trailer_done && n) return CETTA_QDAG_FR_ERR_TRAILING;
    if (n) {
        if (!cetta_qdag_fr_reserve_in(fr, n)) return CETTA_QDAG_FR_ERR_NOMEM;
        memcpy(fr->in_buf + fr->in_len, bytes, n);
        fr->in_len += n;
    }
    if (final) fr->input_final = true;
    return CETTA_QDAG_FR_OK;
}

/* Advances frame decoding as far as buffered input permits, verifying every
 * completed frame's hash before exposing its bytes in fr->pay_buf. */
static inline CettaQdagFrameStatus cetta_qdag_fr_pump(CettaQdagFrameReader *fr) {
    if (!fr->header_done) {
        size_t avail = fr->in_len - fr->in_pos;
        if (avail < 56u)
            return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
        const uint8_t *p = fr->in_buf + fr->in_pos;
        if (memcmp(p, CETTA_QDAG_MAGIC, 8u) != 0) return CETTA_QDAG_FR_ERR_MAGIC;
        uint32_t ver = cetta_qdag_get_u32le(p + 40u);
        uint32_t flags = cetta_qdag_get_u32le(p + 44u);
        uint32_t policy = cetta_qdag_get_u32le(p + 48u);
        uint32_t nsorts = cetta_qdag_get_u32le(p + 52u);
        if (nsorts == 0 || nsorts > CETTA_QDAG_MAX_SORTS) return CETTA_QDAG_FR_ERR_HEADER;
        size_t hbytes = cetta_qdag_header_bytes(nsorts);
        if (avail < hbytes)
            return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
        uint64_t got_hash = cetta_qdag_get_u64le(p + hbytes - 8u);
        uint64_t exp_hash = cetta_xxh64(p, hbytes - 8u, 0);
        if (got_hash != exp_hash) return CETTA_QDAG_FR_ERR_HASH;
        /* Only now do the version and the flags say what a writer meant. */
        if (ver != CETTA_QDAG_VERSION) return CETTA_QDAG_FR_ERR_VERSION;
        if (flags & ~CETTA_QDAG_FLAGS_SUPPORTED) return CETTA_QDAG_FR_ERR_OPTIONS;
        memcpy(fr->hdr.profile_id, p + 8u, 32u);
        fr->hdr.version = ver;
        fr->hdr.flags = flags;
        fr->hdr.policy = policy;
        fr->hdr.nsorts = nsorts;
        size_t off = 56u;
        for (uint32_t i = 0; i < nsorts; i++) {
            fr->hdr.max_stack[i] = cetta_qdag_get_u32le(p + off);
            off += 4u;
        }
        for (uint32_t i = 0; i < nsorts; i++) {
            fr->hdr.max_slots[i] = cetta_qdag_get_u32le(p + off);
            off += 4u;
        }
        fr->hdr.header_hash = got_hash;
        fr->chain_hash = got_hash;
        fr->in_pos += hbytes;
        fr->header_done = true;
    }

    while (!fr->trailer_done) {
        size_t avail = fr->in_len - fr->in_pos;
        if (avail < 4u)
            return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
        const uint8_t *p = fr->in_buf + fr->in_pos;
        uint32_t raw_len = cetta_qdag_get_u32le(p);
        if (raw_len == 0u) {
            /* Trailer: 4 + 8 + 8 = 20 bytes */
            if (avail < 20u)
                return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
            uint64_t rec_cnt = cetta_qdag_get_u64le(p + 4u);
            uint64_t got_root = cetta_qdag_get_u64le(p + 12u);
            uint64_t exp_root = cetta_qdag_trailer_hash(fr->chain_hash, rec_cnt);
            if (got_root != exp_root) return CETTA_QDAG_FR_ERR_HASH;
            fr->in_pos += 20u;
            fr->trailer_records = rec_cnt;
            fr->trailer_done = true;
            if (fr->in_pos != fr->in_len) return CETTA_QDAG_FR_ERR_TRAILING;
            return CETTA_QDAG_FR_DONE;
        }
        if (raw_len > CETTA_QDAG_MAX_FRAME_BYTES) return CETTA_QDAG_FR_ERR_LIMIT;
        if (avail < 8u)
            return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
        uint32_t wire_len = cetta_qdag_get_u32le(p + 4u);
        if (wire_len != raw_len) return CETTA_QDAG_FR_ERR_HEADER; /* uncompressed v0 */
        size_t fbytes = 8u + (size_t)wire_len + 8u;
        if (avail < fbytes)
            return fr->input_final ? CETTA_QDAG_FR_ERR_TRUNCATED : CETTA_QDAG_FR_NEED_INPUT;
        const uint8_t *payload = p + 8u;
        uint64_t got_fh = cetta_qdag_get_u64le(payload + wire_len);
        uint64_t exp_fh = cetta_qdag_frame_hash(fr->chain_hash, raw_len, payload);
        if (got_fh != exp_fh) return CETTA_QDAG_FR_ERR_HASH;
        if (!cetta_qdag_fr_append_pay(fr, payload, raw_len)) return CETTA_QDAG_FR_ERR_NOMEM;
        fr->chain_hash = exp_fh;
        fr->frames_verified++;
        fr->in_pos += fbytes;
        /* Stop once payload buffer has at least one frame so caller can drain incrementally. */
        if (fr->pay_len - fr->pay_pos >= CETTA_QDAG_DEFAULT_FRAME_BYTES)
            return CETTA_QDAG_FR_OK;
    }

    if (fr->in_pos != fr->in_len) return CETTA_QDAG_FR_ERR_TRAILING;
    return CETTA_QDAG_FR_DONE;
}

/* How many bytes the next step still needs: the rest of the header, of a
 * frame or of the trailer, or of the length that says how long this is. A
 * reader that asks a pipe for no more never waits for bytes that it can do
 * without. */
static inline size_t cetta_qdag_fr_wanted(const CettaQdagFrameReader *fr) {
    if (fr->trailer_done) return 0;
    const uint8_t *p = fr->in_buf + fr->in_pos;
    size_t have = fr->in_len - fr->in_pos, need;
    if (!fr->header_done) {
        need = 56u;
        if (have >= need) need = cetta_qdag_header_bytes(cetta_qdag_get_u32le(p + 52u));
    } else {
        need = 4u;
        if (have >= need) {
            uint32_t raw_len = cetta_qdag_get_u32le(p);
            need = raw_len ? 16u + (size_t)raw_len : 20u;
        }
    }
    return need > have ? need - have : 0;
}

/* ------------------------------------------------------------------------ */
/* Frame writer                                                              */
/* ------------------------------------------------------------------------ */

/* Cuts a payload into frames of one size. A failure to write is kept and
 * said at the end. */
typedef struct {
    FILE *out;
    uint8_t *frame;
    uint32_t size, room;
    uint64_t chain;
    bool ok;
} CettaQdagFrameWriter;

static inline void cetta_qdag_fw_bytes(CettaQdagFrameWriter *fw, const void *bytes, size_t n) {
    if (fw->ok && n && fwrite(bytes, 1, n, fw->out) != n) fw->ok = false;
}

static inline bool cetta_qdag_fw_open(CettaQdagFrameWriter *fw, FILE *out,
                                      const CettaQdagHeader *h, uint32_t frame_bytes) {
    uint8_t header[64u + 8u * CETTA_QDAG_MAX_SORTS];
    memset(fw, 0, sizeof *fw);
    fw->out = out;
    fw->room = frame_bytes;
    fw->frame = (uint8_t *)malloc(frame_bytes ? frame_bytes : 1u);
    fw->ok = fw->frame && frame_bytes && frame_bytes <= CETTA_QDAG_MAX_FRAME_BYTES;
    size_t n = cetta_qdag_write_header(header, sizeof header, h, &fw->chain);
    if (!n) fw->ok = false;
    cetta_qdag_fw_bytes(fw, header, n);
    return fw->ok;
}

static inline void cetta_qdag_fw_frame(CettaQdagFrameWriter *fw) {
    uint8_t number[8];
    cetta_qdag_put_u32le(number, fw->size);
    cetta_qdag_put_u32le(number + 4, fw->size);
    cetta_qdag_fw_bytes(fw, number, 8u);
    cetta_qdag_fw_bytes(fw, fw->frame, fw->size);
    fw->chain = cetta_qdag_frame_hash(fw->chain, fw->size, fw->frame);
    cetta_qdag_put_u64le(number, fw->chain);
    cetta_qdag_fw_bytes(fw, number, 8u);
    fw->size = 0;
}

static inline void cetta_qdag_fw_put(CettaQdagFrameWriter *fw, const void *bytes, size_t n) {
    const uint8_t *p = (const uint8_t *)bytes;
    while (fw->ok && n) {
        size_t part = n < fw->room - fw->size ? n : fw->room - fw->size;
        memcpy(fw->frame + fw->size, p, part);
        fw->size += (uint32_t)part;
        p += part;
        n -= part;
        if (fw->size == fw->room) cetta_qdag_fw_frame(fw);
    }
}

/* The last frame and the trailer. The file itself stays open. */
static inline bool cetta_qdag_fw_close(CettaQdagFrameWriter *fw, uint64_t records) {
    uint8_t trailer[20];
    if (fw->ok && fw->size) cetta_qdag_fw_frame(fw);
    cetta_qdag_put_u32le(trailer, 0u);
    cetta_qdag_put_u64le(trailer + 4, records);
    cetta_qdag_put_u64le(trailer + 12, cetta_qdag_trailer_hash(fw->chain, records));
    cetta_qdag_fw_bytes(fw, trailer, sizeof trailer);
    free(fw->frame);
    fw->frame = NULL;
    return fw->ok;
}

#endif /* CETTA_QDAG_FRAME_H */
