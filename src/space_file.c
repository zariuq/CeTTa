#define _POSIX_C_SOURCE 200809L
#include "space_file.h"
#include "native/mam/cetta_mam_order.h"

#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

enum {
    SPACE_FILE_VERSION = 1u,
    SPACE_FILE_HEADER_BYTES = 120u,
    SPACE_FILE_FLAGS_NONE = 0u
};

static const char space_file_magic[8] = {'C', 'E', 'T', 'T', 'A', 'S', 'F', '1'};

typedef struct {
    uint64_t symbol_count;
    uint64_t fact_count;
    uint64_t order_count;
    uint64_t key_width;       /* 4 or 8 bytes per key column code */
    uint64_t dict_index_off;
    uint64_t dict_bytes_off;
    uint64_t rec_index_off;
    uint64_t rec_bytes_off;
    uint64_t order_index_off;
    uint64_t order_cols_off;
    uint64_t order_data_off;
    uint64_t file_size;
} SpaceFileHeader;

typedef struct {
    uint64_t keys_off;
    uint64_t facts_off;
    uint32_t width;
    uint32_t columns[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
} SpaceFileOrderInfo;

struct CettaSpaceFile {
    const uint8_t *base;
    size_t size;
    SpaceFileHeader header;
    uint64_t dict_bytes_len;
    uint64_t rec_bytes_len;
    SpaceFileOrderInfo *orders;
    uint64_t file_id;
    bool validated;
    bool mixed_arity;
    uint32_t arity;
};

/* Monotonic identity assigned once on open; never mutated during reads. */
static _Atomic uint64_t space_file_next_id = 1u;

static uint32_t load_u32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t load_u64(const uint8_t *p) {
    uint64_t v = 0u;
    for (int i = 0; i < 8; i++)
        v |= (uint64_t)p[i] << (i * 8);
    return v;
}

static void store_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

static void store_u64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++)
        p[i] = (uint8_t)((v >> (i * 8)) & 0xffu);
}

static uint64_t load_key_code(const uint8_t *p, uint64_t key_width) {
    return key_width == 4u ? (uint64_t)load_u32(p) : load_u64(p);
}

static int symbol_compare(const char *a, uint32_t alen,
                          const char *b, uint32_t blen) {
    uint32_t n = alen < blen ? alen : blen;
    int order = n ? memcmp(a, b, n) : 0;
    if (order != 0)
        return order;
    return (alen > blen) - (alen < blen);
}

static bool mul_u64_ok(uint64_t a, uint64_t b, uint64_t *out) {
    if (a != 0u && b > UINT64_MAX / a)
        return false;
    *out = a * b;
    return true;
}

static bool add_u64_ok(uint64_t a, uint64_t b, uint64_t *out) {
    if (b > UINT64_MAX - a)
        return false;
    *out = a + b;
    return true;
}

static bool align8_u64_ok(uint64_t v, uint64_t *out) {
    uint64_t rem = v & 7u;
    if (rem == 0u) {
        *out = v;
        return true;
    }
    return add_u64_ok(v, 8u - rem, out);
}

static bool span_ok(uint64_t offset, uint64_t length, uint64_t limit) {
    return offset <= limit && length <= limit - offset;
}

/* ── Growable byte buffer for writing ──────────────────────────────────── */

typedef struct {
    uint8_t *data;
    size_t length;
    size_t capacity;
    bool failed;
} ByteBuffer;

static void buffer_reserve(ByteBuffer *buf, size_t extra) {
    if (buf->failed)
        return;
    if (extra > SIZE_MAX - buf->length) {
        buf->failed = true;
        return;
    }
    size_t needed = buf->length + extra;
    if (needed <= buf->capacity)
        return;
    size_t cap = buf->capacity ? buf->capacity : 256u;
    while (cap < needed) {
        if (cap > SIZE_MAX / 2u) {
            cap = needed;
            break;
        }
        cap *= 2u;
    }
    uint8_t *next = realloc(buf->data, cap);
    if (!next) {
        buf->failed = true;
        return;
    }
    buf->data = next;
    buf->capacity = cap;
}

static void buffer_put(ByteBuffer *buf, const void *bytes, size_t n) {
    if (!n || buf->failed)
        return;
    buffer_reserve(buf, n);
    if (!buf->failed) {
        memcpy(buf->data + buf->length, bytes, n);
        buf->length += n;
    }
}

static void buffer_put_u32(ByteBuffer *buf, uint32_t v) {
    uint8_t raw[4];
    store_u32(raw, v);
    buffer_put(buf, raw, sizeof(raw));
}

static void buffer_put_u64(ByteBuffer *buf, uint64_t v) {
    uint8_t raw[8];
    store_u64(raw, v);
    buffer_put(buf, raw, sizeof(raw));
}

static void buffer_put_varint(ByteBuffer *buf, uint64_t v) {
    uint8_t raw[10];
    size_t n = 0u;
    do {
        uint8_t byte = (uint8_t)(v & 0x7fu);
        v >>= 7;
        if (v)
            byte |= 0x80u;
        raw[n++] = byte;
    } while (v);
    buffer_put(buf, raw, n);
}

static void buffer_pad8(ByteBuffer *buf) {
    static const uint8_t zeros[8] = {0};
    size_t rem = buf->length & 7u;
    if (rem != 0u)
        buffer_put(buf, zeros, 8u - rem);
}

static bool read_varint(const uint8_t *base, uint64_t *cursor, uint64_t end,
                        uint64_t *out) {
    uint64_t v = 0u;
    unsigned shift = 0u;
    while (*cursor < end) {
        uint8_t byte = base[(*cursor)++];
        if (shift == 63u && byte > 1u)
            return false;
        v |= (uint64_t)(byte & 0x7fu) << shift;
        if ((byte & 0x80u) == 0u) {
            *out = v;
            return true;
        }
        shift += 7u;
        if (shift >= 64u)
            return false;
    }
    return false;
}

/* ── Writing ───────────────────────────────────────────────────────────── */

typedef struct {
    CettaSpaceFileField field;
    size_t slot;
} RawSymbol;

static int compare_raw_symbol(const void *left, const void *right) {
    const RawSymbol *a = left;
    const RawSymbol *b = right;
    int order = symbol_compare(a->field.bytes, a->field.length,
                               b->field.bytes, b->field.length);
    if (order != 0)
        return order;
    return (a->slot > b->slot) - (a->slot < b->slot);
}

static bool write_all(int fd, const uint8_t *data, size_t length) {
    size_t done = 0u;
    while (done < length) {
        ssize_t n = write(fd, data + done, length - done);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            return false;
        done += (size_t)n;
    }
    return true;
}

/* Publish atomically via a sibling temporary file + rename so any existing
 * mapped view of `path` keeps its original inode untouched and immutable. */
static bool publish_file_bytes(const char *path, const uint8_t *data,
                               size_t length) {
    size_t path_len = strlen(path);
    static const char suffix[] = ".tmp-XXXXXX";
    if (path_len > SIZE_MAX - sizeof(suffix))
        return false;
    char *tmp = malloc(path_len + sizeof(suffix));
    if (!tmp)
        return false;
    memcpy(tmp, path, path_len);
    memcpy(tmp + path_len, suffix, sizeof(suffix));
    int fd = mkstemp(tmp);
    if (fd < 0) {
        free(tmp);
        return false;
    }
    bool ok = write_all(fd, data, length);
    if (ok)
        (void)fchmod(fd, 0644);
    if (close(fd) != 0)
        ok = false;
    if (ok && rename(tmp, path) != 0)
        ok = false;
    if (!ok)
        unlink(tmp);
    free(tmp);
    return ok;
}

static bool validate_order_specs(const CettaSpaceFileOrder *orders,
                                 size_t order_count) {
    for (size_t k = 0u; k < order_count; k++) {
        uint32_t w = orders[k].width;
        if (w == 0u || w > CETTA_SPACE_FILE_MAX_ORDER_WIDTH || !orders[k].columns)
            return false;
        for (uint32_t i = 0u; i < w; i++) {
            for (uint32_t j = i + 1u; j < w; j++) {
                if (orders[k].columns[i] == orders[k].columns[j])
                    return false;
            }
        }
    }
    return true;
}

static int compare_order_fact(uint64_t a, uint64_t b,
                              const uint64_t *keys, uint32_t width) {
    const uint64_t *ka = keys + a * (size_t)width;
    const uint64_t *kb = keys + b * (size_t)width;
    for (uint32_t j = 0u; j < width; j++) {
        if (ka[j] != kb[j])
            return (ka[j] > kb[j]) - (ka[j] < kb[j]);
    }
    return (a > b) - (a < b);
}

/* Thread-safe, deterministic O(N log N) bottom-up merge sort for fact IDs
 * ordered by (keys[id * width ..], id). */
static bool sort_order_facts(uint64_t *facts, size_t count,
                             const uint64_t *keys, uint32_t width) {
    if (count <= 1u)
        return true;
    uint64_t *scratch = malloc(count * sizeof(*scratch));
    if (!scratch)
        return false;
    uint64_t *src = facts;
    uint64_t *dst = scratch;
    for (size_t run = 1u; run < count; run <<= 1) {
        for (size_t left = 0u; left < count; left += 2u * run) {
            size_t mid = left + run < count ? left + run : count;
            size_t right = left + 2u * run < count ? left + 2u * run : count;
            size_t i = left, j = mid, out = left;
            while (i < mid && j < right) {
                if (compare_order_fact(src[i], src[j], keys, width) <= 0)
                    dst[out++] = src[i++];
                else
                    dst[out++] = src[j++];
            }
            while (i < mid)
                dst[out++] = src[i++];
            while (j < right)
                dst[out++] = src[j++];
        }
        uint64_t *tmp = src;
        src = dst;
        dst = tmp;
    }
    if (src != facts)
        memcpy(facts, src, count * sizeof(*facts));
    free(scratch);
    return true;
}

bool cetta_space_file_write_ordered(const char *path,
                                    const CettaSpaceFileFact *facts,
                                    size_t count,
                                    const CettaSpaceFileOrder *orders,
                                    size_t order_count) {
    static const uint32_t default_col0[1] = {0u};
    static const CettaSpaceFileOrder default_order = {default_col0, 1u};

    if (!path || (count > 0u && !facts))
        return false;
    if (order_count == 0u) {
        orders = &default_order;
        order_count = 1u;
    } else if (!orders || !validate_order_specs(orders, order_count)) {
        return false;
    }

    size_t total_fields = 0u;
    for (size_t i = 0u; i < count; i++) {
        if (facts[i].arity > 0u && !facts[i].fields)
            return false;
        if (facts[i].arity > SIZE_MAX - total_fields)
            return false;
        total_fields += facts[i].arity;
    }

    RawSymbol *raw = total_fields ? malloc(total_fields * sizeof(*raw)) : NULL;
    uint64_t *codes = total_fields ? malloc(total_fields * sizeof(*codes)) : NULL;
    size_t *fact_starts = count ? malloc(count * sizeof(*fact_starts)) : NULL;
    CettaSpaceFileField *dict = NULL;
    uint64_t *rec_offsets = malloc((count + 1u) * sizeof(*rec_offsets));
    ByteBuffer rec_bytes = {0};
    ByteBuffer out = {0};
    uint64_t *order_keys_tmp = NULL;
    uint64_t *order_facts_tmp = NULL;
    bool ok = false;

    if ((total_fields && (!raw || !codes)) || (count && !fact_starts) || !rec_offsets)
        goto cleanup;

    size_t slot = 0u;
    for (size_t i = 0u; i < count; i++) {
        fact_starts[i] = slot;
        for (uint32_t j = 0u; j < facts[i].arity; j++) {
            if (facts[i].fields[j].length > 0u && !facts[i].fields[j].bytes)
                goto cleanup;
            raw[slot].field = facts[i].fields[j];
            raw[slot].slot = slot;
            slot++;
        }
    }
    if (total_fields > 1u)
        qsort(raw, total_fields, sizeof(*raw), compare_raw_symbol);

    /* Deduplicate symbols into a strictly sorted dictionary. */
    size_t dict_count = 0u;
    if (total_fields > 0u) {
        dict = malloc(total_fields * sizeof(*dict));
        if (!dict)
            goto cleanup;
        for (size_t i = 0u; i < total_fields; i++) {
            if (dict_count == 0u ||
                symbol_compare(raw[i].field.bytes, raw[i].field.length,
                               dict[dict_count - 1u].bytes,
                               dict[dict_count - 1u].length) != 0) {
                dict[dict_count++] = raw[i].field;
            }
            codes[raw[i].slot] = (uint64_t)(dict_count - 1u);
        }
    }

    /* Encode records as LEB128 varints (arity, field_0, ..., field_{a-1}). */
    for (size_t i = 0u; i < count; i++) {
        rec_offsets[i] = (uint64_t)rec_bytes.length;
        buffer_put_varint(&rec_bytes, facts[i].arity);
        size_t base_slot = fact_starts[i];
        for (uint32_t j = 0u; j < facts[i].arity; j++)
            buffer_put_varint(&rec_bytes, codes[base_slot + j]);
    }
    rec_offsets[count] = (uint64_t)rec_bytes.length;
    if (rec_bytes.failed)
        goto cleanup;

    uint64_t key_width = (uint64_t)dict_count < UINT32_MAX ? 4u : 8u;

    /* Reserve space for the fixed header; fill offsets as sections append. */
    uint8_t zero_header[SPACE_FILE_HEADER_BYTES] = {0};
    buffer_put(&out, zero_header, sizeof(zero_header));

    /* Dictionary index and bytes. */
    uint64_t dict_index_off = (uint64_t)out.length;
    uint64_t running = 0u;
    for (size_t i = 0u; i < dict_count; i++) {
        buffer_put_u64(&out, running);
        running += dict[i].length;
    }
    buffer_put_u64(&out, running);
    uint64_t dict_bytes_off = (uint64_t)out.length;
    for (size_t i = 0u; i < dict_count; i++)
        buffer_put(&out, dict[i].bytes, dict[i].length);
    buffer_pad8(&out);

    /* Record index and bytes. */
    uint64_t rec_index_off = (uint64_t)out.length;
    for (size_t i = 0u; i <= count; i++)
        buffer_put_u64(&out, rec_offsets[i]);
    uint64_t rec_bytes_off = (uint64_t)out.length;
    buffer_put(&out, rec_bytes.data, rec_bytes.length);
    buffer_pad8(&out);

    /* Order descriptors: offsets table + u32 columns table. */
    uint64_t order_index_off = (uint64_t)out.length;
    uint64_t col_cursor = 0u;
    for (size_t k = 0u; k < order_count; k++) {
        buffer_put_u64(&out, col_cursor);
        col_cursor += orders[k].width;
    }
    buffer_put_u64(&out, col_cursor);
    uint64_t order_cols_off = (uint64_t)out.length;
    for (size_t k = 0u; k < order_count; k++) {
        for (uint32_t j = 0u; j < orders[k].width; j++)
            buffer_put_u32(&out, orders[k].columns[j]);
    }
    buffer_pad8(&out);

    /* Order index arrays: for each order k, aligned keys_k then facts_k. */
    uint64_t order_data_off = (uint64_t)out.length;
    uint32_t max_width = 0u;
    for (size_t k = 0u; k < order_count; k++) {
        if (orders[k].width > max_width)
            max_width = orders[k].width;
    }
    if (count > 0u) {
        if (max_width > SIZE_MAX / count ||
            count * (size_t)max_width > SIZE_MAX / sizeof(*order_keys_tmp))
            goto cleanup;
        order_keys_tmp = malloc(count * (size_t)max_width * sizeof(*order_keys_tmp));
        order_facts_tmp = malloc(count * sizeof(*order_facts_tmp));
        if (!order_keys_tmp || !order_facts_tmp)
            goto cleanup;
    }

    for (size_t k = 0u; k < order_count; k++) {
        uint32_t w = orders[k].width;
        const uint32_t *cols = orders[k].columns;
        for (size_t i = 0u; i < count; i++) {
            order_facts_tmp[i] = (uint64_t)i;
            uint32_t arity = facts[i].arity;
            size_t base_slot = fact_starts[i];
            uint64_t *dst = order_keys_tmp + i * (size_t)w;
            for (uint32_t j = 0u; j < w; j++) {
                uint32_t col = cols[j];
                dst[j] = col < arity ? (1u + codes[base_slot + col]) : 0u;
            }
        }
        if (!sort_order_facts(order_facts_tmp, count, order_keys_tmp, w))
            goto cleanup;

        /* Emit keys in sorted order, padded to 8 bytes, then fact IDs. */
        if (key_width == 4u) {
            for (size_t i = 0u; i < count; i++) {
                const uint64_t *src = order_keys_tmp + order_facts_tmp[i] * (size_t)w;
                for (uint32_t j = 0u; j < w; j++)
                    buffer_put_u32(&out, (uint32_t)src[j]);
            }
        } else {
            for (size_t i = 0u; i < count; i++) {
                const uint64_t *src = order_keys_tmp + order_facts_tmp[i] * (size_t)w;
                for (uint32_t j = 0u; j < w; j++)
                    buffer_put_u64(&out, src[j]);
            }
        }
        buffer_pad8(&out);
        for (size_t i = 0u; i < count; i++)
            buffer_put_u64(&out, order_facts_tmp[i]);
    }

    if (out.failed)
        goto cleanup;

    /* Fill fixed header. */
    memcpy(out.data, space_file_magic, sizeof(space_file_magic));
    store_u64(out.data + 8, SPACE_FILE_VERSION);
    store_u64(out.data + 16, SPACE_FILE_FLAGS_NONE);
    store_u64(out.data + 24, (uint64_t)dict_count);
    store_u64(out.data + 32, (uint64_t)count);
    store_u64(out.data + 40, (uint64_t)order_count);
    store_u64(out.data + 48, key_width);
    store_u64(out.data + 56, dict_index_off);
    store_u64(out.data + 64, dict_bytes_off);
    store_u64(out.data + 72, rec_index_off);
    store_u64(out.data + 80, rec_bytes_off);
    store_u64(out.data + 88, order_index_off);
    store_u64(out.data + 96, order_cols_off);
    store_u64(out.data + 104, order_data_off);
    store_u64(out.data + 112, (uint64_t)out.length);

    ok = publish_file_bytes(path, out.data, out.length);

cleanup:
    free(order_keys_tmp);
    free(order_facts_tmp);
    free(out.data);
    free(rec_bytes.data);
    free(rec_offsets);
    free(dict);
    free(fact_starts);
    free(codes);
    free(raw);
    return ok;
}

bool cetta_space_file_write(const char *path, const CettaSpaceFileFact *facts,
                            size_t count) {
    return cetta_space_file_write_ordered(path, facts, count, NULL, 0u);
}

/* ── Bounded header validation (O(1 + order_count)) ────────────────────── */

static const char *space_file_validate_header(CettaSpaceFile *file) {
    const uint8_t *base = file->base;
    uint64_t size = (uint64_t)file->size;
    if (size < SPACE_FILE_HEADER_BYTES)
        return "file shorter than header";
    if (memcmp(base, space_file_magic, sizeof(space_file_magic)) != 0)
        return "bad magic";
    if (load_u64(base + 8) != SPACE_FILE_VERSION)
        return "unknown version";
    if (load_u64(base + 16) != SPACE_FILE_FLAGS_NONE)
        return "unsupported flags";

    SpaceFileHeader *h = &file->header;
    h->symbol_count = load_u64(base + 24);
    h->fact_count = load_u64(base + 32);
    h->order_count = load_u64(base + 40);
    h->key_width = load_u64(base + 48);
    h->dict_index_off = load_u64(base + 56);
    h->dict_bytes_off = load_u64(base + 64);
    h->rec_index_off = load_u64(base + 72);
    h->rec_bytes_off = load_u64(base + 80);
    h->order_index_off = load_u64(base + 88);
    h->order_cols_off = load_u64(base + 96);
    h->order_data_off = load_u64(base + 104);
    h->file_size = load_u64(base + 112);

    if (h->file_size != size)
        return "size disagrees with the header";
    if (h->key_width != 4u && h->key_width != 8u)
        return "bad key width";
    if (h->key_width == 4u && h->symbol_count >= UINT32_MAX)
        return "key width too narrow for symbol count";
    if (h->symbol_count == UINT64_MAX || h->fact_count == UINT64_MAX ||
        h->order_count == UINT64_MAX)
        return "counts overflow";

    uint64_t dict_index_bytes = 0u, rec_index_bytes = 0u, order_index_bytes = 0u;
    if (!mul_u64_ok(h->symbol_count + 1u, 8u, &dict_index_bytes) ||
        !mul_u64_ok(h->fact_count + 1u, 8u, &rec_index_bytes) ||
        !mul_u64_ok(h->order_count + 1u, 8u, &order_index_bytes))
        return "counts overflow";

    if (h->dict_index_off != SPACE_FILE_HEADER_BYTES ||
        !span_ok(h->dict_index_off, dict_index_bytes, size) ||
        h->dict_bytes_off != h->dict_index_off + dict_index_bytes ||
        h->rec_index_off < h->dict_bytes_off ||
        (h->rec_index_off & 7u) != 0u ||
        !span_ok(h->rec_index_off, rec_index_bytes, size) ||
        h->rec_bytes_off != h->rec_index_off + rec_index_bytes ||
        h->order_index_off < h->rec_bytes_off ||
        (h->order_index_off & 7u) != 0u ||
        !span_ok(h->order_index_off, order_index_bytes, size) ||
        h->order_cols_off != h->order_index_off + order_index_bytes ||
        h->order_data_off < h->order_cols_off ||
        (h->order_data_off & 7u) != 0u ||
        h->order_data_off > size)
        return "sections out of place";

    /* O(1) endpoint sanity on dictionary and record offset tables. */
    uint64_t dict_span = h->rec_index_off - h->dict_bytes_off;
    uint64_t dict_first = load_u64(base + h->dict_index_off);
    uint64_t dict_last = load_u64(base + h->dict_index_off + h->symbol_count * 8u);
    if (dict_first != 0u || dict_last > dict_span || dict_span - dict_last >= 8u)
        return "dictionary span mismatch";
    file->dict_bytes_len = dict_last;

    uint64_t rec_span = h->order_index_off - h->rec_bytes_off;
    uint64_t rec_first = load_u64(base + h->rec_index_off);
    uint64_t rec_last = load_u64(base + h->rec_index_off + h->fact_count * 8u);
    if (rec_first != 0u || rec_last > rec_span || rec_span - rec_last >= 8u)
        return "record span mismatch";
    file->rec_bytes_len = rec_last;

    /* Validate order descriptors and compute exact order table offsets. */
    if (h->order_count > SIZE_MAX / sizeof(*file->orders))
        return "too many orders";
    if (h->order_count > 0u) {
        file->orders = calloc((size_t)h->order_count, sizeof(*file->orders));
        if (!file->orders)
            return "out of memory";
    }

    uint64_t order_cols_span = h->order_data_off - h->order_cols_off;
    uint64_t prev_col_off = load_u64(base + h->order_index_off);
    if (prev_col_off != 0u)
        return "order column offsets invalid";

    uint64_t data_cursor = h->order_data_off;
    uint64_t facts_bytes = 0u;
    if (!mul_u64_ok(h->fact_count, 8u, &facts_bytes))
        return "fact index size overflow";

    for (uint64_t k = 0u; k < h->order_count; k++) {
        uint64_t next_col_off = load_u64(base + h->order_index_off + (k + 1u) * 8u);
        if (next_col_off <= prev_col_off)
            return "empty or descending order width";
        uint64_t width = next_col_off - prev_col_off;
        if (width > CETTA_SPACE_FILE_MAX_ORDER_WIDTH)
            return "order width too large";
        uint64_t col_byte_end = 0u;
        if (!mul_u64_ok(next_col_off, 4u, &col_byte_end) || col_byte_end > order_cols_span)
            return "order columns out of bounds";

        SpaceFileOrderInfo *info = &file->orders[k];
        info->width = (uint32_t)width;
        for (uint32_t j = 0u; j < info->width; j++) {
            uint32_t col = load_u32(base + h->order_cols_off + (prev_col_off + j) * 4u);
            for (uint32_t p = 0u; p < j; p++) {
                if (info->columns[p] == col)
                    return "duplicate column in order";
            }
            info->columns[j] = col;
        }
        prev_col_off = next_col_off;

        uint64_t row_codes = 0u, raw_key_bytes = 0u, padded_key_bytes = 0u;
        if (!mul_u64_ok(h->fact_count, width, &row_codes) ||
            !mul_u64_ok(row_codes, h->key_width, &raw_key_bytes) ||
            !align8_u64_ok(raw_key_bytes, &padded_key_bytes))
            return "order key size overflow";

        info->keys_off = data_cursor;
        if (!span_ok(info->keys_off, padded_key_bytes, size))
            return "order keys out of bounds";
        data_cursor = info->keys_off + padded_key_bytes;

        info->facts_off = data_cursor;
        if (!span_ok(info->facts_off, facts_bytes, size))
            return "order facts out of bounds";
        data_cursor = info->facts_off + facts_bytes;
    }

    uint64_t used_col_bytes = 0u;
    if (!mul_u64_ok(prev_col_off, 4u, &used_col_bytes) ||
        order_cols_span < used_col_bytes ||
        order_cols_span - used_col_bytes >= 8u)
        return "order columns span mismatch";
    if (data_cursor != size)
        return "order data size mismatch";
    return NULL;
}

/* ── Checked per-access helpers (safe on both validated and view opens) ── */

static bool checked_symbol(const CettaSpaceFile *file, uint64_t position,
                           CettaSpaceFileField *out) {
    if (position >= file->header.symbol_count)
        return false;
    const uint8_t *base = file->base;
    uint64_t start = load_u64(base + file->header.dict_index_off + position * 8u);
    uint64_t end = load_u64(base + file->header.dict_index_off + (position + 1u) * 8u);
    if (end < start || end > file->dict_bytes_len || end - start > UINT32_MAX)
        return false;
    out->bytes = (const char *)(base + file->header.dict_bytes_off + start);
    out->length = (uint32_t)(end - start);
    return true;
}

static bool checked_record_span(const CettaSpaceFile *file, uint64_t fact_id,
                                uint64_t *start_out, uint64_t *end_out) {
    if (fact_id >= file->header.fact_count)
        return false;
    const uint8_t *base = file->base;
    uint64_t start = load_u64(base + file->header.rec_index_off + fact_id * 8u);
    uint64_t end = load_u64(base + file->header.rec_index_off + (fact_id + 1u) * 8u);
    if (end < start || end > file->rec_bytes_len)
        return false;
    *start_out = file->header.rec_bytes_off + start;
    *end_out = file->header.rec_bytes_off + end;
    return true;
}

/* Decodes record `fact_id` and verifies its columns listed in `order` match
 * `expected_codes[0..check_len-1]` (using 0 for col >= arity, else 1 + code).
 * Also validates full record well-formedness (varints + symbol bounds). */
static bool checked_record_matches_order(const CettaSpaceFile *file,
                                         uint64_t fact_id,
                                         const SpaceFileOrderInfo *order,
                                         const uint64_t *expected_codes,
                                         uint32_t check_len) {
    uint64_t cursor = 0u, end = 0u;
    if (!checked_record_span(file, fact_id, &cursor, &end))
        return false;
    uint64_t arity = 0u;
    if (!read_varint(file->base, &cursor, end, &arity) || arity > UINT32_MAX)
        return false;

    uint64_t observed[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    for (uint32_t j = 0u; j < check_len; j++)
        observed[j] = 0u;

    for (uint64_t col = 0u; col < arity; col++) {
        uint64_t sym = 0u;
        if (!read_varint(file->base, &cursor, end, &sym) ||
            sym >= file->header.symbol_count)
            return false;
        for (uint32_t j = 0u; j < check_len; j++) {
            if (order->columns[j] == col)
                observed[j] = 1u + sym;
        }
    }
    if (cursor != end)
        return false;
    for (uint32_t j = 0u; j < check_len; j++) {
        if (observed[j] != expected_codes[j])
            return false;
    }
    return true;
}

/* ── Full structural validation (O(symbols + records + orders * facts)) ── */

static const char *space_file_validate_full(CettaSpaceFile *file,
                                           CettaSpaceFileAdmit admit, void *ctx) {
    const uint8_t *base = file->base;
    const SpaceFileHeader *h = &file->header;

    /* 1. Dictionary: offsets monotonic within dict_bytes_len, lengths <= u32,
     *    symbols strictly ascending. */
    uint64_t prev_off = 0u;
    CettaSpaceFileField prev_sym = {NULL, 0u};
    for (uint64_t i = 0u; i < h->symbol_count; i++) {
        uint64_t start = load_u64(base + h->dict_index_off + i * 8u);
        uint64_t end = load_u64(base + h->dict_index_off + (i + 1u) * 8u);
        if (start != prev_off || end < start || end > file->dict_bytes_len)
            return "dictionary offsets out of order";
        if (end - start > UINT32_MAX)
            return "a symbol too long";
        CettaSpaceFileField sym = {
            (const char *)(base + h->dict_bytes_off + start),
            (uint32_t)(end - start)
        };
        if (i > 0u && symbol_compare(prev_sym.bytes, prev_sym.length,
                                     sym.bytes, sym.length) >= 0)
            return "dictionary not strictly ascending";
        prev_sym = sym;
        prev_off = end;
    }
    if (prev_off != file->dict_bytes_len)
        return "dictionary end offset mismatch";

    /* 2. Records: every offset ascending and every record decodes cleanly
     *    with all field codes inside the dictionary. */
    prev_off = 0u;
    for (uint64_t i = 0u; i < h->fact_count; i++) {
        uint64_t start = load_u64(base + h->rec_index_off + i * 8u);
        uint64_t end = load_u64(base + h->rec_index_off + (i + 1u) * 8u);
        if (start != prev_off || end < start || end > file->rec_bytes_len)
            return "record offsets out of order";
        uint64_t cursor = h->rec_bytes_off + start;
        uint64_t limit = h->rec_bytes_off + end;
        uint64_t arity = 0u;
        if (!read_varint(base, &cursor, limit, &arity) || arity > UINT32_MAX)
            return "bad record arity";
        if (i == 0) file->arity = (uint32_t)arity;
        else if (arity != file->arity) file->mixed_arity = true;
        if (!arity && admit && !admit(NULL, 0u, ctx))
            return "empty record outside the data domain";
        for (uint64_t col = 0u; col < arity; col++) {
            uint64_t sym = 0u;
            if (!read_varint(base, &cursor, limit, &sym) || sym >= h->symbol_count)
                return "record references missing symbol";
            if (!col && admit) {
                CettaSpaceFileField head;
                if (!checked_symbol(file, sym, &head) ||
                    !admit(&head, (uint32_t)arity, ctx))
                    return "record outside the data domain";
            }
        }
        if (cursor != limit)
            return "trailing bytes in record";
        prev_off = end;
    }
    if (prev_off != file->rec_bytes_len)
        return "record end offset mismatch";

    /* 3. Each order index: a permutation of 0..fact_count-1 (CettaMamOrder),
     *    strictly ascending by (key, fact_id), and agreeing with each record. */
    for (uint64_t k = 0u; k < h->order_count; k++) {
        const SpaceFileOrderInfo *info = &file->orders[k];
        uint32_t w = info->width;
        CettaMamOrder perm;
        if (!cetta_mam_order_begin(&perm, h->fact_count))
            return "out of memory validating order";

        uint64_t prev_keys[CETTA_SPACE_FILE_MAX_ORDER_WIDTH] = {0};
        uint64_t prev_fact = 0u;
        const char *problem = NULL;
        uint64_t row_bytes = (uint64_t)w * h->key_width;

        for (uint64_t i = 0u; i < h->fact_count; i++) {
            uint64_t fact_id = load_u64(base + info->facts_off + i * 8u);
            if (!cetta_mam_order_take(&perm, fact_id)) {
                problem = "order is not a permutation of the facts";
                break;
            }
            uint64_t cur_keys[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
            const uint8_t *kp = base + info->keys_off + i * row_bytes;
            for (uint32_t j = 0u; j < w; j++)
                cur_keys[j] = load_key_code(kp + (uint64_t)j * h->key_width, h->key_width);

            if (i > 0u) {
                int cmp = 0;
                for (uint32_t j = 0u; j < w; j++) {
                    if (prev_keys[j] != cur_keys[j]) {
                        cmp = (prev_keys[j] > cur_keys[j]) - (prev_keys[j] < cur_keys[j]);
                        break;
                    }
                }
                if (cmp > 0 || (cmp == 0 && prev_fact >= fact_id)) {
                    problem = "order keys out of order";
                    break;
                }
            }
            if (!checked_record_matches_order(file, fact_id, info, cur_keys, w)) {
                problem = "order key disagrees with its fact";
                break;
            }
            for (uint32_t j = 0u; j < w; j++)
                prev_keys[j] = cur_keys[j];
            prev_fact = fact_id;
        }
        bool complete = cetta_mam_order_finish(&perm);
        if (problem)
            return problem;
        if (!complete)
            return "order is not a permutation of the facts";
    }
    return NULL;
}

/* ── Opening, validating, closing ──────────────────────────────────────── */

static CettaSpaceFile *space_file_open_impl(const char *path, bool full_validate,
                                            CettaSpaceFileAdmit admit, void *ctx,
                                            const char **error) {
    const char *problem = NULL;
    if (!path) {
        problem = "no path";
        goto fail_early;
    }
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        problem = "cannot open file";
        goto fail_early;
    }
    struct stat info;
    if (fstat(fd, &info) != 0 || !S_ISREG(info.st_mode) ||
        info.st_size < (off_t)SPACE_FILE_HEADER_BYTES ||
        (uint64_t)info.st_size > SIZE_MAX) {
        close(fd);
        problem = "unreadable or truncated file";
        goto fail_early;
    }
    size_t size = (size_t)info.st_size;
    void *mapped = mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (mapped == MAP_FAILED) {
        problem = "cannot map file";
        goto fail_early;
    }
    CettaSpaceFile *file = calloc(1u, sizeof(*file));
    if (!file) {
        munmap(mapped, size);
        problem = "out of memory";
        goto fail_early;
    }
    file->base = mapped;
    file->size = size;
    file->file_id = atomic_fetch_add_explicit(&space_file_next_id, 1u,
                                              memory_order_relaxed);

    problem = space_file_validate_header(file);
    if (!problem && full_validate) {
        problem = space_file_validate_full(file, admit, ctx);
        if (!problem)
            file->validated = true;
    }
    if (problem) {
        cetta_space_file_close(file);
        goto fail_early;
    }
    if (error)
        *error = NULL;
    return file;

fail_early:
    if (error)
        *error = problem;
    return NULL;
}

CettaSpaceFile *cetta_space_file_open(const char *path, const char **error) {
    return space_file_open_impl(path, true, NULL, NULL, error);
}

CettaSpaceFile *cetta_space_file_open_facts(const char *path,
                                            CettaSpaceFileAdmit admit,
                                            void *ctx, const char **error) {
    return space_file_open_impl(path, true, admit, ctx, error);
}

CettaSpaceFile *cetta_space_file_open_view(const char *path, const char **error) {
    return space_file_open_impl(path, false, NULL, NULL, error);
}

bool cetta_space_file_validate(CettaSpaceFile *file, const char **error) {
    if (!file) {
        if (error)
            *error = "no file";
        return false;
    }
    if (file->validated) {
        if (error)
            *error = NULL;
        return true;
    }
    const char *problem = space_file_validate_full(file, NULL, NULL);
    if (problem) {
        if (error)
            *error = problem;
        return false;
    }
    file->validated = true;
    if (error)
        *error = NULL;
    return true;
}

bool cetta_space_file_is_validated(const CettaSpaceFile *file) {
    return file ? file->validated : false;
}

void cetta_space_file_close(CettaSpaceFile *file) {
    if (!file)
        return;
    free(file->orders);
    if (file->base)
        munmap((void *)file->base, file->size);
    free(file);
}

uint64_t cetta_space_file_fact_count(const CettaSpaceFile *file) {
    return file ? file->header.fact_count : 0u;
}

uint64_t cetta_space_file_symbol_count(const CettaSpaceFile *file) {
    return file ? file->header.symbol_count : 0u;
}

uint64_t cetta_space_file_order_count(const CettaSpaceFile *file) {
    return file ? file->header.order_count : 0u;
}

uint64_t cetta_space_file_identity(const CettaSpaceFile *file) {
    return file ? file->file_id : 0u;
}

bool cetta_space_file_order_columns(const CettaSpaceFile *file,
                                    uint64_t order_index,
                                    uint32_t *columns_out,
                                    uint32_t capacity,
                                    uint32_t *width_out) {
    if (!file || order_index >= file->header.order_count)
        return false;
    const SpaceFileOrderInfo *info = &file->orders[order_index];
    if (width_out)
        *width_out = info->width;
    if (info->width > capacity || !columns_out)
        return false;
    memcpy(columns_out, info->columns, info->width * sizeof(*columns_out));
    return true;
}

bool cetta_space_file_find_order(const CettaSpaceFile *file,
                                 const uint32_t *columns,
                                 uint32_t prefix_len,
                                 uint64_t *order_index_out,
                                 bool *fact_ordered_out) {
    if (!file || !order_index_out || file->header.order_count == 0u ||
        (prefix_len > 0u && !columns) || prefix_len > CETTA_SPACE_FILE_MAX_ORDER_WIDTH)
        return false;
    if (prefix_len == 0u) {
        *order_index_out = 0u;
        if (fact_ordered_out)
            *fact_ordered_out = file->header.fact_count <= 1u;
        return true;
    }

    bool found = false;
    uint64_t best = 0u;
    uint32_t best_width = UINT32_MAX;
    for (uint64_t k = 0u; k < file->header.order_count; k++) {
        const SpaceFileOrderInfo *info = &file->orders[k];
        if (info->width < prefix_len)
            continue;
        bool match = true;
        for (uint32_t j = 0u; j < prefix_len; j++) {
            if (info->columns[j] != columns[j]) {
                match = false;
                break;
            }
        }
        if (match && info->width < best_width) {
            best = k;
            best_width = info->width;
            found = true;
            if (best_width == prefix_len)
                break;
        }
    }
    if (!found)
        return false;
    *order_index_out = best;
    if (fact_ordered_out)
        *fact_ordered_out = (best_width == prefix_len) || (file->header.fact_count <= 1u);
    return true;
}

/* ── Fact and borrowed CettaMamPlace inspection ────────────────────────── */

static bool decode_fact_fields(const CettaSpaceFile *file, uint64_t index,
                               CettaSpaceFileField *fields, uint32_t capacity,
                               uint32_t *arity_out) {
    if (!file || !arity_out)
        return false;
    uint64_t cursor = 0u, end = 0u;
    if (!checked_record_span(file, index, &cursor, &end))
        return false;
    uint64_t arity = 0u;
    if (!read_varint(file->base, &cursor, end, &arity) || arity > UINT32_MAX)
        return false;
    *arity_out = (uint32_t)arity;
    if (arity > capacity || (arity > 0u && !fields))
        return false;
    for (uint32_t field = 0u; field < (uint32_t)arity; field++) {
        uint64_t sym = 0u;
        if (!read_varint(file->base, &cursor, end, &sym) ||
            !checked_symbol(file, sym, &fields[field]))
            return false;
    }
    return cursor == end;
}

bool cetta_space_file_fact_observed(const CettaSpaceFile *file, uint64_t index,
                                    CettaSpaceFileField *fields,
                                    uint32_t capacity, uint32_t *arity_out,
                                    CettaSpaceFileReadObserver *observer) {
    if (!decode_fact_fields(file, index, fields, capacity, arity_out))
        return false;
    if (observer)
        observer->records_read++;
    return true;
}

bool cetta_space_file_fact(const CettaSpaceFile *file, uint64_t index,
                           CettaSpaceFileField *fields, uint32_t capacity,
                           uint32_t *arity_out) {
    return decode_fact_fields(file, index, fields, capacity, arity_out);
}

bool cetta_space_file_place_arity(const CettaSpaceFile *file,
                                  CettaMamPlace place,
                                  uint32_t *arity_out) {
    if (!file || !arity_out || place.context != 0u)
        return false;
    uint64_t cursor = 0u, end = 0u;
    if (!checked_record_span(file, place.syntax, &cursor, &end))
        return false;
    uint64_t arity = 0u;
    if (!read_varint(file->base, &cursor, end, &arity) || arity > UINT32_MAX)
        return false;
    *arity_out = (uint32_t)arity;
    return true;
}

bool cetta_space_file_place_field(const CettaSpaceFile *file,
                                  CettaMamPlace place,
                                  uint32_t field_index,
                                  CettaSpaceFileField *field_out) {
    if (!file || !field_out || place.context != 0u)
        return false;
    uint64_t cursor = 0u, end = 0u;
    if (!checked_record_span(file, place.syntax, &cursor, &end))
        return false;
    uint64_t arity = 0u;
    if (!read_varint(file->base, &cursor, end, &arity) ||
        arity > UINT32_MAX || field_index >= arity)
        return false;
    for (uint32_t col = 0u; col <= field_index; col++) {
        uint64_t sym = 0u;
        if (!read_varint(file->base, &cursor, end, &sym))
            return false;
        if (col == field_index)
            return checked_symbol(file, sym, field_out);
    }
    return false;
}

bool cetta_space_file_place_fields(const CettaSpaceFile *file,
                                   CettaMamPlace place,
                                   CettaSpaceFileField *fields,
                                   uint32_t capacity,
                                   uint32_t *arity_out) {
    if (place.context != 0u)
        return false;
    return decode_fact_fields(file, place.syntax, fields, capacity, arity_out);
}

/* ── Multi-column prefix seek, cursor, validated count, ordered collect ── */

static bool space_file_find_symbol(const CettaSpaceFile *file,
                                   const char *bytes, uint32_t length,
                                   uint64_t *code_out, bool *corrupt_out) {
    if (length > 0u && !bytes)
        return false;
    uint64_t count = file->header.symbol_count;
    if (count == 0u)
        return false;
    uint64_t low = 0u, high = count;
    while (low < high) {
        uint64_t mid = low + (high - low) / 2u;
        CettaSpaceFileField sym;
        if (!checked_symbol(file, mid, &sym)) {
            if (corrupt_out)
                *corrupt_out = true;
            return false;
        }
        int cmp = symbol_compare(sym.bytes, sym.length, bytes, length);
        if (cmp < 0)
            low = mid + 1u;
        else
            high = mid;
    }
    if (low >= count)
        return false;
    CettaSpaceFileField found;
    if (!checked_symbol(file, low, &found)) {
        if (corrupt_out)
            *corrupt_out = true;
        return false;
    }
    if (symbol_compare(found.bytes, found.length, bytes, length) != 0)
        return false;
    *code_out = low;
    return true;
}

static int compare_row_prefix(const CettaSpaceFile *file,
                              const SpaceFileOrderInfo *info,
                              uint64_t row,
                              const uint64_t *prefix_codes,
                              uint32_t prefix_len) {
    uint64_t kw = file->header.key_width;
    const uint8_t *kp = file->base + info->keys_off +
                        row * (uint64_t)info->width * kw;
    for (uint32_t j = 0u; j < prefix_len; j++) {
        uint64_t code = load_key_code(kp + (uint64_t)j * kw, kw);
        if (code != prefix_codes[j])
            return (code > prefix_codes[j]) - (code < prefix_codes[j]);
    }
    return 0;
}

static void init_empty_cursor(CettaSpaceFileCursor *cursor,
                              const CettaSpaceFile *file,
                              bool corrupt) {
    *cursor = (CettaSpaceFileCursor){
        .file = file,
        .fact_ordered = true,
        .corrupt = corrupt
    };
}

bool cetta_space_file_seek_prefix(const CettaSpaceFile *file,
                                  uint64_t order_index,
                                  const CettaSpaceFileField *prefix,
                                  uint32_t prefix_len,
                                  CettaSpaceFileCursor *cursor) {
    if (!cursor)
        return false;
    init_empty_cursor(cursor, file, false);
    if (!file || order_index >= file->header.order_count)
        return false;
    const SpaceFileOrderInfo *info = &file->orders[order_index];
    if (prefix_len > info->width || (prefix_len > 0u && !prefix))
        return false;

    uint64_t codes[CETTA_SPACE_FILE_MAX_ORDER_WIDTH] = {0};
    for (uint32_t j = 0u; j < prefix_len; j++) {
        uint64_t sym_code = 0u;
        bool corrupt = false;
        if (!space_file_find_symbol(file, prefix[j].bytes, prefix[j].length,
                                    &sym_code, &corrupt)) {
            cursor->corrupt = corrupt;
            return false;
        }
        codes[j] = 1u + sym_code;
    }

    uint64_t n = file->header.fact_count;
    uint64_t start = 0u, stop = n;
    if (prefix_len > 0u && n > 0u) {
        /* Lower bound: first row with row_prefix >= codes. */
        uint64_t lo = 0u, hi = n;
        while (lo < hi) {
            uint64_t mid = lo + (hi - lo) / 2u;
            if (compare_row_prefix(file, info, mid, codes, prefix_len) < 0)
                lo = mid + 1u;
            else
                hi = mid;
        }
        start = lo;

        /* Upper bound: first row >= start with row_prefix > codes. */
        lo = start;
        hi = n;
        while (lo < hi) {
            uint64_t mid = lo + (hi - lo) / 2u;
            if (compare_row_prefix(file, info, mid, codes, prefix_len) <= 0)
                lo = mid + 1u;
            else
                hi = mid;
        }
        stop = lo;
    }

    cursor->file = file;
    cursor->order_index = order_index;
    cursor->next = start;
    cursor->end = stop;
    cursor->prefix_len = prefix_len;
    if (prefix_len > 0u)
        memcpy(cursor->prefix_codes, codes, prefix_len * sizeof(*codes));
    cursor->fact_ordered = (prefix_len == info->width) || (stop - start <= 1u);
    cursor->has_prev = false;
    cursor->corrupt = false;
    return true;
}

bool cetta_space_file_seek(const CettaSpaceFile *file,
                           const char *key, uint32_t key_length,
                           CettaSpaceFileCursor *cursor) {
    if (!cursor)
        return false;
    init_empty_cursor(cursor, file, false);
    if (!file)
        return false;
    const uint32_t col0 = 0u;
    uint64_t order_index = 0u;
    if (!cetta_space_file_find_order(file, &col0, 1u, &order_index, NULL))
        return false;
    CettaSpaceFileField field = {key, key_length};
    return cetta_space_file_seek_prefix(file, order_index, &field, 1u, cursor);
}

bool cetta_space_file_cursor_next(CettaSpaceFileCursor *cursor,
                                  uint64_t *fact_index) {
    if (!cursor || !fact_index || !cursor->file || cursor->corrupt ||
        cursor->next >= cursor->end)
        return false;

    const CettaSpaceFile *file = cursor->file;
    const SpaceFileOrderInfo *info = &file->orders[cursor->order_index];
    uint64_t pos = cursor->next;
    uint64_t fact_id = load_u64(file->base + info->facts_off + pos * 8u);

    if (!file->validated) {
        /* Guard every unvalidated yield: bounds, inline key match,
         * monotonic fact_id when claiming fact_ordered, and actual record
         * agreement on every bound prefix column. */
        if (fact_id >= file->header.fact_count ||
            (cursor->prefix_len > 0u &&
             compare_row_prefix(file, info, pos, cursor->prefix_codes,
                                cursor->prefix_len) != 0) ||
            (cursor->fact_ordered && cursor->has_prev &&
             fact_id <= cursor->prev_fact) ||
            !checked_record_matches_order(file, fact_id, info,
                                          cursor->prefix_codes,
                                          cursor->prefix_len)) {
            cursor->corrupt = true;
            cursor->next = cursor->end;
            return false;
        }
    }

    cursor->next = pos + 1u;
    cursor->prev_fact = fact_id;
    cursor->has_prev = true;
    *fact_index = fact_id;
    return true;
}

bool cetta_space_file_cursor_next_place(CettaSpaceFileCursor *cursor,
                                        CettaMamPlace *place_out) {
    if (!place_out)
        return false;
    uint64_t fact_id = 0u;
    if (!cetta_space_file_cursor_next(cursor, &fact_id))
        return false;
    *place_out = cetta_space_file_place(fact_id);
    return true;
}

bool cetta_space_file_cursor_fact_ordered(const CettaSpaceFileCursor *cursor) {
    return cursor ? cursor->fact_ordered : false;
}

bool cetta_space_file_cursor_corrupt(const CettaSpaceFileCursor *cursor) {
    return cursor ? cursor->corrupt : false;
}

bool cetta_space_file_cursor_validated_remaining(const CettaSpaceFileCursor *cursor,
                                                 uint64_t *count_out) {
    if (count_out)
        *count_out = 0u;
    if (!cursor || !count_out || !cursor->file || !cursor->file->validated)
        return false;
    *count_out = cursor->next <= cursor->end ? cursor->end - cursor->next : 0u;
    return true;
}

bool cetta_space_file_prefix_count_validated(const CettaSpaceFile *file,
                                             uint64_t order_index,
                                             const CettaSpaceFileField *prefix,
                                             uint32_t prefix_len,
                                             uint64_t *count_out) {
    if (count_out)
        *count_out = 0u;
    if (!file || !count_out || !file->validated ||
        order_index >= file->header.order_count ||
        prefix_len > file->orders[order_index].width ||
        (prefix_len > 0u && !prefix))
        return false;
    CettaSpaceFileCursor cursor;
    (void)cetta_space_file_seek_prefix(file, order_index, prefix, prefix_len, &cursor);
    return cetta_space_file_cursor_validated_remaining(&cursor, count_out);
}

static void heapsort_u64(uint64_t *a, size_t n) {
    if (n <= 1u)
        return;
    for (size_t start = n / 2u; start > 0u; ) {
        size_t root = --start;
        for (;;) {
            size_t child = root * 2u + 1u;
            if (child >= n)
                break;
            if (child + 1u < n && a[child] < a[child + 1u])
                child++;
            if (a[root] >= a[child])
                break;
            uint64_t tmp = a[root];
            a[root] = a[child];
            a[child] = tmp;
            root = child;
        }
    }
    for (size_t end = n - 1u; end > 0u; end--) {
        uint64_t tmp = a[0];
        a[0] = a[end];
        a[end] = tmp;
        size_t root = 0u;
        for (;;) {
            size_t child = root * 2u + 1u;
            if (child >= end)
                break;
            if (child + 1u < end && a[child] < a[child + 1u])
                child++;
            if (a[root] >= a[child])
                break;
            uint64_t swap = a[root];
            a[root] = a[child];
            a[child] = swap;
            root = child;
        }
    }
}

bool cetta_space_file_cursor_collect_ordered(CettaSpaceFileCursor *cursor,
                                             uint64_t *fact_ids_out,
                                             size_t capacity,
                                             size_t *count_out) {
    if (count_out)
        *count_out = 0u;
    if (!cursor || !count_out || !cursor->file)
        return false;
    size_t count = 0u;
    uint64_t fact_id = 0u;
    while (cetta_space_file_cursor_next(cursor, &fact_id)) {
        if (count >= capacity || !fact_ids_out)
            return false;
        fact_ids_out[count++] = fact_id;
    }
    if (cursor->corrupt)
        return false;
    if (!cursor->fact_ordered && count > 1u)
        heapsort_u64(fact_ids_out, count);
    *count_out = count;
    return true;
}

/* ── Ordered selective visible cursor (FileOccurrences.layered) ────────── */

enum {
    VISIBLE_FILE_DONE = 0u,
    VISIBLE_FILE_RANGE = 1u,  /* physical fact_id in [file_next, file_end) */
    VISIBLE_FILE_SLICE = 2u,  /* exact-width order_facts[file_next, file_end) */
    VISIBLE_FILE_MINHEAP = 3u /* lazy min-heap of unblocked physical fact_ids */
};

bool cetta_space_file_mask_hides(const CettaSpaceFileMask *mask, uint64_t fact_id) {
    if (!mask)
        return false;
    if (mask->blocked_bits && fact_id < mask->blocked_bits_limit &&
        ((mask->blocked_bits[fact_id >> 6] >> (fact_id & 63u)) & 1u) != 0u)
        return true;
    if (mask->blocked_sorted && mask->blocked_sorted_count > 0u) {
        size_t lo = 0u, hi = mask->blocked_sorted_count;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2u;
            uint64_t v = mask->blocked_sorted[mid];
            if (v < fact_id)
                lo = mid + 1u;
            else if (v > fact_id)
                hi = mid;
            else
                return true;
        }
    }
    if (mask->is_blocked && mask->is_blocked(mask->ctx, fact_id))
        return true;
    return false;
}

/* Read up to the last comparison or requested field on a validated
 * row. Only a selected spelling needs a dictionary lookup. */
static bool validated_record_matches_residual(const CettaSpaceFile *file,
                                              uint64_t fact_id,
                                              const uint32_t *cols,
                                              const uint64_t *codes,
                                              uint32_t count,
                                              uint32_t max_col,
                                              const CettaMamColumnLinks *links,
                                              CettaSpaceFileColumns *projection) {
    uint64_t cursor = 0u, end = 0u;
    if (!checked_record_span(file, fact_id, &cursor, &end))
        return false;
    uint64_t arity = 0u;
    if (!read_varint(file->base, &cursor, end, &arity) || arity <= max_col)
        return false;
    if (links->width && arity != links->width) return false;
    if (projection && arity != projection->arity) return false;
    uint64_t wanted = projection ? projection->wanted : 0u;
    uint64_t fields[CETTA_MAM_COLUMN_LIMIT];
    for (uint32_t col = 0u; col <= max_col || wanted; col++, wanted >>= 1) {
        uint64_t sym = 0u;
        if (!read_varint(file->base, &cursor, end, &sym))
            return false;
        if (col < links->width) {
            uint32_t prior = links->prior[col];
            if (prior && sym != fields[prior - 1u]) return false;
            fields[col] = sym;
        }
        for (uint32_t j = 0u; j < count; j++) {
            if (cols[j] == col && (1u + sym) != codes[j])
                return false;
        }
        if ((wanted & 1u) && !checked_symbol(file, sym, &projection->fields[col]))
            return false;
    }
    return true;
}

static void minheap_sift_down(uint64_t *h, size_t n, size_t root) {
    uint64_t val = h[root];
    for (;;) {
        size_t child = root * 2u + 1u;
        if (child >= n)
            break;
        if (child + 1u < n && h[child + 1u] < h[child])
            child++;
        if (val <= h[child])
            break;
        h[root] = h[child];
        root = child;
    }
    h[root] = val;
}

static void minheap_build(uint64_t *h, size_t n) {
    for (size_t i = n / 2u; i > 0u; )
        minheap_sift_down(h, n, --i);
}

static bool tail_fact_matches_query(const CettaSpaceFileVisibleCursor *cursor,
                                    size_t tail_index) {
    if (cursor->tail.matches)
        return cursor->tail.matches(cursor->tail.ctx, tail_index);
    if (!cursor->tail.facts)
        return false;
    const CettaSpaceFileFact *fact = &cursor->tail.facts[tail_index];
    for (uint32_t j = 0u; j < cursor->query_len; j++) {
        uint32_t col = cursor->query_cols[j];
        if (col >= fact->arity)
            return false;
        const CettaSpaceFileField *got = &fact->fields[col];
        const CettaSpaceFileField *want = &cursor->query_fields[j];
        if (got->length != want->length)
            return false;
        if (want->length > 0u &&
            (!got->bytes || !want->bytes ||
             memcmp(got->bytes, want->bytes, want->length) != 0))
            return false;
    }
    return true;
}

static bool visible_open(bool ordered, const CettaSpaceFile *file,
                         const uint32_t *columns,
                         const CettaSpaceFileField *prefix,
                         uint32_t prefix_len,
                         const CettaSpaceFileMask *mask,
                         const CettaSpaceFileTail *tail,
                         CettaSpaceFileVisibleCursor *cursor) {
    if (!cursor)
        return false;
    *cursor = (CettaSpaceFileVisibleCursor){0};
    if (!file || !file->validated ||
        prefix_len > CETTA_SPACE_FILE_MAX_ORDER_WIDTH ||
        (prefix_len > 0u && (!columns || !prefix)))
        return false;
    if (tail && tail->count > 0u && !tail->matches && !tail->facts)
        return false;

    /* Reject duplicate bound columns. */
    for (uint32_t i = 0u; i < prefix_len; i++) {
        if (prefix[i].length > 0u && !prefix[i].bytes)
            return false;
        for (uint32_t j = i + 1u; j < prefix_len; j++) {
            if (columns[i] == columns[j])
                return false;
        }
    }

    cursor->file = file;
    cursor->mask = mask;
    if (tail && tail->count > 0u) {
        cursor->tail = *tail;
        cursor->has_tail = true;
    }
    cursor->query_len = prefix_len;
    if (prefix_len > 0u) {
        memcpy(cursor->query_cols, columns, prefix_len * sizeof(*columns));
        memcpy(cursor->query_fields, prefix, prefix_len * sizeof(*prefix));
    }

    uint64_t n = file->header.fact_count;
    if (n == 0u) {
        cursor->file_mode = VISIBLE_FILE_DONE;
        return true;
    }

    if (prefix_len == 0u) {
        cursor->file_mode = VISIBLE_FILE_RANGE;
        cursor->file_next = 0u;
        cursor->file_end = n;
        return true;
    }

    /* Resolve every bound prefix symbol against the file dictionary.
     * An absent symbol leaves the file segment empty (0 records decoded)
     * while the live tail still answers newly published symbols. */
    uint64_t query_codes[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    for (uint32_t i = 0u; i < prefix_len; i++) {
        uint64_t sym_code = 0u;
        if (!space_file_find_symbol(file, prefix[i].bytes, prefix[i].length,
                                    &sym_code, NULL)) {
            cursor->file_mode = VISIBLE_FILE_DONE;
            return true;
        }
        query_codes[i] = 1u + sym_code;
    }

    /* Choose the order covering the longest leading prefix of bound columns
     * (in any permutation), breaking ties in favor of exact width (zero-sort
     * ascending physical fact_id order), then narrowest width. */
    uint64_t best_order = 0u;
    uint32_t best_matched = 0u;
    uint32_t best_width = UINT32_MAX;
    bool best_exact = false;
    uint32_t best_map[CETTA_SPACE_FILE_MAX_ORDER_WIDTH] = {0};

    for (uint64_t k = 0u; k < file->header.order_count; k++) {
        const SpaceFileOrderInfo *info = &file->orders[k];
        uint32_t matched = 0u;
        uint32_t map[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
        for (uint32_t j = 0u; j < info->width; j++) {
            uint32_t found = UINT32_MAX;
            for (uint32_t q = 0u; q < prefix_len; q++) {
                if (columns[q] == info->columns[j]) {
                    found = q;
                    break;
                }
            }
            if (found == UINT32_MAX)
                break;
            map[matched++] = found;
        }
        if (matched == 0u)
            continue;
        bool exact = (matched == info->width);
        bool better = matched > best_matched ||
            (matched == best_matched && exact && !best_exact) ||
            (matched == best_matched && exact == best_exact && info->width < best_width);
        if (better) {
            best_order = k;
            best_matched = matched;
            best_width = info->width;
            best_exact = exact;
            memcpy(best_map, map, matched * sizeof(*map));
            if (matched == prefix_len && exact)
                break;
        }
    }

    /* Record any residual bound columns not covered by the chosen order prefix. */
    uint32_t max_res = 0u;
    for (uint32_t q = 0u; q < prefix_len; q++) {
        bool covered = false;
        for (uint32_t j = 0u; j < best_matched; j++) {
            if (best_map[j] == q) {
                covered = true;
                break;
            }
        }
        if (!covered) {
            uint32_t idx = cursor->residual_len++;
            cursor->residual_cols[idx] = columns[q];
            cursor->residual_codes[idx] = query_codes[q];
            if (columns[q] > max_res)
                max_res = columns[q];
        }
    }
    cursor->residual_max_col = max_res;

    if (best_matched == 0u) {
        cursor->file_mode = VISIBLE_FILE_RANGE;
        cursor->file_next = 0u;
        cursor->file_end = n;
        return true;
    }

    const SpaceFileOrderInfo *info = &file->orders[best_order];
    uint64_t order_codes[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    for (uint32_t j = 0u; j < best_matched; j++)
        order_codes[j] = query_codes[best_map[j]];

    uint64_t lo = 0u, hi = n;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2u;
        if (compare_row_prefix(file, info, mid, order_codes, best_matched) < 0)
            lo = mid + 1u;
        else
            hi = mid;
    }
    uint64_t start = lo;
    lo = start;
    hi = n;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2u;
        if (compare_row_prefix(file, info, mid, order_codes, best_matched) <= 0)
            lo = mid + 1u;
        else
            hi = mid;
    }
    uint64_t stop = lo;
    uint64_t run = stop - start;

    if (run == 0u) {
        cursor->file_mode = VISIBLE_FILE_DONE;
        return true;
    }
    if (run == n) {
        /* Validated permutation covers every fact: physical range 0..n-1 directly! */
        cursor->file_mode = VISIBLE_FILE_RANGE;
        cursor->file_next = 0u;
        cursor->file_end = n;
        return true;
    }
    if (!ordered || best_exact || run <= 1u) {
        /* An unordered observer accepts a contiguous run directly. */
        cursor->file_mode = VISIBLE_FILE_SLICE;
        cursor->order_index = best_order;
        cursor->file_next = start;
        cursor->file_end = stop;
        return true;
    }

    /* Partial prefix on wider order: build O(V) lazy Floyd min-heap of
     * unblocked physical fact_ids without decoding any records! */
    if (run > SIZE_MAX / sizeof(uint64_t))
        return false;
    uint64_t *buf = cursor->inline_heap;
    size_t cap = CETTA_SPACE_FILE_VISIBLE_INLINE;
    if (run > cap) {
        buf = malloc((size_t)run * sizeof(*buf));
        if (!buf) {
            *cursor = (CettaSpaceFileVisibleCursor){0};
            return false;
        }
        cap = (size_t)run;
    }
    size_t visible_n = 0u;
    const uint8_t *facts_base = file->base + info->facts_off;
    for (uint64_t pos = start; pos < stop; pos++) {
        uint64_t fid = load_u64(facts_base + pos * 8u);
        if (!cetta_space_file_mask_hides(mask, fid))
            buf[visible_n++] = fid;
    }
    if (visible_n == 0u) {
        if (buf != cursor->inline_heap)
            free(buf);
        cursor->file_mode = VISIBLE_FILE_DONE;
        return true;
    }
    if (visible_n <= CETTA_SPACE_FILE_VISIBLE_INLINE && buf != cursor->inline_heap) {
        memcpy(cursor->inline_heap, buf, visible_n * sizeof(*buf));
        free(buf);
        buf = cursor->inline_heap;
    }
    minheap_build(buf, visible_n);
    cursor->heap = buf;
    cursor->heap_len = visible_n;
    cursor->file_mode = VISIBLE_FILE_MINHEAP;
    return true;
}

bool cetta_space_file_visible_cursor_open(const CettaSpaceFile *file,
                                          const uint32_t *columns,
                                          const CettaSpaceFileField *prefix,
                                          uint32_t prefix_len,
                                          const CettaSpaceFileMask *mask,
                                          const CettaSpaceFileTail *tail,
                                          CettaSpaceFileVisibleCursor *cursor) {
    return visible_open(true, file, columns, prefix, prefix_len, mask, tail, cursor);
}

bool cetta_space_file_select(const CettaSpaceFile *file, const uint32_t *columns,
                             const CettaSpaceFileField *prefix, uint32_t n,
                             const CettaMamColumnLinks *links, bool ordered,
                             const CettaSpaceFileMask *mask, CettaSpaceFileVisibleCursor *cursor) {
    if (!links || !cetta_mam_columns_valid(links, links->width) ||
        !visible_open(ordered, file, columns, prefix, n, mask, NULL, cursor))
        return false;
    if (links->width) {
        cursor->links = *links;
        /* Width is checked in the record header. Only a comparison
         * needs the values in the suffix after the fixed columns. */
        for (uint32_t i = links->width; i > cursor->residual_max_col + 1u; --i) {
            if (links->prior[i - 1u]) {
                cursor->residual_max_col = i - 1u;
                break;
            }
        }
    }
    return true;
}

bool cetta_space_file_visible_cursor_next(CettaSpaceFileVisibleCursor *cursor,
                                          CettaSpaceFileVisibleItem *item_out) {
    return cetta_space_file_selected_next(cursor, item_out, NULL);
}

bool cetta_space_file_selected_next(CettaSpaceFileVisibleCursor *cursor,
                                    CettaSpaceFileVisibleItem *item_out,
                                    CettaSpaceFileColumns *projection) {
    if (!cursor || !item_out || !cursor->file)
        return false;
    if (projection && (cursor->has_tail || !projection->arity ||
        projection->arity > CETTA_MAM_COLUMN_LIMIT ||
        (projection->arity < 64u && projection->wanted >> projection->arity)))
        return false;

    const CettaSpaceFile *file = cursor->file;
    while (cursor->file_mode != VISIBLE_FILE_DONE) {
        uint64_t fact_id = 0u;
        if (cursor->file_mode == VISIBLE_FILE_RANGE) {
            if (cursor->file_next >= cursor->file_end) {
                cursor->file_mode = VISIBLE_FILE_DONE;
                break;
            }
            fact_id = cursor->file_next++;
            if (cetta_space_file_mask_hides(cursor->mask, fact_id))
                continue;
        } else if (cursor->file_mode == VISIBLE_FILE_SLICE) {
            if (cursor->file_next >= cursor->file_end) {
                cursor->file_mode = VISIBLE_FILE_DONE;
                break;
            }
            const SpaceFileOrderInfo *info = &file->orders[cursor->order_index];
            fact_id = load_u64(file->base + info->facts_off + cursor->file_next * 8u);
            cursor->file_next++;
            if (cetta_space_file_mask_hides(cursor->mask, fact_id))
                continue;
        } else {
            /* VISIBLE_FILE_MINHEAP: already filtered against mask at open. */
            if (cursor->heap_len == 0u) {
                if (cursor->heap && cursor->heap != cursor->inline_heap)
                    free(cursor->heap);
                cursor->heap = NULL;
                cursor->file_mode = VISIBLE_FILE_DONE;
                break;
            }
            fact_id = cursor->heap[0];
            cursor->heap_len--;
            if (cursor->heap_len > 0u) {
                cursor->heap[0] = cursor->heap[cursor->heap_len];
                minheap_sift_down(cursor->heap, cursor->heap_len, 0u);
            } else {
                if (cursor->heap != cursor->inline_heap)
                    free(cursor->heap);
                cursor->heap = NULL;
                cursor->file_mode = VISIBLE_FILE_DONE;
            }
        }

        if ((projection || cursor->residual_len || cursor->links.width) &&
            !validated_record_matches_residual(file, fact_id,
                                               cursor->residual_cols,
                                               cursor->residual_codes,
                                               cursor->residual_len,
                                               cursor->residual_max_col, &cursor->links, projection))
            continue;

        *item_out = (CettaSpaceFileVisibleItem){
            .source = CETTA_SPACE_FILE_ITEM_FILE,
            .index = fact_id,
            .place = cetta_space_file_place(fact_id)
        };
        return true;
    }

    if (cursor->has_tail) {
        while (cursor->tail_next < cursor->tail.count) {
            size_t tid = cursor->tail_next++;
            if (!tail_fact_matches_query(cursor, tid))
                continue;
            *item_out = (CettaSpaceFileVisibleItem){
                .source = CETTA_SPACE_FILE_ITEM_TAIL,
                .index = (uint64_t)tid,
                .place = {0u, 0u}
            };
            return true;
        }
    }
    return false;
}

bool cetta_space_file_count(const CettaSpaceFile *file, uint64_t end,
                            uint32_t arity, const uint32_t *columns,
                            const CettaSpaceFileField *prefix, uint32_t n,
                            const CettaSpaceFileMask *mask, uint64_t *count,
                            uint64_t *examined) {
    if (!count || !examined || !file || !file->validated ||
        end > file->header.fact_count) return false;
    CettaSpaceFileVisibleCursor cursor;
    if (!visible_open(false, file, columns, prefix, n, mask, NULL, &cursor)) return false;
    *count = 0;
    *examined = 0;
    /* Unordered selection borrows slices and never allocates a sorting heap. */
    if (!file->mixed_arity && arity != file->arity) return true;
    if (!file->mixed_arity && !mask && !cursor.residual_len &&
        end == file->header.fact_count)
        return cetta_space_file_visible_cursor_file_upper_bound(&cursor, count);
    *examined = cursor.file_end - cursor.file_next;
    CettaSpaceFileVisibleItem row;
    while (cetta_space_file_visible_cursor_next(&cursor, &row)) {
        if (row.index >= end) continue;
        uint32_t width = file->arity;
        if (file->mixed_arity && !cetta_space_file_place_arity(file, row.place, &width))
            return false;
        if (width == arity) ++*count;
    }
    return true;
}

bool cetta_space_file_visible_cursor_clone(const CettaSpaceFileVisibleCursor *src,
                                           CettaSpaceFileVisibleCursor *dst) {
    if (!src || !dst)
        return false;
    *dst = *src;
    dst->heap = NULL;
    if (src->file_mode == VISIBLE_FILE_MINHEAP && src->heap_len > 0u) {
        if (src->heap_len <= CETTA_SPACE_FILE_VISIBLE_INLINE) {
            memcpy(dst->inline_heap, src->heap, src->heap_len * sizeof(*dst->inline_heap));
            dst->heap = dst->inline_heap;
        } else {
            uint64_t *copy = malloc(src->heap_len * sizeof(*copy));
            if (!copy) {
                *dst = (CettaSpaceFileVisibleCursor){0};
                return false;
            }
            memcpy(copy, src->heap, src->heap_len * sizeof(*copy));
            dst->heap = copy;
        }
    }
    return true;
}

void cetta_space_file_visible_cursor_close(CettaSpaceFileVisibleCursor *cursor) {
    if (!cursor)
        return;
    if (cursor->heap && cursor->heap != cursor->inline_heap)
        free(cursor->heap);
    *cursor = (CettaSpaceFileVisibleCursor){0};
}

bool cetta_space_file_visible_cursor_file_upper_bound(
    const CettaSpaceFileVisibleCursor *cursor, uint64_t *upper_out) {
    if (upper_out)
        *upper_out = 0u;
    if (!cursor || !upper_out || !cursor->file)
        return false;
    if (cursor->file_mode == VISIBLE_FILE_DONE)
        *upper_out = 0u;
    else if (cursor->file_mode == VISIBLE_FILE_MINHEAP)
        *upper_out = (uint64_t)cursor->heap_len;
    else
        *upper_out = cursor->file_next <= cursor->file_end
            ? cursor->file_end - cursor->file_next : 0u;
    return true;
}

/* ── Compaction (Mettapedia.Machines.SpaceFileOverlay) ─────────────────── */

static bool facts_equal(const CettaSpaceFileFact *a,
                        const CettaSpaceFileFact *b) {
    if (a->arity != b->arity)
        return false;
    for (uint32_t i = 0u; i < a->arity; i++) {
        if (a->fields[i].length != b->fields[i].length)
            return false;
        if (a->fields[i].length > 0u &&
            memcmp(a->fields[i].bytes, b->fields[i].bytes,
                   a->fields[i].length) != 0)
            return false;
    }
    return true;
}

static bool fact_hidden(const CettaSpaceFileFact *fact,
                        const CettaSpaceFileFact *tombstones,
                        size_t tombstone_count) {
    for (size_t i = 0u; i < tombstone_count; i++) {
        if (facts_equal(fact, &tombstones[i]))
            return true;
    }
    return false;
}

bool cetta_space_file_compact(const CettaSpaceFile *file,
                              const CettaSpaceFileFact *added,
                              size_t added_count,
                              const CettaSpaceFileFact *tombstones,
                              size_t tombstone_count, const char *path) {
    if (!file || !path || (added_count > 0u && !added) ||
        (tombstone_count > 0u && !tombstones))
        return false;

    uint64_t file_count = file->header.fact_count;
    if (file_count > SIZE_MAX || added_count > SIZE_MAX - (size_t)file_count)
        return false;
    size_t max_facts = (size_t)file_count + added_count;

    size_t field_room = 0u;
    for (uint64_t i = 0u; i < file_count; i++) {
        uint32_t arity = 0u;
        if (!cetta_space_file_place_arity(file, cetta_space_file_place(i), &arity))
            return false;
        if (arity > SIZE_MAX - field_room)
            return false;
        field_room += arity;
    }

    CettaSpaceFileField *pool = field_room ? malloc(field_room * sizeof(*pool)) : NULL;
    CettaSpaceFileFact *kept = max_facts ? malloc(max_facts * sizeof(*kept)) : NULL;
    CettaSpaceFileOrder *orders = file->header.order_count
        ? malloc((size_t)file->header.order_count * sizeof(*orders)) : NULL;
    bool ok = false;

    if ((field_room && !pool) || (max_facts && !kept) ||
        (file->header.order_count && !orders))
        goto cleanup;

    for (uint64_t k = 0u; k < file->header.order_count; k++) {
        orders[k].columns = file->orders[k].columns;
        orders[k].width = file->orders[k].width;
    }

    size_t pool_used = 0u, kept_count = 0u;
    for (uint64_t i = 0u; i < file_count; i++) {
        uint32_t arity = 0u;
        CettaSpaceFileField *slot = pool + pool_used;
        uint32_t room = field_room - pool_used > UINT32_MAX
            ? UINT32_MAX : (uint32_t)(field_room - pool_used);
        if (!cetta_space_file_place_fields(file, cetta_space_file_place(i),
                                           slot, room, &arity))
            goto cleanup;
        CettaSpaceFileFact fact = {slot, arity};
        if (!fact_hidden(&fact, tombstones, tombstone_count)) {
            kept[kept_count++] = fact;
            pool_used += arity;
        }
    }
    for (size_t i = 0u; i < added_count; i++)
        kept[kept_count++] = added[i];

    ok = cetta_space_file_write_ordered(path, kept, kept_count,
                                        orders, (size_t)file->header.order_count);

cleanup:
    free(orders);
    free(kept);
    free(pool);
    return ok;
}
