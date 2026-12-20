#define _POSIX_C_SOURCE 200809L
#include "native_disk_postings.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#define BM25_K1 1.2
#define BM25_B  0.75

/* ── LEB128 varint helpers ────────────────────────────────────────────────── */

static inline bool read_varint(const unsigned char *buf, size_t len,
                               size_t *pos, uint64_t *out) {
    uint64_t v = 0u;
    unsigned shift = 0u;
    size_t p = *pos;
    while (p < len && shift < 64u) {
        unsigned char b = buf[p++];
        v |= (uint64_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0u) {
            *pos = p;
            *out = v;
            return true;
        }
        shift += 7u;
    }
    return false;
}

static inline size_t write_varint(unsigned char *out, uint64_t v) {
    size_t n = 0u;
    while (v >= 0x80u) {
        out[n++] = (unsigned char)((v & 0x7Fu) | 0x80u);
        v >>= 7u;
    }
    out[n++] = (unsigned char)v;
    return n;
}

/* ── PV01 delta-varint list codec ─────────────────────────────────────────── */

/* Every item takes at least one byte, or two with a separate payload. A larger
 * count is damage, and must not size an allocation. */
static bool list_open(const unsigned char *bytes, size_t len, size_t *pos, uint32_t *count) {
    if (!bytes || len < 2u || bytes[0] > 3u)
        return false;
    uint64_t items = 0u;
    *pos = 1u;
    if (!read_varint(bytes, len, pos, &items) || items > UINT32_MAX ||
        items > (len - *pos) / (bytes[0] == 2u ? 2u : 1u))
        return false;
    *count = (uint32_t)items;
    return true;
}

bool cetta_delta_count(const unsigned char *bytes, size_t len, uint32_t *count_out) {
    size_t pos;
    return count_out && list_open(bytes, len, &pos, count_out);
}

bool cetta_delta_pack(uint8_t flags, const uint32_t *ids, const uint32_t *payloads,
                      size_t count, unsigned char **out_bytes, size_t *out_len) {
    if (!out_bytes || !out_len || flags > 3u)
        return false;
    *out_bytes = NULL;
    *out_len = 0u;
    if (count > 0u && !ids)
        return false;
    if (count > 0u && flags > 0u && !payloads)
        return false;
    if (count > UINT32_MAX)
        return false;

    /* Upper bound: 1 byte flags + 5 bytes count + up to 12 bytes/item. */
    if (count > (SIZE_MAX - 16u) / 12u)
        return false;
    size_t cap = 16u + count * 12u;
    unsigned char *buf = malloc(cap);
    if (!buf)
        return false;

    size_t pos = 0u;
    buf[pos++] = flags;
    pos += write_varint(buf + pos, (uint64_t)count);

    uint32_t prev = 0u;
    for (size_t i = 0u; i < count; i++) {
        uint32_t id = ids[i];
        if (i > 0u && (flags == 3u ? id <= prev : id < prev)) {
            free(buf);
            return false;
        }
        uint32_t delta = (i == 0u) ? id : (id - prev);
        prev = id;
        if (flags == 0u) {
            pos += write_varint(buf + pos, delta);
        } else if (flags == 1u) {
            uint64_t combined = ((uint64_t)delta << 1u) | (uint64_t)(payloads[i] & 1u);
            pos += write_varint(buf + pos, combined);
        } else if (flags == 3u) {
            if (payloads[i] > 3u) {
                free(buf);
                return false;
            }
            uint64_t combined = ((uint64_t)delta << 2u) | (uint64_t)(payloads[i] & 3u);
            pos += write_varint(buf + pos, combined);
        } else {
            pos += write_varint(buf + pos, delta);
            pos += write_varint(buf + pos, payloads[i]);
        }
    }

    *out_bytes = buf;
    *out_len = pos;
    return true;
}

bool cetta_delta_unpack(const unsigned char *bytes, size_t len, size_t limit,
                        uint32_t **ids_out, uint32_t **payloads_out,
                        uint32_t *total_count_out, size_t *decoded_out) {
    if (!ids_out || !payloads_out || !total_count_out || !decoded_out)
        return false;
    *ids_out = NULL;
    *payloads_out = NULL;
    *total_count_out = 0u;
    *decoded_out = 0u;

    size_t pos;
    if (!list_open(bytes, len, &pos, total_count_out))
        return false;
    uint8_t flags = bytes[0];
    size_t want = limit < *total_count_out ? limit : *total_count_out;
    if (want == 0u)
        return true;

    uint32_t *ids = malloc(want * sizeof(*ids));
    uint32_t *payloads = malloc(want * sizeof(*payloads));
    if (!ids || !payloads) {
        free(ids);
        free(payloads);
        return false;
    }

    uint32_t prev = 0u;
    for (size_t i = 0u; i < want; i++) {
        uint64_t v = 0u, p = 0u;
        if (!read_varint(bytes, len, &pos, &v)) {
            free(ids);
            free(payloads);
            return false;
        }
        uint64_t delta;
        if (flags == 0u) {
            delta = v;
            p = 0u;
        } else if (flags == 1u) {
            p = v & 1u;
            delta = v >> 1u;
        } else if (flags == 3u) {
            p = v & 3u;
            delta = v >> 2u;
            if (i > 0u && delta == 0u) {
                free(ids);
                free(payloads);
                return false;
            }
        } else {
            delta = v;
            if (!read_varint(bytes, len, &pos, &p) || p > UINT32_MAX) {
                free(ids);
                free(payloads);
                return false;
            }
        }
        uint64_t cur = (i == 0u) ? delta : ((uint64_t)prev + delta);
        if (cur > UINT32_MAX) {
            free(ids);
            free(payloads);
            return false;
        }
        prev = (uint32_t)cur;
        ids[i] = prev;
        payloads[i] = (uint32_t)p;
    }

    *ids_out = ids;
    *payloads_out = payloads;
    *decoded_out = want;
    return true;
}

/* ── Search ───────────────────────────────────────────────────────────────── */

/* One word's list, read in document order. */
typedef struct {
    const unsigned char *data;
    unsigned char *owned;
    size_t len, pos;
    uint32_t left, doc, payload;
} Word;

/* The words that begin with a search term: a heap on their next document. */
typedef struct {
    Word *words;
    size_t count, cap;
    uint64_t postings;
    double idf;
} Term;

static bool compute_prefix_upper(const unsigned char *lo, size_t lo_len,
                                 unsigned char *hi_out, size_t *hi_len_out) {
    size_t n = lo_len;
    while (n > 0u && lo[n - 1u] == 0xFFu)
        n--;
    if (n == 0u)
        return false;
    memcpy(hi_out, lo, n);
    hi_out[n - 1u]++;
    *hi_len_out = n;
    return true;
}

static inline double bm25_idf(uint64_t total_docs, uint64_t df) {
    double n = total_docs > 0u ? (double)total_docs : 1.0;
    double d = (double)df;
    double ratio = (n - d + 0.5) / (d + 0.5);
    if (ratio < 0.0)
        ratio = 0.0;
    return log(ratio + 1.0);
}

static inline double bm25_score(double idf, uint32_t payload, const double w[4]) {
    double tf = w[0] * (double)(payload & 3u)
              + w[1] * (double)((payload >> 2u) & 3u)
              + w[2] * (double)((payload >> 4u) & 3u)
              + w[3] * (double)((payload >> 6u) & 3u);
    if (tf <= 0.0)
        return 0.0;
    uint32_t dl_q = (payload >> 8u) & 0xFFu;
    double dl_ratio = dl_q > 0u ? ((double)dl_q / 16.0) : 1.0;
    double denom = tf + BM25_K1 * (1.0 - BM25_B + BM25_B * dl_ratio);
    return idf * (tf * (BM25_K1 + 1.0)) / denom;
}

static CettaDiskStatus word_next(Word *w) {
    uint64_t delta = 0u, payload = 0u;
    if (!w->left)
        return CETTA_DISK_END;
    if (!read_varint(w->data, w->len, &w->pos, &delta) ||
        !read_varint(w->data, w->len, &w->pos, &payload) ||
        delta > UINT32_MAX - w->doc || payload > UINT32_MAX)
        return CETTA_DISK_CORRUPT;
    w->left--;
    w->doc += (uint32_t)delta;
    w->payload = (uint32_t)payload;
    return CETTA_DISK_OK;
}

static void sift(Word *heap, size_t count, size_t at) {
    Word moved = heap[at];
    for (size_t child; (child = 2u * at + 1u) < count; at = child) {
        if (child + 1u < count && heap[child + 1u].doc < heap[child].doc)
            child++;
        if (heap[child].doc >= moved.doc)
            break;
        heap[at] = heap[child];
    }
    heap[at] = moved;
}

/* Move the first word past its document, to `doc` or beyond. */
static CettaDiskStatus term_step(Term *t, uint32_t doc) {
    Word *first = &t->words[0];
    CettaDiskStatus st;
    do
        st = word_next(first);
    while (st == CETTA_DISK_OK && first->doc < doc);
    if (st == CETTA_DISK_END) {
        free(first->owned);
        *first = t->words[--t->count];
        st = CETTA_DISK_OK;
    }
    if (t->count > 1u)
        sift(t->words, t->count, 0u);
    return st;
}

static void term_free(Term *t) {
    for (size_t i = 0u; i < t->count; i++)
        free(t->words[i].owned);
    free(t->words);
}

static CettaDiskStatus term_open(const CettaDiskStoreView *view, CettaDiskBytes prefix,
                                 CettaDiskBytes text, uint64_t total_docs, Term *t) {
    if (text.size > SIZE_MAX - prefix.size)
        return CETTA_DISK_INVALID;
    size_t len = prefix.size + text.size, upper_len = 0u;
    unsigned char *lower = malloc(len), *upper = malloc(len);
    CettaDiskStoreCursor *cursor = NULL;
    CettaDiskStatus st = CETTA_DISK_NOMEM;
    if (lower && upper) {
        if (prefix.size)
            memcpy(lower, prefix.data, prefix.size);
        memcpy(lower + prefix.size, text.data, text.size);
        bool bounded = compute_prefix_upper(lower, len, upper, &upper_len);
        st = cetta_disk_store_cursor_open_range(view, &(CettaDiskBytes){lower, len}, false,
            bounded ? &(CettaDiskBytes){upper, upper_len} : NULL, &cursor);
    }
    free(lower);
    free(upper);
    while (st == CETTA_DISK_OK) {
        CettaDiskBuffer key = {0};
        CettaDiskStoreBlob blob = {0};
        st = cetta_disk_store_cursor_next(cursor, &key, &blob);
        cetta_disk_buffer_free(&key);
        if (st != CETTA_DISK_OK)
            break;
        if (t->count == t->cap) {
            size_t cap = t->cap ? t->cap * 2u : 8u;
            Word *grown = realloc(t->words, cap * sizeof(*grown));
            if (!grown) {
                st = CETTA_DISK_NOMEM;
                break;
            }
            t->words = grown;
            t->cap = cap;
        }
        Word w = {.len = (size_t)blob.size};
        CettaDiskBytes mapped;
        if (cetta_disk_store_blob_mmap_view(view, blob, &mapped)) {
            w.data = mapped.data;
        } else {
            size_t got = 0u;
            w.data = w.owned = malloc(w.len ? w.len : 1u);
            st = w.owned ? cetta_disk_store_blob_read(view, blob, 0u, w.owned, w.len, &got) : CETTA_DISK_NOMEM;
        }
        if (st == CETTA_DISK_OK && (!list_open(w.data, w.len, &w.pos, &w.left) || w.data[0] != 2u))
            st = CETTA_DISK_CORRUPT;
        uint32_t postings = w.left;
        if (st == CETTA_DISK_OK && postings)
            st = word_next(&w);
        if (st == CETTA_DISK_OK && postings) {
            t->words[t->count++] = w;
            t->postings += postings;
        } else {
            free(w.owned);
        }
    }
    cetta_disk_store_cursor_close(cursor);
    for (size_t i = t->count / 2u; i-- > 0u;)
        sift(t->words, t->count, i);
    t->idf = bm25_idf(total_docs, t->postings < total_docs ? t->postings : total_docs);
    return st == CETTA_DISK_END ? CETTA_DISK_OK : st;
}

static int by_postings(const void *a, const void *b) {
    uint64_t x = ((const Term *)a)->postings, y = ((const Term *)b)->postings;
    return (x > y) - (x < y);
}

static int by_rank(const void *a, const void *b) {
    const CettaBm25Hit *x = a, *y = b;
    if (x->score != y->score)
        return x->score > y->score ? -1 : 1;
    return (x->doc_id > y->doc_id) - (x->doc_id < y->doc_id);
}

/* The best `limit` hits: a full buffer is sorted and cut back to them. */
typedef struct {
    CettaBm25Hit *hits;
    size_t len, cap, limit;
    bool cut;
} Best;

static bool best_add(Best *b, CettaBm25Hit hit) {
    if (!b->limit || (b->cut && by_rank(&hit, &b->hits[b->limit - 1u]) > 0))
        return true;
    if (b->len == b->cap && b->cap / 2u >= b->limit) {
        qsort(b->hits, b->len, sizeof(*b->hits), by_rank);
        b->len = b->limit;
        b->cut = true;
    } else if (b->len == b->cap) {
        size_t cap = b->cap ? b->cap * 2u : 64u;
        CettaBm25Hit *grown = realloc(b->hits, cap * sizeof(*grown));
        if (!grown)
            return false;
        b->hits = grown;
        b->cap = cap;
    }
    b->hits[b->len++] = hit;
    return true;
}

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
        size_t *total_matched_out) {
    if (!hits_out || !hits_len_out || !total_matched_out)
        return CETTA_DISK_INVALID;
    *hits_out = NULL;
    *hits_len_out = 0u;
    *total_matched_out = 0u;
    if (!view || !weights || (text_count && !texts))
        return CETTA_DISK_INVALID;
    Term *terms = calloc(text_count ? text_count : 1u, sizeof(*terms));
    if (!terms)
        return CETTA_DISK_NOMEM;

    CettaDiskStatus st = CETTA_DISK_OK;
    size_t count = 0u, total = 0u;
    bool more = true;
    for (size_t i = 0u; st == CETTA_DISK_OK && more && i < text_count; i++) {
        if (!texts[i].size)
            continue;
        Term *t = &terms[count++];
        st = term_open(view, prefix, texts[i], total_docs, t);
        more = t->count > 0u;
    }
    qsort(terms, count, sizeof(*terms), by_postings);

    /* Every term moves on to the next document that all of them may have. */
    Best best = {.limit = limit};
    uint64_t doc = 0u;
    more = more && count > 0u;
    while (st == CETTA_DISK_OK && more) {
        size_t agreed = 0u;
        while (st == CETTA_DISK_OK && more && agreed < count) {
            Term *t = &terms[agreed];
            if (t->words[0].doc < doc) {
                st = term_step(t, (uint32_t)doc);
                more = t->count > 0u;
            } else if (t->words[0].doc > doc) {
                doc = t->words[0].doc;
                agreed = 0u;
            } else {
                agreed++;
            }
        }
        if (st != CETTA_DISK_OK || !more)
            break;
        CettaBm25Hit hit = {.doc_id = (uint32_t)doc++};
        for (size_t i = 0u; st == CETTA_DISK_OK && i < count; i++) {
            Term *t = &terms[i];
            double score = 0.0;
            while (st == CETTA_DISK_OK && t->count && t->words[0].doc == hit.doc_id) {
                double s = bm25_score(t->idf, t->words[0].payload, weights);
                if (s > score)
                    score = s;
                st = term_step(t, hit.doc_id);
            }
            hit.score += score;
            more = more && t->count > 0u;
        }
        total++;
        if (st == CETTA_DISK_OK && !best_add(&best, hit))
            st = CETTA_DISK_NOMEM;
    }
    for (size_t i = 0u; i < count; i++)
        term_free(&terms[i]);
    free(terms);
    if (st != CETTA_DISK_OK) {
        free(best.hits);
        return st;
    }
    if (best.len)
        qsort(best.hits, best.len, sizeof(*best.hits), by_rank);
    *hits_out = best.hits;
    *hits_len_out = best.len < limit ? best.len : limit;
    *total_matched_out = total;
    return CETTA_DISK_OK;
}
