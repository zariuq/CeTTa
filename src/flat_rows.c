#include "flat_rows.h"
#include "native/mam/cetta_mam_occurrences.h"

#include <stdlib.h>
#include <string.h>

/* MORK reserves the 17-byte 0xff-initiated number for an out-of-line
 * symbol. Such a number cannot be read as a short spelling. */
static bool inline_symbol(const CettaSpaceFileField *field) {
    return field->length && field->length < 64 && field->bytes &&
           !(field->length == 17 && (unsigned char)field->bytes[0] == 255);
}

static bool append_field(unsigned char *key, size_t *len, CettaSpaceFileField field) {
    if (!inline_symbol(&field)) return false;
    key[(*len)++] = (unsigned char)(192 + field.length);
    memcpy(key + *len, field.bytes, field.length);
    *len += field.length;
    return true;
}

bool cetta_mork_record(const CettaSpaceFileField *fields, uint32_t n,
                       unsigned char key[CETTA_MORK_ROW_BYTES], size_t *length) {
    if ((!fields && n) || n > 63 || !key || !length) return false;
    *length = 1;
    key[0] = (unsigned char)n;
    for (uint32_t i = 0; i < n; ++i)
        if (!append_field(key, length, fields[i])) return false;
    return true;
}

/* Return borrowed fields. The initial validation checks every byte. */
static bool field_next(CettaActBytes key, size_t *at, CettaSpaceFileField *field) {
    if (*at >= key.size || key.data[*at] <= 192) return false;
    uint32_t n = key.data[(*at)++] - 192;
    if (n > key.size - *at) return false;
    *field = (CettaSpaceFileField){(const char *)key.data + *at, n};
    *at += n;
    return inline_symbol(field);
}

typedef struct {
    CettaSpaceFileAdmit admit;
    void *context;
} Policy;

static bool admit_key(CettaActBytes key, uint64_t value, void *ctx) {
    const Policy *policy = ctx;
    if (value || !key.size || key.data[0] > 63) return false;
    size_t at = 1;
    CettaSpaceFileField head = {0}, other;
    for (uint32_t i = 0; i < key.data[0]; ++i)
        if (!field_next(key, &at, i ? &other : &head)) return false;
    return at == key.size && (!policy->admit ||
        policy->admit(key.data[0] ? &head : NULL, key.data[0], policy->context));
}

bool cetta_flat_rows_open(CettaFlatRows *source, const char *path, CettaSpaceFileAdmit admit,
                          void *context, const char **error) {
    *source = (CettaFlatRows){0};
    CettaActTree *tree = NULL;
    CettaActStatus status = cetta_act_open(path, &tree);
    if (status != CETTA_ACT_OK) {
        source->records = cetta_space_file_open_facts(path, admit, context, error);
        return source->records != NULL;
    }
    Policy policy = {admit, context};
    /* The stride only controls the space/time trade-off. Ordinals and
     * all admissible queries are independent of this choice. */
    status = cetta_act_directory(tree, 64, admit_key, &policy, &source->paths);
    cetta_act_release(tree);
    if (error) *error = status == CETTA_ACT_OK ? NULL :
        status == CETTA_ACT_UNSUPPORTED ? "expected flat MORK symbol facts of value zero" :
        cetta_act_status_name(status);
    return status == CETTA_ACT_OK;
}

void cetta_flat_rows_close(CettaFlatRows *source) {
    cetta_space_file_close(source->records);
    cetta_act_directory_free(source->paths);
    *source = (CettaFlatRows){0};
}

uint64_t cetta_flat_rows_size(const CettaFlatRows *source) {
    return source->records ? cetta_space_file_fact_count(source->records)
                           : cetta_act_directory_count(source->paths);
}

void cetta_flat_rows_return(CettaRowLoan *loan) {
    if (loan->fields != loan->local) free(loan->fields);
    cetta_act_cursor_close(loan->owner);
    loan->owner = NULL;
    loan->fields = NULL;
}

bool cetta_flat_rows_get(const CettaFlatRows *source, CettaRowRef row, CettaRowLoan *out) {
    out->fields = out->local;
    out->owner = NULL;
    CettaMamPlace place = cetta_space_file_place(row.index);
    if (source->paths) {
        /* A scan already holds this key. Only random access needs a
         * separate cursor to recover the row from its absolute rank. */
        if (!row.key.size) {
            uint64_t value;
            if (cetta_act_select(source->paths, row.index, &out->owner) != CETTA_ACT_OK ||
                cetta_act_cursor_next(out->owner, &row.key, &value) != CETTA_ACT_OK) goto failed;
        }
        if (!row.key.size || row.key.data[0] > 63) goto failed;
        out->length = row.key.data[0];
    } else if (!cetta_space_file_place_arity(source->records, place, &out->length))
        goto failed;
    if (out->length > sizeof(out->local) / sizeof(*out->local)) {
        out->fields = calloc(out->length, sizeof(*out->fields));
        if (!out->fields) goto failed;
    }
    if (source->paths) {
        size_t at = 1;
        for (uint32_t i = 0; i < out->length; ++i)
            if (!field_next(row.key, &at, out->fields + i)) goto failed;
        if (at != row.key.size) goto failed;
    } else if (!cetta_space_file_place_fields(source->records, place, out->fields,
                                               out->length, &out->length)) goto failed;
    return true;
failed:
    cetta_flat_rows_return(out);
    return false;
}

/* Arity and the initial run of fixed arguments are a literal byte prefix.
 * A later rigid column is a residual filter on borrowed fields. */
static bool paths_begin(const CettaFlatRows *source, const CettaRowProjection *q,
                        const CettaSpaceFileMask *mask, CettaRowCursor *out) {
    out->paths.query = *q;
    out->paths.mask = mask;
    if (!q->fixed) {
        out->paths.end = out->offer = cetta_flat_rows_size(source);
        return true;
    }
    if (q->arity > 63) return true;
    unsigned char key[CETTA_MORK_ROW_BYTES];
    size_t len = 1;
    key[0] = (unsigned char)q->arity;
    for (uint32_t i = 0; i < q->n; ++i) {
        if (q->cols[i] >= q->arity || !inline_symbol(&q->fields[i])) return true;
        if (q->cols[i] == out->paths.covered) {
            if (!append_field(key, &len, q->fields[i])) return false;
            ++out->paths.covered;
        }
    }
    if (cetta_act_prefix_range(source->paths, (CettaActBytes){key,len},
                                &out->paths.pos, &out->paths.end) != CETTA_ACT_OK)
        return false;
    out->offer = out->paths.end - out->paths.pos;
    return true;
}

bool cetta_flat_rows_scan(const CettaFlatRows *source, const CettaRowProjection *q,
                          const CettaSpaceFileMask *mask, bool ordered, CettaRowCursor *out) {
    *out = (CettaRowCursor){.source = source};
    if (q->n > CETTA_SPACE_FILE_MAX_ORDER_WIDTH ||
        (q->links.width && (!q->fixed || q->links.width != q->arity))) return false;
    for (uint32_t i = 1; i < q->n; ++i)
        if (q->cols[i] <= q->cols[i-1]) return false;
    if (source->paths)
        return cetta_mam_columns_valid(&q->links, q->arity) && paths_begin(source, q, mask, out);
    if (!cetta_space_file_select(source->records, q->cols, q->fields, q->n,
                                 &q->links, ordered, mask, &out->records))
        return false;
    return cetta_space_file_visible_cursor_file_upper_bound(&out->records, &out->offer);
}

/* Equalities on a MORK path compare the complete length-tagged fields.
 * A prefix fixed by the directory can still contain the first copy. */
static bool residual(CettaActBytes key, const CettaRowProjection *q, uint32_t bound,
                     CettaSpaceFileColumns *projection) {
    if (projection && projection->arity != key.data[0]) return false;
    uint64_t wanted = projection ? projection->wanted : 0u;
    if (!wanted && bound == q->n && !q->links.width) return true;
    uint16_t start[CETTA_MAM_COLUMN_LIMIT];
    size_t at = 1;
    for (uint32_t col = 0; col < key.data[0]; ++col) {
        size_t begin = at;
        CettaSpaceFileField field;
        if (!field_next(key, &at, &field)) return false;
        if (q->links.width) {
            uint32_t first = q->links.prior[col];
            if (first) {
                size_t prev = start[first - 1u];
                if (key.data[prev] != key.data[begin] ||
                    memcmp(key.data + prev + 1, field.bytes, field.length)) return false;
            }
            start[col] = (uint16_t)begin;
        }
        if (bound < q->n && col == q->cols[bound]) {
            const CettaSpaceFileField *want = q->fields + bound++;
            if (field.length != want->length || memcmp(field.bytes, want->bytes, field.length))
                return false;
        }
        if (wanted & 1u) projection->fields[col] = field;
        wanted >>= 1;
        if (!wanted && bound == q->n && !q->links.width) return true;
    }
    return !wanted && bound == q->n;
}

CettaRowStep cetta_flat_rows_next(CettaRowCursor *c, CettaRowRef *out,
                                   CettaSpaceFileColumns *projection) {
    if (c->source->records) {
        CettaSpaceFileVisibleItem row;
        if (!cetta_space_file_selected_next(&c->records, &row, projection)) return CETTA_ROW_END;
        *out = (CettaRowRef){.index = row.index};
        return CETTA_ROW_ITEM;
    }
    while (c->paths.pos < c->paths.end) {
        if (!c->paths.walk && cetta_act_select(c->source->paths, c->paths.pos,
                                               &c->paths.walk) != CETTA_ACT_OK)
            return CETTA_ROW_FAILED;
        uint64_t value;
        if (cetta_act_cursor_next(c->paths.walk, &out->key, &value) != CETTA_ACT_OK)
            return CETTA_ROW_FAILED;
        out->index = c->paths.pos++;
        if (cetta_space_file_mask_hides(c->paths.mask, out->index) ||
            !residual(out->key, &c->paths.query, c->paths.covered, projection)) continue;
        return CETTA_ROW_ITEM;
    }
    return CETTA_ROW_END;
}

bool cetta_flat_rows_clone(const CettaRowCursor *src, CettaRowCursor *dst) {
    *dst = *src;
    if (src->source->records)
        return cetta_space_file_visible_cursor_clone(&src->records, &dst->records);
    return !src->paths.walk ||
        cetta_act_cursor_clone(src->paths.walk, false, &dst->paths.walk) == CETTA_ACT_OK;
}

void cetta_flat_rows_end(CettaRowCursor *c) {
    if (!c->source) return;
    if (c->source->records) cetta_space_file_visible_cursor_close(&c->records);
    else cetta_act_cursor_close(c->paths.walk);
    c->source = NULL;
}

size_t cetta_flat_rows_cursor_bytes(const CettaRowCursor *c) {
    if (c->source->paths) return cetta_act_cursor_bytes(c->paths.walk);
    if (!c->records.heap || c->records.heap == c->records.inline_heap) return 0;
    return c->records.heap_len * sizeof(uint64_t);
}

bool cetta_flat_rows_count(const CettaFlatRows *source, const CettaRowProjection *q,
                           uint64_t end, const CettaSpaceFileMask *mask,
                           uint64_t *count, uint64_t *examined) {
    if (!q->fixed || q->arity > UINT32_MAX || end > cetta_flat_rows_size(source))
        return false;
    if (source->records && !q->links.width)
        return cetta_space_file_count(source->records, end, (uint32_t)q->arity,
                                       q->cols, q->fields, q->n, mask, count, examined);
    CettaRowCursor rows;
    if (!cetta_flat_rows_scan(source, q, mask, false, &rows)) return false;
    *count = 0;
    *examined = 0;
    if (source->paths) {
        if (end < rows.paths.end) rows.paths.end = end;
        if (rows.paths.end <= rows.paths.pos) return true;
    }
    if (source->paths && !q->links.width && q->n == rows.paths.covered &&
        (!mask || (!mask->is_blocked && !mask->blocked_bits))) {
        *count = rows.paths.end - rows.paths.pos;
        if (mask && mask->blocked_sorted) {
            CettaMamHoles holes = {mask->blocked_sorted, mask->blocked_sorted_count};
            *count -= cetta_mam_holes_before(holes, rows.paths.end) -
                      cetta_mam_holes_before(holes, rows.paths.pos);
        }
        return true;
    }
    *examined = source->paths ? rows.paths.end - rows.paths.pos : rows.offer;
    CettaRowRef row;
    CettaRowStep step;
    while ((step = cetta_flat_rows_next(&rows, &row, NULL)) == CETTA_ROW_ITEM)
        if (row.index < end) ++*count;
    cetta_flat_rows_end(&rows);
    return step == CETTA_ROW_END;
}
