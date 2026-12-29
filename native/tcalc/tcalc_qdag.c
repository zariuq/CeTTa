/* TCTERM01 carries the expression DAG and optional occurrence spellings as
 * two separate Q-DAG sorts. An abstraction has one body, a bound variable
 * has an index. Neither uses the local id or the spelling of a binder. */
#include "tcalc_qdag.h"
#include "tcalc_binder.h"
#include "tcalc_memory.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "reference/tcalc_binder_name.h"
#include "../mam/cetta_qdag_plan.h"

enum { TERMS, SPELLINGS, SORTS };
enum {
    SYMBOL = 1, STRING, NATURAL, NEGATIVE, LARGE, TUPLE, LAMBDA, BOUND, APPLY, QUOTE, DROP, REF,
    SPELL = 0x10, ABSENT, SPELL_REF,
    SAVE = 0x80
};
static const uint8_t profile[32] = "TCTERM01";

static bool ordinary(const TcTerms *terms) {
    return tc_has_item_offsets(terms) && !terms->failed && !terms->digits && !terms->integer_marks;
}

/* Private heads never occur as atoms on the wire. These are exactly the
 * ports of a native binding form, omitting both its mark and the integer
 * field of an index. */
static unsigned instruction(const TcTerms *t, TcTerm id, const uint32_t **items, uint32_t *count) {
    *count = 0;
    switch (tc_kind(t, id)) {
    case TC_SYMBOL: return SYMBOL;
    case TC_STRING: return STRING;
    case TC_INTEGER: return tc_value(t, id) < 0 ? NEGATIVE : NATURAL;
    case TC_BIG_INTEGER: return LARGE;
    case TC_EXPRESSION: break;
    default: return 0; /* unknown, local, private mark or run-local issued name */
    }
    uint32_t n = tc_length(t, id);
    if (!n) return TUPLE;
    *items = t->item + t->node[id].start;
    *count = n;
    TcBinderTag tag = tc_binder_tag(t, id);
    if (tag == TC_SYNTAX) return TUPLE;
    ++*items;
    --*count;
    if (tag == TC_BINDER_APPLY) return n >= 2 ? APPLY : 0;
    if (n != 2) return 0;
    switch (tag) {
    case TC_BINDER_LAMBDA: return LAMBDA;
    case TC_BINDER_QUOTE: return QUOTE;
    case TC_BINDER_DROP: return DROP;
    case TC_BINDER_INDEX: {
        TcTerm index = **items;
        *count = 0;
        return tc_kind(t, index) == TC_INTEGER && (uint64_t)tc_value(t, index) <= UINT32_MAX ? BOUND : 0;
    }
    default: return 0;
    }
}

static bool term_parts(const void *data, uint32_t id, const uint32_t **items, uint32_t *count) {
    const TcTerms *t = data;
    return id < t->nodes && instruction(t, id, items, count);
}

static bool label_parts(const void *data, uint32_t id, const uint32_t **items, uint32_t *count) {
    const TcTerms *t = data;
    if (id >= t->labels_len || t->labels_len - id < 2) return false;
    *count = t->labels[id];
    if (*count > t->labels_len - id - 2 || t->labels[id + 1] >= t->labels_len) return false;
    *items = t->labels + id + 2;
    for (uint32_t i = 0; i < *count; ++i)
        if ((*items)[i] >= id) return false;
    return true;
}

static void put_number(CettaQdagFrameWriter *out, uint64_t n) {
    uint8_t bytes[10];
    size_t width = cetta_qdag_put_uleb(bytes, n);
    cetta_qdag_fw_put(out, bytes, width);
}

static void put_bytes(CettaQdagFrameWriter *out, const char *text, size_t length) {
    put_number(out, length);
    cetta_qdag_fw_put(out, text, length);
}

static bool put_term(CettaQdagFrameWriter *out, const void *data, uint32_t id, bool save) {
    const TcTerms *t = data;
    const uint32_t *items = NULL;
    uint32_t count;
    unsigned op = instruction(t, id, &items, &count);
    uint8_t byte = (uint8_t)(op | (save ? SAVE : 0));
    cetta_qdag_fw_put(out, &byte, 1);
    switch (op) {
    case SYMBOL: case STRING: case LARGE: {
        size_t length;
        const char *text = tc_bytes(t, id, &length);
        put_bytes(out, text, length);
        break;
    }
    case NEGATIVE: put_number(out, (uint64_t)(-1 - tc_value(t, id))); break;
    case NATURAL: put_number(out, (uint64_t)tc_value(t, id)); break;
    case BOUND: put_number(out, (uint64_t)tc_value(t, *items)); break;
    case TUPLE: case APPLY: put_number(out, count); break;
    default: break;
    }
    return op && out->ok;
}

/* A named binder ends in a dot. An explicit native binder such as lam
 * retains its original head, which the printer handles separately. */
static bool valid_label(const char *text, size_t length) {
    return !length || (!memchr(text, 0, length) &&
                       (text[length - 1] != '.' || tr_binder_head(text, length)));
}

static bool put_label(CettaQdagFrameWriter *out, const void *data, uint32_t id, bool save) {
    const TcTerms *t = data;
    uint8_t byte = (uint8_t)((id ? SPELL : ABSENT) | (save ? SAVE : 0));
    cetta_qdag_fw_put(out, &byte, 1);
    if (id) {
        uint32_t offset = t->labels[id + 1];
        const char *text = offset ? (const char *)(t->labels + offset) : "";
        size_t length = strlen(text);
        if (!valid_label(text, length)) return false;
        put_bytes(out, text, length);
        put_number(out, t->labels[id]);
    }
    return out->ok;
}

bool tc_qdag_write(TcTerms *source, TcTerm root, TcSpelling occurrence, FILE *out) {
    if (!ordinary(source) || !out || tc_locally_closed(source, root) != TC_DECIDED_ADMITTED) return false;
    CettaQdagPlan plans[SORTS] = {0};
    bool ok = cetta_qdag_plan(&plans[TERMS], root, term_parts, source) &&
              (!occurrence || cetta_qdag_plan(&plans[SPELLINGS], occurrence, label_parts, source));
    if (ok) {
        CettaQdagHeader h = {.version = CETTA_QDAG_VERSION, .nsorts = SORTS};
        memcpy(h.profile_id, profile, sizeof profile);
        uint64_t records = 0;
        for (int i = 0; i < SORTS; ++i) {
            h.max_stack[i] = plans[i].max_stack;
            h.max_slots[i] = plans[i].max_slots;
            records += plans[i].count;
        }
        CettaQdagFrameWriter writer;
        ok = cetta_qdag_fw_open(&writer, out, &h, CETTA_QDAG_DEFAULT_FRAME_BYTES) &&
             cetta_qdag_emit(&plans[TERMS], &writer, REF, put_term, source) &&
             cetta_qdag_emit(&plans[SPELLINGS], &writer, SPELL_REF, put_label, source);
        ok = cetta_qdag_fw_close(&writer, records) && ok && !ferror(out);
    }
    for (int i = 0; i < SORTS; ++i) cetta_qdag_plan_free(&plans[i]);
    return ok;
}

/* Accept a single framed value, including on a non-seekable input. Read
 * only the bytes actually delivered. No allocation uses an unverified
 * frame size, record count, arity or atom length. */
static bool payload(FILE *in, CettaQdagFrameReader *frames) {
    uint8_t buffer[16384];
    for (;;) {
        size_t n = fread(buffer, 1, sizeof buffer, in);
        if (ferror(in) || cetta_qdag_fr_feed(frames, buffer, n, feof(in) != 0) != CETTA_QDAG_FR_OK)
            return false;
        CettaQdagFrameStatus status;
        do status = cetta_qdag_fr_pump(frames);
        while (status == CETTA_QDAG_FR_OK);
        if (status == CETTA_QDAG_FR_DONE)
            return frames->pay_len && fgetc(in) == EOF && !ferror(in);
        if (status != CETTA_QDAG_FR_NEED_INPUT || !n) return false;
    }
}

typedef struct {
    const uint8_t *at, *end;
    uint32_t *items;
    size_t room;
} Input;

static bool read_count(Input *input, uint32_t *out) {
    uint64_t n;
    if (cetta_qdag_get_uleb(&input->at, input->end, true, &n) || n > UINT32_MAX) return false;
    *out = (uint32_t)n;
    return true;
}

static const char *read_bytes(Input *input, uint32_t *n) {
    if (!read_count(input, n) || *n > (size_t)(input->end - input->at)) return NULL;
    const char *text = (const char *)input->at;
    input->at += *n;
    return text;
}

static bool operands(Input *input, CettaQdagSort *sort, uint32_t n) {
    if (n > sort->sp) return false;
    if (n > input->room) {
        uint32_t *more = tc_memory(input->items, n, sizeof *more);
        if (!more) return false;
        input->items = more;
        input->room = n;
    }
    while (n) {
        void *item;
        if (!cetta_qdag_pop(sort, &item)) return false;
        input->items[--n] = (uint32_t)(uintptr_t)item;
    }
    return true;
}

static uint32_t produce(Input *input, CettaQdagSort *sort, TcTerms *terms, unsigned op) {
    uint32_t n;
    switch (op) {
    case SYMBOL: case STRING: case LARGE: case SPELL: {
        const char *text = read_bytes(input, &n);
        if (!text) return 0;
        if (op == SYMBOL) return tc_symbol(terms, text, n);
        if (op == STRING) return tc_string(terms, text, n);
        if (op == LARGE) {
            TcTerm big = tc_number(terms, text, n);
            size_t length;
            if (!big || tc_kind(terms, big) != TC_BIG_INTEGER) return 0;
            (void)tc_bytes(terms, big, &length);
            return length == n ? big : 0;
        }
        uint32_t arity;
        if (!valid_label(text, n) || !read_count(input, &arity) || !operands(input, sort, arity)) return 0;
        return tc_spell(terms, 0, text, n, input->items, arity);
    }
    case NEGATIVE: case NATURAL: {
        uint64_t value;
        if (cetta_qdag_get_uleb63(&input->at, input->end, true, &value)) return 0;
        return tc_integer(terms, op == NEGATIVE ? -1 - (int64_t)value : (int64_t)value);
    }
    case BOUND: {
        if (!read_count(input, &n)) return 0;
        TcTerm index = tc_integer(terms, n);
        return index ? tc_binding_form(terms, TC_BINDER_INDEX, &index, 1) : 0;
    }
    case TUPLE: case APPLY: case LAMBDA: case QUOTE: case DROP: {
        n = 1;
        if ((op == TUPLE || op == APPLY) && !read_count(input, &n)) return 0;
        if (!operands(input, sort, n)) return 0;
        if (op == TUPLE) {
            /* The ordinary constructor can splice a receiver's clause
             * suffix. A stored value already has its final ports. */
            const TcTerm empty = 0;
            TcTerm tuple = tc_expression(terms, n ? input->items : &empty, n);
            if (!tuple || tc_length(terms, tuple) != n) return 0;
            for (uint32_t i = 0; i < n; ++i)
                if (tc_item(terms, tuple, i) != input->items[i]) return 0;
            return tuple;
        }
        if (!n) return 0;
        TcBinderTag tag = op == APPLY ? TC_BINDER_APPLY : op == LAMBDA ? TC_BINDER_LAMBDA :
                          op == QUOTE ? TC_BINDER_QUOTE : TC_BINDER_DROP;
        TcTerm term = tc_binding_form(terms, tag, input->items, n);
        return term && tc_binder_tag(terms, term) == tag ? term : 0;
    }
    default: return 0;
    }
}

static uint32_t decode(const CettaQdagFrameReader *frames, TcTerms *terms, TcSpelling *occurrence) {
    const CettaQdagHeader *h = &frames->hdr;
    if (h->flags || h->policy || h->nsorts != SORTS || memcmp(h->profile_id, profile, sizeof profile)) return 0;
    CettaQdagSort sorts[SORTS];
    cetta_qdag_sorts_init(sorts, h);
    Input input = {.at = frames->pay_buf, .end = frames->pay_buf + frames->pay_len};
    uint64_t records = 0;
    TcTerm root = 0;
    while (input.at < input.end) {
        unsigned byte = *input.at++, op = byte & ~SAVE;
        bool save = (byte & SAVE) != 0;
        unsigned s = op >= SPELL ? SPELLINGS : TERMS;
        if (s == TERMS && sorts[SPELLINGS].sp) goto done;
        CettaQdagSort *sort = sorts + s;
        void *item;
        if (op == REF || op == SPELL_REF) {
            bool last;
            uint32_t slot;
            if (save || cetta_qdag_decode_ref(sort, &input.at, input.end, true, &slot, &last) ||
                !cetta_qdag_bank_read(sort, slot, last, &item)) goto done;
        } else if (op == ABSENT && !save) {
            item = NULL;
        } else {
            uint32_t id = produce(&input, sort, terms, op);
            if (!id || terms->failed) goto done;
            item = (void *)(uintptr_t)id;
            if (save && (!h->max_slots[s] || !cetta_qdag_bank_save(sort, item, NULL))) goto done;
        }
        if (!h->max_stack[s] || !cetta_qdag_push(sort, item)) goto done;
        ++records;
    }
    if (records != frames->trailer_records || sorts[TERMS].sp != 1 || sorts[SPELLINGS].sp > 1) goto done;
    for (int i = 0; i < SORTS; ++i)
        if (sorts[i].live_slots || sorts[i].peak_sp != h->max_stack[i] ||
            sorts[i].peak_slots != h->max_slots[i]) goto done;
    if (sorts[SPELLINGS].sp) {
        *occurrence = (TcSpelling)(uintptr_t)sorts[SPELLINGS].stk[0];
        if (!*occurrence) goto done;
    }
    root = (TcTerm)(uintptr_t)sorts[TERMS].stk[0];
    if (tc_locally_closed(terms, root) != TC_DECIDED_ADMITTED) root = 0;
done:
    for (int i = 0; i < SORTS; ++i) cetta_qdag_sort_free(sorts + i);
    free(input.items);
    return root;
}

/* Decode into an isolated pool. Only the complete closed root crosses into
 * the caller's table, using the same transfer as in-memory results. */
TcTerm tc_qdag_read(TcTerms *target, FILE *in, TcSpelling *occurrence) {
    if (occurrence) *occurrence = 0;
    if (!ordinary(target) || target->norm_count || !in) return 0;
    CettaQdagFrameReader frames;
    cetta_qdag_fr_init(&frames, 0);
    TcTerms *source = payload(in, &frames) ? tc_terms_new() : NULL;
    TcSpelling labels = 0;
    TcTerm root = source ? decode(&frames, source, &labels) : 0;
    cetta_qdag_fr_free(&frames);
    TcTransfer *copy = root ? tc_transfer_open(source, target) : NULL;
    TcTerm result = copy ? tc_transfer_term(copy, root) : 0;
    if (result && labels) {
        TcSpelling mapped = tc_transfer_spelling(copy, labels);
        if (mapped) tc_remember_spelling(target, result, mapped);
        if (!mapped || target->failed) result = 0;
        else if (occurrence) *occurrence = mapped;
    }
    tc_transfer_close(copy);
    if (source) tc_terms_free(source);
    return result;
}
