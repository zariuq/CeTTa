#include "tcalc_binder.h"
#include "tcalc_records.h"

#include <stdlib.h>
#include <string.h>

enum { HAS_APPLICATION = 1, HAS_BUILDER = 2 };

typedef struct {
    uint64_t loose;
    unsigned flags;
    bool known;
} TermInfo;

struct TcBinder {
    TcTerms *terms;
    TermInfo *info;
    size_t info_capacity;
};

TcBinder *tc_binder_new(TcTerms *terms) {
    TcBinder *binder = calloc(1, sizeof *binder);
    if (binder) binder->terms = terms;
    return binder;
}

void tc_binder_free(TcBinder *binder) {
    if (!binder) return;
    free(binder->info);
    free(binder);
}

void tc_binder_forget_recycled(TcBinder *binder) {
    const TcTerms *t = binder->terms;
    size_t count = binder->info_capacity < t->nodes ? binder->info_capacity : t->nodes;
    for (size_t i = 1; i < count; ++i)
        if (t->node[i].kind == TC_RECYCLED_NODE) binder->info[i].known = false;
    if (count < binder->info_capacity)
        memset(binder->info + count, 0, (binder->info_capacity - count) * sizeof *binder->info);
}

TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value) {
    if (tc_kind(terms, value) != TC_EXPRESSION || tc_length(terms, value) == 0)
        return TC_SYNTAX;
    TcTerm head = tc_item(terms, value, 0);
    if (tc_kind(terms, head) != TC_INTEGER) return TC_SYNTAX;
    int64_t tag = tc_value(terms, head);
    return tag <= TC_BINDER_LAMBDA && tag >= TC_BINDER_BUILD_FRESH ? (TcBinderTag)tag : TC_SYNTAX;
}

TcTerm tc_binder_term(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    if (count == UINT32_MAX) return 0;
    TcTerm small[16];
    TcTerm *items = count < 16 ? small : malloc(((size_t)count + 1) * sizeof *items);
    if (!items) return 0;
    items[0] = tc_integer(terms, tag);
    if (count) memcpy(items + 1, args, (size_t)count * sizeof *items);
    TcTerm result = items[0] ? tc_expression(terms, items, count + 1) : 0;
    if (items != small) free(items);
    return result;
}

static TermInfo information(TcBinder *binder, TcTerm value) {
    if (value < binder->info_capacity && binder->info[value].known) return binder->info[value];
    TcTerms *terms = binder->terms;
    TcBinderTag tag = tc_binder_tag(terms, value);
    TermInfo info = {.known = true};
    if (tag == TC_BINDER_INDEX) {
        info.loose = (uint64_t)tc_value(terms, tc_item(terms, value, 1)) + 1;
    } else if (tc_kind(terms, value) == TC_EXPRESSION) {
        if (tag == TC_BINDER_APPLY) info.flags = HAS_APPLICATION;
        if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH) info.flags = HAS_BUILDER;
        for (uint32_t i = 1; i < tc_length(terms, value); ++i) {
            TermInfo child = information(binder, tc_item(terms, value, i));
            if (child.loose > info.loose) info.loose = child.loose;
            info.flags |= child.flags;
        }
        if (tag == TC_BINDER_LAMBDA && info.loose) --info.loose;
    }
    if (value >= binder->info_capacity) {
        size_t cap = binder->info_capacity ? binder->info_capacity : 64;
        while (cap <= value) cap *= 2;
        TermInfo *allocated = realloc(binder->info, cap * sizeof *allocated);
        if (allocated) {
            memset(allocated + binder->info_capacity, 0, (cap - binder->info_capacity) * sizeof *allocated);
            binder->info = allocated;
            binder->info_capacity = cap;
        }
    }
    if (value < binder->info_capacity) binder->info[value] = info;
    return info;
}

typedef struct { uint64_t key; TcTerm value; } BindingMemo;

typedef struct {
    TcBinder *binder;
    TcTerm replacement; /* zero for a shift */
    uint32_t amount;
    BindingMemo *memo;
    size_t capacity, used;
} BinderEdit;

static BindingMemo *memo_slot(BindingMemo *table, size_t capacity, uint64_t key) {
    uint64_t mixed = (key ^ (key >> 29)) * UINT64_C(0x9e3779b97f4a7c15);
    size_t slot = (size_t)(mixed ^ (mixed >> 33)) & (capacity - 1);
    while (table[slot].value && table[slot].key != key) slot = (slot + 1) & (capacity - 1);
    return table + slot;
}

static void remember(BinderEdit *edit, uint64_t key, TcTerm value) {
    if (!value) return;
    if ((edit->used + 1) * 2 >= edit->capacity) {
        size_t cap = edit->capacity ? edit->capacity * 2 : 128;
        BindingMemo *table = calloc(cap, sizeof *table);
        if (!table) return;
        for (size_t i = 0; i < edit->capacity; ++i) {
            BindingMemo item = edit->memo[i];
            if (item.value) *memo_slot(table, cap, item.key) = item;
        }
        free(edit->memo);
        edit->memo = table;
        edit->capacity = cap;
    }
    BindingMemo *slot = memo_slot(edit->memo, edit->capacity, key);
    if (!slot->value) ++edit->used;
    *slot = (BindingMemo){key, value};
}

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth);

static TcTerm shift(TcBinder *binder, TcTerm value, uint32_t amount) {
    if (!amount) return value;
    BinderEdit edit = {.binder = binder, .amount = amount};
    TcTerm result = edit_term(&edit, value, 0);
    free(edit.memo);
    return result;
}

static TcTerm index_term(TcTerms *terms, uint64_t index) {
    if (index > UINT32_MAX) return 0;
    TcTerm n = tc_integer(terms, (int64_t)index);
    return n ? tc_binder_term(terms, TC_BINDER_INDEX, &n, 1) : 0;
}

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *terms = binder->terms;
    if (information(binder, term).loose <= depth) return term;
    uint64_t key = ((uint64_t)term << 32) | depth;
    TcTerm known = edit->capacity ? memo_slot(edit->memo, edit->capacity, key)->value : 0;
    if (known) return known;
    TcBinderTag tag = tc_binder_tag(terms, term);
    TcTerm result;
    if (tag == TC_BINDER_INDEX) {
        uint64_t i = (uint64_t)tc_value(terms, tc_item(terms, term, 1));
        if (!edit->replacement) result = index_term(terms, i + edit->amount);
        else if (i == depth) result = shift(binder, edit->replacement, depth);
        else result = index_term(terms, i - 1);
    } else {
        if (tag == TC_BINDER_LAMBDA && depth == UINT32_MAX) return 0;
        uint32_t n = tc_length(terms, term);
        TcTerm small[16];
        TcTerm *args = n <= 16 ? small : malloc((size_t)n * sizeof *args);
        if (!args) return 0;
        args[0] = tc_item(terms, term, 0);
        bool ok = true, changed = false;
        uint32_t inside = depth + (uint32_t)(tag == TC_BINDER_LAMBDA);
        for (uint32_t i = 1; i < n && ok; ++i) {
            TcTerm old = tc_item(terms, term, i);
            args[i] = edit_term(edit, old, inside);
            ok = args[i] != 0;
            changed |= args[i] != old;
        }
        result = ok ? changed ? tc_expression(terms, args, n) : term : 0;
        if (args != small) free(args);
    }
    remember(edit, key, result);
    return result;
}

TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument) {
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, 0);
    free(edit.memo);
    return result;
}

static TcTerm build(TcBinder *binder, TcTerm term, uint64_t first_fresh, uint32_t fresh, unsigned wanted);

TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count) {
    TcTerms *terms = binder->terms;
    uint32_t consumed = 0;
    while (consumed < count && tc_binder_tag(terms, function) == TC_BINDER_LAMBDA) {
        function = tc_binder_substitute(binder, tc_item(terms, function, 1), args[consumed++]);
        if (!function) return 0;
        function = build(binder, function, 0, 0, HAS_APPLICATION);
        if (!function) return 0;
    }
    if (consumed == count) return function;
    uint32_t prefix = tc_binder_tag(terms, function) == TC_BINDER_APPLY ? tc_length(terms, function) - 1 : 1;
    if (count - consumed > UINT32_MAX - prefix) return 0;
    uint32_t total = prefix + count - consumed;
    TcTerm small[16];
    TcTerm *pending = total <= 16 ? small : malloc((size_t)total * sizeof *pending);
    if (!pending) return 0;
    if (tc_binder_tag(terms, function) == TC_BINDER_APPLY) {
        for (uint32_t i = 0; i < prefix; ++i) pending[i] = tc_item(terms, function, i + 1);
    } else {
        pending[0] = function;
    }
    memcpy(pending + prefix, args + consumed, (size_t)(count - consumed) * sizeof *args);
    TcTerm result = tc_binder_term(terms, TC_BINDER_APPLY, pending, total);
    if (pending != small) free(pending);
    return result;
}

static TcTerm build(TcBinder *binder, TcTerm term, uint64_t first_fresh, uint32_t fresh, unsigned wanted) {
    if (!(information(binder, term).flags & wanted)) return term;
    TcTerms *terms = binder->terms;
    TcBinderTag tag = tc_binder_tag(terms, term);
    if (tag == TC_BINDER_BUILD_FRESH) {
        uint64_t offset = (uint64_t)tc_value(terms, tc_item(terms, term, 1));
        if (offset >= fresh || first_fresh > (uint64_t)INT64_MAX - offset) return 0;
        TcTerm name = tc_integer(terms, (int64_t)(first_fresh + offset));
        return name ? tc_binder_term(terms, TC_BINDER_NAME, &name, 1) : 0;
    }
    uint32_t n = tc_length(terms, term);
    TcTerm small[16];
    TcTerm *args = n <= 16 ? small : malloc((size_t)n * sizeof *args);
    if (!args) return 0;
    args[0] = tc_item(terms, term, 0);
    bool ok = true, changed = false;
    for (uint32_t i = 1; i < n && ok; ++i) {
        TcTerm old = tc_item(terms, term, i);
        args[i] = build(binder, old, first_fresh, fresh, wanted);
        ok = args[i] != 0;
        changed |= args[i] != old;
    }
    TcTerm result = 0;
    if (ok && (tag == TC_BINDER_BUILD_APPLY || (tag == TC_BINDER_APPLY && wanted == HAS_APPLICATION)))
        result = n >= 2 ? tc_binder_apply(binder, args[1], args + 2, n - 2) : 0;
    else if (ok)
        result = changed ? tc_expression(terms, args, n) : term;
    if (args != small) free(args);
    return result;
}

TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh) {
    return build(binder, closed_template, first_fresh, fresh, HAS_BUILDER);
}
