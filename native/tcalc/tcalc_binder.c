#include "tcalc_binder.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

enum { HAS_APPLICATION = 1, HAS_BUILDER = 2, RANGE_HIGH = 4, INFO_KNOWN = 8, HAS_LOCAL_NAME = 16 };
enum { EDIT_CACHE_SIZE = 4096, SHORT_SPINE = 3, WIDE_SLOTS = 64 };

typedef struct {
    uint64_t loose;
    unsigned flags;
} TermInfo;

typedef struct { TcTerm body; uint32_t parameter; TcTerm result; } EditEntry;
typedef struct { TcTerm body, args[SHORT_SPINE], result; uint32_t count; } InstanceEntry;
/* Short keys fit inline. Longer keys share a bounded append-only buffer.
 * On rollover discard the directory before reusing its storage. */
typedef struct { TcTerm body, result; uint32_t start, count; } WideEntry;
typedef struct {
    WideEntry entries[WIDE_SLOTS];
    uint32_t used;
    TcTerm arguments[EDIT_CACHE_SIZE];
} WideCache;

typedef struct {
    TcTerm term;
    uint32_t next;
    TermInfo summary;
} InfoFrame;

typedef struct {
    TcTerm term;
    uint32_t depth, next;
    size_t output;
    bool changed, binds;
} EditFrame;

typedef struct {
    EditFrame *frames;
    size_t frame_capacity;
    TcTerm *arguments;
    size_t arg_capacity;
} EditWork;

typedef struct {
    TcTerm term;
    unsigned wanted;
    uint32_t next, count;
    size_t output;
    bool changed, applying;
} ProductFrame;

typedef struct {
    ProductFrame *frames;
    size_t frame_capacity;
    TcTerm *arguments;
    size_t arg_capacity;
} ProductWork;

struct TcBinder {
    TcTerms *terms;
    InfoFrame *info_frames;
    size_t info_capacity;
    EditWork substitution, shift;
    ProductWork products;
    EditEntry *substitutions, *shifts;
    InstanceEntry *instances;
    WideCache *wide;
    uint64_t collection;
};

TcBinder *tc_binder_new(TcTerms *terms) {
    TcBinder *binder = calloc(1, sizeof *binder);
    if (binder) binder->terms = terms;
    return binder;
}

static void release_work(TcBinder *binder) {
    free(binder->substitutions);
    free(binder->shifts);
    free(binder->instances);
    free(binder->wide);
    free(binder->info_frames);
    free(binder->substitution.frames);
    free(binder->substitution.arguments);
    free(binder->shift.frames);
    free(binder->shift.arguments);
    free(binder->products.frames);
    free(binder->products.arguments);
}

void tc_binder_free(TcBinder *binder) {
    if (!binder) return;
    release_work(binder);
    free(binder);
}

void tc_binder_forget_recycled(TcBinder *binder) {
    if (binder->substitutions)
        memset(binder->substitutions, 0, EDIT_CACHE_SIZE * sizeof *binder->substitutions);
    if (binder->shifts)
        memset(binder->shifts, 0, EDIT_CACHE_SIZE * sizeof *binder->shifts);
    if (binder->instances)
        memset(binder->instances, 0, EDIT_CACHE_SIZE * sizeof *binder->instances);
    if (binder->wide) {
        memset(binder->wide->entries, 0, sizeof binder->wide->entries);
        binder->wide->used = 0;
    }
    binder->collection = binder->terms->collections;
}

TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value) {
    const TcNode *node = terms->node + value;
    if (node->kind != TC_EXPRESSION || !node->length || node->head) return TC_SYNTAX;
    const TcNode *head = terms->node + terms->item[node->start];
    if (head->kind != TC_INTEGER && head->kind != TC_BINDING) return TC_SYNTAX;
    int64_t tag = head->value;
    int64_t last = head->kind == TC_BINDING ? TC_BINDER_TEXT : TC_BINDER_BUILD_FRESH;
    return tag <= TC_BINDER_LAMBDA && tag >= last ? (TcBinderTag)tag : TC_SYNTAX;
}

static TcTerm form_with_head(TcTerms *terms, TcTerm head, const TcTerm *args, uint32_t count) {
    if (count == UINT32_MAX) return 0;
    TcTerm small[16];
    TcTerm *items = count < 16 ? small : malloc(((size_t)count + 1) * sizeof *items);
    if (!items) return 0;
    items[0] = head;
    if (count) memcpy(items + 1, args, (size_t)count * sizeof *items);
    TcTerm result = items[0] ? tc_expression(terms, items, count + 1) : 0;
    if (items != small) free(items);
    return result;
}

TcTerm tc_binder_term(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    return form_with_head(terms, tc_integer(terms, tag), args, count);
}

TcTerm tc_binding_form(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    return form_with_head(terms, tc_binding(terms, tag), args, count);
}
static void *grow_work(void *old, size_t *capacity, size_t need, size_t width) {
    if (need <= *capacity) return old;
    size_t n = *capacity ? *capacity : 32;
    while (n < need && n <= SIZE_MAX / 2) n *= 2;
    if (n < need || n > SIZE_MAX / width) return NULL;
    void *items = realloc(old, n * width);
    if (items) *capacity = n;
    return items;
}

static TermInfo saved_info(const TcNode *node) {
    uint64_t upper = node->binder_flags & RANGE_HIGH ? UINT64_C(1) << 32 : 0;
    return (TermInfo){upper | node->loose, node->binder_flags & (HAS_APPLICATION | HAS_BUILDER | HAS_LOCAL_NAME)};
}

static void save_info(TcNode *node, TermInfo info) {
    if (info.loose <= (UINT64_C(1) << 32)) {
        node->loose = (uint32_t)info.loose;
        node->binder_flags = (uint8_t)(INFO_KNOWN | info.flags | (info.loose >> 32 ? RANGE_HIGH : 0));
    }
}

/* Postorder fold on the stored DAG. The import may contain arbitrarily deep
 * expressions even when the checker is only inspecting an outer constructor. */
static bool compute_info(TcBinder *binder, TcTerm term, TermInfo *out) {
    TcTerms *t = binder->terms;
    size_t depth = 0;
    TermInfo answer = {0};
    for (;;) {
        if (term) {
            TcNode *node = t->node + term;
            if (node->binder_flags & INFO_KNOWN) answer = saved_info(node);
            else {
                TcBinderTag tag = tc_binder_tag(t, term);
                answer = (TermInfo){0};
                if (tag == TC_BINDER_INDEX) {
                    if (node->length != 2) return false;
                    answer.loose = (uint64_t)t->node[t->item[node->start + 1]].value + 1;
                } else if (node->kind == TC_EXPRESSION) {
                    if (tag == TC_BINDER_APPLY) answer.flags = HAS_APPLICATION;
                    if (tag == TC_BINDER_NAME || tag == TC_BINDER_TEXT) answer.flags = HAS_LOCAL_NAME;
                    if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH)
                        answer.flags = HAS_BUILDER;
                    uint32_t first = tag != TC_SYNTAX || node->head ? 1u : 0u;
                    if (node->length > first) {
                        InfoFrame *more = grow_work(binder->info_frames, &binder->info_capacity,
                                                   depth + 1, sizeof *more);
                        if (!more) return false;
                        binder->info_frames = more;
                        more[depth++] = (InfoFrame){term, first, answer};
                        term = t->item[node->start + first];
                        continue;
                    }
                }
                save_info(node, answer);
            }
        }
        if (!depth) { *out = answer; return true; }
        InfoFrame *f = binder->info_frames + depth - 1;
        TcNode *node = t->node + f->term;
        if (answer.loose > f->summary.loose) f->summary.loose = answer.loose;
        f->summary.flags |= answer.flags;
        if (++f->next < node->length) {
            term = t->item[node->start + f->next];
        } else {
            answer = f->summary;
            if (tc_binder_tag(t, f->term) == TC_BINDER_LAMBDA && answer.loose) --answer.loose;
            save_info(node, answer);
            --depth;
            term = 0;
        }
    }
}

static inline bool information(TcBinder *binder, TcTerm term, TermInfo *out) {
    TcNode *node = binder->terms->node + term;
    if (!(node->binder_flags & INFO_KNOWN)) return compute_info(binder, term, out);
    *out = saved_info(node);
    return true;
}

/* A dependent sort may bind indices of its own. Only loose indices
 * and references to a private opening prevent its use at the root. */
TcDecision tc_locally_closed(TcTerms *terms, TcTerm term) {
    if (!tc_ground(terms, term)) return TC_DECIDED_DECLINED;
    if (!tc_has_binding(terms, term)) return TC_DECIDED_ADMITTED;
    TcBinder binder = {.terms = terms};
    TermInfo info;
    bool ok = information(&binder, term, &info);
    release_work(&binder);
    if (!ok) return TC_DECIDED_NO_MEMORY;
    if (info.loose || (info.flags & (HAS_LOCAL_NAME | HAS_BUILDER))) return TC_DECIDED_DECLINED;
    return TC_DECIDED_ADMITTED;
}

typedef struct {
    TcBinder *binder;
    TcTerm replacement;
    uint32_t amount;
    const TcBinderImage *image;
    const TcTerm *arguments;
    uint32_t images;
    bool scoped, missing;
    TcTermMemo memo;
} BinderEdit;

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth);

/* Substitution can itself shift an argument under many binders. Keep
 * the two operations separate even when an amount and a term id agree.
 * A miss or allocation failure always leaves the traversal available. */
static uint32_t edit_index(TcBinder *binder, TcTerm body, uint32_t parameter) {
    if (binder->collection != binder->terms->collections) tc_binder_forget_recycled(binder);
    uint32_t hash = body * 0x9e3779b9u ^ parameter * 0x85ebca6bu;
    return (hash ^ (hash >> 16)) & (EDIT_CACHE_SIZE - 1);
}

static EditEntry *edit_slot(TcBinder *binder, EditEntry **table, TcTerm body, uint32_t parameter) {
    uint32_t slot = edit_index(binder, body, parameter);
    if (!*table) *table = calloc(EDIT_CACHE_SIZE, sizeof **table);
    return *table ? *table + slot : NULL;
}

TcTerm tc_binder_shift(TcBinder *binder, TcTerm value, uint32_t amount) {
    if (!amount || !value) return value;
    TermInfo info;
    if (!information(binder, value, &info)) return 0;
    if (!info.loose) return value;
    EditEntry *cached = edit_slot(binder, &binder->shifts, value, amount);
    if (cached && cached->body == value && cached->parameter == amount) return cached->result;
    BinderEdit edit = {.binder = binder, .amount = amount};
    TcTerm result = edit_term(&edit, value, 0);
    free(edit.memo.slots);
    if (result && cached) *cached = (EditEntry){value, amount, result};
    return result;
}

static TcTerm index_term(TcTerms *terms, TcTerm head, uint64_t index) {
    if (index > UINT32_MAX) return 0;
    TcTerm n = tc_integer(terms, (int64_t)index);
    return n ? form_with_head(terms, head, &n, 1) : 0;
}

static TcTerm scope_image(BinderEdit *edit, uint64_t index) {
    for (uint32_t i = 0; i < edit->images; ++i)
        if (edit->image[i].index == index) return edit->image[i].value;
    edit->missing = true;
    return 0;
}

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    EditWork *work = edit->replacement || edit->scoped ? &binder->substitution : &binder->shift;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            TermInfo info;
            if (!information(binder, term, &info)) return 0;
            result = term;
            if (info.loose > depth) {
                uint64_t key = ((uint64_t)term << 32) | depth;
                result = tc_memo_get(&edit->memo, key);
                if (!result) {
                    const TcNode node = t->node[term];
                    TcBinderTag tag = tc_binder_tag(t, term);
                    if (tag == TC_BINDER_INDEX) {
                        TcTerm head = t->item[node.start];
                        uint64_t i = (uint64_t)t->node[t->item[node.start + 1]].value;
                        if (edit->arguments) {
                            uint64_t index = i - depth;
                            if (index < edit->images) {
                                TcTerm argument = edit->arguments[edit->images - 1 - index];
                                result = tc_binder_shift(binder, argument, depth);
                            } else result = index_term(t, head, i - edit->images);
                        } else if (edit->scoped) {
                            TcTerm image = scope_image(edit, i - depth);
                            result = image ? tc_binder_shift(binder, image, depth) : 0;
                        } else if (!edit->replacement) result = index_term(t, head, i + edit->amount);
                        else if (i == depth) result = tc_binder_shift(binder, edit->replacement, depth);
                        else result = index_term(t, head, i - 1);
                        if (!result) return 0;
                        /* Only a child can recur in this traversal. */
                        if (used) tc_memo_put(&edit->memo, key, result);
                    } else {
                        uint32_t first = tag != TC_SYNTAX || node.head ? 1u : 0u;
                        if (node.length <= first || (tag == TC_BINDER_LAMBDA && depth == UINT32_MAX) ||
                            arguments > SIZE_MAX - node.length) return 0;
                        EditFrame *f = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *f);
                        if (!f) return 0;
                        work->frames = f;
                        TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                                 arguments + node.length, sizeof *args);
                        if (!args) return 0;
                        work->arguments = args;
                        f[used++] = (EditFrame){term, depth, first, arguments, false, tag == TC_BINDER_LAMBDA};
                        args[arguments] = t->item[node.start];
                        arguments += node.length;
                        term = t->item[node.start + first];
                        depth += tag == TC_BINDER_LAMBDA;
                        continue;
                    }
                }
            }
        }
        if (!used) return result;
        EditFrame *f = work->frames + used - 1;
        const TcNode node = t->node[f->term];
        TcTerm *args = work->arguments + f->output;
        args[f->next] = result;
        f->changed |= result != t->item[node.start + f->next];
        if (++f->next < node.length) {
            term = t->item[node.start + f->next];
            depth = f->depth + f->binds;
        } else {
            result = f->term;
            if (f->changed) {
                bool ground = !edit->scoped && node.ground && (!edit->replacement || t->node[edit->replacement].ground);
                result = ground ? tc_ground_expression(t, node.head, args, node.length)
                                : tc_expression(t, args, node.length);
                if (!result) return 0;
            }
            if (used > 1) tc_memo_put(&edit->memo, ((uint64_t)f->term << 32) | f->depth, result);
            arguments = f->output;
            --used;
            term = 0;
        }
    }
}

/* Invert an application of an unknown to distinct names in opening order.
 * The subject is closed relative to those names and any surrounding scope.
 * At depth d the last parameter is index d. Existing inner indices stay
 * bound where they were. A loose index cannot stand for a supplied name.
 * Memo keys include depth because a shared child may occur under two scopes. */
static TcTerm capture(TcTerms *terms, const TcTerm *names, const uint32_t *spine,
                      uint32_t count, TcTerm subject) {
    EditWork work = {0};
    TcTermMemo memo = {0};
    size_t used = 0, arguments = 0;
    TcTerm term = subject, result = 0, answer = 0;
    uint32_t depth = 0;
    for (;;) {
        if (term) {
            uint64_t key = ((uint64_t)term << 32) | depth;
            result = tc_memo_get(&memo, key);
            if (!result) {
                TcNode node = terms->node[term];
                if (node.kind == TC_RECYCLED_NODE || node.kind == TC_LOCAL || node.kind == TC_UNKNOWN ||
                    node.kind == TC_BINDING) goto done;
                bool tagged = node.kind == TC_EXPRESSION && node.length &&
                              terms->node[terms->item[node.start]].kind == TC_BINDING;
                TcBinderTag tag = tagged ? tc_binder_tag(terms, term) : TC_SYNTAX;
                if (tagged && (tag == TC_SYNTAX || tag == TC_BINDER_BUILD_FRESH ||
                               tag == TC_BINDER_BUILD_APPLY || node.length < 2)) goto done;
                result = term;
                if (spine && !names && (tag == TC_BINDER_APPLY || tag == TC_BINDER_TEXT || tag == TC_BINDER_NAME))
                    goto done;
                if (names && (node.kind == TC_SYMBOL || tag == TC_BINDER_NAME)) {
                    for (uint32_t i = 0; i < count; ++i) {
                        if (term != names[i]) continue;
                        uint64_t index = (uint64_t)depth + count - 1 - i;
                        if (index > UINT32_MAX) goto done;
                        TcTerm n = tc_integer(terms, (int64_t)index);
                        if (!n || !(result = tc_binding_form(terms, TC_BINDER_INDEX, &n, 1))) goto done;
                        break;
                    }
                } else if (tag == TC_BINDER_INDEX) {
                    TcTerm n = terms->item[node.start + 1];
                    if (node.length != 2 || tc_kind(terms, n) != TC_INTEGER) goto done;
                    uint64_t index = (uint64_t)tc_value(terms, n);
                    if (index >= depth) {
                        if (!spine) goto done;
                        uint32_t i = 0;
                        while (i < count && ((names && names[i]) || spine[i] != index - depth)) ++i;
                        if (i == count) goto done;
                        result = index_term(terms, terms->item[node.start], (uint64_t)depth + count - 1 - i);
                        if (!result) goto done;
                    }
                } else if (node.kind == TC_EXPRESSION && node.length) {
                    if ((tag == TC_BINDER_LAMBDA && (node.length != 2 || depth == UINT32_MAX)) ||
                        arguments > SIZE_MAX - node.length) goto done;
                    EditFrame *frames = grow_work(work.frames, &work.frame_capacity, used + 1, sizeof *frames);
                    if (!frames) goto done;
                    work.frames = frames;
                    TcTerm *args = grow_work(work.arguments, &work.arg_capacity,
                                             arguments + node.length, sizeof *args);
                    if (!args) goto done;
                    work.arguments = args;
                    if (tagged) args[arguments] = terms->item[node.start];
                    frames[used++] = (EditFrame){term, depth, tagged, arguments, false, false};
                    arguments += node.length;
                    term = terms->item[node.start + tagged];
                    depth += tag == TC_BINDER_LAMBDA;
                    continue;
                }
            }
        }
        if (!used) break;
        EditFrame *f = &work.frames[used - 1];
        TcNode node = terms->node[f->term];
        TcTerm *args = work.arguments + f->output;
        args[f->next] = result;
        f->changed |= result != terms->item[node.start + f->next];
        if (++f->next < node.length) {
            term = terms->item[node.start + f->next];
            depth = f->depth;
            continue;
        }
        result = f->changed ? tc_expression(terms, args, node.length) : f->term;
        if (!result) goto done;
        if (used > 1) tc_memo_put(&memo, ((uint64_t)f->term << 32) | f->depth, result);
        arguments = f->output;
        --used;
        term = 0;
    }
    for (uint32_t i = 0; result && i < count; ++i)
        result = tc_binding_form(terms, TC_BINDER_LAMBDA, &result, 1);
    answer = result;
done:
    free(memo.slots);
    free(work.frames);
    free(work.arguments);
    return answer;
}

#include "tcalc_spelling.inc"

TcTerm tc_binder_capture(TcTerms *terms, const TcTerm *names, uint32_t count, TcTerm subject) {
    if (!terms || !subject || subject >= terms->nodes || (count && !names)) return 0;
    for (uint32_t i = 0; i < count; ++i) {
        if (!names[i] || names[i] >= terms->nodes ||
            (tc_kind(terms, names[i]) != TC_SYMBOL && tc_binder_tag(terms, names[i]) != TC_BINDER_NAME))
            return 0;
        for (uint32_t j = 0; j < i; ++j) if (names[i] == names[j]) return 0;
    }
    return capture(terms, names, NULL, count, subject);
}

/* Each occurrence of F supplies a partial renaming from F's parameters
 * into its enclosing lambdas. Invert the first, then apply the resulting
 * body at every occurrence, including the first. A missing index or a
 * different arity cannot be repaired by binding a caller's variable. */
enum { PATTERN_WIDTH = 32 };  /* current decision limit, not a syntax limit */
typedef struct {
    uint32_t slot, width, index[PATTERN_WIDTH];
} PatternSpine;

static bool pattern_spine(const TcTerms *terms, TcTerm term, uint32_t depth,
                          uint32_t unknowns, PatternSpine *spine) {
    uint32_t length = tc_length(terms, term);
    if (length < 3 || length - 2 > depth || length - 2 > PATTERN_WIDTH ||
        tc_kind(terms, tc_item(terms, term, 0)) != TC_BINDING ||
        tc_binder_tag(terms, term) != TC_BINDER_APPLY) return false;
    TcTerm variable = tc_item(terms, term, 1);
    if (tc_kind(terms, variable) != TC_UNKNOWN || tc_index(terms, variable) >= unknowns) return false;
    spine->slot = tc_index(terms, variable);
    spine->width = length - 2;
    for (uint32_t i = 0; i < spine->width; ++i) {
        TcTerm arg = tc_item(terms, term, i + 2);
        if (tc_length(terms, arg) != 2 || tc_kind(terms, tc_item(terms, arg, 0)) != TC_BINDING ||
            tc_binder_tag(terms, arg) != TC_BINDER_INDEX) return false;
        TcTerm n = tc_item(terms, arg, 1);
        if (tc_kind(terms, n) != TC_INTEGER || (uint64_t)tc_value(terms, n) >= depth) return false;
        spine->index[i] = (uint32_t)tc_value(terms, n);
        for (uint32_t j = 0; j < i; ++j) if (spine->index[j] == spine->index[i]) return false;
    }
    return true;
}

typedef struct { TcTerm pattern, value; uint32_t depth; } PatternEquation;
typedef struct { TcTerm closure; uint32_t width; } PatternAnswer;

static bool reopen(TcBinder *binder, const PatternSpine *spine, TcTerm call, TcTerm closure,
                   TcTerm expected) {
    TcBinderImage images[PATTERN_WIDTH];
    TcTerms *terms = binder->terms;
    for (uint32_t i = 0; i < spine->width; ++i) {
        images[i] = (TcBinderImage){spine->width - 1 - i, tc_item(terms, call, i + 2)};
        closure = tc_item(terms, closure, 1);
    }
    TcTerm actual = 0;
    return tc_binder_substitute_scope(binder, closure, images, spine->width, &actual)
               == TC_DECIDED_ADMITTED && actual == expected;
}

/* At one closed equation, a flexible head may stand for the other
 * applied to a projection of its parameters. Only eliminate a head when
 * the other can express the entire intersection. A new representative
 * would require a separate generality check and a fresh frame slot. */
static bool project_heads(TcTerms *t, TcTerm left, TcTerm right, uint32_t unknowns,
                          TcTerm *values, uint64_t *fuel) {
    uint32_t depth = 0;
    while (tc_length(t, left) == 2 && tc_kind(t, tc_item(t, left, 0)) == TC_BINDING &&
           tc_binder_tag(t, left) == TC_BINDER_LAMBDA) {
        if (tc_length(t, right) != 2 || tc_item(t, left, 0) != tc_item(t, right, 0) ||
            ++depth >= *fuel) return false;
        left = tc_item(t, left, 1);
        right = tc_item(t, right, 1);
    }
    PatternSpine a, b;
    if (!depth || !pattern_spine(t, left, depth, unknowns, &a) ||
        !pattern_spine(t, right, depth, unknowns, &b) || a.slot == b.slot) return false;
    /* At equal widths retain the lower numbered variable, as for the
     * surrounding solver's frame aliases. Both heads are at level zero. */
    bool orient = a.width > b.width || (a.width == b.width && a.slot > b.slot);
    const PatternSpine *from = orient ? &a : &b;
    TcTerm call = orient ? left : right, body = orient ? right : left;
    TcBinderImage inverse[PATTERN_WIDTH];
    TcTerm head = tc_item(t, tc_item(t, call, 2), 0);
    for (uint32_t i = 0; i < from->width; ++i) {
        TcTerm target = index_term(t, head, from->width - 1 - i);
        if (!target) return false;
        inverse[i] = (TcBinderImage){from->index[i], target};
    }
    TcBinder binder = {.terms = t};
    TcTerm closure = 0;
    bool ok = tc_binder_substitute_scope(&binder, body, inverse, from->width, &closure)
              == TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; ok && i < from->width; ++i)
        ok = (closure = tc_binding_form(t, TC_BINDER_LAMBDA, &closure, 1)) != 0;
    ok = ok && reopen(&binder, from, call, closure, body);
    release_work(&binder);
    if (!ok) return false;
    for (uint32_t i = 0; i < unknowns; ++i)
        if (!tc_unknown(t, i)) return false;
    for (uint32_t i = 0; i < unknowns; ++i)
        values[i] = i == from->slot ? closure : tc_unknown(t, i);
    *fuel -= depth + 1u;
    return true;
}

/* Source work is one unit per equation and one beta step for a
 * previously assigned head. Staging keeps a declined trial invisible,
 * including at a fuel cut in the last child of a constructor. */
bool tc_binder_solve_pattern(TcTerms *t, TcTerm pattern, TcTerm value,
                             uint32_t unknowns, TcTerm *values, uint64_t *fuel) {
    if (!t || t->failed || !pattern || pattern >= t->nodes || !value || value >= t->nodes ||
        !unknowns || !values || !fuel || !*fuel ||
        !t->node[pattern].binding || tc_ground(t, pattern)) return false;
    if (!tc_ground(t, value)) return project_heads(t, pattern, value, unknowns, values, fuel);
    PatternAnswer small[8] = {0};
    PatternAnswer *answers = unknowns <= 8 ? small : calloc(unknowns, sizeof *answers);
    if (!answers) return false;
    TcBinder binder = {.terms = t};
    PatternEquation local[8], *pending = local;
    size_t capacity = sizeof local / sizeof *local, used = 0;
    uint64_t left = *fuel;
    uint32_t depth = 0;
    bool ok = false;
    for (;;) {
        if (!left) goto done;
        --left;
        TcNode node = t->node[pattern];
        if (node.kind != TC_EXPRESSION || !node.length || node.ground) goto done;
        if (tc_kind(t, t->item[node.start]) == TC_BINDING) {
            TcBinderTag tag = tc_binder_tag(t, pattern);
            if (tag == TC_BINDER_LAMBDA) {
                if (node.length != 2 || depth == UINT32_MAX || tc_length(t, value) != 2 ||
                    tc_item(t, value, 0) != t->item[node.start]) goto done;
                pattern = t->item[node.start + 1];
                value = tc_item(t, value, 1);
                ++depth;
                continue;
            }
            PatternSpine spine;
            if (!pattern_spine(t, pattern, depth, unknowns, &spine)) goto done;
            PatternAnswer *answer = &answers[spine.slot];
            if (answer->closure) {
                if (spine.width != answer->width || !left) goto done;
                --left;
            } else {
                answer->width = spine.width;
                answer->closure = capture(t, NULL, spine.index, spine.width, value);
                if (!answer->closure) goto done;
            }
            if (!reopen(&binder, &spine, pattern, answer->closure, value)) goto done;
        } else {
            if (tc_length(t, value) != node.length || tc_kind(t, tc_item(t, value, 0)) == TC_BINDING ||
                node.length > left || used > SIZE_MAX - node.length) goto done;
            for (uint32_t i = node.length; i; --i) {
                TcTerm a = t->item[node.start + i - 1], b = tc_item(t, value, i - 1);
                if (a == b) {
                    /* Do not elide a conversion or text operation. */
                    if (t->node[a].binding) goto done;
                    --left;
                    continue;
                }
                if (used == capacity) {
                    PatternEquation *items = grow_work(pending == local ? NULL : pending,
                                                        &capacity, used + 1, sizeof *items);
                    if (!items) goto done;
                    if (pending == local) memcpy(items, local, sizeof local);
                    pending = items;
                }
                pending[used++] = (PatternEquation){a, b, depth};
            }
        }
        if (!used) break;
        PatternEquation eq = pending[--used];
        pattern = eq.pattern;
        value = eq.value;
        depth = eq.depth;
    }
    for (uint32_t i = 0; i < unknowns; ++i)
        if (!answers[i].closure && !(answers[i].closure = tc_unknown(t, i))) goto done;
    for (uint32_t i = 0; i < unknowns; ++i) values[i] = answers[i].closure;
    *fuel = left;
    ok = true;
done:
    release_work(&binder);
    if (pending != local) free(pending);
    if (answers != small) free(answers);
    return ok;
}

/* A view below d binders preserves indices below d, reads the next n
 * from the arguments in reverse order, and lowers outer indices by n.
 * On entering an argument it becomes a lift by d, starting at cut zero. */
typedef struct {
    TcTerm code;
    uint32_t cut;
    uint32_t lift;
    bool argument;
} ImageView;

typedef struct {
    ImageView left, right;
} ImagePair;

static bool view_variable(TcBinder *binder, const TcBinderInstance *image,
                          ImageView *view, TcTerm *head, uint64_t *index) {
    TcTerms *terms = binder->terms;
    *head = 0;
    for (;;) {
        TcTerm code = view->code;
        if (!code || code >= terms->nodes || terms->node[code].kind == TC_RECYCLED_NODE)
            return false;
        if (tc_binder_tag(terms, code) != TC_BINDER_INDEX) return true;
        const TcNode *node = terms->node + code;
        if (node->length != 2u) return false;
        TcTerm digit = terms->item[node->start + 1];
        if (terms->node[digit].kind != TC_INTEGER) return false;
        uint64_t i = (uint64_t)terms->node[digit].value;
        if (i > UINT32_MAX) return false;
        if (i >= view->cut) {
            uint32_t slot = (uint32_t)i - view->cut;
            if (view->argument) i += view->lift;
            else if (slot < image->count) {
                TcTerm value = image->arguments[image->count-1-slot];
                *view = (ImageView){value, 0, view->cut, true};
                continue;
            } else i -= image->count;
        }
        *head = terms->item[node->start];
        *index = i;
        return i <= UINT32_MAX;
    }
}

static bool fixed_view(TcBinder *binder, const TcBinderInstance *image, ImageView view) {
    if (view.argument ? !view.lift : !image->count) return true;
    TermInfo info;
    return information(binder, view.code, &info) && info.loose <= view.cut;
}

/* Confirm agreement without interning either image. A failed trial
 * proves nothing. In particular a pair beyond the work bound goes
 * back to ordinary simultaneous substitution, including in replay. */
bool tc_binder_images_agree(TcBinder *binder, TcBinderInstance a, TcBinderInstance b) {
    enum { LIMIT = 32 };
    if (!binder || !a.body || !b.body ||
        (a.count && !a.arguments) || (b.count && !b.arguments)) return false;
    TcTerms *terms = binder->terms;
    for (unsigned j = 0; j < a.count; ++j)
        if (!a.arguments[j] || a.arguments[j] >= terms->nodes ||
            terms->node[a.arguments[j]].kind == TC_RECYCLED_NODE) return false;
    for (unsigned j = 0; j < b.count; ++j)
        if (!b.arguments[j] || b.arguments[j] >= terms->nodes ||
            terms->node[b.arguments[j]].kind == TC_RECYCLED_NODE) return false;
    ImagePair stack[LIMIT];
    stack[0] = (ImagePair){{a.body,0,0,false}, {b.body,0,0,false}};
    unsigned size = 1, remaining = LIMIT;
    while (size) {
        if (!remaining--) return false;
        ImagePair pair = stack[--size];
        ImageView x = pair.left, y = pair.right;
        TcTerm left, right;
        uint64_t i = 0, j = 0;
        if (!view_variable(binder, &a, &x, &left, &i) ||
            !view_variable(binder, &b, &y, &right, &j)) return false;
        if (left || right) {
            if (left != right || i != j) return false;
            continue;
        }
        if (x.code == y.code && fixed_view(binder, &a, x) && fixed_view(binder, &b, y))
            continue;
        const TcNode *u = terms->node + x.code, *v = terms->node + y.code;
        if (u->kind != TC_EXPRESSION || v->kind != TC_EXPRESSION ||
            u->length != v->length || !u->length) return false;
        TcBinderTag op = tc_binder_tag(terms, x.code);
        if (op != tc_binder_tag(terms, y.code)) return false;
        unsigned head = op != TC_SYNTAX || u->head ? 1u : 0u;
        if ((op != TC_SYNTAX || v->head ? 1u : 0u) != head) return false;
        const TcTerm *xs = terms->item + u->start, *ys = terms->item + v->start;
        if (head && xs[0] != ys[0]) return false;
        if (u->length - head > LIMIT - size) return false;
        if (op == TC_BINDER_LAMBDA) { ++x.cut; ++y.cut; }
        for (uint32_t k = head; k < u->length; ++k) {
            /* At the outer level an index in the body names exactly
             * its argument. Check it against a known child directly. */
            if (a.count && !b.count && !x.cut && !x.argument &&
                tc_binder_tag(terms, xs[k]) == TC_BINDER_INDEX) {
                const TcNode *var = terms->node + xs[k];
                if (var->length != 2u) return false;
                TcTerm digit = terms->item[var->start+1];
                if (terms->node[digit].kind != TC_INTEGER) return false;
                uint64_t slot = (uint64_t)terms->node[digit].value;
                if (slot < a.count) {
                    if (!remaining-- || a.arguments[a.count-1-slot] != ys[k]) return false;
                    continue;
                }
            }
            x.code = xs[k]; y.code = ys[k];
            stack[size++] = (ImagePair){x,y};
        }
    }
    return true;
}

TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument) {
    EditEntry *cached = edit_slot(binder, &binder->substitutions, body, argument);
    if (cached && cached->body == body && cached->parameter == argument && cached->result) return cached->result;
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, 0);
    free(edit.memo.slots);
    if (result && cached) *cached = (EditEntry){body, argument, result};
    return result;
}

TcTerm tc_binder_substitute_at(TcBinder *binder, TcTerm body, uint32_t index, TcTerm argument) {
    if (!index) return tc_binder_substitute(binder, body, argument);
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, index);
    free(edit.memo.slots);
    return result;
}

static TcTerm readback(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count,
                       TcTerm candidate) {
    if (!count) return body;
    if (!args || !body) return 0;
    for (uint32_t j = 0; j < count; ++j) if (!args[j]) return 0;
    /* These reads need no traversal and cannot evict a substitution. */
    const TcNode *node = binder->terms->node + body;
    /* Index zero denotes the last argument. If every loose index is
     * covered, earlier arguments cannot affect a substitution or a shift. */
    if (node->binder_flags & INFO_KNOWN) {
        uint64_t loose = saved_info(node).loose;
        if (!loose) return body;
        if (loose < count) {
            args += count - loose;
            count = (uint32_t)loose;
        }
    }
    if (node->length == 2 && tc_binder_tag(binder->terms, body) == TC_BINDER_INDEX) {
        uint64_t index = (uint64_t)binder->terms->node[binder->terms->item[node->start + 1]].value;
        if (index < count) return args[count - 1 - index];
    }
    if (count == 1) return tc_binder_substitute(binder, body, args[0]);
    InstanceEntry *cached = NULL;
    WideEntry *wide = NULL;
    if (count <= SHORT_SPINE) {
        uint32_t slot = edit_index(binder, body, args[count-1]);
        if (!binder->instances)
            binder->instances = calloc(EDIT_CACHE_SIZE, sizeof *binder->instances);
        if (binder->instances) {
            cached = binder->instances + slot;
            if (cached->body == body && cached->count == count &&
                !memcmp(cached->args, args, count * sizeof(*args))) return cached->result;
        }
    } else if (count <= EDIT_CACHE_SIZE) {
        uint32_t slot = edit_index(binder, body, args[count-1]) & (WIDE_SLOTS - 1);
        if (!binder->wide)
            binder->wide = calloc(1, sizeof *binder->wide);
        if (binder->wide) {
            wide = binder->wide->entries + slot;
            if (wide->body == body && wide->count == count &&
                !memcmp(binder->wide->arguments + wide->start, args, count * sizeof(*args))) return wide->result;
        }
    }
    if (candidate && tc_binder_images_agree(binder, (TcBinderInstance){body,args,count},
                                             (TcBinderInstance){candidate,NULL,0}))
        return candidate;
    BinderEdit edit = {.binder=binder, .arguments=args, .images=count, .scoped=true};
    TcTerm result = edit_term(&edit, body, 0);
    free(edit.memo.slots);
    if (result && cached) {
        cached->body = body;
        cached->count = count;
        cached->result = result;
        memcpy(cached->args, args, count * sizeof(*args));
    } else if (result && wide) {
        WideCache *cache = binder->wide;
        if (cache->used > EDIT_CACHE_SIZE - count) {
            memset(cache->entries, 0, sizeof cache->entries);
            cache->used = 0;
        }
        *wide = (WideEntry){body, result, cache->used, count};
        memcpy(cache->arguments + cache->used, args, count * sizeof(*args));
        cache->used += count;
    }
    return result;
}

TcTerm tc_binder_instantiate(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count) {
    return readback(binder, body, args, count, 0);
}

TcTerm tc_binder_readback(TcBinder *binder, TcBinderInstance image, TcTerm candidate) {
    return readback(binder, image.body, image.arguments, image.count, candidate);
}

TcDecision tc_binder_substitute_scope(TcBinder *binder, TcTerm body, const TcBinderImage *image,
                                      uint32_t count, TcTerm *result) {
    BinderEdit edit = {.binder = binder, .image = image, .images = count, .scoped = true};
    *result = edit_term(&edit, body, 0);
    free(edit.memo.slots);
    if (edit.missing) return TC_DECIDED_DECLINED;
    return *result ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static TcTerm pending_application(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count) {
    TcTerms *terms = binder->terms;
    uint32_t prefix = tc_binder_tag(terms, function) == TC_BINDER_APPLY ? tc_length(terms, function) - 1 : 1;
    if (count > UINT32_MAX - prefix) return 0;
    uint32_t total = prefix + count;
    TcTerm small[16];
    TcTerm *pending = total <= 16 ? small : malloc((size_t)total * sizeof *pending);
    if (!pending) return 0;
    if (tc_binder_tag(terms, function) == TC_BINDER_APPLY) {
        for (uint32_t i = 0; i < prefix; ++i) pending[i] = tc_item(terms, function, i + 1);
    } else {
        pending[0] = function;
    }
    memcpy(pending + prefix, args, (size_t)(count) * sizeof *args);
    TcTerm result = tc_binder_term(terms, TC_BINDER_APPLY, pending, total);
    if (pending != small) free(pending);
    return result;
}

/* Retain the remaining spine without evaluating its operands. */
TcTerm tc_binder_append(TcBinder *binder, TcTerm function, TcTerm spine, uint32_t first) {
    TcTerms *terms = binder->terms;
    TcNode node = terms->node[spine];
    if (node.length <= first) return function;
    return pending_application(binder, function, terms->item + node.start + first, node.length - first);
}

static TcTerm build(TcBinder *binder, TcTerm term, uint64_t first_fresh, uint32_t fresh, unsigned wanted) {
    TcTerms *t = binder->terms;
    ProductWork *work = &binder->products;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            TermInfo info;
            if (!information(binder, term, &info)) return 0;
            result = term;
            if (info.flags & wanted) {
                TcBinderTag tag = tc_binder_tag(t, term);
                if (tag == TC_BINDER_BUILD_FRESH) {
                    uint64_t offset = (uint64_t)tc_value(t, tc_item(t, term, 1));
                    if (offset >= fresh || first_fresh > (uint64_t)INT64_MAX - offset) return 0;
                    TcTerm name = tc_integer(t, (int64_t)(first_fresh + offset));
                    result = name ? tc_binder_term(t, TC_BINDER_NAME, &name, 1) : 0;
                    if (!result) return 0;
                } else {
                    const TcNode node = t->node[term];
                    if (node.length < 2 || arguments > SIZE_MAX - node.length) return 0;
                    ProductFrame *more = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *more);
                    if (!more) return 0;
                    work->frames = more;
                    TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                             arguments + node.length, sizeof *args);
                    if (!args) return 0;
                    work->arguments = args;
                    more[used++] = (ProductFrame){.term = term, .wanted = wanted, .next = 1,
                                                    .count = node.length, .output = arguments};
                    args[arguments] = t->item[node.start];
                    arguments += node.length;
                    term = t->item[node.start + 1];
                    continue;
                }
            }
        }
        if (!used) return result;
        ProductFrame *f = work->frames + used - 1;
        TcTerm *args = work->arguments + f->output;
        if (!f->applying) {
            const TcNode node = t->node[f->term];
            args[f->next] = result;
            f->changed |= result != t->item[node.start + f->next];
            wanted = f->wanted;
            if (++f->next < node.length) {
                term = t->item[node.start + f->next];
                continue;
            }
            TcBinderTag tag = tc_binder_tag(t, f->term);
            if (tag == TC_BINDER_BUILD_APPLY || (tag == TC_BINDER_APPLY && wanted == HAS_APPLICATION)) {
                /* Resume any remaining arguments after reducing the body. */
                result = args[1];
                f->applying = true;
                f->next = 2;
            } else {
                result = f->changed ? tc_expression(t, args, node.length) : f->term;
                if (!result) return 0;
                arguments = f->output;
                --used;
                term = 0;
                continue;
            }
        }
        if (f->next < f->count) {
            if (tc_binder_tag(t, result) == TC_BINDER_LAMBDA) {
                term = tc_binder_substitute(binder, tc_item(t, result, 1), args[f->next++]);
                if (!term) return 0;
                wanted = HAS_APPLICATION;
                continue;
            }
            result = pending_application(binder, result, args + f->next, f->count - f->next);
            if (!result) return 0;
        }
        arguments = f->output;
        --used;
        term = 0;
    }
}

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
    return pending_application(binder, function, args + consumed, count - consumed);
}

TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh) {
    return build(binder, closed_template, first_fresh, fresh, HAS_BUILDER);
}
