#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

enum { HAS_APPLICATION = 1, HAS_BUILDER = 2, RANGE_HIGH = 4, INFO_KNOWN = 8, HAS_LOCAL_NAME = 16 };
/* The low flags summarize a subtree. The high flags describe just
 * this constructor and never propagate to its parent. */
enum {
    EDIT_RIGID = 32, EDIT_INDEX = 64, EDIT_DYNAMIC = 96, EDIT_LAMBDA = 128,
    EDIT_MASK = EDIT_DYNAMIC | EDIT_LAMBDA
};
enum { EDIT_CACHE_SIZE = 65536, SHORT_SPINE = 6, WIDE_SLOTS = 8192, WIDE_ARGS = 131072 };
/* A single large binder can request lifts at many depths. Keep the
 * depth-indexed entries apart from short substitutions and spines. */
enum { LIFT_CACHE_SIZE = 131072, ORIGIN_ROWS = 131072 };

/* Every loose index i sets bit i modulo 32. A collision can only
 * cause an unnecessary read. The loose range is still exact. */
typedef struct {
    uint64_t loose;
    unsigned flags;
    uint32_t slots;
} TermInfo;

typedef struct { TcTerm body; uint32_t parameter; TcTerm result; } EditEntry;
typedef struct { TcTerm label, value; } IndexTerm;
enum { INDEX_COUNT = 64 };
typedef struct { TcTerm body, args[SHORT_SPINE], result; uint32_t count, packed; } InstanceEntry;
typedef struct { TcTerm body, result; uint32_t start, count, packed; } WideEntry;
typedef struct {
    WideEntry entries[WIDE_SLOTS];
    uint32_t used;
    TcTerm arguments[WIDE_ARGS];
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

/* On a rigid record of up to three fields, at most two parts wait.
 * Wide records, variable heads and deeper stacks use the general
 * traversal with the same depth-indexed memo. No frame holds a pointer
 * into the term store across a possible insertion. */
typedef struct { TcTerm source, left, middle; uint32_t cutoff; } NarrowFrame;
enum { NARROW_DEPTH = 128 };

enum { LOCAL_EDIT_ROWS = 4096 };
typedef struct {
    uint64_t key;
    uint32_t walk;
    TcTerm result;
} EditRow;

typedef struct {
    uint32_t walk;
    EditRow *rows;
    NarrowFrame *stack;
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

typedef struct { TcTerm tag, call, head; uint32_t arity; } SpineEntry;

typedef struct { TcTerm source, depth, amount, result; } LiftEntry;
typedef struct { TcTerm source, depth, argument, result; } CachedOpening;
typedef struct {
    TcTerm source, result;
    uint8_t depth, count, left, right;
    TcTerm x, y;
} SparseImage;

enum { TUPLE_SLOTS = 131072 };
typedef struct { TcTerm label, x, y, result; } EditedTuple;

/* Each plan is a postorder walk over the open part of a source term.
 * A slot is read at its own binder depth. Nonzero child numbers name
 * earlier instructions. Other children are independent of this walk. */
enum { PLAN_SLOTS = 131072, PLAN_WORDS = 1048576, PLAN_LIMIT = 256 };
typedef struct {
    TcTerm label, result;
    union {
        struct { TcTerm x, y; };
        struct { uint32_t slot, depth; };
    };
    uint16_t left, right;
    uint32_t length;
} PlanWord;

typedef struct {
    TcTerm source;
    uint32_t start;
    uint16_t count, attempts_left;
} Plan;

typedef struct {
    TcTerm source;
    uint32_t depth;
    uint32_t walk;
    uint16_t output;
} PlanKey;

typedef struct {
    TcTerm term;
    uint32_t depth;
    uint16_t left;
    uint8_t next, binds;
} PlanFrame;

typedef struct {
    uint32_t used, seen_walk;
    Plan table[PLAN_SLOTS];
    PlanWord *word;
    size_t capacity;
    PlanFrame frame[PLAN_LIMIT];
    PlanKey seen[256];
} PlanStore;

enum { FIELD_ROWS = 16, FIELD_WIDTH = 128 };
typedef struct {
    TcTerm source;
    uint32_t needed;
    uint16_t slot[FIELD_WIDTH];
} FieldPlan;

struct TcBinder {
    TcTerms *terms;
    InfoFrame *info_frames;
    size_t info_capacity;
    EditWork substitution, shift;
    ProductWork products;
    EditEntry *substitutions, *shifts;
    InstanceEntry *instances;
    SpineEntry *spines;
    LiftEntry *lifts, *origins;
    CachedOpening *openings;
    SparseImage *sparse;
    EditedTuple *tuples;
    PlanStore *plans;
    unsigned plan_requests, tuple_requests;
    WideCache *wide;
    FieldPlan *fields;
    uint64_t collection;
    IndexTerm indices[INDEX_COUNT];
};

/* A result of an edit is a function of the terms alone, so what one user
 * learned holds for the next one. The table of terms keeps one released
 * binder with its caches, and a collection empties them as always. */
TcBinder *tc_binder_new(TcTerms *terms) {
    TcBinder *binder = terms->idle_binder;
    if (binder) {
        terms->idle_binder = NULL;
        return binder;
    }
    binder = calloc(1, sizeof *binder);
    if (binder) binder->terms = terms;
    return binder;
}

static void release_work(TcBinder *binder) {
    free(binder->substitutions);
    free(binder->shifts);
    free(binder->instances);
    free(binder->spines);
    free(binder->lifts);
    free(binder->origins);
    free(binder->openings);
    free(binder->sparse);
    free(binder->tuples);
    if (binder->plans) free(binder->plans->word);
    free(binder->plans);
    free(binder->wide);
    free(binder->fields);
    free(binder->info_frames);
    free(binder->substitution.stack);
    free(binder->shift.stack);
    free(binder->substitution.rows);
    free(binder->shift.rows);
    free(binder->substitution.frames);
    free(binder->substitution.arguments);
    free(binder->shift.frames);
    free(binder->shift.arguments);
    free(binder->products.frames);
    free(binder->products.arguments);
}

static void discard(void *binder) {
    if (!binder) return;
    release_work(binder);
    free(binder);
}

void tc_binder_free(TcBinder *binder) {
    if (!binder) return;
    TcTerms *terms = binder->terms;
    if (terms->idle_binder) {
        discard(binder);
        return;
    }
    terms->idle_binder = binder;
    terms->free_binder = discard;
}

void tc_terms_reset_binder(TcTerms *terms) {
    if (!terms || !terms->idle_binder) return;
    discard(terms->idle_binder);
    terms->idle_binder = NULL;
}

void tc_binder_forget_recycled(TcBinder *binder) {
    if (binder->substitutions)
        memset(binder->substitutions, 0, EDIT_CACHE_SIZE * sizeof *binder->substitutions);
    if (binder->shifts)
        memset(binder->shifts, 0, EDIT_CACHE_SIZE * sizeof *binder->shifts);
    if (binder->plans) {
        memset(binder->plans->table, 0, sizeof binder->plans->table);
        binder->plans->used = 0;
    }
    if (binder->tuples)
        memset(binder->tuples, 0, TUPLE_SLOTS * sizeof *binder->tuples);
    if (binder->sparse)
        memset(binder->sparse, 0, EDIT_CACHE_SIZE * sizeof *binder->sparse);
    if (binder->origins)
        memset(binder->origins, 0, ORIGIN_ROWS * sizeof *binder->origins);
    if (binder->openings)
        memset(binder->openings, 0, EDIT_CACHE_SIZE * sizeof *binder->openings);
    if (binder->lifts)
        memset(binder->lifts, 0, LIFT_CACHE_SIZE * sizeof *binder->lifts);
    if (binder->spines)
        memset(binder->spines, 0, EDIT_CACHE_SIZE * sizeof *binder->spines);
    if (binder->instances)
        memset(binder->instances, 0, EDIT_CACHE_SIZE * sizeof *binder->instances);
    if (binder->fields) memset(binder->fields, 0, FIELD_ROWS * sizeof *binder->fields);
    if (binder->wide) {
        memset(binder->wide->entries, 0, sizeof binder->wide->entries);
        binder->wide->used = 0;
    }
    memset(binder->indices, 0, sizeof binder->indices);
    binder->collection = binder->terms->collections;
}

/* An application has the form (tag function argument). Retain a
 * bounded set of recently observed heads. The spine depends on the
 * syntax alone, including the caller's choice of application tag. */
TcTerm tc_binder_spine(TcBinder *binder, TcTerm tag, TcTerm call, uint32_t *argc) {
    TcTerms *terms = binder->terms;
    if (binder->collection != terms->collections) tc_binder_forget_recycled(binder);
    if (!binder->spines)
        binder->spines = calloc(EDIT_CACHE_SIZE, sizeof *binder->spines);
    SpineEntry *cache = binder->spines;
    SpineEntry *slot = cache ? cache + (call & (EDIT_CACHE_SIZE - 1)) : NULL;
    if (slot && slot->tag == tag && slot->call == call) {
        *argc = slot->arity;
        return slot->head;
    }
    TcTerm root = call;
    uint32_t n = 0;
    while (call && call < terms->nodes) {
        const TcNode *node = terms->node + call;
        if (node->kind != TC_EXPRESSION || !node->length || tc_expression_label(node->value) != tag) break;
        ++n;
        call = node->length < 2 ? 0 : tc_read_item(terms, (size_t)node->start + 1);
    }
    if (slot) *slot = (SpineEntry){tag, root, call, n};
    *argc = n;
    return call;
}

TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value) {
    const TcNode *node = terms->node + value;
    if (node->kind != TC_EXPRESSION || !node->length || node->head) return TC_SYNTAX;
    const TcNode *head = terms->node + tc_expression_label(node->value);
    if (head->kind != TC_BINDING && (head->kind != TC_INTEGER || !terms->integer_marks)) return TC_SYNTAX;
    int64_t tag = head->value;
    int64_t last = head->kind == TC_BINDING ? TC_ACTIVATE : TC_BINDER_BUILD_FRESH;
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
    TcTerm mark = terms->integer_marks ? tc_integer(terms, tag) : tc_binding(terms, tag);
    return form_with_head(terms, mark, args, count);
}

TcTerm tc_binding_form(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    return form_with_head(terms, tc_binding(terms, tag), args, count);
}
static void *grow_work(void *old, size_t *capacity, size_t need, size_t width) {
    if (need <= *capacity) return tc_moved(old, need, *capacity, width);
    size_t n = *capacity ? *capacity : 32;
    while (n < need && n <= SIZE_MAX / 2) n *= 2;
    if (n < need || n > SIZE_MAX / width) return NULL;
    void *items = tc_memory(old, n, width);
    if (items) *capacity = n;
    return items;
}

/* An open expression with an edit summary uses its scratch word
 * for support. The interning index stores its hash separately. */
static inline uint32_t loose_slots(const TcNode *node) {
    return node->hash;
}

static TermInfo saved_info(const TcNode *node) {
    uint64_t upper = node->binder_flags & RANGE_HIGH ? UINT64_C(1) << 32 : 0;
    uint64_t loose = upper | node->loose;
    uint32_t slots = !loose ? 0 : (node->binder_flags & EDIT_MASK) ? loose_slots(node) : UINT32_MAX;
    return (TermInfo){loose, node->binder_flags & (HAS_APPLICATION | HAS_BUILDER | HAS_LOCAL_NAME), slots};
}

static unsigned edit_shape(const TcTerms *terms, const TcNode *node, TcBinderTag tag) {
    if (tag == TC_BINDER_INDEX) return EDIT_INDEX;
    if (tag == TC_BINDER_LAMBDA) return EDIT_LAMBDA;
    if (tag == TC_SYNTAX && !node->head && node->kind == TC_EXPRESSION &&
        node->length && terms->node[terms->item[node->start]].kind == TC_EXPRESSION)
        return EDIT_DYNAMIC;
    return EDIT_RIGID;
}

static void save_info(const TcTerms *terms, TcNode *node, TermInfo info, TcBinderTag tag) {
    if (info.loose <= (UINT64_C(1) << 32)) {
        if (info.loose) node->hash = info.slots;
        node->loose = (uint32_t)info.loose;
        node->binder_flags = (uint8_t)(INFO_KNOWN | info.flags | edit_shape(terms, node, tag) |
                                       (info.loose >> 32 ? RANGE_HIGH : 0));
    }
}

/* Postorder fold on the stored DAG. The import may contain arbitrarily deep
 * expressions even when the checker is only inspecting an outer constructor. */
static TcDecision compute_info(TcBinder *binder, TcTerm term, TermInfo *out) {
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
                    if (node->length != 2) return TC_DECIDED_DECLINED;
                    const TcNode *digit = t->node + t->item[node->start + 1];
                    if (digit->kind != TC_INTEGER || (uint64_t)digit->value > UINT32_MAX) return TC_DECIDED_DECLINED;
                    uint64_t index = (uint64_t)digit->value;
                    answer.loose = index + 1;
                    answer.slots = UINT32_C(1) << (index & 31);
                } else if (node->kind == TC_EXPRESSION) {
                    if (tag == TC_BINDER_APPLY) answer.flags = HAS_APPLICATION;
                    if (tag == TC_BINDER_NAME || tag == TC_BINDER_TEXT) answer.flags = HAS_LOCAL_NAME;
                    if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH)
                        answer.flags = HAS_BUILDER;
                    uint32_t first = tag != TC_SYNTAX || node->head ||
                        (node->length && t->node[t->item[node->start]].kind != TC_EXPRESSION)
                        ? 1u : 0u;
                    if (node->length > first) {
                        InfoFrame *more = grow_work(binder->info_frames, &binder->info_capacity,
                                                   depth + 1, sizeof *more);
                        if (!more) { t->failed = true; return TC_DECIDED_NO_MEMORY; }
                        binder->info_frames = more;
                        more[depth++] = (InfoFrame){term, first, answer};
                        term = t->item[node->start + first];
                        continue;
                    }
                }
                save_info(t, node, answer, tag);
            }
        }
        if (!depth) { *out = answer; return TC_DECIDED_ADMITTED; }
        InfoFrame *f = binder->info_frames + depth - 1;
        TcNode *node = t->node + f->term;
        if (answer.loose > f->summary.loose) f->summary.loose = answer.loose;
        f->summary.flags |= answer.flags;
        f->summary.slots |= answer.slots;
        if (++f->next < node->length) {
            term = t->item[node->start + f->next];
        } else {
            answer = f->summary;
            TcBinderTag tag = tc_binder_tag(t, f->term);
            if (tag == TC_BINDER_LAMBDA && answer.loose) {
                --answer.loose;
                /* The low bit may describe index 32 or a higher multiple.
                 * Keep that possibility only while the range permits it. */
                answer.slots = (answer.slots >> 1) | (answer.loose >= 32 ? answer.slots << 31 : 0);
            }
            save_info(t, node, answer, tag);
            --depth;
            term = 0;
        }
    }
}

static inline bool information(TcBinder *binder, TcTerm term, TermInfo *out) {
    TcNode *node = binder->terms->node + term;
    if (!(node->binder_flags & INFO_KNOWN))
        return compute_info(binder, term, out) == TC_DECIDED_ADMITTED;
    *out = saved_info(node);
    return true;
}

/* Keep the temporary summary workspace off the common query path. */
static __attribute__((noinline)) TcDecision closed_unknown(TcTerms *terms, TcTerm term) {
    TcBinder binder = {.terms=terms};
    TermInfo info;
    TcDecision status = compute_info(&binder, term, &info);
    free(binder.info_frames);
    if (status != TC_DECIDED_ADMITTED) return status;
    return info.loose || (info.flags & (HAS_LOCAL_NAME | HAS_BUILDER)) ?
        TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
}

/* A dependent sort may bind indices of its own. Only loose indices
 * and references to a private opening prevent its use at the root. */
TcDecision tc_locally_closed(TcTerms *terms, TcTerm term) {
    if (!term || term >= terms->nodes || !terms->node[term].ground)
        return TC_DECIDED_DECLINED;
    const TcNode *node = terms->node + term;
    if (!(node->binder_flags & INFO_KNOWN)) return closed_unknown(terms, term);
    return node->loose || (node->binder_flags & (RANGE_HIGH | HAS_LOCAL_NAME | HAS_BUILDER)) ?
        TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
}

bool tc_indices_within(TcTerms *terms, TcTerm term, uint64_t binders) {
    TcBinder binder = {.terms = terms};
    TermInfo info;
    bool known = information(&binder, term, &info);
    free(binder.info_frames);
    return known && info.loose <= binders;
}

bool tc_loose_indices(const TcTerms *terms, TcTerm term, uint32_t *range, uint32_t *slots) {
    if (!term || term >= terms->nodes || !terms->node[term].ground) return false;
    const TcNode *node = terms->node + term;
    if (!(node->binder_flags & INFO_KNOWN) || (node->binder_flags & (RANGE_HIGH | HAS_BUILDER))) return false;
    *range = node->loose;
    *slots = saved_info(node).slots;
    return true;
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
    /* A short telescope can open just one field before it is discarded.
     * Delay the large direct-mapped table until this binder sees reuse. */
    if (!*table && !binder->tuples && binder->tuple_requests < 16) return NULL;
    uint32_t slot = edit_index(binder, body, parameter);
    if (!*table) *table = calloc(EDIT_CACHE_SIZE, sizeof **table);
    return *table ? *table + slot : NULL;
}

static inline bool node_is_closed(const TcTerms *t, TcTerm x) {
    const TcNode *n = t->node + x;
    return (n->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN && !n->loose;
}

TcTerm tc_binder_shift(TcBinder *binder, TcTerm value, uint32_t amount) {
    if (!amount || !value) return value;
    if (node_is_closed(binder->terms, value)) return value;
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

/* An index keeps its original tag even when native syntax and rule
 * templates share the same pool. */
static inline TcTerm shifted_index(TcBinder *binder, TcTerm head, uint64_t index) {
    if (index >= INDEX_COUNT || binder->terms->measure || binder->terms->failed)
        return index_term(binder->terms, head, index);
    IndexTerm *item = binder->indices + index;
    if (item->label != head) {
        TcTerm value = index_term(binder->terms, head, index);
        if (!value) return 0;
        *item = (IndexTerm){head, value};
    }
    return item->value;
}

static TcTerm scope_image(BinderEdit *edit, uint64_t index) {
    for (uint32_t i = 0; i < edit->images; ++i)
        if (edit->image[i].index == index) return edit->image[i].value;
    edit->missing = true;
    return 0;
}

/* The table is private to one simultaneous substitution. Nested lifts
 * have their own workspace. On a collision retain the old binding in
 * the ordinary memo, so a shared DAG never turns into a tree walk. */
static inline EditRow *edit_row(EditWork *work, TcTerm t, uint32_t depth) {
    return work->rows ? work->rows + ((t ^ depth) & (LOCAL_EDIT_ROWS - 1)) : NULL;
}

static inline TcTerm recalled(BinderEdit *edit, EditWork *work, TcTerm t, uint32_t depth) {
    EditRow *slot = edit_row(work, t, depth);
    if (slot) {
        if (slot->walk != work->walk) return 0;
        if (slot->key == (((uint64_t)t << 32) | depth)) return slot->result;
    }
    return tc_memo_get(&edit->memo, ((uint64_t)t << 32) | depth);
}

static inline void remember(BinderEdit *edit, EditWork *work, TcTerm t, uint32_t depth, TcTerm result) {
    EditRow *slot = edit_row(work, t, depth);
    if (slot && slot->walk != work->walk)
        *slot = (EditRow){((uint64_t)t << 32) | depth, work->walk, result};
    else
        tc_memo_put(&edit->memo, ((uint64_t)t << 32) | depth, result);
}

/* An inner shift is keyed by its cutoff as well as by the shift.
 * A subterm below a binder may have a different image elsewhere. */
static inline LiftEntry *lift_slot(LiftEntry *rows, TcTerm term, uint32_t depth, uint32_t amount) {
    uint32_t key = term ^ (amount * 0x9e3779b9u) ^ (depth * 0x85ebca6bu);
    return rows + ((key ^ (key >> 16)) & (LIFT_CACHE_SIZE - 1));
}

/* Only complete tuples are reusable. Every child id is nonzero, so
 * the zero in the third position distinguishes a pair from a triple. */
static inline TcTerm edited_expression(TcTerms *terms, EditedTuple *tuples, const TcNode *node, const TcTerm *args) {
    EditedTuple *slot = NULL;
    TcTerm x = 0, y = 0;
    if (tuples && (node->length == 3 || node->length == 2)) {
        x = args[1]; y = node->length == 3 ? args[2] : 0;
        uint32_t h = (x * 0x9e3779b9u) ^ (y * 0x85ebca6bu) ^ args[0];
        slot = tuples + ((h ^ (h >> 16)) & (TUPLE_SLOTS - 1));
        if (slot->x == x && slot->y == y && slot->label == args[0]) return slot->result;
    }
    TcTerm result = tc_expression(terms, args, node->length);
    if (slot && result) *slot = (EditedTuple){args[0], x, y, result};
    return result;
}

/* A plan is optional. The ordinary iterative traversal handles wide
 * records, nonrigid heads and terms outside the bounded plan store. */
static bool make_plan(TcTerms *t, PlanStore *store, Plan *plan) {
    TcTerm term = plan->source;
    uint32_t depth = 0, stack = 0;
    uint16_t count = 0, answer = 0;
    PlanWord *more = grow_work(store->word, &store->capacity, store->used + PLAN_LIMIT, sizeof *more);
    if (!more) return false;
    store->word = more;
    PlanWord *word = more + store->used;
    if (!++store->seen_walk) {
        memset(store->seen, 0, sizeof store->seen);
        ++store->seen_walk;
    }
    uint32_t sw = store->seen_walk;
    for (;;) {
        if (term) {
            const TcNode *node = t->node + term;
            if (!(node->binder_flags & INFO_KNOWN)) return false;
            answer = 0;
            if (saved_info(node).loose > depth) {
                unsigned bucket = (term ^ (depth * 0x9e3779b9u)) & 255;
                PlanKey *key = store->seen + bucket;
                if (key->walk == sw && key->source == term && key->depth == depth) answer = key->output;
                else {
                    if (count >= PLAN_LIMIT || node->kind != TC_EXPRESSION) return false;
                    TcBinderTag tag = tc_binder_tag(t, term);
                    const TcTerm *args = t->item + node->start;
                    if (tag == TC_BINDER_INDEX) {
                        if (node->length != 2 || t->node[args[1]].kind != TC_INTEGER) return false;
                        uint64_t i = (uint64_t)t->node[args[1]].value;
                        if (i > UINT32_MAX || i < depth) return false;
                        word[count++] = (PlanWord){.label=args[0], .slot=(uint32_t)i - depth, .depth=depth};
                        answer = count;
                        *key = (PlanKey){term, depth, sw, count};
                    } else {
                        if ((node->length != 2 && node->length != 3) || stack >= PLAN_LIMIT)
                            return false;
                        if (tag == TC_SYNTAX && !node->head &&
                            t->node[args[0]].kind == TC_EXPRESSION) return false;
                        bool binds = tag == TC_BINDER_LAMBDA;
                        store->frame[stack++] = (PlanFrame){term, depth, 0, 1, binds};
                        term = args[1];
                        depth += binds;
                        continue;
                    }
                }
            }
        }
        if (!stack) {
            if (!count || count != answer) return false;
            plan->start = store->used;
            plan->count = count;
            store->used += count;
            return true;
        }
        PlanFrame *frame = store->frame + stack - 1;
        const TcNode *node = t->node + frame->term;
        const TcTerm *args = t->item + node->start;
        if (frame->next == 1) {
            frame->left = answer;
            if (node->length == 3) {
                frame->next = 2;
                term = args[2];
                depth = frame->depth + frame->binds;
                continue;
            }
        }
        if (count >= PLAN_LIMIT) return false;
        word[count++] = (PlanWord){.label=args[0], .x=args[1],
            .y=node->length == 3 ? args[2] : 0, .length=node->length,
            .result=frame->term, .left=frame->left, .right=node->length == 3 ? answer : 0};
        unsigned bucket = (frame->term ^ (frame->depth * 0x9e3779b9u)) & 255;
        store->seen[bucket] = (PlanKey){frame->term, frame->depth, sw, count};
        answer = count;
        term = 0;
        --stack;
    }
}

/* Avoid building a directory for short-lived binders and compiling
 * one-off bodies. An unsuitable body continues to use the ordinary
 * traversal until the slot changes. */
static Plan *request_plan(TcBinder *binder, TcTerm term) {
    PlanStore *store = binder->plans;
    if (!store) {
        if (++binder->plan_requests < 256) return NULL;
        binder->plan_requests = 0;
        store = binder->plans = calloc(1, sizeof *store);
        if (!store) return NULL;
    }
    Plan *plan = store->table + (term & (PLAN_SLOTS - 1));
    if (plan->source != term) {
        *plan = (Plan){.source=term, .attempts_left=1};
        return NULL;
    }
    if (plan->count) return plan;
    if (plan->attempts_left == 0) return NULL;
    if (store->used > PLAN_WORDS - PLAN_LIMIT) {
        store->used = 0;
        memset(store->table, 0, sizeof store->table);
        *plan = (Plan){.source=term};
    }
    plan->attempts_left = 0;
    return make_plan(binder->terms, store, plan) ? plan : NULL;
}

/* A constructor carries its last two actual children. A hit makes
 * the same term as rebuilding it. Slots are read afresh, including
 * lifts under binders and lowering of references past the arguments. */
static TcTerm run_plan(TcBinder *binder, Plan *plan, const TcTerm *args, uint32_t count,
                       EditedTuple *tuples) {
    TcTerms *terms = binder->terms;
    PlanWord *words = binder->plans->word + plan->start;
    for (unsigned j = 0; j < plan->count; ++j) {
        PlanWord *op = words + j;
        if (!op->length) {
            if (op->slot < count) {
                TcTerm value = args[count - 1 - op->slot];
                op->result = (op->depth && !node_is_closed(terms, value)) ? tc_binder_shift(binder, value, op->depth) : value;
            } else op->result = shifted_index(binder, op->label, op->depth + op->slot - count);
            if (!op->result) return 0;
        } else {
            TcTerm x = op->left ? words[op->left - 1].result : op->x;
            TcTerm y = op->right ? words[op->right - 1].result : op->y;
            if (x != op->x || y != op->y) {
                TcTerm items[] = {op->label, x, y};
                TcNode node = {.length=op->length};
                TcTerm made = edited_expression(terms, tuples, &node, items);
                if (!made) return 0;
                op->x = x; op->y = y; op->result = made;
            }
        }
    }
    return words[plan->count - 1].result;
}

typedef enum { EDIT_LIFT, EDIT_OPEN, EDIT_APPLY, EDIT_SCOPE } EditMode;

static inline EditMode edit_mode(const BinderEdit *edit) {
    if (edit->arguments) return EDIT_APPLY;
    if (edit->scoped) return EDIT_SCOPE;
    return edit->replacement ? EDIT_OPEN : EDIT_LIFT;
}

static inline __attribute__((always_inline)) TcTerm edit_variable(
        EditMode mode, BinderEdit *edit, const TcNode *source, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *terms = binder->terms;
    TcTerm head = terms->item[source->start];
    TcTerm digit = terms->item[source->start + 1];
    uint64_t index = (uint64_t)terms->node[digit].value;
    if (mode == EDIT_LIFT) return shifted_index(binder, head, index + edit->amount);
    uint64_t slot = index - depth;
    if (mode == EDIT_SCOPE) {
        TcTerm image = scope_image(edit, slot);
        return image ? tc_binder_shift(binder, image, depth) : 0;
    }
    uint32_t count = mode == EDIT_OPEN ? 1 : edit->images;
    if (slot >= count) return shifted_index(binder, head, index - count);
    TcTerm argument = mode == EDIT_OPEN ? edit->replacement : edit->arguments[count - 1 - slot];
    return (depth && !node_is_closed(terms, argument)) ? tc_binder_shift(binder, argument, depth) : argument;
}

static inline void ensure_edit_walk(EditWork *work) {
    if (!work->rows) work->rows = calloc(LOCAL_EDIT_ROWS, sizeof *work->rows);
    if (!++work->walk) {
        if (work->rows) memset(work->rows, 0, LOCAL_EDIT_ROWS * sizeof *work->rows);
        ++work->walk;
    }
}

static TcTerm edit_records(BinderEdit *edit, TcTerm term, uint32_t depth, EditWork *work,
                           EditedTuple *tuples, LiftEntry *lifts) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            const TcNode *read = t->node + term;
            bool open;
            if (read->binder_flags & INFO_KNOWN) {
                open = read->loose > depth || (read->binder_flags & RANGE_HIGH);
            } else {
                TermInfo info;
                if (compute_info(binder, term, &info) != TC_DECIDED_ADMITTED) return 0;
                open = info.loose > depth;
            }
            result = term;
            if (open) {
                result = recalled(edit, work, term, depth);
                if (lifts && !result) {
                    const LiftEntry *e = lift_slot(lifts, term, depth, edit->amount);
                    if (e->source == term && e->depth == depth && e->amount == edit->amount)
                        result = e->result;
                }
                if (!result) {
                    const TcNode node = t->node[term];
                    unsigned flags = node.binder_flags;
                    if (!(flags & EDIT_MASK)) flags = edit_shape(t, &node, tc_binder_tag(t, term));
                    if ((flags & EDIT_MASK) == EDIT_INDEX) {
                        result = edit_variable(edit_mode(edit), edit, &node, depth);
                        if (!result) return 0;
                        /* Only a child can recur in this traversal. */
                        if (used) remember(edit, work, term, depth, result);
                    } else {
                        uint32_t first = (flags & EDIT_MASK) != EDIT_DYNAMIC;
                        bool binds = (flags & EDIT_LAMBDA) != 0;
                        if (node.length <= first || (binds && depth == UINT32_MAX) ||
                            arguments > SIZE_MAX - node.length) return 0;
                        EditFrame *f = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *f);
                        if (!f) return 0;
                        work->frames = f;
                        TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                                 arguments + node.length, sizeof *args);
                        if (!args) return 0;
                        work->arguments = args;
                        f[used++] = (EditFrame){term, depth, first, arguments, false, binds};
                        args[arguments] = t->item[node.start];
                        arguments += node.length;
                        term = t->item[node.start + first];
                        depth += binds;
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
                result = edited_expression(t, tuples, &node, args);
                if (!result) return 0;
            }
            if (lifts)
                *lift_slot(lifts, f->term, f->depth, edit->amount) =
                    (LiftEntry){f->term, f->depth, edit->amount, result};
            if (used > 1) remember(edit, work, f->term, f->depth, result);
            arguments = f->output;
            --used;
            term = 0;
        }
    }
}

/* A lift can start anywhere in the gap above the last protected
 * index. An opening may do so only when it reads no replacement
 * there. Deep cutoffs retain the complete depth. */
static inline uint32_t effective_cutoff(uint32_t slots, uint32_t depth, bool replace) {
    if (!depth || depth >= 31) return depth;
    uint32_t next = UINT32_C(1) << depth;
    if (replace && (slots & next)) return depth;
    uint32_t lower = slots & (next - 1);
    return lower ? 32u - (unsigned)__builtin_clz(lower) : 0;
}

/* An earlier lift inserted an interval of unused positions. A
 * simultaneous opening wholly inside that interval cannot observe any
 * argument. A later lift anywhere in the interval extends it. */
static inline TcTerm previous_shift(TcBinder *binder, TcTerm term, uint32_t depth,
                                    EditMode mode, const BinderEdit *edit) {
    const LiftEntry *origin = binder->origins + (term & (ORIGIN_ROWS - 1));
    if (origin->result != term || depth < origin->depth) return 0;
    uint32_t start = depth - origin->depth;
    uint32_t drop = mode == EDIT_LIFT ? 0 : mode == EDIT_OPEN ? 1 : edit->images;
    if (start > origin->amount || drop > origin->amount - start ||
        edit->amount > UINT32_MAX - origin->amount) return 0;
    uint32_t amount = origin->amount - drop + edit->amount;
    if (!amount) return origin->source;
    const LiftEntry *e = lift_slot(binder->lifts, origin->source, origin->depth, amount);
    return e->source == origin->source && e->depth == origin->depth && e->amount == amount ?
        e->result : 0;
}

/* Index a shift in both directions. If two inserted intervals meet,
 * retain the combined displacement from their original source. Both
 * tables belong to one binder and are cleared when identifiers recycle. */
static inline void remember_shift(TcBinder *binder, LiftEntry entry) {
    *lift_slot(binder->lifts, entry.source, entry.depth, entry.amount) = entry;
    if (!binder->origins || entry.source == entry.result) return;
    const LiftEntry *prior = binder->origins + (entry.source & (ORIGIN_ROWS - 1));
    if (prior->result == entry.source && prior->depth <= entry.depth &&
        entry.depth - prior->depth <= prior->amount &&
        prior->amount <= UINT32_MAX - entry.amount) {
        entry.source = prior->source;
        entry.depth = prior->depth;
        entry.amount += prior->amount;
        *lift_slot(binder->lifts, entry.source, entry.depth, entry.amount) = entry;
    }
    binder->origins[entry.result & (ORIGIN_ROWS - 1)] = entry;
}

/* The three frequent edits share this walk. Specialize at its entry
 * so that a lift never probes openings and a substitution never
 * updates the lift table. Sparse scope images use the general walker. */
static inline __attribute__((always_inline)) TcTerm edit_narrow(
        EditMode mode, BinderEdit *edit, TcTerm term, uint32_t depth,
        EditWork *work, EditedTuple *tuples, LiftEntry *lifts) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    if (!work->stack) work->stack = malloc(NARROW_DEPTH * sizeof *work->stack);
    NarrowFrame *stack = work->stack;
    if (mode == EDIT_OPEN && !binder->openings)
        binder->openings = calloc(EDIT_CACHE_SIZE, sizeof *binder->openings);
    CachedOpening *openings = mode == EDIT_OPEN ? binder->openings : NULL;
    SparseImage *sparse = NULL;
    if (mode == EDIT_APPLY && edit->images < 32) {
        if (!binder->sparse) binder->sparse = calloc(EDIT_CACHE_SIZE, sizeof *binder->sparse);
        sparse = binder->sparse;
    }
    if (!stack) return edit_records(edit, term, depth, work, tuples, lifts);
    /* The summary fold visits every edge the edit can follow. All
     * those children have summaries by the time the root is known.
     * An index is a leaf. It needs no traversal memo of its own. */
    if (!(t->node[term].binder_flags & INFO_KNOWN)) {
        TermInfo info;
        if (compute_info(binder, term, &info) != TC_DECIDED_ADMITTED) return 0;
    }
    unsigned height = 0, visited = 0;
    bool memo_active = false;
    TcTerm result;
    for (;;) {
        const TcNode *node = t->node + term;
        unsigned flags = node->binder_flags;
        if (!(flags & RANGE_HIGH) && node->loose <= depth) {
            result = term;
        } else if ((flags & EDIT_MASK) == EDIT_INDEX) {
            result = edit_variable(mode, edit, node, depth);
            if (!result) return 0;
        } else if (node->length < 2 || node->length > 4 ||
                   (flags & EDIT_MASK) == EDIT_DYNAMIC || height >= NARROW_DEPTH) {
            if (!memo_active) { ensure_edit_walk(work); memo_active = true; }
            result = edit_records(edit, term, depth, work, tuples, lifts);
            if (!result) return 0;
            if (height) remember(edit, work, term, depth, result);
        } else {
            result = memo_active ? recalled(edit, work, term, depth) : 0;
            if (lifts && !result) {
                uint32_t at = effective_cutoff(loose_slots(node), depth, false);
                const LiftEntry *e = lift_slot(lifts, term, at, edit->amount);
                if (e->source == term && e->depth == at && e->amount == edit->amount)
                    result = e->result;
            }
            if (!result && openings) {
                const CachedOpening *e = openings + (term & (EDIT_CACHE_SIZE - 1));
                if (e->source == term &&
                    e->depth == effective_cutoff(loose_slots(node), depth, true) &&
                    (!e->argument || edit->replacement == e->argument))
                    result = e->result;
            }
            if (!result && sparse) {
                const SparseImage *e = sparse + (term & (EDIT_CACHE_SIZE - 1));
                if (e->source == term && e->depth == depth && e->count == edit->images &&
                    (!e->x || e->x == edit->arguments[e->left]) &&
                    (!e->y || e->y == edit->arguments[e->right]))
                    result = e->result;
            }
            if (!result && binder->origins)
                result = previous_shift(binder, term, depth, mode, edit);
            if (!result) {
                if (!memo_active && ++visited >= 24u) { ensure_edit_walk(work); memo_active = true; }
                stack[height++] = (NarrowFrame){term, 0, 0, depth};
                if (flags & EDIT_LAMBDA) {
                    if (depth == UINT32_MAX) return 0;
                    ++depth;
                }
                term = t->item[node->start + 1];
                const TcNode *first = t->node + term;
                if (node->length >= 3 &&
                    !(first->binder_flags & RANGE_HIGH) &&
                    first->loose <= depth) {
                    stack[height-1].left = term;
                    term = t->item[node->start + 2];
                    if (node->length == 4) {
                        const TcNode *middle = t->node + term;
                        if (!(middle->binder_flags & RANGE_HIGH) &&
                            middle->loose <= depth) {
                            stack[height-1].middle = term;
                            term = t->item[node->start + 3];
                        }
                    }
                }
                continue;
            }
        }
        for (;;) {
            if (!height) return result;
            NarrowFrame *frame = stack + height - 1;
            const TcNode *parent = t->node + frame->source;
            const TcTerm *children = t->item + parent->start;
            if (!frame->left && parent->length >= 3) {
                frame->left = result;
                term = children[2];
                depth = frame->cutoff + !!(parent->binder_flags & EDIT_LAMBDA);
                const TcNode *right = t->node + term;
                if ((right->binder_flags & RANGE_HIGH) ||
                    right->loose > depth) break;
                result = term;
            }
            if (parent->length == 4 && !frame->middle) {
                frame->middle = result;
                term = children[3];
                depth = frame->cutoff + !!(parent->binder_flags & EDIT_LAMBDA);
                const TcNode *last = t->node + term;
                if ((last->binder_flags & RANGE_HIGH) ||
                    last->loose > depth) break;
                result = term;
            }
            TcTerm left = frame->left ? frame->left : result;
            TcTerm middle = frame->middle ? frame->middle : result;
            if (left == children[1] && (parent->length == 2 || middle == children[2]) &&
                (parent->length < 4 || result == children[3])) {
                result = frame->source;
            } else {
                TcTerm parts[] = {children[0], left, middle, result};
                result = edited_expression(t, tuples, parent, parts);
                if (!result) return 0;
            }
            if (lifts) {
                uint32_t at = effective_cutoff(loose_slots(&t->node[frame->source]), frame->cutoff, false);
                remember_shift(binder, (LiftEntry){frame->source, at, edit->amount, result});
            }
            if (openings) {
                TcTerm argument = edit->replacement;
                if (!(loose_slots(&t->node[frame->source]) & (UINT32_C(1) << (frame->cutoff & 31))))
                    argument = 0;
                openings[frame->source & (EDIT_CACHE_SIZE - 1)] =
                    (CachedOpening){frame->source,
                        effective_cutoff(loose_slots(&t->node[frame->source]), frame->cutoff, true),
                        argument, result};
            }
            /* Given the same source, depth and arity, only arguments
             * read by a loose slot can change the image. Keep up to
             * two such arguments, in their original positions. */
            if (sparse && frame->cutoff <= 31 - edit->images) {
                unsigned n = edit->images;
                uint32_t bits = loose_slots(&t->node[frame->source]) >> frame->cutoff;
                uint32_t a = bits & ((UINT32_C(1) << n) - 1), b = a & (a - 1);
                if (!(b & (b - 1))) {
                    unsigned j = a ? n - 1 - __builtin_ctz(a) : 0;
                    unsigned k = b ? n - 1 - __builtin_ctz(b) : 0;
                    /* The support window bounds depth and arity by 31.
                     * Every recorded argument position lies within it. */
                    sparse[frame->source & (EDIT_CACHE_SIZE - 1)] =
                        (SparseImage){frame->source, result, (uint8_t)frame->cutoff,
                            (uint8_t)n, (uint8_t)j, (uint8_t)k,
                            a ? edit->arguments[j] : 0, b ? edit->arguments[k] : 0};
                }
            }
            if (--height && memo_active) remember(edit, work, frame->source, frame->cutoff, result);
        }
    }
}

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    EditWork *work = edit->replacement || edit->scoped ? &binder->substitution : &binder->shift;
    if (binder->collection != t->collections) tc_binder_forget_recycled(binder);
    if (!binder->tuples && ++binder->tuple_requests >= 128) {
        binder->tuple_requests = 0;
        binder->tuples = calloc(TUPLE_SLOTS, sizeof *binder->tuples);
    }
    EditedTuple *tuples = t->measure || t->failed ? NULL : binder->tuples;
    if (!depth && !t->measure && !t->failed && (edit->replacement || edit->arguments)) {
        Plan *plan = request_plan(binder, term);
        if (plan) {
            if (edit->replacement) return run_plan(binder, plan, &edit->replacement, 1, tuples);
            return run_plan(binder, plan, edit->arguments, edit->images, tuples);
        }
    }
    LiftEntry *lifts = NULL;
    if (edit->amount) {
        if (!binder->lifts) binder->lifts = calloc(LIFT_CACHE_SIZE, sizeof *binder->lifts);
        if (tuples && binder->lifts && !binder->origins)
            binder->origins = calloc(ORIGIN_ROWS, sizeof *binder->origins);
        lifts = binder->lifts;
    }
    /* Only bump walk & touch work->rows if edit_narrow enters DAG mode (>= 24 nodes) or edit_records runs. */
    if (!term) return 0;
    if (tuples) {
        if (edit->amount) return edit_narrow(EDIT_LIFT, edit, term, depth, work, tuples, lifts);
        if (edit->replacement) return edit_narrow(EDIT_OPEN, edit, term, depth, work, tuples, NULL);
        if (edit->arguments) return edit_narrow(EDIT_APPLY, edit, term, depth, work, tuples, NULL);
    }
    ensure_edit_walk(work);
    return edit_records(edit, term, depth, work, tuples, lifts);
}

static bool is_name(const TcTerms *terms, TcTerm term) {
    return tc_kind(terms, term) == TC_SYMBOL || tc_binder_tag(terms, term) == TC_BINDER_NAME;
}

/* The items of an expression, one behind the other. Those of a number are written to `pair`. */
static const TcTerm *items_of(const TcTerms *t, TcTerm term, TcTerm pair[2]) {
    size_t start = t->node[term].start;
    if (!tc_is_number(t, term)) return t->item + start;
    pair[0] = t->item[start];
    pair[1] = tc_read_item(t, start + 1);
    return pair;
}

/* Whether the term is a number in which none of these stands. */
static bool number_without(const TcTerms *terms, TcTerm term, const TcTerm *names, uint32_t count) {
    if (!tc_is_number(terms, term)) return false;
    for (uint32_t i = 0; names && i < count; ++i)
        if (names[i] && tc_digits_hold(terms, term, names[i])) return false;
    return true;
}

/* Invert an application of an unknown to distinct names in opening order.
 * The subject is closed relative to those names and any surrounding scope.
 * At depth d the last parameter is index d. Existing inner indices stay
 * bound where they were. A loose index cannot stand for a supplied name.
 * A closed compound term is captured like a name, at each of its occurrences.
 * Memo keys include depth because a shared child may occur under two scopes. */
static TcTerm capture(TcTerms *terms, const TcTerm *names, const uint32_t *spine,
                      uint32_t count, TcTerm subject, uint64_t *remaining) {
    EditWork work = {0};
    TcTermMemo memo = {0};
    size_t used = 0, arguments = 0;
    TcTerm term = subject, result = 0, answer = 0;
    uint32_t depth = 0;
    bool compound = false;
    for (uint32_t i = 0; names && i < count; ++i) compound |= names[i] && !is_name(terms, names[i]);
    for (;;) {
        if (term) {
            uint64_t key = ((uint64_t)term << 32) | depth;
            result = tc_memo_get(&memo, key);
            if (!result) {
                if (remaining && !*remaining) goto done;
                if (remaining) --*remaining;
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
                bool name = node.kind == TC_SYMBOL || tag == TC_BINDER_NAME;
                uint32_t captured = count;
                if (names && (name || compound))
                    for (captured = 0; captured < count && term != names[captured]; ++captured) {}
                if (captured < count) {
                    uint64_t index = (uint64_t)depth + count - 1 - captured;
                    if (index > UINT32_MAX) goto done;
                    TcTerm n = tc_integer(terms, (int64_t)index);
                    if (!n || !(result = tc_binding_form(terms, TC_BINDER_INDEX, &n, 1))) goto done;
                } else if (names && name) {
                    /* another name stays */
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
                } else if (node.kind == TC_EXPRESSION && node.length && !number_without(terms, term, names, count)) {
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
                    term = tc_read_item(terms, (size_t)node.start + tagged);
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
        f->changed |= result != tc_read_item(terms, (size_t)node.start + f->next);
        if (++f->next < node.length) {
            term = tc_read_item(terms, (size_t)node.start + f->next);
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
        if (!names[i] || names[i] >= terms->nodes || !is_name(terms, names[i])) return 0;
        for (uint32_t j = 0; j < i; ++j) if (names[i] == names[j]) return 0;
    }
    return capture(terms, names, NULL, count, subject, NULL);
}

TcTerm tc_binder_abstract(TcTerms *terms, TcTerm argument, TcTerm subject) {
    return tc_binder_abstract_within(terms, argument, subject, NULL);
}

TcTerm tc_binder_abstract_within(TcTerms *terms, TcTerm argument, TcTerm subject, uint64_t *remaining) {
    if (!terms || !argument || argument >= terms->nodes || !subject || subject >= terms->nodes) return 0;
    TcBinder binder = {.terms = terms};
    TermInfo info;
    bool closed = tc_ground(terms, argument) && information(&binder, argument, &info) &&
                  !info.loose && !(info.flags & HAS_BUILDER);
    free(binder.info_frames);
    return closed ? capture(terms, &argument, NULL, 1, subject, remaining) : 0;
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
    TcBinder *binder = tc_binder_new(t);
    if (!binder) return false;
    TcTerm closure = 0;
    bool ok = tc_binder_substitute_scope(binder, body, inverse, from->width, &closure)
              == TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; ok && i < from->width; ++i)
        ok = (closure = tc_binding_form(t, TC_BINDER_LAMBDA, &closure, 1)) != 0;
    ok = ok && reopen(binder, from, call, closure, body);
    tc_binder_free(binder);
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
        !(t->node[pattern].binding & TC_NODE_BINDING) || tc_ground(t, pattern)) return false;
    if (!tc_ground(t, value)) return project_heads(t, pattern, value, unknowns, values, fuel);
    PatternAnswer small[8] = {0};
    PatternAnswer *answers = unknowns <= 8 ? small : calloc(unknowns, sizeof *answers);
    if (!answers) return false;
    TcBinder *binder = NULL;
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
                answer->closure = capture(t, NULL, spine.index, spine.width, value, NULL);
                if (!answer->closure) goto done;
            }
            if ((!binder && !(binder = tc_binder_new(t))) ||
                !reopen(binder, &spine, pattern, answer->closure, value)) goto done;
        } else {
            if (tc_length(t, value) != node.length || tc_kind(t, tc_item(t, value, 0)) == TC_BINDING ||
                node.length > left || used > SIZE_MAX - node.length) goto done;
            for (uint32_t i = node.length; i; --i) {
                TcTerm a = t->item[node.start + i - 1], b = tc_item(t, value, i - 1);
                if (a == b) {
                    /* Do not elide a conversion or text operation. */
                    if (t->node[a].binding & TC_NODE_BINDING) goto done;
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
    tc_binder_free(binder);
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
        TcTerm half_x[2], half_y[2];
        const TcTerm *xs = items_of(terms, x.code, half_x), *ys = items_of(terms, y.code, half_y);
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

static TcTerm direct_fields(TcBinder *binder, TcTerm body, const TcTerm *args,
                            uint32_t count, TcTerm candidate);

TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument) {
    if (!argument || !body) return 0;
    TcTerms *terms = binder->terms;
    if (node_is_closed(terms, body)) return body;
    const TcNode *node = terms->node + body;
    if (node->length == 2 && tc_binder_tag(terms, body) == TC_BINDER_INDEX) {
        TcTerm item = terms->item[node->start + 1];
        const TcNode *digit = terms->node + item;
        if (digit->kind == TC_INTEGER && digit->value == 0) return argument;
    }
    if (!(node->binder_flags & INFO_KNOWN)) {
        TermInfo info;
        if (!information(binder, body, &info)) return 0;
        if (!info.loose) return body;
        node = terms->node + body;
    }
    if (node->kind == TC_EXPRESSION && node->length >= 2 && node->length <= FIELD_WIDTH) {
        TcTerm projected = direct_fields(binder, body, &argument, 1, 0);
        if (projected) return projected;
        if (terms->failed) return 0;
    }
    EditEntry *cached = edit_slot(binder, &binder->substitutions, body, argument);
    if (cached && cached->body == body && cached->parameter == argument && cached->result) return cached->result;
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, 0);
    free(edit.memo.slots);
    if (result && cached) *cached = (EditEntry){body, argument, result};
    return result;
}

TcTerm tc_open_abstraction(TcTerms *terms, TcTerm abstraction, TcTerm argument) {
    if (tc_binder_tag(terms, abstraction) != TC_BINDER_LAMBDA) return 0;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) { terms->failed = true; return 0; }
    TcTerm result = tc_binder_substitute(binder, tc_item(terms, abstraction, 1), argument);
    tc_binder_free(binder);
    return result;
}

TcTerm tc_binder_substitute_at(TcBinder *binder, TcTerm body, uint32_t index, TcTerm argument) {
    if (!index || !argument) return tc_binder_substitute(binder, body, argument);
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, index);
    free(edit.memo.slots);
    return result;
}

/* A record whose only open children are outer parameters needs no
 * tree walk. Store the positions and leave every other child as read.
 * Lambda and variable heads use the general binder traversal. */
static bool field_plan(TcBinder *binder, FieldPlan *plan, TcTerm term) {
    TcTerms *terms = binder->terms;
    const TcNode *node = terms->node + term;
    const TcTerm *children = terms->item + node->start;
    TcBinderTag head = tc_binder_tag(terms, term);
    if (head == TC_BINDER_LAMBDA || head == TC_BINDER_INDEX ||
        (head == TC_SYNTAX && !node->head && terms->node[children[0]].kind == TC_EXPRESSION))
        return false;
    uint32_t needed = 0;
    plan->slot[0] = 0;
    for (uint32_t j = 1; j < node->length; ++j) {
        TcTerm child = children[j];
        const TcNode *part = terms->node + child;
        if (!(part->binder_flags & INFO_KNOWN)) return false;
        uint64_t loose = saved_info(part).loose;
        if (loose && (loose > UINT16_MAX || part->length != 2 ||
                      tc_binder_tag(terms, child) != TC_BINDER_INDEX ||
                      terms->node[terms->item[part->start + 1]].kind != TC_INTEGER))
            return false;
        if (loose > needed) needed = (uint32_t)loose;
        plan->slot[j] = (uint16_t)loose;
    }
    plan->needed = needed;
    return true;
}

static TcTerm direct_fields(TcBinder *binder, TcTerm body, const TcTerm *args,
                            uint32_t count, TcTerm candidate) {
    TcTerms *terms = binder->terms;
    const TcNode *node = terms->node + body;
    if (node->kind != TC_EXPRESSION || node->length < 2 || node->length > FIELD_WIDTH ||
        tc_is_number(terms, body) || terms->measure || terms->failed) return 0;
    if (binder->collection != terms->collections) tc_binder_forget_recycled(binder);
    if (!binder->fields) {
        binder->fields = calloc(FIELD_ROWS, sizeof *binder->fields);
        if (!binder->fields) return 0;
    }
    FieldPlan *plan = binder->fields + (body & (FIELD_ROWS - 1));
    if (plan->source != body) {
        plan->source = body;
        plan->needed = UINT32_MAX;
        if (!field_plan(binder, plan, body)) return 0;
    }
    if (plan->needed > count || plan->needed == UINT32_MAX) return 0;
    if (!plan->needed) return body;
    TcTerm values[FIELD_WIDTH];
    const TcTerm *children = terms->item + node->start;
    for (uint32_t j = 0; j < node->length; ++j)
        values[j] = plan->slot[j] ? args[count - plan->slot[j]] : children[j];
    if (!terms->norm_count && candidate && candidate < terms->nodes) {
        const TcNode *known = terms->node + candidate;
        if (known->kind == TC_EXPRESSION && known->length == node->length &&
            !memcmp(values, terms->item + known->start, node->length * sizeof *values))
            return candidate;
    }
    return tc_expression(terms, values, node->length);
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
        TcTerm item = binder->terms->item[node->start + 1];
        const TcNode *digit = binder->terms->node + item;
        if (digit->kind != TC_INTEGER || (uint64_t)digit->value > UINT32_MAX) return 0;
        uint64_t index = (uint64_t)digit->value;
        if (index < count) return args[count - 1 - index];
    }
    if (count == 1 && !candidate) {
        if ((node->binder_flags & (INFO_KNOWN | EDIT_MASK)) && !(loose_slots(node) & 1u)) {
            EditEntry *ce = edit_slot(binder, &binder->substitutions, body, 0);
            if (ce && ce->body == body && ce->parameter == 0 && ce->result) return ce->result;
            TcTerm r = tc_binder_substitute(binder, body, args[0]);
            if (r && ce) *ce = (EditEntry){body, 0, r};
            return r;
        }
        return tc_binder_substitute(binder, body, args[0]);
    }
    if (node->kind == TC_EXPRESSION && node->length >= 2 && node->length <= FIELD_WIDTH) {
        if (!(node->binder_flags & INFO_KNOWN)) {
            TermInfo info;
            if (!information(binder, body, &info)) return 0;
            if (!info.loose) return body;
            node = binder->terms->node + body;
        }
        TcTerm projected = direct_fields(binder, body, args, count, candidate);
        if (projected) return projected;
        if (binder->terms->failed) return 0;
    }
    TcTerm packed_buf[32];
    const TcTerm *key_args = args;
    uint32_t key_len = count;
    uint32_t key_hash = count * 0x9e3779b9u;
    if (count <= 32 && (node->binder_flags & INFO_KNOWN) && (node->binder_flags & EDIT_MASK)) {
        uint32_t live = (count == 32 ? 0xFFFFFFFFu : ((UINT32_C(1) << count) - 1u)) & loose_slots(node);
        key_len = 0;
        for (uint32_t m = live; m; m &= m - 1) {
            unsigned bit = (unsigned)__builtin_ctz(m);
            TcTerm v = args[count - 1 - bit];
            packed_buf[key_len++] = v;
            key_hash = (key_hash ^ v) * 0x85ebca6bu;
        }
        key_args = packed_buf;
    } else {
        key_hash ^= args[count-1] ^ (args[0] * 0x9e3779b9u) ^ (args[count/2] * 0x85ebca6bu);
    }
    InstanceEntry *cached = NULL;
    WideEntry *wide = NULL;
    if (key_len <= SHORT_SPINE) {
        uint32_t slot = edit_index(binder, body, key_hash);
        if (!binder->instances)
            binder->instances = calloc(EDIT_CACHE_SIZE, sizeof *binder->instances);
        if (binder->instances) {
            cached = binder->instances + slot;
            if (cached->body == body && cached->count == count && cached->packed == key_len &&
                (!key_len || !memcmp(cached->args, key_args, key_len * sizeof(*key_args))))
                return cached->result;
        }
    } else if (key_len <= WIDE_ARGS) {
        uint32_t slot = edit_index(binder, body, key_hash) & (WIDE_SLOTS - 1);
        if (!binder->wide)
            binder->wide = calloc(1, sizeof *binder->wide);
        if (binder->wide) {
            wide = binder->wide->entries + slot;
            if (wide->body == body && wide->count == count && wide->packed == key_len &&
                !memcmp(binder->wide->arguments + wide->start, key_args, key_len * sizeof(*key_args)))
                return wide->result;
        }
    }
    if (!binder->terms->norm_count && candidate &&
        tc_binder_images_agree(binder, (TcBinderInstance){body,args,count},
                               (TcBinderInstance){candidate,NULL,0}))
        return candidate;
    BinderEdit edit = {.binder=binder, .arguments=args, .images=count, .scoped=true};
    TcTerm result = edit_term(&edit, body, 0);
    free(edit.memo.slots);
    if (result && cached) {
        cached->body = body;
        cached->count = count;
        cached->packed = key_len;
        cached->result = result;
        if (key_len) memcpy(cached->args, key_args, key_len * sizeof(*key_args));
    } else if (result && wide) {
        WideCache *cache = binder->wide;
        if (cache->used > WIDE_ARGS - key_len) {
            memset(cache->entries, 0, sizeof cache->entries);
            cache->used = 0;
        }
        *wide = (WideEntry){body, result, cache->used, count, key_len};
        memcpy(cache->arguments + cache->used, key_args, key_len * sizeof(*key_args));
        cache->used += key_len;
    }
    return result;
}

TcTerm tc_binder_instantiate(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count) {
    return readback(binder, body, args, count, 0);
}

/* At most 64 earlier bindings can participate. A bit in a term's
 * modulo-32 summary may cover several positions, so an alias only adds
 * work. It never allows a live slot to be skipped. */
static bool need_bindings(TcBinder *binder, const TcDelayedBinding *env,
                          TcDelayedTerm term, uint64_t *needed) {
    if (!term.scope) return true;
    TermInfo info;
    if (!information(binder, term.code, &info)) return false;
    unsigned n = 0;
    for (unsigned i = term.scope; i && n < info.loose; i = env[i-1].outer, ++n) {
        if (info.slots & (UINT32_C(1) << (n & 31))) *needed |= UINT64_C(1) << (i-1);
    }
    return true;
}

static TcTerm read_binding(TcBinder *binder, const TcDelayedBinding *env,
                           const TcTerm *values, TcDelayedTerm term) {
    if (!term.scope) return term.code;
    const TcNode *node = binder->terms->node + term.code;
    if ((node->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN && !node->loose)
        return term.code;
    TcTerm args[64];
    unsigned n = 0;
    if ((node->binder_flags & EDIT_MASK) == EDIT_INDEX && node->length == 2) {
        TcTerm digit = binder->terms->item[node->start+1];
        uint64_t ix = (uint64_t)binder->terms->node[digit].value;
        unsigned scope = term.scope;
        while (scope && ix) { scope = env[scope-1].outer; --ix; }
        if (scope) return values[scope-1];
    }
    for (unsigned i = term.scope; i; i = env[i-1].outer)
        args[63 - n++] = values[i-1];
    return tc_binder_instantiate(binder, term.code, args + 64 - n, n);
}

static bool valid_delayed(const TcTerms *terms, TcDelayedTerm term, unsigned count) {
    return term.code && term.code < terms->nodes && terms->node[term.code].kind != TC_RECYCLED_NODE &&
           term.scope <= count;
}

bool tc_binder_delayed(TcBinder *binder, const TcDelayedBinding *env, uint32_t count,
                       const TcDelayedTerm *terms, TcTerm *answers, size_t roots) {
    if (!binder || count > 64 || (count && !env) || (roots && (!terms || !answers))) return false;
    TcTerm values[64];
    uint64_t needed = 0;
    for (unsigned i = 0; i < count; ++i) {
        if (env[i].outer > i || !valid_delayed(binder->terms, env[i].argument, i)) return false;
        /* Unused argument positions retain their source handles. The
         * support test guarantees that no readback can observe them. */
        values[i] = env[i].argument.code;
    }
    for (size_t i = 0; i < roots; ++i)
        if (!valid_delayed(binder->terms, terms[i], count) ||
            !need_bindings(binder, env, terms[i], &needed)) return false;
    for (unsigned i = count; needed && i; --i)
        if (((needed >> (i-1)) & 1) &&
            !need_bindings(binder, env, env[i-1].argument, &needed)) return false;
    while (needed) {
        unsigned i = (unsigned)__builtin_ctzll(needed);
        needed &= needed - 1;
        values[i] = read_binding(binder, env, values, env[i].argument);
        if (!values[i]) return false;
    }
    for (size_t i = 0; i < roots; ++i) {
        answers[i] = read_binding(binder, env, values, terms[i]);
        if (!answers[i]) return false;
    }
    return true;
}

TcTerm tc_binder_readback(TcBinder *binder, TcBinderInstance image, TcTerm candidate) {
    return readback(binder, image.body, image.arguments, image.count, candidate);
}

/* A closed part, including a product over its own binders, cannot
 * observe any field. Otherwise only the suffix up to its loose range
 * can be read. Copy before rebuilding, since a new term can move the
 * pool's item array. */
TcTerm tc_binder_readback_fields(TcBinder *binder, TcTerm body, TcTerm tuple,
                                 uint32_t first, uint32_t count, TcTerm candidate) {
    if (!binder || !body || !tuple) return 0;
    TcTerms *terms = binder->terms;
    if (body >= terms->nodes || tuple >= terms->nodes ||
        terms->node[body].kind == TC_RECYCLED_NODE) return 0;
    const TcNode *source = terms->node + tuple;
    if (source->kind != TC_EXPRESSION || first > source->length ||
        count > source->length - first) return 0;
    if (!count) return body;
    TermInfo info;
    if (!information(binder, body, &info)) return 0;
    if (!info.loose) return body;
    if (count > info.loose) {
        first += count - (uint32_t)info.loose;
        count = (uint32_t)info.loose;
    }
    TcTerm pair[2];
    const TcTerm *fields = items_of(terms, tuple, pair) + first;
    if (terms->node[body].length >= 2) {
        TcTerm projected = direct_fields(binder, body, fields, count, candidate);
        if (projected) return projected;
        if (terms->failed) return 0;
    }
    TcTerm local[32];
    TcTerm *args = count <= 32 ? local : malloc((size_t)count * sizeof *args);
    if (!args) return 0;
    memcpy(args, fields, count * sizeof *args);
    TcTerm result = readback(binder, body, args, count, candidate);
    if (args != local) free(args);
    return result;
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
    TcTerm pair[2];
    return pending_application(binder, function, items_of(terms, spine, pair) + first, node.length - first);
}

/* What is made of a term: of a template the term with fresh names in place of
 * its marks, of any other term the one with its applications computed. The
 * parts of a graph can stand in it many times over. After the first few parts
 * the walk keeps what it has made of each, and the work follows the distinct
 * ones. */
typedef struct {
    uint64_t first_fresh;
    uint32_t fresh;
    uint64_t *remaining; /* one unit for each contraction, NULL without a limit */
    TcTermMemo done;     /* by what is wanted and the term */
    uint32_t parts;
} Making;

static uint64_t making_key(TcTerm term, unsigned wanted) {
    return (uint64_t)wanted << 32 | term;
}

static TcDecision make_parts(TcBinder *binder, TcTerm term, unsigned wanted, Making *making, TcTerm *made) {
    enum { PLAIN_PARTS = 64 };
    TcTerms *t = binder->terms;
    ProductWork *work = &binder->products;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            TermInfo info;
            if (!information(binder, term, &info)) return TC_DECIDED_NO_MEMORY;
            result = info.flags & wanted ? tc_memo_get(&making->done, making_key(term, wanted)) : term;
            if (!result) {
                TcBinderTag tag = tc_binder_tag(t, term);
                if (tag == TC_BINDER_BUILD_FRESH) {
                    uint64_t offset = (uint64_t)tc_value(t, tc_item(t, term, 1));
                    if (offset >= making->fresh || making->first_fresh > (uint64_t)INT64_MAX - offset)
                        return TC_DECIDED_NO_MEMORY;
                    TcTerm name = tc_integer(t, (int64_t)(making->first_fresh + offset));
                    result = name ? tc_binder_term(t, TC_BINDER_NAME, &name, 1) : 0;
                    if (!result) return TC_DECIDED_NO_MEMORY;
                } else {
                    const TcNode node = t->node[term];
                    uint32_t first = tag != TC_SYNTAX || node.head ||
                        (node.length && t->node[t->item[node.start]].kind != TC_EXPRESSION)
                        ? 1u : 0u;
                    if (node.length <= first)
                        return tag == TC_BINDER_APPLY || tag == TC_BINDER_BUILD_APPLY
                            ? TC_DECIDED_DECLINED : TC_DECIDED_NO_MEMORY;
                    if (arguments > SIZE_MAX - node.length) return TC_DECIDED_NO_MEMORY;
                    ProductFrame *more = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *more);
                    if (!more) return TC_DECIDED_NO_MEMORY;
                    work->frames = more;
                    TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                             arguments + node.length, sizeof *args);
                    if (!args) return TC_DECIDED_NO_MEMORY;
                    work->arguments = args;
                    more[used++] = (ProductFrame){.term = term, .wanted = wanted, .next = first,
                                                    .count = node.length, .output = arguments};
                    if (first) args[arguments] = t->item[node.start];
                    arguments += node.length;
                    term = t->item[node.start + first];
                    continue;
                }
            }
        }
        if (!used) {
            *made = result;
            return TC_DECIDED_ADMITTED;
        }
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
            } else if (!(result = f->changed ? tc_expression(t, args, node.length) : f->term)) {
                return TC_DECIDED_NO_MEMORY;
            }
        }
        if (f->applying && f->next < f->count) {
            if (tc_binder_tag(t, result) == TC_BINDER_LAMBDA) {
                if (making->remaining) {
                    if (!*making->remaining) return TC_DECIDED_INTERRUPTED;
                    --*making->remaining;
                }
                term = tc_binder_substitute(binder, tc_item(t, result, 1), args[f->next++]);
                if (!term) return TC_DECIDED_NO_MEMORY;
                wanted = HAS_APPLICATION;
                continue;
            }
            result = pending_application(binder, result, args + f->next, f->count - f->next);
            if (!result) return TC_DECIDED_NO_MEMORY;
        }
        if (++making->parts > PLAIN_PARTS && !tc_memo_put(&making->done, making_key(f->term, f->wanted), result))
            return TC_DECIDED_NO_MEMORY;
        arguments = f->output;
        --used;
        term = 0;
    }
}

static TcDecision make_term(TcBinder *binder, TcTerm term, unsigned wanted, Making making, TcTerm *made) {
    TcDecision status = make_parts(binder, term, wanted, &making, made);
    free(making.done.slots);
    return status;
}

TcDecision tc_binder_compute(TcBinder *binder, TcTerm term, uint64_t *remaining, TcTerm *computed) {
    return make_term(binder, term, HAS_APPLICATION, (Making){.remaining = remaining}, computed);
}

bool tc_fixed_form(TcTerms *terms, TcTerm term) {
    if (!tc_has_binding(terms, term)) return tc_ground(terms, term);
    return tc_locally_closed(terms, term) == TC_DECIDED_ADMITTED &&
        !(terms->node[term].binder_flags & HAS_APPLICATION);
}

TcDecision tc_closed_value(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining) {
    TcDecision status = tc_locally_closed(terms, term);
    if (status != TC_DECIDED_ADMITTED) return status;
    *value = term;
    if (!(terms->node[term].binder_flags & HAS_APPLICATION)) return status;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    status = tc_binder_compute(binder, term, remaining, value);
    tc_binder_free(binder);
    return status;
}

TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count) {
    TcTerms *terms = binder->terms;
    uint32_t consumed = 0;
    while (consumed < count && tc_binder_tag(terms, function) == TC_BINDER_LAMBDA) {
        function = tc_binder_substitute(binder, tc_item(terms, function, 1), args[consumed++]);
        if (!function) return 0;
        if (make_term(binder, function, HAS_APPLICATION, (Making){0}, &function) != TC_DECIDED_ADMITTED) return 0;
    }
    if (consumed == count) return function;
    return pending_application(binder, function, args + consumed, count - consumed);
}

TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh) {
    TcTerm made;
    return make_term(binder, closed_template, HAS_BUILDER, (Making){.first_fresh = first_fresh, .fresh = fresh}, &made) ==
        TC_DECIDED_ADMITTED ? made : 0;
}
