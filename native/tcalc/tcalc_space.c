/* tcalc_space.c - a tcalc exploration whose atoms live in a native CeTTa space.
 *
 * Each interpretation of the program is explored here instead of in tcalc's
 * own store (tcalc_store.c, tcalc_trie.c), and printed by tcalc_cli.c as an
 * exploration of tcalc's own is:
 *   - an atom is a CeTTa term: an id of the run's term universe;
 *   - the atoms of the state at hand are the atoms of one native space, a bag
 *     that keeps every copy, read by tcalc through the space's own scan and
 *     indexes (the TcStoreOps below, over space_match_scan);
 *   - tcalc decides every firing of each rule there (tc_find_firings: the
 *     protocol tc_fire, the checks reading the space too), and each admitted
 *     firing names the state it reaches: the state's atoms less the taken
 *     occurrences, with the made atoms;
 *   - the states met are kept in a visited table by an incremental multiset
 *     hash (the sum of a mix of each atom's term id, copies counted) and their
 *     exact canonical forms (the distinct term ids, sorted, each with its
 *     copies), which settle a collision exactly; the table's term ids are
 *     roots of the universe while it lives;
 *   - the exploration is tcalc's own: breadth first from the initial state,
 *     each state expanded once, so that a budget reaches the same states, and
 *     the steps kept, so that a cycle is found (src/runner.h).  The space is
 *     moved to each state it expands: the atoms it lacks are added and the
 *     atoms it does not hold are removed, through the space's own add and
 *     remove, and its hash is kept with each.
 * Held here: step one over a multiset store, its outcomes observed, on the C
 * backend, from atoms without unknowns whose firings make atoms without
 * unknowns.  tcalc_cli.c explores any other interpretation, and a run whose
 * firing makes an atom with unknowns, on tcalc's own store, which prints the
 * same lines. */
#define _POSIX_C_SOURCE 200809L

#include "tcalc_space.h"
#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_pool.h"
#include "tcalc_stable_form.h"
#include "tcalc_cli.h"
#include "tcalc_core.h"
#include "tcalc_collection.h"
#include "../mam/cetta_mam_row_index.h"
#include "tcalc_context.h"
#include "tcalc_syntax.h"
#include "../../src/runner.h"
#include "../../src/space.h"
#include "../../src/space_match_scan.h"
#include "../../src/space_match_columns.h"
#include "../../src/stats.h"
#include "../../src/symbol.h"
#include "../../src/term_universe.h"

#include <stdlib.h>
#include <string.h>

/* An atom of a canonical form: a term and its copies. */
typedef struct {
    AtomId id;
    uint64_t copies;
} SpAtomCopies;

/* A change a firing makes: a term's copies, one taken (-1) or made (+1). */
typedef struct {
    AtomId id;
    int64_t delta;
} SpChange;

/* A state met: its hash and its canonical form, `len` atoms of the pool from
 * `form`. */
typedef struct {
    uint64_t hash;
    uint64_t issued;
    TcTerm name_key;
    size_t form, len;
    TcSpelling spellings;
} SpState;

/* The range of positions offered by one scan of a fixed state. */
typedef struct {
    size_t first, len;
    TcTerm pattern;
} SpRead;

/* The change that a command made: the space's revision before it and after
 * it, and which of the copies taken are its own. */
typedef struct {
    uint64_t before, after;
    size_t taken, ntaken;
} SpCommit;

typedef struct SpRun SpRun;
typedef struct {
    SpRun *run;
    size_t first, len, next;
} SpCursor;

struct SpRun {
    TcProgram *program;
    TcTerms *terms;
    TcReflection actions;
    TcInterpretation how;
    SpaceEngine engine;
    TermUniverse universe;
    SymbolTable local_symbols;
    Arena arena;     /* the universe's persistent arena */
    Arena scratch;   /* the patterns the space's scans read, one scan's at a time */
    Space space;
    bool universe_live, space_live, arena_live, scratch_live, rooted;
    /* terms both ways: TcTerm -> AtomId + 1 (0: not yet), and AtomId -> TcTerm */
    AtomId *atom_of; size_t atom_of_cap;
    CettaMamRowIndex term_of;
    /* the states met */
    SpState *state; size_t states, state_cap;
    bool private_names;
    SpAtomCopies *pool; size_t pool_len, pool_cap;
    uint32_t *slot; size_t slots, slots_used;   /* state + 1, 0 empty */
    /* the space: its atoms as a canonical form, which also names the
     * occurrences tcalc reads (each atom once, with its copies), and their
     * hash.  Judgments read the program's atoms as they are written, each at a
     * place of its own, and then those of the commands in the order in which
     * they come. An atom that a command takes leaves its place empty for a
     * while. `number` has the number of each place, which no other one gets. */
    SpAtomCopies *held; size_t held_len, held_cap, empty;
    uint64_t *number; size_t number_cap; uint64_t numbered;
    uint64_t hash;
    /* the last commands' changes, and the places of the copies they took */
    SpCommit *commit; size_t commits, commit_cap;
    TcOccurrence *taken; size_t takens, taken_cap;
    /* the state expanded and the states its firings reach */
    uint32_t at;
    TcFiringImage image;
    uint32_t *next; size_t nexts, next_cap;
    SpChange *change; size_t changes, change_cap;
    SpAtomCopies *built; size_t built_len, built_cap;
    AtomId *halt; size_t halts;
    RunBudget budget;
    uint32_t *outcome; size_t outcomes, outcome_cap;
    bool declined;   /* a firing made an atom with unknowns: tcalc's own store runs it */
    bool binding_free, outstanding;
    /* the reads of the state expanded: each pattern read once, its atoms a
     * run of `read`, found again by the pattern (a term of tcalc's table,
     * equal patterns one term) */
    TcTerm *read; size_t reads, read_cap;
    SpRead *ranges; size_t range_cap;
    CettaMamRowIndex patterns;
};

static bool sp_grow(void **items, size_t *cap, size_t need, size_t width) {
    if (need <= *cap) return true;
    size_t n = *cap ? *cap : 16;
    while (n < need) {
        if (n > SIZE_MAX / 2) return false;
        n *= 2;
    }
    if (n > SIZE_MAX / width) return false;
    void *grown = realloc(*items, n * width);
    if (!grown) return false;
    *items = grown;
    *cap = n;
    return true;
}

/* An atom's share of a state's hash. */
static inline uint64_t sp_mix(AtomId id) {
    uint64_t z = (uint64_t)id + UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

/* ---- Terms both ways --------------------------------------------------------
 * tcalc's fixed terms are symbols, integers, strings and expressions of them,
 * each a universe term of the same kind: equal tcalc terms are one universe
 * term, so an atom's identity is its id.  A term with a local or an unknown has
 * no universe term here. */

/* A term number already identifies the full key in atom_of. Borrow that
 * column for each lookup, including while rebuilding the reverse index.
 * A second term with the same image still resolves to the first one. */
static CettaMamRowKey sp_id_key(AtomId id) {
    return (CettaMamRowKey){0, (uint32_t)id, (uint32_t)(id >> 32)};
}

static CettaMamRowKey sp_term_key(const void *store, uint32_t term) {
    return sp_id_key(((const AtomId *)store)[term] - 1);
}

static TcTerm sp_term(const SpRun *r, AtomId id) {
    CettaMamRowView view = {r->atom_of, sp_term_key};
    return cetta_mam_row_get(&r->term_of, view, sp_id_key(id));
}

static bool sp_note(SpRun *r, TcTerm term, AtomId id) {
    size_t had = r->atom_of_cap;
    if (!sp_grow((void **)&r->atom_of, &r->atom_of_cap, (size_t)term + 1, sizeof *r->atom_of))
        return false;
    if (r->atom_of_cap > had) memset(r->atom_of + had, 0, (r->atom_of_cap - had) * sizeof *r->atom_of);
    CettaMamRowView view = {r->atom_of, sp_term_key};
    CettaMamRowKey key = sp_id_key(id);
    if (!cetta_mam_row_get(&r->term_of, view, key) &&
        !cetta_mam_row_insert(&r->term_of, view, key, term, NULL)) return false;
    r->atom_of[term] = id + 1;
    return true;
}

/* The term table holds byte spans. The universe reads a decimal C string. */
static char *sp_decimal(const TcTerms *terms, TcTerm term) {
    size_t n;
    const char *text = tc_bytes(terms, term, &n);
    return strndup(text, n);
}

/* The universe term noted for a term, or CETTA_ATOM_ID_NONE. */
static AtomId sp_known_atom(const SpRun *r, TcTerm term) {
    return term < r->atom_of_cap && r->atom_of[term] ? r->atom_of[term] - 1 : CETTA_ATOM_ID_NONE;
}

/* The universe term of a symbol, a number, a string or an operation of
 * binders. */
static AtomId sp_leaf_atom(SpRun *r, TcTerm term) {
    AtomId id = CETTA_ATOM_ID_NONE;
    size_t n = 0;
    switch (tc_kind(r->terms, term)) {
    case TC_SYMBOL: {
        const char *bytes = tc_bytes(r->terms, term, &n);
        if (n > UINT32_MAX) break;
        SymbolId sym = symbol_intern_bytes(g_symbols, (const uint8_t *)bytes, (uint32_t)n);
        if (sym != SYMBOL_ID_NONE) id = tu_intern_symbol(&r->universe, sym);
        break;
    }
    case TC_INTEGER:
        id = tu_intern_int(&r->universe, tc_value(r->terms, term));
        break;
    case TC_BIG_INTEGER: {
        char *decimal = sp_decimal(r->terms, term);
        if (!decimal) break;
        id = tu_intern_bigint(&r->universe, decimal);
        free(decimal);
        break;
    }
    case TC_ISSUED: {
        /* The native index reuses the stable name tag. Private openings
         * use nonnegative numbers. The inverse map returns the rigid leaf
         * to the matcher and never exposes these fields as a pattern. */
        AtomId pair[] = {tu_intern_stable_tag(&r->universe, CETTA_INTERNAL_TAG_TCALC_NAME),
                         tu_intern_int(&r->universe, -1 - tc_value(r->terms, term))};
        if (pair[0] != CETTA_ATOM_ID_NONE && pair[1] != CETTA_ATOM_ID_NONE)
            id = tu_expr_from_ids(&r->universe, pair, 2);
        break;
    }
    case TC_BINDING: {
        CettaInternalTag tag = tcalc_stable_form(tc_value(r->terms, term));
        if (tag) id = tu_intern_stable_tag(&r->universe, tag);
        break;
    }
    case TC_STRING: {
        const char *bytes = tc_bytes(r->terms, term, &n);
        id = tu_intern_string_n(&r->universe, bytes, n);
        break;
    }
    default:
        break;
    }
    return id;
}

/* Only a conversion to a native atom or scan pattern needs the host
 * symbols. A run can stay entirely in TcTerms, including questions
 * answered in an empty space. Borrow an existing table when embedded. */
static bool sp_symbols(SpRun *r) {
    if (g_symbols) return true;
    if (!symbol_table_try_init(&r->local_symbols)) return false;
    if (!symbol_table_try_init_builtins(&r->local_symbols, &g_builtin_syms)) {
        symbol_table_free(&r->local_symbols);
        return false;
    }
    g_symbols = &r->local_symbols;
    return true;
}

/* The universe term of a fixed tcalc term; CETTA_ATOM_ID_NONE for a term
 * with a local or an unknown, or when memory ran out. An expression waits
 * until its items have theirs. */
static AtomId sp_atom(SpRun *r, TcTerm term) {
    AtomId id = sp_known_atom(r, term);
    if (id != CETTA_ATOM_ID_NONE) return id;
    if (!sp_symbols(r)) return CETTA_ATOM_ID_NONE;
    TcTerm *open = NULL;
    AtomId *items = NULL;
    size_t n = 0, cap = 0, items_cap = 0;
    bool ok = run_push_u32(realloc, &open, &n, &cap, term);
    while (ok && n) {
        TcTerm at = open[n - 1];
        if (sp_known_atom(r, at) != CETTA_ATOM_ID_NONE) { --n; continue; }
        if (tc_kind(r->terms, at) != TC_EXPRESSION) id = sp_leaf_atom(r, at);
        else {
            uint32_t len = tc_length(r->terms, at);
            size_t before = n;
            ok = sp_grow((void **)&items, &items_cap, len, sizeof *items);
            for (uint32_t i = 0; ok && i < len; ++i) {
                TcTerm item = tc_item(r->terms, at, i);   /* none if the table has no room for the digits of a number */
                items[i] = sp_known_atom(r, item);
                ok = item && (items[i] != CETTA_ATOM_ID_NONE || run_push_u32(realloc, &open, &n, &cap, item));
            }
            if (!ok || n > before) continue;
            id = tu_expr_from_ids(&r->universe, items, (CettaExprLen)len);
        }
        ok = id != CETTA_ATOM_ID_NONE && sp_note(r, at, id);
    }
    free(open);
    free(items);
    return ok ? sp_known_atom(r, term) : CETTA_ATOM_ID_NONE;
}

/* A part of a pattern that is no expression, or one without items. */
static Atom *sp_leaf_pattern(SpRun *r, TcTerm term) {
    size_t n = 0;
    switch (tc_kind(r->terms, term)) {
    case TC_SYMBOL: {
        const char *bytes = tc_bytes(r->terms, term, &n);
        if (n > UINT32_MAX) return NULL;
        SymbolId sym = symbol_intern_bytes(g_symbols, (const uint8_t *)bytes, (uint32_t)n);
        return sym == SYMBOL_ID_NONE ? NULL : atom_symbol_id(&r->scratch, sym);
    }
    case TC_INTEGER:
        return atom_int(&r->scratch, tc_value(r->terms, term));
    case TC_BIG_INTEGER: {
        char *decimal = sp_decimal(r->terms, term);
        if (!decimal) return NULL;
        Atom *number = atom_bigint(&r->scratch, decimal);
        free(decimal);
        return number;
    }
    case TC_STRING: {
        const char *bytes = tc_bytes(r->terms, term, &n);
        return atom_string_n(&r->scratch, bytes, n);
    }
    case TC_LOCAL:
    case TC_UNKNOWN:
    case TC_ISSUED:
    case TC_BINDING:
        return atom_var_with_id(&r->scratch, "tcalc", fresh_var_id());
    case TC_EXPRESSION:
        return atom_expr(&r->scratch, NULL, 0);
    }
    return NULL;
}

/* An expression whose items before `next` are made. */
typedef struct {
    TcTerm term;
    uint32_t next;
    Atom **items;
} SpOpenPattern;

/* A pattern of tcalc's as an atom the space's scan reads: its locals and
 * unknowns are variables, each occurrence its own (the scan may offer more
 * atoms than the pattern meets; tcalc unifies). */
static Atom *sp_pattern(SpRun *r, TcTerm term) {
    if (!sp_symbols(r)) return NULL;
    SpOpenPattern *open = NULL;
    size_t n = 0, cap = 0;
    Atom *made = NULL;
    for (;;) {
        uint32_t len = tc_kind(r->terms, term) == TC_EXPRESSION ? tc_length(r->terms, term) : 0;
        if (len) {
            Atom **items = arena_alloc(&r->scratch, len * sizeof *items);
            if (!items || !sp_grow((void **)&open, &cap, n + 1, sizeof *open)) { made = NULL; break; }
            open[n++] = (SpOpenPattern){.term = term, .items = items};
        } else {
            made = sp_leaf_pattern(r, term);
            for (; made && n; --n) {
                SpOpenPattern *around = &open[n - 1];
                around->items[around->next++] = made;
                len = tc_length(r->terms, around->term);
                if (around->next < len) break;
                made = atom_expr(&r->scratch, around->items, (CettaExprLen)len);
            }
            if (!made || !n) break;
        }
        term = tc_item(r->terms, open[n - 1].term, open[n - 1].next);
    }
    free(open);
    return made;
}

/* ---- The states met ---------------------------------------------------------- */

static int sp_change_order(const void *a, const void *b) {
    AtomId x = ((const SpChange *)a)->id, y = ((const SpChange *)b)->id;
    return x < y ? -1 : x > y;
}

static int sp_id_order(const void *a, const void *b) {
    AtomId x = *(const AtomId *)a, y = *(const AtomId *)b;
    return x < y ? -1 : x > y;
}

/* The state of the canonical form FORM (N atoms) with hash HASH: the one met
 * before, or a new one.  UINT32_MAX when memory ran out. */
static uint64_t sp_state_key(uint64_t hash, uint64_t issued, TcTerm name_key) {
    return name_key ? sp_mix(name_key) : hash ^ (issued * UINT64_C(0x9E3779B97F4A7C15));
}

static uint32_t sp_intern(SpRun *r, uint64_t hash, uint64_t issued, const SpAtomCopies *form, size_t n) {
    TcTerm name_key = 0;
    if (r->private_names) {
        uint32_t count = 0;
        for (size_t i = 0; i < n; ++i) {
            if (form[i].copies > UINT32_MAX - count) return UINT32_MAX;
            count += (uint32_t)form[i].copies;
        }
        TcTerm *terms = malloc((count ? count : 1) * sizeof *terms);
        if (!terms) return UINT32_MAX;
        uint32_t at = 0;
        for (size_t i = 0; i < n; ++i) {
            TcTerm term = sp_term(r, form[i].id);
            if (!term) { free(terms); return UINT32_MAX; }
            for (uint64_t k = 0; k < form[i].copies; ++k) terms[at++] = term;
        }
        name_key = tc_name_key(r->terms, terms, count);
        free(terms);
        if (!name_key) return UINT32_MAX;
    }
    uint64_t key = sp_state_key(hash, issued, name_key);
    if (r->slots) {
        size_t mask = r->slots - 1;
        for (size_t i = key & mask; r->slot[i]; i = (i + 1) & mask) {
            const SpState *s = &r->state[r->slot[i] - 1];
            if (name_key) {
                if (name_key == s->name_key) return r->slot[i] - 1;
                continue;
            }
            if (s->hash == hash && s->issued == issued && s->len == n &&
                (n == 0 || memcmp(r->pool + s->form, form, n * sizeof *form) == 0))
                return r->slot[i] - 1;
        }
    }
    if (r->states >= UINT32_MAX - 1 ||
        !sp_grow((void **)&r->state, &r->state_cap, r->states + 1, sizeof *r->state) ||
        !sp_grow((void **)&r->pool, &r->pool_cap, r->pool_len + n, sizeof *r->pool))
        return UINT32_MAX;
    if ((r->slots_used + 1) * 2 > r->slots) {
        size_t slots = r->slots ? r->slots * 2 : 1024;
        uint32_t *grown = calloc(slots, sizeof *grown);
        if (!grown) return UINT32_MAX;
        for (size_t k = 0; k < r->states; k++) {
            size_t j = sp_state_key(r->state[k].hash, r->state[k].issued, r->state[k].name_key) & (slots - 1);
            while (grown[j]) j = (j + 1) & (slots - 1);
            grown[j] = (uint32_t)k + 1;
        }
        free(r->slot);
        r->slot = grown;
        r->slots = slots;
    }
    uint32_t q = (uint32_t)r->states++;
    r->state[q] = (SpState){.hash = hash, .issued = issued, .name_key = name_key, .form = r->pool_len, .len = n};
    if (n) memcpy(r->pool + r->pool_len, form, n * sizeof *form);
    r->pool_len += n;
    size_t mask = r->slots - 1, i = key & mask;
    while (r->slot[i]) i = (i + 1) & mask;
    r->slot[i] = q + 1;
    r->slots_used++;
    return q;
}

/* The visited table's terms are roots of the universe while it lives. So are
 * the atoms held, which after a command are in no state of the table. */
static void sp_roots(const TermUniverse *universe, TermUniverseRootVisit visit, void *visit_context,
                     void *provider_context) {
    (void)universe;
    const SpRun *r = provider_context;
    for (size_t i = 0; i < r->pool_len; i++) visit(visit_context, r->pool[i].id);
    for (size_t i = 0; i < r->held_len; i++) visit(visit_context, r->held[i].id);
}

/* The state the changes r->change make to the state the space holds: its
 * canonical form merged with them, its hash moved by them.  UINT32_MAX when
 * memory ran out. */
static uint32_t sp_successor(SpRun *r) {
    qsort(r->change, r->changes, sizeof *r->change, sp_change_order);
    if (!sp_grow((void **)&r->built, &r->built_cap, r->held_len + r->changes, sizeof *r->built))
        return UINT32_MAX;
    uint64_t hash = r->hash;
    size_t i = 0, j = 0, n = 0;
    while (i < r->held_len || j < r->changes) {
        AtomId id;
        int64_t copies = 0;
        if (j >= r->changes || (i < r->held_len && r->held[i].id < r->change[j].id)) {
            id = r->held[i].id;
            copies = (int64_t)r->held[i++].copies;
        } else {
            id = r->change[j].id;
            if (i < r->held_len && r->held[i].id == id) copies = (int64_t)r->held[i++].copies;
            for (; j < r->changes && r->change[j].id == id; j++) {
                copies += r->change[j].delta;
                hash += r->change[j].delta > 0 ? sp_mix(id) : 0 - sp_mix(id);
            }
        }
        if (copies < 0) return UINT32_MAX;   /* a taken atom the state does not hold */
        if (copies > 1 && r->how.store == TC_STORE_SET) {
            hash -= ((uint64_t)copies - 1) * sp_mix(id);
            copies = 1;
        }
        if (copies) r->built[n++] = (SpAtomCopies){id, (uint64_t)copies};
    }
    r->built_len = n;
    return sp_intern(r, hash, r->image.output_issued, r->built, n);
}

/* ---- The space ----------------------------------------------------------------
 * The one native space holds the atoms of one state at a time.  Moving it to
 * another adds the atoms it lacks and removes the atoms it holds beyond them,
 * through the space's own add and remove; its hash follows each. */

static bool sp_space_add(SpRun *r, AtomId id, uint64_t copies) {
    for (uint64_t k = 0; k < copies; k++) {
        if (!space_add_atom_ids_batch(&r->space, &id, 1)) return false;
        r->hash += sp_mix(id);
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TCALC_SPACE_OCCURRENCE_ADD, copies);
    return true;
}

static bool sp_space_remove(SpRun *r, AtomId id, uint64_t copies) {
    for (uint64_t k = 0; k < copies; k++) {
        if (!space_remove_atom_id(&r->space, id)) return false;
        r->hash -= sp_mix(id);
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TCALC_SPACE_OCCURRENCE_REMOVE, copies);
    return true;
}

static bool sp_move(SpRun *r, uint32_t q) {
    const SpState s = r->state[q];
    const SpAtomCopies *to = r->pool + s.form;
    size_t i = 0, j = 0;
    while (i < r->held_len || j < s.len) {
        if (j >= s.len || (i < r->held_len && r->held[i].id < to[j].id)) {
            if (!sp_space_remove(r, r->held[i].id, r->held[i].copies)) return false;
            i++;
        } else if (i >= r->held_len || to[j].id < r->held[i].id) {
            if (!sp_space_add(r, to[j].id, to[j].copies)) return false;
            j++;
        } else {
            if (to[j].copies > r->held[i].copies) {
                if (!sp_space_add(r, to[j].id, to[j].copies - r->held[i].copies)) return false;
            } else if (to[j].copies < r->held[i].copies) {
                if (!sp_space_remove(r, to[j].id, r->held[i].copies - to[j].copies)) return false;
            }
            i++;
            j++;
        }
    }
    if (r->hash != s.hash) return false;
    if (!sp_grow((void **)&r->held, &r->held_cap, s.len ? s.len : 1, sizeof *r->held)) return false;
    if (s.len) memcpy(r->held, to, s.len * sizeof *to);
    r->held_len = s.len;
    r->at = q;
    /* The space's scans read stored atoms with their terms: a relation's kept
     * facts are given back to the stored atoms first. */
    space_dense_settle(&r->space, SYMBOL_ID_NONE);
    return true;
}

/* The atom of the state held whose term is ID: its place in the canonical
 * form, or SIZE_MAX. */
static size_t sp_held_find(const SpRun *r, AtomId id) {
    size_t lo = 0, hi = r->held_len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (r->held[mid].id < id) lo = mid + 1;
        else hi = mid;
    }
    return lo < r->held_len && r->held[lo].id == id ? lo : SIZE_MAX;
}

/* ---- tcalc's reads of the space (TcStoreOps) ---------------------------------- */

static CettaMamRowKey sp_pattern_key(const void *store, uint32_t id) {
    return (CettaMamRowKey){0, ((const SpRead *)store)[id-1].pattern, 0};
}

static const SpRead *sp_read_find(const SpRun *r, TcTerm pattern) {
    CettaMamRowView view = {r->ranges, sp_pattern_key};
    uint32_t id = cetta_mam_row_get(&r->patterns, view, (CettaMamRowKey){0, pattern, 0});
    return id ? &r->ranges[id-1] : NULL;
}

static bool sp_read_note(SpRun *r, TcTerm pattern, size_t first, size_t len) {
    if (r->patterns.used >= UINT32_MAX ||
        !sp_grow((void **)&r->ranges, &r->range_cap, r->patterns.used+1, sizeof *r->ranges))
        return false;
    uint32_t id = (uint32_t)r->patterns.used + 1;
    r->ranges[id-1] = (SpRead){first, len, pattern};
    CettaMamRowView view = {r->ranges, sp_pattern_key};
    return cetta_mam_row_insert(&r->patterns, view, sp_pattern_key(r->ranges, id), id, NULL);
}

static void sp_reads_clear(SpRun *r) {
    r->reads = 0;
    cetta_mam_row_clear(&r->patterns);
}

/* Equal copies have one held position with its multiplicity. First sort
 * the terms in this slice by the calculus's own structural order. Empty
 * slices need no address. Positions can be recovered after sorting, so
 * neither the comparator nor nested cursors borrow the growable table. */
static bool sp_distinct(SpRun *r, size_t first) {
    size_t n = r->reads - first;
    if (n < 2) return true;
    TcTerm *slice = r->read + first;
    if (n > UINT32_MAX || !tc_sort_terms(r->terms, slice, (uint32_t)n)) return false;
    size_t kept = 1;
    for (size_t j = 1; j < n; ++j)
        if (slice[j] != slice[kept-1]) slice[kept++] = slice[j];
    r->reads = first + kept;
    return true;
}

/* Two occurrences of the same hole in this frame receive the same
 * value. Record these links separately from the space's wildcard
 * selector, whose fresh variables only route the read. Scoped solving
 * retains its complete domain and its reduction charges. */
static CettaMamColumnLinks sp_links(const SpRun *r, TcTerm pattern) {
    CettaMamColumnLinks links = {0};
    const TcTerms *terms = r->terms;
    if (!r->binding_free || r->how.conditions || tc_program_view(r->program).judgments ||
        tc_kind(terms, pattern) != TC_EXPRESSION) return links;
    uint32_t n = tc_length(terms, pattern);
    if (n > CETTA_MAM_COLUMN_LIMIT) return links;
    TcTerm seen[CETTA_MAM_COLUMN_LIMIT];
    for (uint32_t i = 0; i < n; ++i) {
        TcTerm item = tc_item(terms, pattern, i);
        seen[i] = item;
        if (!item) return (CettaMamColumnLinks){0};
        TcKind kind = tc_kind(terms, item);
        if (kind != TC_LOCAL && kind != TC_UNKNOWN) continue;
        for (uint32_t j = 0; j < i; ++j) {
            if (seen[j] != item) continue;
            links.width = (uint8_t)n;
            links.prior[i] = (uint8_t)(j + 1u);
            break;
        }
    }
    return links;
}

/* The input of this store is ground. Eliminate impossible partners
 * before sorting the distinct atoms in the calculus's order. */
static bool sp_apart(const SpRun *r, const CettaMamColumnLinks *links, AtomId atom) {
    const CettaTermHdr *h = tu_hdr(&r->universe, atom);
    if (!h || h->tag != ATOM_EXPR || (h->aux32 & CETTA_TERM_HDR_DATA_MASK) != links->width)
        return false;
    for (uint32_t i = 0; i < links->width; ++i) {
        uint32_t prior = links->prior[i];
        if (prior && space_symbol_columns(&r->universe, h, prior - 1u, i) == SPACE_COLUMNS_APART)
            return true;
    }
    return false;
}

static TcStoreStatus sp_open(void *store, const TcTerms *t, TcTerm pattern, void **out) {
    (void)t;
    SpRun *r = store;
    SpCursor *c = calloc(1, sizeof *c);
    if (!c) return TC_STORE_NO_MEMORY;
    c->run = r;
    if (!r->binding_free) {
        /* Reduction can change a head. Every pattern sees the full
         * held range in the same order. Successor construction only
         * writes to built. The range is fixed until sp_expand returns. */
        if (!r->reads && r->held_len) {
            if (!sp_grow((void **)&r->read, &r->read_cap, r->held_len, sizeof *r->read)) {
                free(c);
                return TC_STORE_NO_MEMORY;
            }
            for (size_t i = 0; i < r->held_len; ++i) {
                TcTerm value = sp_term(r, r->held[i].id);
                if (!value) {
                    free(c);
                    return TC_STORE_INVALIDATED;
                }
                r->read[i] = value;
            }
            r->reads = r->held_len;
        }
        c->len = r->held_len;
        *out = c;
        return TC_STORE_READY;
    }
    const SpRead *saved = sp_read_find(r, pattern);
    if (saved) {
        c->first = saved->first;
        c->len = saved->len;
        *out = c;
        return TC_STORE_READY;
    }
    c->first = r->reads;
    if (tc_ground(r->terms, pattern)) {   /* one term: the space's exact index */
        AtomId id = sp_atom(r, pattern);
        size_t at = id == CETTA_ATOM_ID_NONE ? SIZE_MAX : sp_held_find(r, id);
        bool held = at != SIZE_MAX && space_holds_atom_id_exact(&r->space, id);
        if (id == CETTA_ATOM_ID_NONE ||
            (held && (at > UINT32_MAX || r->reads == SIZE_MAX ||
             !sp_grow((void **)&r->read, &r->read_cap, r->reads + 1, sizeof *r->read))) ||
            !sp_read_note(r, pattern, c->first, held ? 1 : 0)) {
            free(c);
            return TC_STORE_NO_MEMORY;
        }
        if (held) r->read[r->reads++] = (uint32_t)at;
        c->len = r->reads - c->first;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TCALC_SPACE_PROBE);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TCALC_SPACE_CANDIDATE, c->len);
        *out = c;
        return TC_STORE_READY;
    }
    ArenaMark mark = arena_mark(&r->scratch);
    Atom *p = sp_pattern(r, pattern);
    SpaceMatchScan scan;
    space_match_scan_init_empty(&scan);
    if (!p || space_match_scan_open(&scan, &r->space, &r->scratch, p, SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
                  SPACE_MATCH_CURSOR_READY) {
        space_match_scan_release(&scan);
        arena_reset(&r->scratch, mark);
        free(c);
        return TC_STORE_NO_MEMORY;
    }
    CettaMamColumnLinks links = sp_links(r, pattern);
    TcStoreStatus status = TC_STORE_READY;
    for (;;) {
        SpaceMatchScanOccurrence offered = {0};
        SpaceMatchScanStep step = space_match_scan_next_occurrence(&scan, &offered);
        if (step == SPACE_MATCH_SCAN_END) break;
        if (links.width && step == SPACE_MATCH_SCAN_OCCURRENCE && offered.id != CETTA_ATOM_ID_NONE &&
            sp_apart(r, &links, offered.id)) continue;
        TcTerm term = step == SPACE_MATCH_SCAN_OCCURRENCE && offered.id != CETTA_ATOM_ID_NONE
                    ? sp_term(r, offered.id) : 0;
        if (!term) {
            status = step == SPACE_MATCH_SCAN_CAPACITY ? TC_STORE_NO_MEMORY : TC_STORE_INVALIDATED;
            break;
        }
        if (r->reads > c->first && r->read[r->reads-1] == term) continue;
        /* Copies need not fit in a term number. Distinct terms always
         * do, so compact an exceptionally long run before appending. */
        if ((r->reads - c->first == UINT32_MAX && !sp_distinct(r, c->first)) ||
            r->reads == SIZE_MAX ||
            !sp_grow((void **)&r->read, &r->read_cap, r->reads + 1, sizeof *r->read)) {
            status = TC_STORE_NO_MEMORY;
            break;
        }
        r->read[r->reads++] = term;
    }
    space_match_scan_release(&scan);
    arena_reset(&r->scratch, mark);
    if (status == TC_STORE_READY && !sp_distinct(r, c->first)) status = TC_STORE_NO_MEMORY;
    for (size_t i = c->first; status == TC_STORE_READY && i < r->reads; ++i) {
        size_t at = sp_held_find(r, sp_known_atom(r, r->read[i]));
        /* Each distinct held atom came from a term in the same pool. */
        if (at == SIZE_MAX || at > UINT32_MAX) status = TC_STORE_INVALIDATED;
        else r->read[i] = (uint32_t)at;
    }
    c->len = r->reads - c->first;
    if (status == TC_STORE_READY && !sp_read_note(r, pattern, c->first, c->len))
        status = TC_STORE_NO_MEMORY;
    if (status != TC_STORE_READY) {
        r->reads = c->first;
        free(c);
        return status;
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TCALC_SPACE_PROBE);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TCALC_SPACE_CANDIDATE, c->len);
    *out = c;
    return TC_STORE_READY;
}

static TcStoreStatus sp_next(void *cursor, TcOccurrence *occurrence) {
    SpCursor *c = cursor;
    if (c->next >= c->len) return TC_STORE_END;
    size_t i = c->next++;
    *occurrence = c->run->binding_free ? c->run->read[c->first + i] : i;
    return TC_STORE_READY;
}

static void sp_close(void *cursor) { free(cursor); }

/* The copies of the atom an occurrence names: the space holds each as an
 * atom of its own; tcalc reads them as one atom and its count. */
static uint64_t sp_copies(void *store, TcOccurrence occurrence) {
    const SpRun *r = store;
    return occurrence < r->held_len ? r->held[occurrence].copies : 0;
}

static TcStoreStatus sp_import(void *store, TcDecideScope *scope, TcTerms *t, TcOccurrence occurrence,
                               TcTerm *out) {
    (void)scope;
    (void)t;
    SpRun *r = store;
    if (occurrence >= r->held_len) return TC_STORE_INVALIDATED;
    TcTerm term = !r->binding_free && occurrence < r->reads
                ? r->read[occurrence] : sp_term(r, r->held[occurrence].id);
    if (!term) return TC_STORE_NO_MEMORY;
    *out = term;
    return TC_STORE_READY;
}

/* The changes of an admitted firing at the state the space holds: what it
 * takes, and then what it makes. */
static TcCommitStatus sp_firing_changes(SpRun *r, const TcTerms *t, const TcOccurrence *taken, size_t ntaken,
                                        const TcTerm *made, size_t nmade) {
    r->changes = 0;
    if (!sp_grow((void **)&r->change, &r->change_cap, ntaken + nmade ? ntaken + nmade : 1, sizeof *r->change))
        return TC_COMMIT_NO_MEMORY;
    for (size_t i = 0; i < ntaken; i++) {   /* an atom once for each copy taken */
        TcOccurrence at = taken[i];
        if (at >= r->held_len) return TC_COMMIT_HOST_ERROR;
        r->change[r->changes++] = (SpChange){r->held[at].id, -1};
    }
    for (size_t i = 0; i < nmade; i++) {
        if (!tc_ground(t, made[i])) {   /* the space holds ground atoms; tcalc's own store runs this */
            r->declined = true;
            return TC_COMMIT_HOST_ERROR;
        }
        AtomId id = sp_atom(r, made[i]);
        if (id == CETTA_ATOM_ID_NONE) return TC_COMMIT_NO_MEMORY;
        r->change[r->changes++] = (SpChange){id, 1};
    }
    return TC_COMMIT_DONE;
}

/* An admitted firing at the state the space holds: the state it reaches,
 * met before or new, is one of the expanded state's successors.  The space
 * is left as it is: the search reads it on. */
static TcCommitStatus sp_commit(void *store, const TcTerms *t, const TcOccurrence *taken, size_t ntaken,
                                const TcTerm *made, size_t nmade) {
    SpRun *r = store;
    TcCommitStatus status = sp_firing_changes(r, t, taken, ntaken, made, nmade);
    if (status != TC_COMMIT_DONE) return status;
    size_t before = r->states;
    uint32_t q = sp_successor(r);
    if (q == UINT32_MAX) return TC_COMMIT_NO_MEMORY;
    if (q == before && t->spelling) {
        /* The merge already sorted the changes by atom. For each
         * multiplicity take precisely copies 0 through k-1, ignoring
         * interleaved arrivals, which have yet to receive their names. */
        TcSpelling labels = r->image.input_names;
        if (labels && ntaken) {
            uint64_t *gone = calloc(ntaken, sizeof *gone);
            if (!gone) return TC_COMMIT_NO_MEMORY;
            uint32_t copy = 0;
            size_t n = 0;
            for (size_t i = 0; i < r->changes; ++i) {
                if (!i || r->change[i].id != r->change[i-1].id) copy = 0;
                if (r->change[i].delta < 0)
                    gone[n++] = (uint64_t)copy++ << 32 | sp_term(r, r->change[i].id);
            }
            labels = tc_spell_remove(r->terms, labels, gone, n);
            free(gone);
        }
        for (size_t i = 0; i < nmade; ++i) {
            if (!tc_has_binding(t, made[i])) continue;
            TcSpelling shown = tc_spell_get(t, r->image.output_names, (uint32_t)i, 0, tc_spelling(t, made[i]));
            labels = tc_spell_cons(r->terms, labels, made[i], shown);
        }
        if (t->failed) return TC_COMMIT_NO_MEMORY;
        r->state[q].spellings = labels;
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TCALC_SPACE_FIRING);
    for (size_t i = 0; i < r->nexts; i++)
        if (r->next[i] == q) return TC_COMMIT_DONE;   /* each successor once */
    if (!sp_grow((void **)&r->next, &r->next_cap, r->nexts + 1, sizeof *r->next)) return TC_COMMIT_NO_MEMORY;
    r->next[r->nexts++] = q;
    return TC_COMMIT_DONE;
}

/* ---- The exploration ------------------------------------------------------------ */

static bool sp_halted(const SpRun *r, uint32_t q) {
    const SpState s = r->state[q];
    const SpAtomCopies *form = r->pool + s.form;
    for (size_t h = 0; h < r->halts; h++) {
        size_t lo = 0, hi = s.len;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (form[mid].id < r->halt[h]) lo = mid + 1;
            else hi = mid;
        }
        if (lo < s.len && form[lo].id == r->halt[h]) return true;
    }
    return false;
}

static bool sp_outcome(SpRun *r, uint32_t q) {
    if (!sp_grow((void **)&r->outcome, &r->outcome_cap, r->outcomes + 1, sizeof *r->outcome)) return false;
    r->outcome[r->outcomes++] = q;
    return true;
}

/* A native Space holds one entry per distinct ground term. The rule
 * planner reads these entries once, leaving copies to the store. */
static RunExpansion sp_receivers(SpRun *r, ProgramView *program) {
    TcTerms *terms = r->terms;
    if (!terms->await_head && !terms->whenever_head && !terms->scope_head) return RUN_EXPANDED;
    /* Use the same receiver elaborator as the internal store. Each
     * state has its own set of available acting occurrences. */
    tc_reflection_free(&r->actions);
    r->actions = (TcReflection){0};
    for (size_t i = 0; i < r->held_len; ++i) {
        TcTerm value = sp_term(r, r->held[i].id);
        if (!value) return RUN_FAILED;
        if (tc_kind(terms, value) != TC_EXPRESSION || tc_length(terms, value) < 2) continue;
        TcTerm head = tc_item(terms, value, 0);
        if (head != terms->await_head && head != terms->whenever_head && head != terms->scope_head) continue;
        if (!tc_reflection_note(&r->actions, value)) return RUN_FAILED;
    }
    if (!r->actions.count) return RUN_EXPANDED;
    if (r->actions.count > UINT32_MAX ||
        !tc_sort_terms(terms, r->actions.pending, (uint32_t)r->actions.count)) return RUN_FAILED;
    uint64_t remaining = r->budget.limit - r->budget.spent;
    TcDecision status = tc_reflection_prepare(&r->actions, terms, program, &remaining);
    r->budget.spent = r->budget.limit - remaining;
    if (status == TC_DECIDED_INTERRUPTED) return RUN_STOP;
    return status == TC_DECIDED_ADMITTED ? RUN_EXPANDED : RUN_FAILED;
}

static RunExpansion sp_firings(SpRun *r, const ProgramView *program, bool *pending) {
    TcStoreOps ops = {.store = r, .open = sp_open, .next = sp_next, .close = sp_close,
                      .import = sp_import, .commit = sp_commit, .copies = sp_copies};
    for (uint32_t rule = 0; rule < program->rules; rule++) {
        uint64_t count = 0;
        uint64_t before = r->budget.limit - r->budget.spent, remaining = before;
        TcDecision d = tc_find_firings_in_view(r->terms, program, rule, &r->how, &ops, false, &count,
                                               &remaining, &r->image);
        r->budget.spent += before - remaining;
        if (d == TC_DECIDED_INTERRUPTED) {
            if (!remaining) return RUN_STOP;
            *pending = r->outstanding = true;
            continue;
        }
        if (d != TC_DECIDED_ADMITTED && d != TC_DECIDED_DECLINED) return RUN_FAILED;
    }
    return RUN_EXPANDED;
}

/* Expands state q (tcalc_core.c, explore_state): a unit of work; a state
 * holding a halt atom is an outcome with no step; otherwise its steps are the
 * states its firings reach, and it is an outcome when it has none. */
static RunExpansion sp_expand(void *lane, uint32_t q, RunGraph *g) {
    SpRun *r = lane;
    if (!run_spend(&r->budget)) return RUN_STOP;
    if (sp_halted(r, q)) return run_steps(g, NULL, 0) && sp_outcome(r, q) ? RUN_EXPANDED : RUN_FAILED;
    if (!sp_move(r, q)) return RUN_FAILED;
    sp_reads_clear(r);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TCALC_SPACE_STATE);
    r->nexts = 0;
    ProgramView program = tc_program_view(r->program);
    program.binding_free = r->binding_free;
    r->image.input_names = r->state[q].spellings;
    r->image.branching = true;
    r->image.input_issued = r->state[q].issued;
    bool pending = false;
    RunExpansion result = sp_receivers(r, &program);
    if (result != RUN_EXPANDED) return result;
    result = sp_firings(r, &program, &pending);
    if (result != RUN_EXPANDED) return result;
    if (!run_steps(g, r->next, r->nexts)) return RUN_FAILED;
    if (!pending && !r->nexts && !sp_outcome(r, q)) return RUN_FAILED;
    return RUN_EXPANDED;
}

static void sp_release(SpRun *r) {
    if (r->rooted) term_universe_remove_root_provider(&r->universe, sp_roots, r);
    if (r->space_live) space_free(&r->space);
    if (r->universe_live) term_universe_free(&r->universe);
    if (r->arena_live) arena_free(&r->arena);
    if (r->scratch_live) arena_free(&r->scratch);
    if (g_symbols == &r->local_symbols) {
        g_symbols = NULL;
        symbol_table_free(&r->local_symbols);
        g_builtin_syms = (BuiltinSyms){0};
    }
    cetta_mam_row_release(&r->term_of); free(r->atom_of);
    free(r->state); free(r->pool); free(r->slot);
    free(r->held); free(r->number); free(r->next); free(r->change); free(r->built);
    free(r->commit); free(r->taken);
    tc_reflection_free(&r->actions);
    free(r->halt); free(r->outcome);
    cetta_mam_row_release(&r->patterns); free(r->ranges); free(r->read);
}

/* A closed application can expose a receiver, or change which
 * occurrences have the same key. Judge its operands before indexing.
 * A judgment store, by contrast, holds the written occurrences. */
static uint32_t sp_initial(SpRun *r, bool explore) {
    size_t n = 0;
    const TcTerm *initial = tc_program_atoms(r->program, &n);
    AtomId *ids = malloc((n ? n : 1) * sizeof *ids);
    if (!ids) return UINT32_MAX;
    TcSpelling labels = tc_program_spellings(r->program);
    bool reduce = false;
    if (explore && !r->binding_free)
        for (size_t i = 0; i < n && !reduce; ++i)
            reduce = tc_node_fast(r->terms, initial[i])->binder_flags & TC_INFO_HAS_APPLICATION;
    if (reduce) {
        ProgramView program = tc_program_view(r->program);
        TcSpellingView names = tc_spelling_view(r->terms, labels, initial, n, TC_SPELL_SOURCE);
        uint64_t remaining = r->budget.limit - r->budget.spent;
        bool ok = true;
        labels = 0;
        for (size_t i = 0; i < n; ++i) {
            TcTerm value = 0;
            TcDecision status = tc_entry_value(r->terms, &program, &r->how, initial[i], &value, &remaining);
            if (status != TC_DECIDED_ADMITTED) {
                r->outstanding = status == TC_DECIDED_INTERRUPTED || status == TC_DECIDED_DECLINED;
                ok = false;
                break;
            }
            if (r->terms->spelling && tc_has_binding(r->terms, value)) {
                TcSpelling style = tc_spelling_at(&names, i);
                if (style && value != initial[i])
                    style = tc_display_instance(r->terms, NULL, initial[i], style, value);
                labels = tc_spell_cons(r->terms, labels, value, style);
            }
            if (r->terms->failed || (ids[i] = sp_atom(r, value)) == CETTA_ATOM_ID_NONE) {
                ok = false;
                break;
            }
        }
        r->budget.spent = r->budget.limit - remaining;
        tc_spelling_close(&names);
        if (!ok) { free(ids); return UINT32_MAX; }
    } else for (size_t i = 0; i < n; i++)
        if ((ids[i] = sp_atom(r, initial[i])) == CETTA_ATOM_ID_NONE) { free(ids); return UINT32_MAX; }
    qsort(ids, n, sizeof *ids, sp_id_order);
    uint64_t hash = 0;
    size_t len = 0;
    if (!sp_grow((void **)&r->built, &r->built_cap, n ? n : 1, sizeof *r->built)) { free(ids); return UINT32_MAX; }
    for (size_t i = 0; i < n; i++) {
        if (i && ids[i] == ids[i - 1] && r->how.store == TC_STORE_SET) continue;
        hash += sp_mix(ids[i]);
        if (len && r->built[len - 1].id == ids[i]) r->built[len - 1].copies++;
        else r->built[len++] = (SpAtomCopies){ids[i], 1};
    }
    free(ids);
    uint32_t q = sp_intern(r, hash, r->terms->issued, r->built, len);
    if (q != UINT32_MAX) r->state[q].spellings = labels;
    return q;
}

/* ---- The explorer tcalc_cli.c runs ---------------------------------------------- */

typedef struct {
    SpaceEngine engine;
} SpEnv;

static bool sp_closed_input(TcProgram *program) {
    size_t n = 0;
    const TcTerm *initial = tc_program_atoms(program, &n);
    for (size_t i = 0; i < n; i++)
        if (!tc_ground(tc_program_terms(program), initial[i])) return false;
    /* Reject a static fresh unknown before spending visits on a run
     * that the native ground store cannot complete. Active occurrences
     * can still add rules, so retain the dynamic check at publication. */
    ProgramView view = tc_program_view(program);
    for (size_t i = 0; i < view.rules; ++i)
        if (!tc_products_from_inputs(tc_program_terms(program), &view, view.rule + i)) return false;
    return true;
}

/* Whether the space holds this interpretation's run: step one over a
 * multiset store, its outcomes observed, on the C backend, from ground atoms.
 * tcalc_cli.c explores any other on tcalc's own store. */
static bool sp_runs(void *env, TcProgram *program, const TcInterpretation *how) {
    (void)env;
    if (tc_program_has_contexts(program) || tc_program_has_normals(program)) return false;
    if (how->step != TC_STEP_ONE || how->store != TC_STORE_MULTISET ||
        how->observe != TC_OBSERVE_OUTCOMES || how->backend != TC_BACKEND_C)
        return false;
    return sp_closed_input(program);
}

static void sp_report_free(void *env, TcalcReport *report) {
    (void)env;
    TcTerm **outcome = (TcTerm **)report->outcome;
    for (size_t i = 0; outcome && i < report->outcomes; i++) free(outcome[i]);
    free(outcome);
    free((size_t *)report->atom_count);
    *report = (TcalcReport){0};
}

static SpRun *sp_run_open(SpEnv *e, TcProgram *program, const TcInterpretation *how) {
    SpRun *r = calloc(1, sizeof *r);
    if (!r) return NULL;
    r->program = program;
    r->terms = tc_program_terms(program);
    r->how = *how;
    r->private_names = tc_private_issuance(program, how) && !tc_dynamic_program(program, program->atom, program->atoms) &&
                       tc_private_atoms(r->terms, program->atom, program->atoms);
    r->engine = e->engine;
    r->budget = (RunBudget){.limit = how->budget};
    arena_init(&r->arena);
    r->arena_live = true;
    arena_init(&r->scratch);
    r->scratch_live = true;
    term_universe_init(&r->universe);
    r->universe_live = true;
    term_universe_set_persistent_arena(&r->universe, &r->arena);
    space_init_with_universe(&r->space, &r->universe);
    r->space_live = true;
    if (!space_match_backend_try_set(&r->space, r->engine) ||
        !(r->rooted = term_universe_add_root_provider(&r->universe, sp_roots, r))) {
        sp_release(r);
        free(r);
        return NULL;
    }
    return r;
}

static bool sp_explore(void *env, TcProgram *program, const TcInterpretation *how, TcalcReport *report,
                       bool *declined) {
    *declined = false;
    *report = (TcalcReport){0};
    SpRun *r = sp_run_open(env, program, how);
    if (!r) return false;
    r->binding_free = !tc_program_has_binding(program) && !tc_program_has_contexts(program) &&
                      !tc_program_needs_general_matching(program);
    bool ok = true;
    size_t halts = 0;
    const TcTerm *halt = tc_program_halts(program, &halts);
    if (ok && halts) {
        ok = (r->halt = malloc(halts * sizeof *r->halt)) != NULL;
        for (size_t i = 0; ok && i < halts; i++) ok = (r->halt[i] = sp_atom(r, halt[i])) != CETTA_ATOM_ID_NONE;
        r->halts = ok ? halts : 0;
    }
    uint32_t initial = ok ? sp_initial(r, true) : UINT32_MAX;
    if (initial == UINT32_MAX && r->outstanding && !r->terms->failed) {
        report->work = r->budget.spent;
        report->memory_ok = true;
        sp_release(r);
        free(r);
        return true;
    }
    RunGraph graph = {.keep_steps = true};
    bool finished = false;
    ok = initial != UINT32_MAX && run_breadth_first(&graph, initial, sp_expand, r, &finished);
    report->states = graph.len;
    report->work = r->budget.spent;
    if (!ok && r->declined) {
        *declined = true;
        run_graph_free(&graph);
        sp_release(r);
        free(r);
        return false;
    }
    ok = ok && run_cyclic(&graph, &report->cyclic);
    report->finished = ok && finished && !r->outstanding;
    report->memory_ok = ok;
    run_graph_free(&graph);
    TcTerm **terms_of = calloc(r->outcomes ? r->outcomes : 1, sizeof *terms_of);
    size_t *counts = calloc(r->outcomes ? r->outcomes : 1, sizeof *counts);
    bool listed = terms_of && counts;
    for (size_t i = 0; listed && i < r->outcomes; i++) {
        const SpState s = r->state[r->outcome[i]];
        if (s.spellings) {
            report->spellings = tc_spell_cons(r->terms, report->spellings, (uint32_t)i, s.spellings);
            if (!report->spellings) { listed = false; break; }
        }
        uint64_t n = 0;
        for (size_t k = 0; k < s.len; k++) n += r->pool[s.form + k].copies;
        listed = (terms_of[i] = malloc((n ? n : 1) * sizeof **terms_of)) != NULL;
        for (size_t k = 0; listed && k < s.len; k++) {
            TcTerm term = sp_term(r, r->pool[s.form + k].id);
            listed = term != 0;
            for (uint64_t c = 0; listed && c < r->pool[s.form + k].copies; c++) terms_of[i][counts[i]++] = term;
        }
    }
    report->outcome = (const TcTerm *const *)terms_of;
    report->atom_count = counts;
    report->outcomes = r->outcomes;
    sp_release(r);
    free(r);
    if (!listed) {
        uint64_t spent = report->work;
        sp_report_free(env, report);
        report->work = spent;
        return false;
    }
    return true;
}

/* A suspended judgment owns its table and its read cursors. The parsed
 * program, store and slot remain borrowed until release, exactly as for
 * the active read. A move grants no authority to adopt another source. */
typedef struct {
    TcJudgmentRead **slot;
    TcJudgmentRead *read;
} ParkedJudgment;

static CettaContinuationStatus sp_capture(void *machine, void **payload) {
    TcJudgmentRead **slot = machine;
    if (!*slot) return CETTA_CONTINUATION_UNSUPPORTED;
    if (!tc_judgment_read_current(*slot)) return CETTA_CONTINUATION_INVALIDATED;
    ParkedJudgment *parked = malloc(sizeof(*parked));
    if (!parked) return CETTA_CONTINUATION_CAPACITY;
    *parked = (ParkedJudgment){slot, *slot};
    *payload = parked;
    *slot = NULL;
    return CETTA_CONTINUATION_READY;
}

static CettaContinuationStatus sp_restore(void *machine, void **payload) {
    ParkedJudgment *parked = *payload;
    if (machine != parked->slot || *parked->slot) return CETTA_CONTINUATION_UNSUPPORTED;
    if (!tc_judgment_read_current(parked->read)) return CETTA_CONTINUATION_INVALIDATED;
    *parked->slot = parked->read;
    *payload = NULL;
    free(parked);
    return CETTA_CONTINUATION_READY;
}

static void sp_destroy(void *payload) {
    ParkedJudgment *parked = payload;
    tc_judgment_read_close(parked->read);
    free(parked);
}

/* The solver frame has opaque allocations. A controller requiring an
 * exact byte count must decline this transfer. */
static bool sp_storage(const void *payload, CettaContinuationStorage *storage) {
    (void)payload;
    (void)storage;
    return false;
}

CettaContinuationMachine cetta_tcalc_judgment_machine(TcJudgmentRead **slot) {
    static const CettaContinuationProvider provider = {
        .representation_name = "scoped-judgment",
        .ownership = {sp_capture, sp_restore, sp_destroy, sp_storage}
    };
    return (CettaContinuationMachine){slot, &provider};
}

static size_t sp_judgment_size(void *store) { return ((const SpRun *)store)->held_len; }

static uint64_t sp_judgment_number(void *store, TcOccurrence place) { return ((const SpRun *)store)->number[place]; }

static uint64_t sp_judgment_revision(void *store) {
    return space_revision(&((const SpRun *)store)->space);
}

static bool sp_judgment_change(void *store, uint64_t revision, TcStoreChange *change) {
    const SpRun *r = store;
    size_t lo = 0, hi = r->commits;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (r->commit[mid].before < revision) lo = mid + 1;
        else hi = mid;
    }
    if (lo == r->commits || r->commit[lo].before != revision) return false;
    *change = (TcStoreChange){.revision = r->commit[lo].after,
                              .taken = r->taken + r->commit[lo].taken, .ntaken = r->commit[lo].ntaken};
    return true;
}

/* Room in the log for a change that takes NTAKEN copies. The log starts anew
 * when it is longer than the list of the atoms held: a reader so far behind
 * reads them again at no greater cost. */
static bool sp_log_room(SpRun *r, size_t ntaken) {
    if (r->commits + r->takens > r->held_len) r->commits = r->takens = 0;
    return sp_grow((void **)&r->commit, &r->commit_cap, r->commits + 1, sizeof *r->commit) &&
           sp_grow((void **)&r->taken, &r->taken_cap, r->takens + ntaken, sizeof *r->taken);
}

/* The space went from the revision BEFORE to its present one, and copies of
 * these atoms left it. */
static void sp_log(SpRun *r, uint64_t before, const TcOccurrence *taken, size_t ntaken) {
    uint64_t after = space_revision(&r->space);
    if (after == before) return;
    if (ntaken) memcpy(r->taken + r->takens, taken, ntaken * sizeof *taken);
    r->commit[r->commits++] = (SpCommit){.before = before, .after = after, .taken = r->takens, .ntaken = ntaken};
    r->takens += ntaken;
}

/* The list of the atoms held closed up. Its places change, so no reader can
 * follow to the present revision. That happens once for as many commands as
 * the list has places. */
static void sp_close_up(SpRun *r) {
    size_t n = 0;
    for (size_t i = 0; i < r->held_len; i++) {
        if (!r->held[i].copies) continue;
        r->number[n] = r->number[i];
        r->held[n++] = r->held[i];
    }
    r->held_len = n;
    r->empty = r->commits = r->takens = 0;
}

/* An atom at a new place, for which there is room. */
static void sp_place(SpRun *r, AtomId id) {
    r->number[r->held_len] = ++r->numbered;
    r->held[r->held_len++] = (SpAtomCopies){id, 1};
}

/* The state at hand is the initial one. A set that is written with an atom
 * twice has two places for it, which a derivation can cite. */
static bool sp_written_places(SpRun *r) {
    size_t n;
    const TcTerm *atoms = tc_program_atoms(r->program, &n);
    if (!sp_grow((void **)&r->held, &r->held_cap, n ? n : 1, sizeof *r->held) ||
        !sp_grow((void **)&r->number, &r->number_cap, n ? n : 1, sizeof *r->number)) return false;
    r->held_len = 0;
    for (size_t i = 0; i < n; i++) {
        AtomId id = sp_atom(r, atoms[i]);
        if (id == CETTA_ATOM_ID_NONE) return false;
        sp_place(r, id);
    }
    return true;
}

/* A command changes the one state at hand, and nothing of the state before it
 * is kept. The space belongs to the run, and nobody reads it during this call:
 * the judgments see it through the operations of their store alone, and none
 * of these runs before the call returns. So the space may change atom by atom,
 * and where it refuses a change the run ends. A set that holds what is made
 * stays as it is, and what is taken from it leaves all its places at once. */
static TcCommitStatus sp_judgment_commit(void *store, const TcTerms *terms, const TcOccurrence *taken,
                                        size_t ntaken, const TcTerm *made, size_t nmade) {
    SpRun *r = store;
    TcCommitStatus status = sp_firing_changes(r, terms, taken, ntaken, made, nmade);
    if (status != TC_COMMIT_DONE) return status;
    if (!sp_grow((void **)&r->held, &r->held_cap, r->held_len + nmade, sizeof *r->held) ||
        !sp_grow((void **)&r->number, &r->number_cap, r->held_len + nmade, sizeof *r->number) ||
        !sp_log_room(r, ntaken)) return TC_COMMIT_NO_MEMORY;
    uint64_t before = space_revision(&r->space);
    for (size_t i = 0; i < r->changes; i++) {
        SpChange *change = &r->change[i];
        bool taking = change->delta < 0;
        if (r->how.store == TC_STORE_SET && space_holds_atom_id_exact(&r->space, change->id) != taking) change->delta = 0;
        else if (!(taking ? sp_space_remove : sp_space_add)(r, change->id, 1)) return TC_COMMIT_NO_MEMORY;
    }
    sp_log(r, before, taken, ntaken);
    for (size_t i = 0; i < ntaken; i++) r->empty += !--r->held[taken[i]].copies;
    for (size_t i = ntaken; i < r->changes; i++)
        if (r->change[i].delta) sp_place(r, r->change[i].id);
    if (r->empty > r->held_len / 2) sp_close_up(r);
    return TC_COMMIT_DONE;
}

static int sp_judgments(void *env, TcJudgments *program, TcProgram *atoms,
                       const TcInterpretation *how, FILE *out, FILE *err) {
    if (!sp_closed_input(atoms)) return tc_judgments_run(program, atoms, how, out, err);
    SpRun *r = sp_run_open(env, atoms, how);
    uint32_t first = r ? sp_initial(r, false) : UINT32_MAX;
    int status = 1;
    if (first != UINT32_MAX && sp_move(r, first) && sp_written_places(r)) {
        TcJudgmentStore store = {.stable_imports = true, .size = sp_judgment_size, .revision = sp_judgment_revision,
            .number = sp_judgment_number, .change = sp_judgment_change,
            .ops = {.store = r, .import = sp_import, .copies = sp_copies, .commit = sp_judgment_commit}};
        status = tc_judgments_run_on(program, atoms, how, &store, out, err);
    } else fputs("error: out of memory\n", err);
    if (r) sp_release(r);
    free(r);
    return status;
}

/* The work counts of tcalc's own store, for the runtime statistics: the atoms
 * its maps held when an exploration ended (tcalc_cli.c). */
void cetta_tcalc_note_stored_atoms(uint64_t atoms) {
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TCALC_STORE_ATOM, atoms);
}

static int run_space_file(const char *path, const char *profile,
                          const char *syntax, SpaceEngine engine, bool automatic,
                          const TcalcPlanner *planner) {
    /* The run's symbols: the space's terms name theirs (its variables are
     * made by id, and need no table of their own). */
    SymbolTable symbols;
    bool own_symbols = g_symbols == NULL;
    if (own_symbols) {
        symbol_table_init(&symbols);
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
    }
    SpEnv env = {.engine = engine};
    TcalcExplorer explorer = {.runs = sp_runs, .explore = sp_explore,
        .judgments = sp_judgments, .report_free = sp_report_free, .env = &env, .automatic = automatic};
    const TcalcRunOptions options = {.planner = planner, .fallback = &explorer};
    int status = cetta_tcalc_run_file_options(path, profile, syntax, &options);
    if (own_symbols) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
    return status;
}

int cetta_tcalc_space_run_file(const char *path, const char *profile,
                               const char *syntax, SpaceEngine engine) {
    return run_space_file(path, profile, syntax, engine, false, NULL);
}

int cetta_tcalc_default_run_file(const char *path, const char *profile,
                                 const char *syntax) {
    return run_space_file(path, profile, syntax, SPACE_ENGINE_NATIVE, true, NULL);
}

int cetta_tcalc_default_run_file_planned(const char *path, const char *profile,
                                         const char *syntax,
                                         uint32_t workers, bool (*interrupted)(void),
                                         const TcalcPlanner *planner) {
    /* A declined plan follows the same store and command dispatcher the
     * caller would have used in the absence of a planner. */
    if (workers > 1) {
        const TcalcRunOptions options = {.planner = planner, .workers = workers,
                                         .interrupted = interrupted};
        return cetta_tcalc_run_file_options(path, profile, syntax, &options);
    }
    return run_space_file(path, profile, syntax, SPACE_ENGINE_NATIVE, true, planner);
}
