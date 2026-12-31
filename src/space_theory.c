#include "space_theory.h"
#include "eval_completion.h"
#include "rule_binding.h"
#include "fallible_alloc.h"

#include <stdlib.h>
#include <string.h>

/* ── Atomic Program-Clock Guard ─────────────────────────────────────────── */

bool space_theory_atomic_clock_guard_recheck(
        SpaceTheoryAtomicClockGuard *guard) {
    if (!guard)
        return false;
    uint64_t clock = space_global_program_epoch();
    if (!space_theory_token_is_current(guard->token))
        return false;
    atomic_store_explicit(&guard->program_clock, clock, memory_order_relaxed);
    return true;
}

/* ── Atom Classification ────────────────────────────────────────────────── */

SpaceTheoryAtomKind space_theory_classify_atom(
        const Atom *atom, SymbolId *head_out, bool *compound_subject_out) {
    if (head_out)
        *head_out = SYMBOL_ID_NONE;
    if (compound_subject_out)
        *compound_subject_out = false;
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len < 3u ||
        !atom->expr.elems[0] || atom->expr.elems[0]->kind != ATOM_SYMBOL)
        return SPACE_THEORY_ATOM_DATA;

    SymbolId form = atom_symbol_current_id(atom->expr.elems[0]);
    SpaceTheoryAtomKind kind =
        space_theory_classify_head_arity(form, atom->expr.len);
    switch (kind) {
    case SPACE_THEORY_ATOM_DATA:
    case SPACE_THEORY_ATOM_EQUATION:
    case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
        return kind;
    case SPACE_THEORY_ATOM_DEFINITION:
    case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION: {
        const Atom *subject = atom->expr.elems[1];
        if (head_out && subject && subject->kind == ATOM_EXPR &&
            subject->expr.len > 0u && subject->expr.elems[0] &&
            subject->expr.elems[0]->kind == ATOM_SYMBOL) {
            *head_out = atom_symbol_current_id(subject->expr.elems[0]);
        }
        return kind;
    }
    case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT: {
        const Atom *subject = atom->expr.elems[1];
        if (subject) {
            if (subject->kind == ATOM_SYMBOL) {
                if (head_out)
                    *head_out = atom_symbol_current_id(subject);
            } else if (subject->kind == ATOM_EXPR) {
                if (compound_subject_out)
                    *compound_subject_out = true;
                if (head_out && subject->expr.len > 0u &&
                    subject->expr.elems[0] &&
                    subject->expr.elems[0]->kind == ATOM_SYMBOL) {
                    *head_out = atom_symbol_current_id(subject->expr.elems[0]);
                }
            }
        }
        return kind;
    }
    }
    return SPACE_THEORY_ATOM_DATA;
}

SpaceTheoryAtomKind space_theory_classify_header(
        const TermUniverse *u, AtomId id, const CettaTermHdr *hdr,
        SymbolId *target_head_out, bool *is_open_out) {
    if (target_head_out)
        *target_head_out = SYMBOL_ID_NONE;
    if (is_open_out)
        *is_open_out = false;
    if (!u || !hdr) {
        if (is_open_out)
            *is_open_out = true;
        return SPACE_THEORY_ATOM_DATA;
    }
    if (hdr->tag == ATOM_VAR) {
        if (is_open_out)
            *is_open_out = true;
        return SPACE_THEORY_ATOM_DATA;
    }
    if (hdr->tag == ATOM_SYMBOL) {
        if (target_head_out)
            *target_head_out = hdr->sym_or_head;
        return SPACE_THEORY_ATOM_DATA;
    }
    if (hdr->tag != ATOM_EXPR) {
        return SPACE_THEORY_ATOM_DATA;
    }
    CettaExprLen arity = hdr->aux32 & CETTA_TERM_HDR_DATA_MASK;
    if (arity == 0u)
        return SPACE_THEORY_ATOM_DATA;
    SymbolId head = hdr->sym_or_head;
    if (head == SYMBOL_ID_NONE) {
        AtomId first_id = tu_child_from_header(u, hdr, 0u);
        const CettaTermHdr *first_hdr = tu_hdr(u, first_id);
        if (!first_hdr || first_hdr->tag == ATOM_VAR) {
            if (is_open_out)
                *is_open_out = true;
        }
        return SPACE_THEORY_ATOM_DATA;
    }
    SpaceTheoryAtomKind kind = space_theory_classify_head_arity(head, arity);
    switch (kind) {
    case SPACE_THEORY_ATOM_DATA:
        if (target_head_out)
            *target_head_out = head;
        return SPACE_THEORY_ATOM_DATA;
    case SPACE_THEORY_ATOM_EQUATION:
        return SPACE_THEORY_ATOM_EQUATION;
    case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
        if (is_open_out)
            *is_open_out = true;
        return SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT;
    case SPACE_THEORY_ATOM_DEFINITION:
    case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION: {
        AtomId lhs_id = tu_child_from_header(u, hdr, 1u);
        const CettaTermHdr *lhs = tu_hdr(u, lhs_id);
        if (!lhs) {
            if (is_open_out)
                *is_open_out = true;
        } else if (lhs->tag == ATOM_EXPR) {
            CettaExprLen lhs_arity = lhs->aux32 & CETTA_TERM_HDR_DATA_MASK;
            if (lhs_arity > 0u && lhs->sym_or_head != SYMBOL_ID_NONE) {
                if (target_head_out)
                    *target_head_out = lhs->sym_or_head;
            } else {
                if (is_open_out)
                    *is_open_out = true;
            }
        } else {
            /* Bare symbol, variable, or grounded LHS can rewrite non-call
             * occurrences globally; treat as open for definition counters. */
            if (is_open_out)
                *is_open_out = true;
        }
        (void)id;
        return kind;
    }
    case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT: {
        AtomId subj_id = tu_child_from_header(u, hdr, 1u);
        const CettaTermHdr *subj = tu_hdr(u, subj_id);
        if (!subj) {
            if (is_open_out)
                *is_open_out = true;
        } else if (subj->tag == ATOM_SYMBOL) {
            if (target_head_out)
                *target_head_out = subj->sym_or_head;
        } else if (subj->tag == ATOM_EXPR) {
            CettaExprLen subj_arity = subj->aux32 & CETTA_TERM_HDR_DATA_MASK;
            if (subj_arity > 0u && subj->sym_or_head != SYMBOL_ID_NONE) {
                if (target_head_out)
                    *target_head_out = subj->sym_or_head;
            } else {
                if (is_open_out)
                    *is_open_out = true;
            }
        } else {
            if (is_open_out)
                *is_open_out = true;
        }
        return kind;
    }
    }
    return SPACE_THEORY_ATOM_DATA;
}

bool space_theory_overlay_chain_tokens_current(
        const Space *space, const SpaceTheoryToken *views, size_t count) {
    if (!views || count == 0u)
        return false;
    for (size_t i = 0u; i < count; i++) {
        if (!space)
            return false;
        SpaceTheoryToken old = views[i];
        if (old.space != space ||
            old.instance_id != space_instance_id(space) ||
            old.equation_revision != space_equation_revision(space) ||
            old.declaration_revision != space_declaration_revision(space)) {
            return false;
        }
        space = space->overlay_base;
    }
    return !space;
}

/* Live rule and alias reads. */

bool space_head_has_alias_rules_slow(
        Space *s, SymbolId head, unsigned admitted_forms) {
    if (!s)
        return false;
    return (admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) != 0u &&
           space_alias_head_in_carrier_slow(s, head) &&
           space_alias_head_has_rules(s, head, admitted_forms);
}

bool space_collect_head_rules(
        Space *s, SymbolId head, unsigned admitted_forms,
        Atom ***out_equations, size_t *out_count, bool *out_via_alias) {
    if (out_equations)
        *out_equations = NULL;
    if (out_count)
        *out_count = 0u;
    if (out_via_alias)
        *out_via_alias = false;
    if (!s || !out_equations || !out_count)
        return false;
    if ((admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) != 0u &&
        space_alias_head_in_carrier(s, head)) {
        if (out_via_alias)
            *out_via_alias = true;
        return space_alias_collect_head_rules(
            s, head, admitted_forms, out_equations, out_count);
    }
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(s, head, admitted_forms, &cursor))
        return false;
    Atom **items = NULL;
    size_t len = 0u, cap = 0u;
    for (;;) {
        SpaceEquationOccurrence occ;
        SpaceEquationCursorStep step = space_rule_cursor_read(&cursor, &occ);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        if (step == SPACE_EQUATION_CURSOR_INVALIDATED) {
            free(items);
            return false;
        }
        if (len == cap) {
            size_t next = cap ? cap * 2u : 8u;
            Atom **grown = realloc(items, next * sizeof(*items));
            if (!grown) {
                free(items);
                return false;
            }
            items = grown;
            cap = next;
        }
        items[len++] = occ.equation;
    }
    *out_equations = items;
    *out_count = len;
    return true;
}

void space_theory_equation_cache_free(SpaceTheoryEquationCache *cache) {
    if (!cache)
        return;
    free(cache->own_alias_ids);
    memset(cache, 0, sizeof(*cache));
}

static bool space_theory_supports_native_alias_scan(const Space *s) {
    if (!s || s->overlay_base || s->native.start != 0u || !s->native.universe ||
        !space_plan_plain_bag(s) ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    if (s->native.len == 0u)
        return true;
    return s->native.atom_ids != NULL &&
           cetta_atom_id_storage_width_bytes_from_bits(
               s->native.atom_id_width_bits) != 0u;
}

static bool space_theory_supports_native_data_scan(const Space *s) {
    return space_theory_supports_native_alias_scan(s) &&
           space_dense_facts(s) == 0u;
}

static bool space_theory_scan_alias_range(const Space *s, CettaIndex from,
                                          CettaIndex to, AtomId **ids,
                                          size_t *len, size_t *cap) {
    if (from >= to)
        return true;
    const TermUniverse *u = s->native.universe;
    size_t width =
        cetta_atom_id_storage_width_bytes_from_bits(s->native.atom_id_width_bits);
    const uint64_t *marks = s->native.marked ? s->native.marks : NULL;
    for (CettaIndex idx = from; idx < to; idx++) {
        if (marks && idx < s->native.mark_occurrences &&
            ((marks[idx >> 6] >> (idx & 63u)) & 1u) != 0u)
            continue;
        AtomId id = cetta_atom_id_storage_load_bits(
            s->native.atom_ids + (size_t)idx * width,
            s->native.atom_id_width_bits);
        const CettaTermHdr *hdr = tu_hdr(u, id);
        if (hdr) {
            if (hdr->tag != ATOM_EXPR)
                continue;
            CettaExprLen arity = hdr->aux32 & CETTA_TERM_HDR_DATA_MASK;
            if (space_theory_classify_head_arity(hdr->sym_or_head, arity) !=
                SPACE_THEORY_ATOM_EQUATION)
                continue;
        } else {
            SymbolId head = term_universe_head_sym_unrecorded(u, id);
            if (!space_theory_is_alias_head(head))
                continue;
        }
        if (*len == *cap) {
            size_t next = *cap ? *cap * 2u : 8u;
            AtomId *grown = realloc(*ids, sizeof(**ids) * next);
            if (!grown)
                return false;
            *ids = grown;
            *cap = next;
        }
        (*ids)[(*len)++] = id;
    }
    return true;
}

static bool space_theory_append_atom(Atom *atom, Atom ***atoms, size_t *len,
                                     size_t *cap) {
    if (!atom)
        return true;
    if (*len == *cap) {
        size_t next = *cap ? *cap * 2u : 8u;
        Atom **grown = realloc(*atoms, sizeof(**atoms) * next);
        if (!grown)
            return false;
        *atoms = grown;
        *cap = next;
    }
    (*atoms)[(*len)++] = atom;
    return true;
}

bool space_collect_aliases(
        Space *s, SpaceTheoryEquationCache *cache,
        Atom ***out_atoms, size_t *out_count) {
    if (out_atoms)
        *out_atoms = NULL;
    if (out_count)
        *out_count = 0u;
    if (!s || !out_atoms || !out_count)
        return false;
    if (!s->native.universe)
        return true;

    Atom **atoms = NULL;
    size_t atom_len = 0u, atom_cap = 0u;

    if (space_theory_supports_native_alias_scan(s)) {
        uint64_t prefix = space_prefix_epoch(s);
        CettaIndex marked = s->native.marked;
        CettaCount cur_len = s->native.len;
        uint64_t u_inst = s->native.universe->instance_id;
        uint64_t u_epoch = s->native.universe->storage_epoch;
        if (cache) {
            if (cache->own_alias_valid &&
                cache->own_alias_prefix_epoch == prefix &&
                cache->own_alias_marked == marked &&
                cache->own_alias_universe_instance == u_inst &&
                cache->own_alias_universe_epoch == u_epoch &&
                cache->own_alias_synced_len <= cur_len) {
                if (!space_theory_scan_alias_range(
                        s, cache->own_alias_synced_len, cur_len,
                        &cache->own_alias_ids, &cache->own_alias_len,
                        &cache->own_alias_cap)) {
                    free(atoms);
                    return false;
                }
            } else {
                cache->own_alias_len = 0u;
                if (!space_theory_scan_alias_range(
                        s, 0u, cur_len,
                        &cache->own_alias_ids, &cache->own_alias_len,
                        &cache->own_alias_cap)) {
                    free(atoms);
                    return false;
                }
            }
            cache->own_alias_synced_len = cur_len;
            cache->own_alias_prefix_epoch = prefix;
            cache->own_alias_marked = marked;
            cache->own_alias_universe_instance = u_inst;
            cache->own_alias_universe_epoch = u_epoch;
            cache->own_alias_valid = true;

            for (size_t i = 0u; i < cache->own_alias_len; i++) {
                Atom *atom = term_universe_get_atom(s->native.universe,
                                                    cache->own_alias_ids[i]);
                if (atom &&
                    space_theory_classify_atom(atom, NULL, NULL) ==
                        SPACE_THEORY_ATOM_EQUATION &&
                    !space_theory_append_atom(atom, &atoms, &atom_len, &atom_cap)) {
                    free(atoms);
                    return false;
                }
            }
        } else {
            AtomId *own_ids = NULL;
            size_t own_len = 0u, own_cap = 0u;
            bool ok = space_theory_scan_alias_range(
                s, 0u, cur_len, &own_ids, &own_len, &own_cap);
            for (size_t i = 0u; ok && i < own_len; i++) {
                Atom *atom = term_universe_get_atom(s->native.universe, own_ids[i]);
                if (atom &&
                    space_theory_classify_atom(atom, NULL, NULL) ==
                        SPACE_THEORY_ATOM_EQUATION)
                    ok = space_theory_append_atom(atom, &atoms, &atom_len, &atom_cap);
            }
            free(own_ids);
            if (!ok) {
                free(atoms);
                return false;
            }
        }

        uint32_t dep_count = space_dependency_count(s);
        for (uint32_t d = 0u; d < dep_count; d++) {
            const Space *dep = space_dependency_at(s, d);
            if (!dep)
                continue;
            if (space_equational_revision(dep) == 0u &&
                !dep->overlay_base && dep->dep_count == 0u)
                continue;
            if (space_theory_supports_native_alias_scan(dep) &&
                dep->native.marked == 0u &&
                dep->imported_len <= dep->native.len) {
                AtomId *dep_ids = NULL;
                size_t dep_len = 0u, dep_cap = 0u;
                bool ok = space_theory_scan_alias_range(
                    dep, dep->imported_len, dep->native.len,
                    &dep_ids, &dep_len, &dep_cap);
                for (size_t i = 0u; ok && i < dep_len; i++) {
                    Atom *atom = term_universe_get_atom(dep->native.universe,
                                                        dep_ids[i]);
                    if (atom &&
                        space_theory_classify_atom(atom, NULL, NULL) ==
                            SPACE_THEORY_ATOM_EQUATION)
                        ok = space_theory_append_atom(atom, &atoms, &atom_len,
                                                      &atom_cap);
                }
                free(dep_ids);
                if (!ok) {
                    free(atoms);
                    return false;
                }
            } else {
                CettaIndex begin = space_imported_length(dep);
                CettaCount dep_total = space_length64(dep);
                for (CettaIndex i = begin; i < dep_total; i++) {
                    Atom *atom = space_get_at64(dep, i);
                    if (atom &&
                        space_theory_classify_atom(atom, NULL, NULL) ==
                            SPACE_THEORY_ATOM_EQUATION &&
                        !space_theory_append_atom(atom, &atoms, &atom_len,
                                                  &atom_cap)) {
                        free(atoms);
                        return false;
                    }
                }
            }
        }
    } else {
        if (cache)
            cache->own_alias_valid = false;
        CettaCount total = space_view_length64(s);
        for (CettaIndex i = 0u; i < total; i++) {
            Atom *atom = space_view_get_at64(s, i);
            if (atom &&
                space_theory_classify_atom(atom, NULL, NULL) ==
                    SPACE_THEORY_ATOM_EQUATION &&
                !space_theory_append_atom(atom, &atoms, &atom_len, &atom_cap)) {
                free(atoms);
                return false;
            }
        }
    }

    *out_atoms = atoms;
    *out_count = atom_len;
    return true;
}

/* ── Lazy Per-Head Clocks, Sealing & Protecting Imports ─────────────────── */

typedef struct SpaceHeadClockEntry {
    SymbolId head;
    uint8_t sealed_mask;
    uint64_t rule_rev;
    uint64_t decl_rev;
    uint64_t data_rev;
} SpaceHeadClockEntry;

/* The latest changes of single names. */
#define SPACE_HEAD_CHANGES 64u
typedef struct {
    SymbolId head;
    uint8_t roles;
} SpaceHeadChange;

struct SpaceHeadClocks {
    uint64_t table_id;
    uint64_t open_rule_rev;
    uint64_t open_decl_rev;
    uint64_t open_data_rev;
    uint64_t opaque_rev;
    uint64_t seal_rev;
    SpaceHeadClockEntry *slots;
    uint32_t cap;
    uint32_t count;
    uint64_t changes; /* of single names, ever */
    SpaceHeadChange latest[SPACE_HEAD_CHANGES];
    struct SpaceHeadAuthoritySeals *authority_seals;
};

static _Atomic uint64_t g_space_head_clocks_next_id = 1u;
_Atomic uint64_t cetta_space_global_head_clocks_active = 0u;

void space_head_clocks_free(struct SpaceHeadClocks *clocks) {
    if (!clocks)
        return;
    if (clocks->authority_seals)
        space_head_authority_seals_free(clocks->authority_seals);
    free(clocks->slots);
    free(clocks);
}

static SpaceHeadClockEntry *head_clocks_find(struct SpaceHeadClocks *clocks,
                                             SymbolId head) {
    if (!clocks || !clocks->slots || clocks->cap == 0u ||
        head == SYMBOL_ID_NONE)
        return NULL;
    uint32_t mask = clocks->cap - 1u;
    for (uint32_t slot = space_theory_symbol_id_mix(head) & mask;;
         slot = (slot + 1u) & mask) {
        SpaceHeadClockEntry *entry = &clocks->slots[slot];
        if (entry->head == head)
            return entry;
        if (entry->head == SYMBOL_ID_NONE)
            return NULL;
    }
}

static bool head_clocks_grow(struct SpaceHeadClocks *clocks, uint32_t new_cap) {
    SpaceHeadClockEntry *slots = calloc(new_cap, sizeof(*slots));
    if (!slots)
        return false;
    for (uint32_t i = 0u; i < new_cap; i++)
        slots[i].head = SYMBOL_ID_NONE;
    uint32_t mask = new_cap - 1u;
    for (uint32_t i = 0u; i < clocks->cap; i++) {
        if (clocks->slots[i].head == SYMBOL_ID_NONE)
            continue;
        for (uint32_t slot = space_theory_symbol_id_mix(clocks->slots[i].head) & mask;;
             slot = (slot + 1u) & mask) {
            if (slots[slot].head == SYMBOL_ID_NONE) {
                slots[slot] = clocks->slots[i];
                break;
            }
        }
    }
    free(clocks->slots);
    clocks->slots = slots;
    clocks->cap = new_cap;
    return true;
}

static struct SpaceHeadClocks *head_clocks_ensure_locked(Space *s) {
    if (s->head_clocks)
        return s->head_clocks;
    struct SpaceHeadClocks *clocks = calloc(1u, sizeof(*clocks));
    if (!clocks)
        return NULL;
    clocks->table_id =
        atomic_fetch_add_explicit(&g_space_head_clocks_next_id, 1u,
                                  memory_order_relaxed);
    if (!head_clocks_grow(clocks, 16u)) {
        free(clocks);
        return NULL;
    }
    atomic_store_explicit(&cetta_space_global_head_clocks_active, 1u,
                          memory_order_release);
    /* Whether there are clocks is asked without the lock. */
    __atomic_store_n(&s->head_clocks, clocks, __ATOMIC_RELEASE);
    return clocks;
}

static SpaceHeadClockEntry *head_clocks_ensure_entry_locked(
        struct SpaceHeadClocks *clocks, SymbolId head) {
    if (!clocks || head == SYMBOL_ID_NONE)
        return NULL;
    SpaceHeadClockEntry *existing = head_clocks_find(clocks, head);
    if (existing)
        return existing;
    if ((clocks->count + 1u) * 2u > clocks->cap) {
        if (!head_clocks_grow(clocks, clocks->cap ? clocks->cap * 2u : 16u))
            return NULL;
    }
    uint32_t mask = clocks->cap - 1u;
    for (uint32_t slot = space_theory_symbol_id_mix(head) & mask;;
         slot = (slot + 1u) & mask) {
        SpaceHeadClockEntry *entry = &clocks->slots[slot];
        if (entry->head == SYMBOL_ID_NONE) {
            *entry = (SpaceHeadClockEntry){.head = head};
            clocks->count++;
            return entry;
        }
    }
}

static void head_clocks_advance(struct SpaceHeadClocks *clocks,
                                SpaceHeadClockEntry *entry, uint8_t roles) {
    if (roles & SPACE_THEORY_ROLE_DATA)
        entry->data_rev++;
    if (roles & SPACE_THEORY_ROLE_RULES)
        entry->rule_rev++;
    if (roles & SPACE_THEORY_ROLE_DECLS)
        entry->decl_rev++;
    clocks->latest[clocks->changes++ % SPACE_HEAD_CHANGES] =
        (SpaceHeadChange){entry->head, roles};
    if (entry->sealed_mask & roles) {
        entry->sealed_mask = (uint8_t)(entry->sealed_mask & ~roles);
        clocks->seal_rev++;
    }
}

static void head_clocks_clear_seals_all(struct SpaceHeadClocks *clocks,
                                        uint8_t roles) {
    if (!clocks || !clocks->slots || roles == 0u)
        return;
    bool cleared = false;
    for (uint32_t i = 0u; i < clocks->cap; i++) {
        if (clocks->slots[i].head != SYMBOL_ID_NONE &&
            (clocks->slots[i].sealed_mask & roles) != 0u) {
            clocks->slots[i].sealed_mask =
                (uint8_t)(clocks->slots[i].sealed_mask & ~roles);
            cleared = true;
        }
    }
    if (cleared)
        clocks->seal_rev++;
}

static void head_clocks_apply_classified(struct SpaceHeadClocks *clocks,
                                         SpaceTheoryAtomKind kind,
                                         SymbolId target_head, bool is_open) {
    switch (kind) {
    case SPACE_THEORY_ATOM_DATA:
        if (is_open) {
            clocks->open_data_rev++;
            clocks->open_rule_rev++;
            clocks->open_decl_rev++;
            head_clocks_clear_seals_all(
                clocks,
                SPACE_THEORY_ROLE_DATA | SPACE_THEORY_ROLE_RULES |
                    SPACE_THEORY_ROLE_DECLS);
        } else if (target_head != SYMBOL_ID_NONE) {
            SpaceHeadClockEntry *entry = head_clocks_find(clocks, target_head);
            if (entry)
                head_clocks_advance(clocks, entry, SPACE_THEORY_ROLE_DATA);
        }
        return;
    case SPACE_THEORY_ATOM_DEFINITION:
    case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION:
        if (is_open || target_head == SYMBOL_ID_NONE) {
            clocks->open_rule_rev++;
            head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_RULES);
        } else {
            SpaceHeadClockEntry *entry = head_clocks_find(clocks, target_head);
            if (entry)
                head_clocks_advance(clocks, entry, SPACE_THEORY_ROLE_RULES);
        }
        return;
    case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT:
        if (is_open || target_head == SYMBOL_ID_NONE) {
            clocks->open_decl_rev++;
            head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_DECLS);
        } else {
            SpaceHeadClockEntry *entry = head_clocks_find(clocks, target_head);
            if (entry)
                head_clocks_advance(clocks, entry, SPACE_THEORY_ROLE_DECLS);
        }
        return;
    case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
        clocks->open_decl_rev++;
        head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_DECLS);
        return;
    case SPACE_THEORY_ATOM_EQUATION:
        /* Equations affect modulo lookups space-wide; equational_revision
         * advances on the Space, and any SPACE_THEORY_ROLE_ALIAS seal clears. */
        head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_ALIAS);
        return;
    }
}

static SymbolId space_theory_data_atom_head(const Atom *atom) {
    if (!atom)
        return SYMBOL_ID_NONE;
    if (atom->kind == ATOM_SYMBOL)
        return atom_symbol_current_id(atom);
    if (atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
        atom->expr.elems[0] && atom->expr.elems[0]->kind == ATOM_SYMBOL)
        return atom_symbol_current_id(atom->expr.elems[0]);
    return SYMBOL_ID_NONE;
}

static bool atom_is_outer_open(const Atom *atom) {
    if (!atom)
        return true;
    if (atom->kind == ATOM_VAR)
        return true;
    return atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
           atom->expr.elems[0] && atom->expr.elems[0]->kind == ATOM_VAR;
}

static void head_clocks_note_atom_id(struct SpaceHeadClocks *clocks,
                                     const Space *source, AtomId id,
                                     const Atom *atom) {
    const TermUniverse *u = source ? source->native.universe : NULL;
    if (u && id != CETTA_ATOM_ID_NONE) {
        const CettaTermHdr *hdr = tu_hdr(u, id);
        if (hdr) {
            SymbolId target_head = SYMBOL_ID_NONE;
            bool is_open = false;
            SpaceTheoryAtomKind kind = space_theory_classify_header(
                u, id, hdr, &target_head, &is_open);
            head_clocks_apply_classified(clocks, kind, target_head, is_open);
            return;
        }
        if (!atom)
            atom = term_universe_peek_atom(u, id);
    }
    if (atom) {
        SymbolId target_head = SYMBOL_ID_NONE;
        SpaceTheoryAtomKind kind =
            space_theory_classify_atom(atom, &target_head, NULL);
        bool is_open = false;
        if (kind == SPACE_THEORY_ATOM_DATA) {
            is_open = atom_is_outer_open(atom);
            if (!is_open)
                target_head = space_theory_data_atom_head(atom);
        } else if (kind == SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT) {
            is_open = true;
        } else if (kind != SPACE_THEORY_ATOM_EQUATION) {
            is_open = target_head == SYMBOL_ID_NONE;
        }
        head_clocks_apply_classified(clocks, kind, target_head, is_open);
        return;
    }
    clocks->opaque_rev++;
    head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_ALL);
}

void space_theory_note_mutation_slow(
        Space *s, const SpaceHeadMutationNote *note, uint8_t fallback_roles) {
    if (!s || !s->head_clocks)
        return;
    struct SpaceHeadClocks *clocks = s->head_clocks;
    if (note && note->already_noted)
        return;
    if (!note || note->is_opaque ||
        (fallback_roles & SPACE_THEORY_ROLE_OPAQUE) != 0u) {
        clocks->opaque_rev++;
        head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_ALL);
        return;
    }
    if (note->has_head) {
        uint8_t roles = note->roles & SPACE_THEORY_ROLE_ALL;
        if (note->head == SYMBOL_ID_NONE) {
            if (roles & SPACE_THEORY_ROLE_DATA)
                clocks->open_data_rev++;
            if (roles & SPACE_THEORY_ROLE_RULES)
                clocks->open_rule_rev++;
            if (roles & SPACE_THEORY_ROLE_DECLS)
                clocks->open_decl_rev++;
            head_clocks_clear_seals_all(clocks, roles);
        } else {
            SpaceHeadClockEntry *entry = head_clocks_find(clocks, note->head);
            if (entry)
                head_clocks_advance(clocks, entry, roles);
            if (roles & SPACE_THEORY_ROLE_ALIAS)
                head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_ALIAS);
        }
        return;
    }
    if (note->has_atom) {
        const Space *source = note->source_space ? note->source_space : s;
        head_clocks_note_atom_id(clocks, source, note->atom_id, note->atom);
        if (note->secondary_atom_id != CETTA_ATOM_ID_NONE) {
            head_clocks_note_atom_id(clocks, source, note->secondary_atom_id,
                                     NULL);
        }
        return;
    }
    clocks->opaque_rev++;
    head_clocks_clear_seals_all(clocks, SPACE_THEORY_ROLE_ALL);
}

bool space_theory_watch_head(Space *s, SymbolId head) {
    if (!s || head == SYMBOL_ID_NONE)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(hc_obs, s);
    SPACE_MAINTAIN(hc_maint, s);
    struct SpaceHeadClocks *clocks = head_clocks_ensure_locked(s);
    if (!clocks)
        return false;
    return head_clocks_ensure_entry_locked(clocks, head) != NULL;
}

bool space_theory_seal_head(Space *s, SymbolId head, uint8_t seal_mask) {
    if (!s || head == SYMBOL_ID_NONE)
        return false;
    seal_mask &= SPACE_THEORY_ROLE_ALL;
    CETTA_SCOPED_SPACE_DEFINITIONS(hc_obs, s);
    SPACE_MAINTAIN(hc_maint, s);
    struct SpaceHeadClocks *clocks = head_clocks_ensure_locked(s);
    if (!clocks)
        return false;
    SpaceHeadClockEntry *entry = head_clocks_ensure_entry_locked(clocks, head);
    if (!entry)
        return false;
    uint8_t next = (uint8_t)(entry->sealed_mask | seal_mask);
    if (next != entry->sealed_mask) {
        entry->sealed_mask = next;
        clocks->seal_rev++;
    }
    return true;
}

uint8_t space_theory_head_sealed_mask(const Space *s, SymbolId head) {
    if (!s || head == SYMBOL_ID_NONE)
        return 0u;
    CETTA_SCOPED_SPACE_DEFINITIONS(hc_obs, s);
    SPACE_MAINTAIN(hc_maint, s);
    SpaceHeadClockEntry *entry = head_clocks_find(s->head_clocks, head);
    return entry ? entry->sealed_mask : 0u;
}

/* A clock of HEAD stands for its facts, its definitions, or both: a look asks
 * for those before it reads the clock. */
static void head_clock_ask(const Space *s, SymbolId head, uint8_t roles) {
    if (__builtin_expect(cetta_look == NULL, 1))
        return;
    if (roles & SPACE_THEORY_ROLE_DATA)
        space_look_ask_head(s, head);
    if (roles & (uint8_t)~SPACE_THEORY_ROLE_DATA)
        space_look_ask_definitions(s);
}

void space_region_guard_ask(const SpaceRegionGuard *guard,
                            const Space *live_theory, const Space *live_data,
                            const Space *live_discovery) {
    space_look_ask_definitions(live_theory);
    if (guard->has_discovery)
        space_look_ask_matches(live_discovery, NULL);
    if (guard->has_data_head)
        head_clock_ask(live_data, guard->data_head.head,
                       guard->data_head.roles);
    else if (guard->data.space)
        space_look_ask_matches(live_data, NULL);
}

bool space_theory_head_clock_capture(
        Space *s, SymbolId head, uint8_t roles, SpaceHeadClockStamp *out) {
    if (out)
        *out = (SpaceHeadClockStamp){0};
    if (!s || head == SYMBOL_ID_NONE || !out)
        return false;
    CETTA_SCOPED_SPACE_ASKED(hc_obs, s);
    head_clock_ask(s, head, roles);
    SPACE_MAINTAIN(hc_maint, s);
    uint64_t instance_id = space_instance_id(s);
    if (instance_id == 0u)
        return false;
    struct SpaceHeadClocks *clocks = head_clocks_ensure_locked(s);
    if (!clocks)
        return false;
    SpaceHeadClockEntry *entry = head_clocks_ensure_entry_locked(clocks, head);
    if (!entry)
        return false;
    uint64_t base_dep_epoch =
        s->overlay_base ? space_overlay_dependency_epoch(s) : 0u;
    if (base_dep_epoch == UINT64_MAX)
        return false;
    *out = (SpaceHeadClockStamp){
        .space = s,
        .overlay_base = s->overlay_base,
        .instance_id = instance_id,
        .table_id = clocks->table_id,
        .head = head,
        .roles = (uint8_t)(roles & SPACE_THEORY_ROLE_ALL),
        .rule_rev = entry->rule_rev,
        .decl_rev = entry->decl_rev,
        .data_rev = entry->data_rev,
        .open_rule_rev = clocks->open_rule_rev,
        .open_decl_rev = clocks->open_decl_rev,
        .open_data_rev = clocks->open_data_rev,
        .opaque_rev = clocks->opaque_rev,
        .equational_revision = space_equational_revision(s),
        .base_dependency_epoch = base_dep_epoch,
        .base_prefix_epoch =
            s->overlay_base ? space_prefix_epoch(s->overlay_base) : 0u,
    };
    return true;
}

bool space_theory_head_clock_current(
        const Space *s, const SpaceHeadClockStamp *stamp) {
    if (!s || !stamp || stamp->space != s || stamp->instance_id == 0u ||
        stamp->table_id == 0u || stamp->head == SYMBOL_ID_NONE)
        return false;
    CETTA_SCOPED_SPACE_ASKED(hc_obs, s);
    head_clock_ask(s, stamp->head, stamp->roles);
    SPACE_MAINTAIN(hc_maint, s);
    if (space_instance_id(s) != stamp->instance_id ||
        s->overlay_base != stamp->overlay_base)
        return false;
    if (s->overlay_base) {
        if (space_overlay_dependency_epoch(s) != stamp->base_dependency_epoch ||
            space_prefix_epoch(s->overlay_base) != stamp->base_prefix_epoch)
            return false;
    }
    struct SpaceHeadClocks *clocks = s->head_clocks;
    if (!clocks || clocks->table_id != stamp->table_id ||
        clocks->opaque_rev != stamp->opaque_rev)
        return false;
    if ((stamp->roles & SPACE_THEORY_ROLE_ALIAS) != 0u &&
        space_equational_revision(s) != stamp->equational_revision)
        return false;
    SpaceHeadClockEntry *entry = head_clocks_find(clocks, stamp->head);
    if (!entry)
        return false;
    if ((stamp->roles & SPACE_THEORY_ROLE_RULES) != 0u &&
        (entry->rule_rev != stamp->rule_rev ||
         clocks->open_rule_rev != stamp->open_rule_rev))
        return false;
    if ((stamp->roles & SPACE_THEORY_ROLE_DECLS) != 0u &&
        (entry->decl_rev != stamp->decl_rev ||
         clocks->open_decl_rev != stamp->open_decl_rev))
        return false;
    if ((stamp->roles & SPACE_THEORY_ROLE_DATA) != 0u &&
        (entry->data_rev != stamp->data_rev ||
         clocks->open_data_rev != stamp->open_data_rev))
        return false;
    return true;
}

/* What all names share: atoms under no fixed name, and modulo lookups. */
static uint64_t head_clocks_shared_rev(const struct SpaceHeadClocks *clocks,
                                       const Space *s, uint8_t roles) {
    uint64_t rev = clocks->opaque_rev;
    if ((roles & SPACE_THEORY_ROLE_RULES) != 0u)
        rev += clocks->open_rule_rev;
    if ((roles & SPACE_THEORY_ROLE_DECLS) != 0u)
        rev += clocks->open_decl_rev;
    if ((roles & SPACE_THEORY_ROLE_DATA) != 0u)
        rev += clocks->open_data_rev;
    if ((roles & SPACE_THEORY_ROLE_ALIAS) != 0u)
        rev += space_equational_revision(s);
    return rev;
}

static uint64_t head_clock_entry_rev(const SpaceHeadClockEntry *entry, uint8_t roles) {
    return ((roles & SPACE_THEORY_ROLE_RULES) != 0u ? entry->rule_rev : 0u) +
           ((roles & SPACE_THEORY_ROLE_DECLS) != 0u ? entry->decl_rev : 0u) +
           ((roles & SPACE_THEORY_ROLE_DATA) != 0u ? entry->data_rev : 0u);
}

static bool head_among(const SymbolId *heads, uint32_t count, SymbolId head) {
    uint32_t low = 0u, high = count;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (heads[middle] < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low < count && heads[low] == head;
}

bool space_theory_head_set_clock_capture(
        Space *s, const SymbolId *heads, uint32_t head_count, uint8_t roles,
        SpaceHeadSetStamp *out) {
    if (out)
        *out = (SpaceHeadSetStamp){0};
    roles &= SPACE_THEORY_ROLE_ALL;
    if (!s || !heads || head_count == 0u || roles == 0u || !out ||
        s->overlay_base != NULL)
        return false;
    CETTA_SCOPED_SPACE_ASKED(hc_obs, s);
    for (uint32_t i = 0u; cetta_look && i < head_count; i++)
        head_clock_ask(s, heads[i], roles);
    SPACE_MAINTAIN(hc_maint, s);
    if (space_instance_id(s) == 0u || s->overlay_base != NULL)
        return false;
    struct SpaceHeadClocks *clocks = head_clocks_ensure_locked(s);
    if (!clocks)
        return false;
    uint64_t shared = head_clocks_shared_rev(clocks, s, roles), combined = shared;
    bool ordered = true;
    for (uint32_t i = 0u; i < head_count; i++) {
        if (heads[i] == SYMBOL_ID_NONE)
            return false;
        SpaceHeadClockEntry *entry =
            head_clocks_ensure_entry_locked(clocks, heads[i]);
        if (!entry)
            return false;
        combined += head_clock_entry_rev(entry, roles);
        ordered = ordered && (i == 0u || heads[i - 1u] < heads[i]);
    }
    *out = (SpaceHeadSetStamp){
        .table_id = clocks->table_id,
        .combined_rev = combined,
        .shared_rev = shared,
        .seen = clocks->changes,
        .head_count = head_count,
        .roles = roles,
        .active = 1u,
        .ordered = ordered,
    };
    return true;
}

bool space_theory_head_set_clock_current(
        const Space *s, const SymbolId *heads, uint32_t head_count,
        SpaceHeadSetStamp *stamp) {
    if (!s || !heads || !stamp || !stamp->active || stamp->table_id == 0u ||
        head_count == 0u || stamp->head_count != head_count ||
        s->overlay_base != NULL)
        return false;
    CETTA_SCOPED_SPACE_ASKED(hc_obs, s);
    for (uint32_t i = 0u; cetta_look && i < head_count; i++)
        head_clock_ask(s, heads[i], stamp->roles);
    SPACE_MAINTAIN(hc_maint, s);
    if (s->overlay_base != NULL)
        return false;
    struct SpaceHeadClocks *clocks = s->head_clocks;
    if (!clocks || clocks->table_id != stamp->table_id)
        return false;
    uint8_t roles = stamp->roles;
    uint64_t combined = head_clocks_shared_rev(clocks, s, roles);
    /* No counter ever goes back, so equal sums mean equal parts. */
    if (combined != stamp->shared_rev)
        return false;
    if (stamp->ordered && clocks->changes - stamp->seen <= SPACE_HEAD_CHANGES) {
        for (uint64_t at = stamp->seen; at < clocks->changes; at++) {
            const SpaceHeadChange *change = &clocks->latest[at % SPACE_HEAD_CHANGES];
            if ((change->roles & roles) != 0u &&
                head_among(heads, head_count, change->head))
                return false;
        }
    } else {
        for (uint32_t i = 0u; i < head_count; i++) {
            const SpaceHeadClockEntry *entry = head_clocks_find(clocks, heads[i]);
            if (!entry)
                return false;
            combined += head_clock_entry_rev(entry, roles);
        }
        if (combined != stamp->combined_rev)
            return false;
    }
    stamp->seen = clocks->changes;
    return true;
}

void space_theory_reads_note(SpaceTheoryReads *reads, SymbolId head) {
    if (!reads || reads->broad) return;
    for (uint32_t i = 0; i < reads->count; ++i)
        if (reads->heads[i] == head) return;
    if (head == SYMBOL_ID_NONE || reads->count == sizeof(reads->heads)/sizeof(*reads->heads))
        reads->broad = true;
    else
        reads->heads[reads->count++] = head;
}

void space_rule_history_add(Arena *owner, SpaceRuleHistory *history,
        const void *table, Atom *written, Atom *effective) {
    SpaceTheoryReads *fixed = &history->fixed;
    if (fixed->broad) return;
    SymbolId head = atom_head_symbol_id(written);
    if (!table || head == SYMBOL_ID_NONE || head != atom_head_symbol_id(effective)) {
        fixed->broad = true;
        return;
    }
    /* Seal the older group before losing any application. A new
     * name may still start a precise group after many unrelated calls. */
    if (history->count == sizeof fixed->heads / sizeof *fixed->heads) {
        space_rule_history_forget_inputs(history);
        if (fixed->broad) return;
    }
    for (uint32_t i = 0; i < fixed->count; ++i)
        if (fixed->heads[i] == head) return;
    for (const SpaceRuleUse *it = history->uses; it; it = it->previous)
        if (it->table == table && it->written == written && it->effective == effective) return;
    /* A lost detail makes its name compulsory. In particular the
     * first saved calls must never represent a longer unseen suffix. */
    SpaceRuleUse *item = arena_alloc(owner, sizeof *item);
    if (!item) {
        space_theory_reads_note(fixed, head);
        return;
    }
    *item = (SpaceRuleUse){table, written, effective, history->uses};
    history->uses = item;
    history->reviewed_at = NULL;
    ++history->count;
}

void space_rule_history_merge(Arena *owner, SpaceRuleHistory *history,
        const SpaceRuleHistory *other) {
    if (other->fixed.broad) history->fixed.broad = true;
    if (history->fixed.broad) return;
    for (uint32_t i = 0; i < other->fixed.count; ++i)
        space_theory_reads_note(&history->fixed, other->fixed.heads[i]);
    for (const SpaceRuleUse *it = other->uses; it && it != history->uses; it = it->previous)
        space_rule_history_add(owner, history, it->table, it->written, it->effective);
}

void space_rule_history_names(const SpaceRuleHistory *history, SpaceTheoryReads *reads) {
    *reads = history->fixed;
    for (const SpaceRuleUse *it = history->uses; it; it = it->previous)
        space_theory_reads_note(reads, atom_head_symbol_id(it->written));
}

void space_rule_history_forget_inputs(SpaceRuleHistory *history) {
    space_rule_history_names(history, &history->fixed);
    history->uses = NULL;
    history->reviewed_at = NULL;
    history->count = 0;
}

void space_rule_history_advance(SpaceRuleHistory *history, const void *from, const void *to) {
    /* A caller can write between its dispatch and its first wait.
     * Checking a different head then cannot certify the earlier call. */
    if (!from || !history->uses) return;
    if (history->reviewed_at != from) {
        for (const SpaceRuleUse *it = history->uses; it; it = it->previous)
            if (it->table != from) return;
    }
    history->reviewed_at = to;
}

void space_rule_restrict_insertion(SpaceRuleComparison *pair,
        SpaceRuleInsertion insertion, const void *reviewed) {
    SpaceRulePosting *after = &pair->after;
    size_t start = after->i, end = after->end;
    size_t next = start, limit = end;
    if (!insertion(pair->before.table, after->table, &start, &end) ||
        start < after->i || start > end || end > after->end) return;
    /* Any new match changes the selection. Compare the insertion to
     * an empty stream. Only a suffix of that very interval is new
     * when the intermediate table certifies the same right edge. */
    pair->before.i = pair->before.end;
    after->i = start;
    after->end = end;
    if (reviewed && reviewed != pair->before.table &&
        insertion(reviewed, after->table, &next, &limit) &&
        start <= next && next <= limit && limit == end)
        pair->confirmed_end = next;
}

SpaceRuleAgreement space_rule_compare(SpaceRuleComparison *pair,
        SpaceRuleNext next, void *context, CettaEvalEpisode *episode) {
    /* A caller can edit again after any pause. Advancing for free
     * could move a denial or a write across that edit. Charge the
     * confirmed prefix and stop at the first unpaid occurrence. */
    if (pair->after.i < pair->confirmed_end) {
        size_t paid = pair->confirmed_end - pair->after.i;
        if (episode && episode->budget_limited && episode->budget_remaining < paid)
            paid = (size_t)episode->budget_remaining;
        if (!cetta_eval_episode_step(episode, paid)) return SPACE_RULE_UNDECIDED;
        pair->after.i += paid;
        if (pair->after.i < pair->confirmed_end) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_FUEL);
            return SPACE_RULE_UNDECIDED;
        }
    }
    /* A pause on the right must retain the left occurrence, even if
     * the two streams have different numbers of intervening misses. */
    for (;;) {
        if (!pair->ready) {
            if (!next(context, &pair->before, &pair->pending)) return SPACE_RULE_UNDECIDED;
            pair->ready = true;
        }
        const void *right;
        if (!next(context, &pair->after, &right)) return SPACE_RULE_UNDECIDED;
        if (pair->pending != right &&
            (!pair->pending || !right || !pair->same_occurrence ||
             !pair->same_occurrence(pair->pending, right))) return SPACE_RULE_DIFFERENT;
        if (!right) return SPACE_RULE_SAME;
        pair->matched = true;
        pair->ready = false;
    }
}

SpaceRuleGuard *space_rule_guard_capture(Arena *owner, Space *s,
        SpaceTheoryToken token, const SpaceTheoryReads *reads) {
    if (!owner || !s || !reads || token.space != s) return NULL;
    SpaceHeadSetStamp stamp = {0};
    uint64_t modules = 0;
    if (!reads->broad && reads->count) {
        CETTA_SCOPED_SPACE_OBSERVE(observe, s);
        /* Never attach current clocks to a decision from an older
         * presentation. Without a stamp only the original revision works. */
        if (space_theory_token_matches_live_space(token, s)) {
            modules = space_module_dependency_epoch(s);
            space_theory_head_set_clock_capture(s, reads->heads, reads->count,
                SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS, &stamp);
        }
    }
    size_t bytes = stamp.active ? stamp.head_count * sizeof(SymbolId) : 0;
    SpaceRuleGuard *guard = arena_alloc(owner, sizeof *guard + bytes);
    if (!guard) return NULL;
    *guard = (SpaceRuleGuard){.token = token, .modules = modules, .stamp = stamp,
                             .equations = reads->count || reads->broad};
    if (bytes) memcpy(guard->heads, reads->heads, bytes);
    return guard;
}

bool space_rule_guard_current(const SpaceRuleGuard *guard, const Space *s) {
    if (!guard || !s || !space_theory_token_cacheable(guard->token)) return false;
    SpaceTheoryToken now = space_theory_token(s);
    if (guard->token.space != s || guard->token.instance_id != now.instance_id ||
        guard->token.base_dependency_epoch != now.base_dependency_epoch) return false;
    if (!guard->equations || guard->token.equation_revision == now.equation_revision) return true;
    if (!guard->stamp.active) return false;
    CETTA_SCOPED_SPACE_OBSERVE(observe, s);
    SpaceHeadSetStamp stamp = guard->stamp;
    return guard->modules == space_module_dependency_epoch(s) &&
        space_theory_head_set_clock_current(s, guard->heads, stamp.head_count, &stamp);
}

/* The composed readers visit own occurrences, then each directly linked module's
 * own suffix. The importer already receives head-clock changes from those
 * modules. Record the ordered visibility boundaries, not pointers into
 * their storage. Other compositions retain the whole-program check. */
static bool theory_reads_plain_member(const Space *s) {
    return s && !s->overlay_base && !s->module_own_view && !s->renamed_view &&
           s->match_backend.kind == SPACE_ENGINE_NATIVE;
}

void space_theory_reads_capture(SpaceTheoryReads *reads, SpaceView view) {
    Space *s = view.space;
    reads->source = view;
    reads->stamp = (SpaceHeadSetStamp){0};
    reads->flat = theory_reads_plain_member(s) &&
        s->dep_count <= sizeof(reads->modules)/sizeof(*reads->modules);
    if (!reads->flat) return;
    reads->imported = s->imported_len;
    reads->module_count = s->dep_count;
    for (uint32_t i = 0; i < s->dep_count; ++i) {
        const Space *module = s->deps[i];
        if (!theory_reads_plain_member(module) || module->dep_count) {
            reads->flat = false;
            return;
        }
        reads->modules[i].instance = space_instance_id(module);
        reads->modules[i].imported = module->imported_len;
    }
    if (!reads->broad)
        space_theory_head_set_clock_capture(s, reads->heads, reads->count,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS | SPACE_THEORY_ROLE_ALIAS,
            &reads->stamp);
}

bool space_theory_reads_current(const SpaceTheoryReads *reads, Space *s) {
    if (!s || reads->source.space != s ||
        !space_theory_token_cacheable(reads->source.token) ||
        reads->source.token.instance_id != s->instance_id) return false;
    if (!reads->flat)
        return reads->source.program_clock == space_global_program_epoch() &&
               space_theory_token_matches_live_space(reads->source.token, s);
    if (!theory_reads_plain_member(s) || s->imported_len != reads->imported ||
        s->dep_count != reads->module_count) return false;
    for (uint32_t i = 0; i < s->dep_count; ++i) {
        const Space *module = s->deps[i];
        if (!theory_reads_plain_member(module) || module->dep_count ||
            space_instance_id(module) != reads->modules[i].instance ||
            module->imported_len != reads->modules[i].imported) return false;
    }
    if (s->dep_count && !reads->stamp.active)
        return reads->source.program_clock == space_global_program_epoch() &&
               space_theory_token_matches_live_space(reads->source.token, s);
    if (space_theory_token_matches_live_space(reads->source.token, s)) return true;
    SpaceHeadSetStamp stamp = reads->stamp;
    return space_theory_head_set_clock_current(s, reads->heads, reads->count, &stamp);
}

static bool space_own_atoms_touch_head(const Space *s, SymbolId head,
                                       uint8_t roles) {
    if (!s || head == SYMBOL_ID_NONE || roles == 0u)
        return false;
    CettaIndex begin = space_imported_length(s);
    CettaCount len = space_length64(s);
    for (CettaIndex i = begin; i < len; i++) {
        Atom *atom = space_get_at64(s, i);
        if (!atom)
            return true;
        if (atom_is_outer_open(atom)) {
            if ((roles & (SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                          SPACE_THEORY_ROLE_DATA)) != 0u)
                return true;
            continue;
        }
        SymbolId atom_head = SYMBOL_ID_NONE;
        SpaceTheoryAtomKind kind =
            space_theory_classify_atom(atom, &atom_head, NULL);
        switch (kind) {
        case SPACE_THEORY_ATOM_DATA:
            if ((roles & SPACE_THEORY_ROLE_DATA) != 0u &&
                space_theory_data_atom_head(atom) == head)
                return true;
            break;
        case SPACE_THEORY_ATOM_DEFINITION:
        case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION:
            if ((roles & SPACE_THEORY_ROLE_RULES) != 0u &&
                (atom_head == head || atom_head == SYMBOL_ID_NONE))
                return true;
            break;
        case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT:
            if ((roles & SPACE_THEORY_ROLE_DECLS) != 0u &&
                (atom_head == head || atom_head == SYMBOL_ID_NONE))
                return true;
            break;
        case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
            if ((roles & SPACE_THEORY_ROLE_DECLS) != 0u)
                return true;
            break;
        case SPACE_THEORY_ATOM_EQUATION:
            if ((roles & SPACE_THEORY_ROLE_ALIAS) != 0u)
                return true;
            break;
        }
    }
    return false;
}

bool space_theory_import_protects_head(
        const Space *importer, const Space *module, SymbolId head,
        uint8_t roles) {
    roles &= SPACE_THEORY_ROLE_ALL;
    if (!importer || !module || head == SYMBOL_ID_NONE || roles == 0u)
        return false;
    if (importer == module)
        return (space_theory_head_sealed_mask(module, head) & roles) == roles;
    CETTA_SCOPED_SPACES2_OBSERVE(protect_guard, importer, module);
    if (importer->overlay_base != NULL)
        return false;
    bool imports_module = false;
    uint32_t dep_count = space_dependency_count(importer);
    for (uint32_t d = 0u; d < dep_count; d++) {
        if (space_dependency_at(importer, d) == module) {
            imports_module = true;
            break;
        }
    }
    if (!imports_module)
        return false;
    uint8_t sealed = 0u;
    {
        SPACE_MAINTAIN(mod_maint, module);
        SpaceHeadClockEntry *entry = head_clocks_find(module->head_clocks, head);
        sealed = entry ? entry->sealed_mask : 0u;
    }
    if ((sealed & roles) != roles)
        return false;
    if (space_own_atoms_touch_head(importer, head, roles))
        return false;
    for (uint32_t d = 0u; d < dep_count; d++) {
        const Space *dep = space_dependency_at(importer, d);
        if (dep && dep != module && space_own_atoms_touch_head(dep, head, roles))
            return false;
    }
    return true;
}

static bool space_head_set_contains(const SymbolId *heads, uint32_t head_count,
                                    SymbolId target) {
    if (!heads || head_count == 0u || target == SYMBOL_ID_NONE)
        return false;
    uint32_t lo = 0u, hi = head_count;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (heads[mid] < target)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return lo < head_count && heads[lo] == target;
}

static bool space_own_atoms_touch_head_set(const Space *s,
                                           const SymbolId *sorted_heads,
                                           uint32_t head_count,
                                           uint8_t roles) {
    if (!s || !sorted_heads || head_count == 0u || roles == 0u)
        return false;
    CettaIndex begin = space_imported_length(s);
    CettaCount len = space_length64(s);
    for (CettaIndex i = begin; i < len; i++) {
        Atom *atom = space_get_at64(s, i);
        if (!atom)
            return true;
        if (atom_is_outer_open(atom)) {
            if ((roles & (SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                          SPACE_THEORY_ROLE_DATA)) != 0u)
                return true;
            continue;
        }
        SymbolId atom_head = SYMBOL_ID_NONE;
        SpaceTheoryAtomKind kind =
            space_theory_classify_atom(atom, &atom_head, NULL);
        switch (kind) {
        case SPACE_THEORY_ATOM_DATA:
            if ((roles & SPACE_THEORY_ROLE_DATA) != 0u &&
                space_head_set_contains(sorted_heads, head_count,
                                        space_theory_data_atom_head(atom)))
                return true;
            break;
        case SPACE_THEORY_ATOM_DEFINITION:
        case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION:
            if ((roles & SPACE_THEORY_ROLE_RULES) != 0u &&
                (atom_head == SYMBOL_ID_NONE ||
                 space_head_set_contains(sorted_heads, head_count, atom_head)))
                return true;
            break;
        case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT:
            if ((roles & SPACE_THEORY_ROLE_DECLS) != 0u &&
                (atom_head == SYMBOL_ID_NONE ||
                 space_head_set_contains(sorted_heads, head_count, atom_head)))
                return true;
            break;
        case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
            if ((roles & SPACE_THEORY_ROLE_DECLS) != 0u)
                return true;
            break;
        case SPACE_THEORY_ATOM_EQUATION:
            if ((roles & SPACE_THEORY_ROLE_ALIAS) != 0u)
                return true;
            break;
        }
    }
    return false;
}

bool space_theory_import_protects_head_set(
        const Space *importer, const Space *module,
        const SymbolId *heads, uint32_t head_count, uint8_t roles) {
    roles &= SPACE_THEORY_ROLE_ALL;
    if (!importer || !module || !heads || head_count == 0u || roles == 0u)
        return false;
    if (importer == module)
        return true;
    CETTA_SCOPED_SPACES2_OBSERVE(protect_guard, importer, module);
    if (importer->overlay_base != NULL)
        return false;
    bool imports_module = false;
    uint32_t dep_count = space_dependency_count(importer);
    for (uint32_t d = 0u; d < dep_count; d++) {
        if (space_dependency_at(importer, d) == module) {
            imports_module = true;
            break;
        }
    }
    if (!imports_module)
        return false;
    if (space_own_atoms_touch_head_set(importer, heads, head_count, roles))
        return false;
    for (uint32_t d = 0u; d < dep_count; d++) {
        const Space *dep = space_dependency_at(importer, d);
        if (dep && dep != module &&
            space_own_atoms_touch_head_set(dep, heads, head_count, roles))
            return false;
    }
    return true;
}

/* ── Per-Head Validity Guard Constructor ────────────────────────────────── */

SpaceRegionGuard space_region_guard_for_head(
        SpaceObserverKind proved_observer,
        Space *theory_space, uint8_t theory_roles,
        Space *data_space, uint8_t data_roles,
        SymbolId head, bool positive_witness_present) {
    SpaceRegionGuard guard = {
        .proved_observer = proved_observer,
        .footprint = SPACE_FOOTPRINT_HEAD_SCOPED,
        .positive_witness_present = positive_witness_present,
        .data_dependency_free =
            data_space != NULL && space_dependency_count(data_space) == 0u,
        .has_discovery = false,
        .has_theory_head = false,
        .has_data_head = false,
        .theory = space_theory_token(theory_space),
        .data = data_space ? space_read_token(data_space) : (SpaceReadToken){0},
        .data_equational_revision = space_equational_revision(data_space),
    };
    if (theory_space && theory_roles != 0u && head != SYMBOL_ID_NONE) {
        guard.has_theory_head = space_theory_head_clock_capture(
            theory_space, head,
            (uint8_t)((theory_roles | SPACE_THEORY_ROLE_ALIAS) &
                      SPACE_THEORY_ROLE_ALL),
            &guard.theory_head);
        if (!guard.has_theory_head) {
            guard.theory.instance_id = 0u;
            return guard;
        }
    }
    if (data_space && data_roles != 0u && head != SYMBOL_ID_NONE) {
        guard.has_data_head = space_theory_head_clock_capture(
            data_space, head,
            (uint8_t)((data_roles | SPACE_THEORY_ROLE_ALIAS) &
                      SPACE_THEORY_ROLE_ALL),
            &guard.data_head);
        if (!guard.has_data_head) {
            guard.has_theory_head = false;
            guard.theory.instance_id = 0u;
            return guard;
        }
    }
    return guard;
}

/* ── Capability-Based Head Write Sealing (`lib/seal`) ───────────────────── */

extern void cetta_seal_retain(struct CettaSealObject *object) __attribute__((weak));
extern void cetta_seal_release(struct CettaSealObject *object) __attribute__((weak));
extern bool cetta_seal_same_brand(const struct CettaSealObject *left,
                                  const struct CettaSealObject *right) __attribute__((weak));
extern uint32_t cetta_seal_facet_rights(const struct CettaSealObject *facet) __attribute__((weak));

#ifndef CETTA_SEAL_RIGHT_SEAL_BIT
#define CETTA_SEAL_RIGHT_SEAL_BIT 1u
#endif

typedef struct SpaceHeadAuthoritySealEntry {
    SymbolId head;
    struct CettaSealObject *brand_anchor;
} SpaceHeadAuthoritySealEntry;

struct SpaceHeadAuthoritySeals {
    SpaceHeadAuthoritySealEntry *items;
    uint32_t len;
    uint32_t cap;
};

_Atomic uint64_t cetta_space_global_head_authority_seals_active = 0u;

void space_head_authority_seals_free(struct SpaceHeadAuthoritySeals *seals) {
    if (!seals)
        return;
    for (uint32_t i = 0u; i < seals->len; i++) {
        if (seals->items[i].brand_anchor && cetta_seal_release)
            cetta_seal_release(seals->items[i].brand_anchor);
    }
    free(seals->items);
    free(seals);
}

static struct CettaSealObject *head_authority_find_local(
        const struct SpaceHeadAuthoritySeals *seals, SymbolId head) {
    if (!seals || head == SYMBOL_ID_NONE)
        return NULL;
    for (uint32_t i = 0u; i < seals->len; i++) {
        if (seals->items[i].head == head)
            return seals->items[i].brand_anchor;
    }
    return NULL;
}

static SpaceTheoryRenamedViewInstance g_renamed_view_instance = NULL;

void space_theory_set_renamed_view_instance(
        SpaceTheoryRenamedViewInstance hook) {
    g_renamed_view_instance = hook;
}

/* A renamed edge changes the queried symbol, so the visited key is the
 * pair (object, head). Use inline storage for the ordinary shallow case. */
typedef struct { const void *object; SymbolId head; } AuthorityNode;
typedef struct {
    AuthorityNode todo_inline[16], seen_inline[32];
    AuthorityNode *todo, *seen;
    size_t todo_len, todo_cap, seen_len, seen_cap;
} AuthorityWalk;

typedef bool (*AuthorityVisitor)(AuthorityWalk *, AuthorityNode, void *, bool *);

static bool authority_push(AuthorityWalk *w, const void *object, SymbolId head) {
    if (!object) return true;
    if (w->todo_len == w->todo_cap) {
        if (w->todo_cap > SIZE_MAX / 2 / sizeof(*w->todo)) return false;
        size_t cap = w->todo_cap * 2;
        AuthorityNode *next = cetta_fallible_malloc(cap * sizeof(*next));
        if (!next) return false;
        memcpy(next, w->todo, w->todo_len * sizeof(*next));
        if (w->todo != w->todo_inline) free(w->todo);
        w->todo = next;
        w->todo_cap = cap;
    }
    w->todo[w->todo_len++] = (AuthorityNode){object, head};
    return true;
}

static AuthorityNode *authority_slot(AuthorityNode *slots, size_t cap, AuthorityNode n) {
    size_t hash = ((uintptr_t)n.object >> 3) ^ ((size_t)n.head * UINT32_C(2654435761));
    for (size_t i = hash & (cap-1);; i = (i+1) & (cap-1))
        if (!slots[i].object || (slots[i].object == n.object && slots[i].head == n.head))
            return &slots[i];
}

static bool authority_walk(const void *root, SymbolId head, AuthorityVisitor visit, void *ctx) {
    AuthorityWalk w = {0};
    w.todo = w.todo_inline; w.todo_cap = sizeof(w.todo_inline) / sizeof(*w.todo);
    w.seen = w.seen_inline; w.seen_cap = sizeof(w.seen_inline) / sizeof(*w.seen);
    bool ok = authority_push(&w, root, head), done = false;
    while (ok && !done && w.todo_len) {
        AuthorityNode n = w.todo[--w.todo_len];
        AuthorityNode *slot = authority_slot(w.seen, w.seen_cap, n);
        if (slot->object) continue;
        if (w.seen_len == w.seen_cap / 2) {
            if (w.seen_cap > SIZE_MAX / 2 / sizeof(*w.seen)) { ok = false; break; }
            size_t cap = 2 * w.seen_cap;
            AuthorityNode *next = cetta_fallible_calloc(cap, sizeof(*next));
            if (!next) { ok = false; break; }
            for (size_t i = 0; i < w.seen_cap; ++i)
                if (w.seen[i].object) *authority_slot(next, cap, w.seen[i]) = w.seen[i];
            if (w.seen != w.seen_inline) free(w.seen);
            w.seen = next; w.seen_cap = cap;
            slot = authority_slot(w.seen, w.seen_cap, n);
        }
        *slot = n;
        ++w.seen_len;
        ok = visit(&w, n, ctx, &done);
    }
    if (w.todo != w.todo_inline) free(w.todo);
    if (w.seen != w.seen_inline) free(w.seen);
    return ok;
}

static bool head_authority_follow(AuthorityWalk *w, const Space *s, SymbolId head) {
    /* Push in reverse lookup order, visiting the overlay first. Its own
     * traversal already visits the effective module dependencies. */
    if (!s->overlay_base)
        for (uint32_t i = s->dep_count; i; --i)
            if (!authority_push(w, s->deps[i-1], head)) return false;
    if (s->renamed_view && g_renamed_view_instance) {
        SymbolId own = SYMBOL_ID_NONE;
        const Space *instance = g_renamed_view_instance(s, head, &own, NULL, NULL);
        if ((head == SYMBOL_ID_NONE || own != SYMBOL_ID_NONE) &&
            !authority_push(w, instance, own)) return false;
    }
    return authority_push(w, s->overlay_base, head);
}

static bool head_authority_find_at(AuthorityWalk *w, AuthorityNode n, void *ctx, bool *done) {
    const Space *s = n.object;
    struct CettaSealObject **out = ctx;
    *out = head_authority_find_local(s->head_clocks ? s->head_clocks->authority_seals : NULL, n.head);
    if (*out) { *done = true; return true; }
    return head_authority_follow(w, s, n.head);
}

static bool head_authority_find(const Space *s, SymbolId head, struct CettaSealObject **out) {
    *out = NULL;
    return head == SYMBOL_ID_NONE || authority_walk(s, head, head_authority_find_at, out);
}

static bool head_authority_add_local(Space *s, SymbolId head,
                                     struct CettaSealObject *brand_anchor,
                                     const char **reason_out) {
    if (!s || !brand_anchor) {
        if (reason_out) *reason_out = "invalid";
        return false;
    }
    struct SpaceHeadClocks *clocks = head_clocks_ensure_locked(s);
    if (!clocks) {
        if (reason_out) *reason_out = "no-memory";
        return false;
    }
    if (!clocks->authority_seals) {
        clocks->authority_seals = calloc(1u, sizeof(*clocks->authority_seals));
        if (!clocks->authority_seals) {
            if (reason_out) *reason_out = "no-memory";
            return false;
        }
    }
    struct SpaceHeadAuthoritySeals *seals = clocks->authority_seals;
    if (head == SYMBOL_ID_NONE) {
        /* An authority in a renamed instance can constrain a wildcard write
         * even when none of the view's given names exposes that head. */
        for (uint32_t i = 0; i < seals->len; ++i)
            if (seals->items[i].brand_anchor == brand_anchor || (cetta_seal_same_brand &&
                cetta_seal_same_brand(seals->items[i].brand_anchor, brand_anchor))) return true;
    }
    struct CettaSealObject *existing = head_authority_find_local(seals, head);
    if (existing) {
        if (existing == brand_anchor || (cetta_seal_same_brand && cetta_seal_same_brand(existing, brand_anchor)))
            return true;
        if (reason_out) *reason_out = "already-sealed";
        return false;
    }
    if (seals->len >= seals->cap) {
        uint32_t next_cap = seals->cap ? seals->cap * 2u : 4u;
        size_t bytes;
        SpaceHeadAuthoritySealEntry *grown = next_cap > seals->cap &&
            !__builtin_mul_overflow((size_t)next_cap, sizeof(*grown), &bytes)
            ? cetta_fallible_realloc(seals->items, bytes) : NULL;
        if (!grown) {
            if (reason_out) *reason_out = "no-memory";
            return false;
        }
        seals->items = grown;
        seals->cap = next_cap;
    }
    if (cetta_seal_retain)
        cetta_seal_retain(brand_anchor);
    seals->items[seals->len++] = (SpaceHeadAuthoritySealEntry){
        .head = head,
        .brand_anchor = brand_anchor,
    };
    atomic_store_explicit(&cetta_space_global_head_authority_seals_active, 1u,
                          memory_order_release);
    return true;
}

bool space_has_write_seals_beyond(const Space *space, const Space *other) {
    if (!space_has_local_write_seals(space))
        return false;
    const struct SpaceHeadAuthoritySeals *seals = space->head_clocks->authority_seals;
    for (uint32_t i = 0u; i < seals->len; i++) {
        struct CettaSealObject *held = NULL;
        if (seals->items[i].head != SYMBOL_ID_NONE &&
            (!head_authority_find(other, seals->items[i].head, &held) || !held))
            return true;
    }
    return false;
}

bool space_has_local_write_seals(const Space *space) {
    return space && space->head_clocks && space->head_clocks->authority_seals &&
           space->head_clocks->authority_seals->len != 0u;
}

/* The receiver is private. All allocations and brand conflicts are checked
 * before it is allowed to replace a published set of authorities. */
static bool space_head_authority_copy_local(Space *dst, const Space *src) {
    if (!space_has_local_write_seals(src)) return true;
    const struct SpaceHeadAuthoritySeals *seals = src->head_clocks->authority_seals;
    for (uint32_t i = 0; i < seals->len; ++i)
        if (!head_authority_add_local(dst, seals->items[i].head,
                                      seals->items[i].brand_anchor, NULL))
            return false;
    return true;
}

typedef struct { Space *dst; const Space *root; } AuthoritySnapshot;

static bool snapshot_visible(AuthoritySnapshot *p, SymbolId h) {
    struct CettaSealObject *anchor;
    return head_authority_find(p->root, h, &anchor) &&
           (!anchor || head_authority_add_local(p->dst, h, anchor, NULL));
}

static bool snapshot_at(AuthorityWalk *w, AuthorityNode n, void *ctx, bool *done) {
    (void)done;
    const Space *s = n.object;
    AuthoritySnapshot *p = ctx;
    /* The shallow copy already reads these modules directly. Keep their
     * authorities live when a module later changes or its link ends. */
    if (s != p->root)
        for (uint32_t i = 0; i < p->dst->dep_count; ++i)
            if (p->dst->deps[i] == s) return true;
    const struct SpaceHeadAuthoritySeals *seals = s->head_clocks ? s->head_clocks->authority_seals : NULL;
    for (uint32_t i = 0; seals && i < seals->len; ++i)
        if (!snapshot_visible(p, seals->items[i].head) ||
            !head_authority_add_local(p->dst, SYMBOL_ID_NONE, seals->items[i].brand_anchor, NULL)) return false;
    if (s->renamed_view && g_renamed_view_instance) {
        const SymbolId *names = NULL;
        uint32_t count = 0;
        SymbolId own = SYMBOL_ID_NONE;
        g_renamed_view_instance(s, SYMBOL_ID_NONE, &own, &names, &count);
        for (uint32_t i = 0; i < count; ++i)
            if (!snapshot_visible(p, names[i])) return false;
    }
    return head_authority_follow(w, s, SYMBOL_ID_NONE);
}

bool space_head_authority_copy_snapshot(Space *dst, const Space *src) {
    if (!src->overlay_base && !src->renamed_view) return space_head_authority_copy_local(dst, src);
    AuthoritySnapshot snap = {dst, src};
    return authority_walk(src, SYMBOL_ID_NONE, snapshot_at, &snap);
}

bool space_prepare_write_seals(const Space *dst, const Space *src,
                               struct SpaceHeadClocks **prepared) {
    *prepared = NULL;
    if (!space_theory_any_head_authority_seals_active() ||
        (!space_has_local_write_seals(dst) && !space_has_local_write_seals(src)))
        return true;
    Space staging = {0};
    if (!space_head_authority_copy_local(&staging, dst) || !space_head_authority_copy_local(&staging, src)) {
        space_head_clocks_free(staging.head_clocks);
        return false;
    }
    *prepared = staging.head_clocks;
    return true;
}

bool space_theory_head_attach_write_seal(
        Space *s, SymbolId head, struct CettaSealObject *brand_anchor,
        const char **reason_out) {
    if (reason_out)
        *reason_out = NULL;
    if (!s || head == SYMBOL_ID_NONE || !brand_anchor) {
        if (reason_out) *reason_out = "invalid";
        return false;
    }
    s = space_mutation_target(s);
    if (!s) {
        if (reason_out) *reason_out = "invalid";
        return false;
    }
    CETTA_SCOPED_SPACE_WRITE(authority, s);
    struct CettaSealObject *inherited = NULL;
    if (space_theory_any_head_authority_seals_active() && !head_authority_find(s, head, &inherited)) {
        if (reason_out) *reason_out = "no-memory";
        return false;
    }
    if (inherited &&
        (!cetta_seal_same_brand || !cetta_seal_same_brand(inherited, brand_anchor))) {
        if (reason_out) *reason_out = "already-sealed";
        return false;
    }
    bool already_local = head_authority_find_local(
        s->head_clocks ? s->head_clocks->authority_seals : NULL, head) != NULL;
    if (!head_authority_add_local(s, head, brand_anchor, reason_out)) return false;
    if (!already_local) space_note_write_authority_change(s);
    return true;
}

bool space_theory_head_is_authority_sealed(const Space *s, SymbolId head) {
    if (!s || head == SYMBOL_ID_NONE ||
        !space_theory_any_head_authority_seals_active())
        return false;
    atomic_thread_fence(memory_order_acquire);
    struct CettaSealObject *anchor;
    return !head_authority_find(s, head, &anchor) || anchor != NULL;
}

static bool head_authority_check_anchor(
        const struct CettaSealObject *brand_anchor,
        const struct CettaSealObject *offered_facet,
        const char **reason_out) {
    if (!brand_anchor)
        return true;
    if (!offered_facet) {
        if (reason_out) *reason_out = "head-sealed";
        return false;
    }
    if (!cetta_seal_same_brand || !cetta_seal_facet_rights) {
        if (reason_out) *reason_out = "wrong-facet";
        return false;
    }
    if (!cetta_seal_same_brand(brand_anchor, offered_facet)) {
        if (reason_out) *reason_out = "wrong-facet";
        return false;
    }
    if ((cetta_seal_facet_rights(offered_facet) & CETTA_SEAL_RIGHT_SEAL_BIT) == 0u) {
        if (reason_out) *reason_out = "missing-right";
        return false;
    }
    return true;
}

typedef struct {
    const Space *target;
    const struct CettaSealObject *facet;
    const char **reason;
} AuthorityCheck;

static bool check_one_head(const Space *target, SymbolId head, const struct CettaSealObject *facet,
                           const char **reason) {
    struct CettaSealObject *anchor;
    if (!head_authority_find(target, head, &anchor)) {
        if (reason) *reason = "no-memory";
        return false;
    }
    return head_authority_check_anchor(anchor, facet, reason);
}

static bool check_all_at(AuthorityWalk *w, AuthorityNode n, void *ctx, bool *done) {
    (void)done;
    AuthorityCheck *check = ctx;
    const Space *s = n.object;
    const struct SpaceHeadAuthoritySeals *seals = s->head_clocks ? s->head_clocks->authority_seals : NULL;
    for (uint32_t i = 0; seals && i < seals->len; ++i)
        if (!head_authority_check_anchor(seals->items[i].brand_anchor, check->facet, check->reason))
            return false;
    return head_authority_follow(w, s, SYMBOL_ID_NONE);
}

static bool check_symbol_at(AuthorityWalk *w, AuthorityNode n, void *ctx, bool *done) {
    (void)done;
    const Atom *atom = n.object;
    AuthorityCheck *check = ctx;
    if (atom->kind == ATOM_SYMBOL) return check_one_head(check->target, atom_symbol_current_id(atom), check->facet, check->reason);
    if (atom->kind == ATOM_EXPR)
        for (CettaExprLen i = atom->expr.len; i; --i)
            if (!authority_push(w, atom->expr.elems[i-1], SYMBOL_ID_NONE)) return false;
    return true;
}

static bool head_authority_scan(const void *root, AuthorityVisitor visitor, AuthorityCheck *check) {
    bool ok = authority_walk(root, SYMBOL_ID_NONE, visitor, check);
    if (!ok && check->reason && !*check->reason) *check->reason = "no-memory";
    return ok;
}

bool space_theory_atom_check_head_seal(
        const Space *target, const Atom *atom,
        const struct CettaSealObject *offered_facet,
        const char **reason_out) {
    if (reason_out)
        *reason_out = NULL;
    if (!target || !atom || !space_theory_any_head_authority_seals_active())
        return true;
    atomic_thread_fence(memory_order_acquire);
    AuthorityCheck check = {target, offered_facet, reason_out};
    SymbolId atom_head = SYMBOL_ID_NONE;
    SpaceTheoryAtomKind kind =
        space_theory_classify_atom(atom, &atom_head, NULL);
    switch (kind) {
    case SPACE_THEORY_ATOM_DEFINITION:
    case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION:
    case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT:
        if (atom_head != SYMBOL_ID_NONE) {
            return check_one_head(target, atom_head, offered_facet, reason_out);
        }
        return head_authority_scan(target, check_all_at, &check);
    case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
        if (atom->kind == ATOM_EXPR && atom->expr.len == 3u) {
            for (CettaExprLen i = 1u; i < 3u; i++) {
                if (!head_authority_scan(atom->expr.elems[i], check_symbol_at, &check))
                    return false;
            }
        }
        return true;
    case SPACE_THEORY_ATOM_EQUATION:
        if (atom->kind == ATOM_EXPR && atom->expr.len >= 3u) {
            for (CettaExprLen i = 1u; i < atom->expr.len; i++) {
                if (!head_authority_scan(atom->expr.elems[i], check_symbol_at, &check))
                    return false;
            }
        }
        return true;
    case SPACE_THEORY_ATOM_DATA:
        if (atom_is_outer_open(atom)) {
            return head_authority_scan(target, check_all_at, &check);
        }
        atom_head = space_theory_data_atom_head(atom);
        if (atom_head != SYMBOL_ID_NONE) {
            return check_one_head(target, atom_head, offered_facet, reason_out);
        }
        return true;
    }
    return true;
}

/* ── Unified Name-Reachability Walk ─────────────────────────────────────── */

enum {
    REACH_POS_LHS = 0,
    REACH_POS_DATA = 1,
    REACH_POS_EVAL = 2,
    REACH_MODE_CUSTOM = 0,
    REACH_MODE_GRADED = 1,
    REACH_MODE_EQUATIONAL = 2,
    REACH_GRADED_HEAD_CAP = 256u,
    REACH_GRADED_CACHE_SLOTS = 8u,
    REACH_HEAD_CACHE_SLOTS = 256u,
    REACH_DATA_CACHE_SLOTS = 16u,
    REACH_DEP_INLINE_CAP = 8u,
    REACH_NODE_BUDGET = 65536u,
    REACH_HEAD_BUDGET = 512u,
    REACH_EQ_BUDGET = 1024u,
    REACH_DATA_ATOM_BUDGET = 65536u,
    REACH_DATA_NODE_BUDGET = 262144u,
    REACH_MATCH_HEAD_CAP = 16u,
    REACH_CLEAN_SYM_SLOTS = 64u,
    REACH_CLEAN_PLAIN_EXPR = 1u << 3,
};

typedef struct {
    SymbolTable *table;
    uint64_t instance;
    SymbolId equals_w;
    SymbolId weight_where;
    SymbolId weight_read;
    SymbolId weight_exact_rational;
    SymbolId lambda_bar;
    SymbolId true_lower;
    SymbolId false_lower;
    SymbolId progn;
    SymbolId prog1;
    SymbolId id_sym;
    SymbolId if_decons_expr;
    SymbolId if_error;
    SymbolId is_var;
    SymbolId is_closed;
    SymbolId is_expr;
    SymbolId is_space;
    SymbolId is_member;
    SymbolId is_ground;
    SymbolId is_function;
    SymbolId cons_sym;
    SymbolId append_sym;
    SymbolId length_sym;
    SymbolId first_from_pair;
    SymbolId second_from_pair;
    SymbolId string_to_symbol;
    SymbolId str_string_to_symbol;
    SymbolId sread;
    SymbolId call_sym;
    SymbolId call_fn_sym;
    SymbolId call_p_sym;
    SymbolId apply_sym;
    SymbolId eq_prove;
} ReachExtraSyms;

static _Thread_local ReachExtraSyms g_reach_extra_syms;

static const ReachExtraSyms *reach_extra_syms(void) {
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (g_reach_extra_syms.table != g_symbols ||
        g_reach_extra_syms.instance != instance) {
        g_reach_extra_syms = (ReachExtraSyms){
            .table = g_symbols,
            .instance = instance,
        };
        if (g_symbols) {
            g_reach_extra_syms.equals_w = symbol_intern_cstr(g_symbols, "=w");
            g_reach_extra_syms.weight_where =
                symbol_intern_cstr(g_symbols, "weight:where");
            g_reach_extra_syms.weight_read =
                symbol_intern_cstr(g_symbols, "weight:read");
            g_reach_extra_syms.weight_exact_rational =
                symbol_intern_cstr(g_symbols, "weight:exact-rational");
            g_reach_extra_syms.lambda_bar =
                symbol_intern_cstr(g_symbols, "|->");
            g_reach_extra_syms.true_lower =
                symbol_intern_cstr(g_symbols, "true");
            g_reach_extra_syms.false_lower =
                symbol_intern_cstr(g_symbols, "false");
            g_reach_extra_syms.progn = symbol_intern_cstr(g_symbols, "progn");
            g_reach_extra_syms.prog1 = symbol_intern_cstr(g_symbols, "prog1");
            g_reach_extra_syms.id_sym = symbol_intern_cstr(g_symbols, "id");
            g_reach_extra_syms.if_decons_expr =
                symbol_intern_cstr(g_symbols, "if-decons-expr");
            g_reach_extra_syms.if_error =
                symbol_intern_cstr(g_symbols, "if-error");
            g_reach_extra_syms.is_var = symbol_intern_cstr(g_symbols, "is-var");
            g_reach_extra_syms.is_closed =
                symbol_intern_cstr(g_symbols, "is-closed");
            g_reach_extra_syms.is_expr =
                symbol_intern_cstr(g_symbols, "is-expr");
            g_reach_extra_syms.is_space =
                symbol_intern_cstr(g_symbols, "is-space");
            g_reach_extra_syms.is_member =
                symbol_intern_cstr(g_symbols, "is-member");
            g_reach_extra_syms.is_ground =
                symbol_intern_cstr(g_symbols, "is-ground");
            g_reach_extra_syms.is_function =
                symbol_intern_cstr(g_symbols, "is-function");
            g_reach_extra_syms.cons_sym = symbol_intern_cstr(g_symbols, "cons");
            g_reach_extra_syms.append_sym =
                symbol_intern_cstr(g_symbols, "append");
            g_reach_extra_syms.length_sym =
                symbol_intern_cstr(g_symbols, "length");
            g_reach_extra_syms.first_from_pair =
                symbol_intern_cstr(g_symbols, "first-from-pair");
            g_reach_extra_syms.second_from_pair =
                symbol_intern_cstr(g_symbols, "second-from-pair");
            g_reach_extra_syms.string_to_symbol =
                symbol_intern_cstr(g_symbols, "string->symbol");
            g_reach_extra_syms.str_string_to_symbol =
                symbol_intern_cstr(g_symbols, "str:string->symbol");
            g_reach_extra_syms.sread = symbol_intern_cstr(g_symbols, "sread");
            g_reach_extra_syms.call_sym = symbol_intern_cstr(g_symbols, "call");
            g_reach_extra_syms.call_fn_sym =
                symbol_intern_cstr(g_symbols, "call-fn");
            g_reach_extra_syms.call_p_sym =
                symbol_intern_cstr(g_symbols, "call-p");
            g_reach_extra_syms.apply_sym =
                symbol_intern_cstr(g_symbols, "apply");
            g_reach_extra_syms.eq_prove =
                symbol_intern_cstr(g_symbols, "eq:prove");
        }
    }
    return &g_reach_extra_syms;
}

/* Exact dependency snapshots (never hashes) so cache hits verify every
 * dependency's identity and revisions explicitly without collision risk. */
typedef struct {
    uint64_t instance_id;
    uint64_t rev1;
    uint64_t rev2;
    uint64_t rev3;
    uint64_t rev4;
} ReachDepEntry;

typedef struct {
    uint32_t count;
    bool cacheable;
    ReachDepEntry entries[REACH_DEP_INLINE_CAP];
} ReachDepSnap;

static void reach_dep_theory_capture(const Space *s, ReachDepSnap *out) {
    uint32_t n = space_dependency_count(s);
    out->count = n;
    if (n > REACH_DEP_INLINE_CAP) {
        out->cacheable = false;
        return;
    }
    out->cacheable = true;
    for (uint32_t d = 0u; d < n; d++) {
        const Space *dep = space_dependency_at(s, d);
        if (!dep) {
            out->entries[d] = (ReachDepEntry){0};
            continue;
        }
        out->entries[d] = (ReachDepEntry){
            .instance_id = space_instance_id(dep),
            .rev1 = space_equation_revision(dep),
            .rev2 = space_declaration_revision(dep),
            .rev3 = space_equational_revision(dep),
            .rev4 = dep->overlay_base ? space_overlay_dependency_epoch(dep) : 0u,
        };
    }
}

static void reach_dep_data_capture(const Space *s, ReachDepSnap *out) {
    uint32_t n = space_dependency_count(s);
    out->count = n;
    if (n > REACH_DEP_INLINE_CAP) {
        out->cacheable = false;
        return;
    }
    out->cacheable = true;
    for (uint32_t d = 0u; d < n; d++) {
        const Space *dep = space_dependency_at(s, d);
        if (!dep) {
            out->entries[d] = (ReachDepEntry){0};
            continue;
        }
        out->entries[d] = (ReachDepEntry){
            .instance_id = space_instance_id(dep),
            .rev1 = space_revision(dep),
            .rev2 = space_equational_revision(dep),
            .rev3 = dep->overlay_base ? space_overlay_dependency_epoch(dep) : 0u,
            .rev4 = space_dense_epoch(dep),
        };
    }
}

static bool reach_dep_snap_eq(const ReachDepSnap *a, const ReachDepSnap *b) {
    if (!a->cacheable || !b->cacheable || a->count != b->count)
        return false;
    for (uint32_t i = 0u; i < a->count; i++) {
        if (a->entries[i].instance_id != b->entries[i].instance_id ||
            a->entries[i].rev1 != b->entries[i].rev1 ||
            a->entries[i].rev2 != b->entries[i].rev2 ||
            a->entries[i].rev3 != b->entries[i].rev3 ||
            a->entries[i].rev4 != b->entries[i].rev4)
            return false;
    }
    return true;
}

static bool reach_dep_theory_matches(const Space *s, const ReachDepSnap *snap) {
    if (!snap->cacheable)
        return false;
    uint32_t n = space_dependency_count(s);
    if (n != snap->count)
        return false;
    for (uint32_t d = 0u; d < n; d++) {
        const Space *dep = space_dependency_at(s, d);
        const ReachDepEntry *e = &snap->entries[d];
        if (!dep) {
            if (e->instance_id != 0u || e->rev1 != 0u || e->rev2 != 0u ||
                e->rev3 != 0u || e->rev4 != 0u)
                return false;
            continue;
        }
        if (space_instance_id(dep) != e->instance_id ||
            space_equation_revision(dep) != e->rev1 ||
            space_declaration_revision(dep) != e->rev2 ||
            space_equational_revision(dep) != e->rev3 ||
            (dep->overlay_base ? space_overlay_dependency_epoch(dep) : 0u) !=
                e->rev4)
            return false;
    }
    return true;
}

typedef struct {
    SpaceTheoryToken token;
    uint64_t symbol_table_id;
    ReachDepSnap dep_theory;
    uint64_t prefix_epoch;
    CettaIndex marked;
    CettaCount scanned_len;
    uint64_t universe_instance;
    uint64_t universe_epoch;
    SymbolId heads[REACH_GRADED_HEAD_CAP];
    uint32_t count;
    bool valid;
    bool incremental;
    bool has_unnamed;
    bool overflow;
} ReachGradedHeadSet;

static _Thread_local ReachGradedHeadSet g_reach_graded_cache[REACH_GRADED_CACHE_SLOTS];
static _Thread_local uint32_t g_reach_graded_next = 0u;
static _Thread_local uint32_t g_reach_graded_last = 0u;

static void reach_graded_add_head(ReachGradedHeadSet *set, SymbolId head) {
    if (head == SYMBOL_ID_NONE) {
        set->has_unnamed = true;
        return;
    }
    for (uint32_t i = 0u; i < set->count; i++) {
        if (set->heads[i] == head)
            return;
    }
    if (set->count >= REACH_GRADED_HEAD_CAP) {
        set->overflow = true;
        return;
    }
    set->heads[set->count++] = head;
}

static bool reach_graded_contains(const ReachGradedHeadSet *set, SymbolId head) {
    if (!set || head == SYMBOL_ID_NONE)
        return false;
    if (set->has_unnamed || set->overflow)
        return true;
    for (uint32_t i = 0u; i < set->count; i++) {
        if (set->heads[i] == head)
            return true;
    }
    return false;
}

static void reach_graded_note_row(ReachGradedHeadSet *set, Atom *row) {
    if (!row) {
        set->has_unnamed = true;
        return;
    }
    Atom *lhs = NULL;
    Atom *grade = NULL;
    if (!space_equation_view(row, true, &lhs, NULL, &grade) || !grade)
        return;
    if (lhs && lhs->kind == ATOM_EXPR && lhs->expr.len > 0u &&
        lhs->expr.elems[0] && lhs->expr.elems[0]->kind == ATOM_SYMBOL) {
        reach_graded_add_head(set, atom_symbol_current_id(lhs->expr.elems[0]));
    } else {
        set->has_unnamed = true;
    }
}

static void reach_graded_scan_native_range(const Space *s, CettaIndex from,
                                           CettaIndex to,
                                           ReachGradedHeadSet *set) {
    if (!s || from >= to || set->has_unnamed || set->overflow)
        return;
    const TermUniverse *u = s->native.universe;
    size_t width =
        cetta_atom_id_storage_width_bytes_from_bits(s->native.atom_id_width_bits);
    const uint64_t *marks = s->native.marked ? s->native.marks : NULL;
    for (CettaIndex idx = from; idx < to; idx++) {
        if (marks && idx < s->native.mark_occurrences &&
            ((marks[idx >> 6] >> (idx & 63u)) & 1u) != 0u)
            continue;
        AtomId id = cetta_atom_id_storage_load_bits(
            s->native.atom_ids + (size_t)idx * width,
            s->native.atom_id_width_bits);
        if (!space_graded_equation_id(u, id))
            continue;
        Atom *row = term_universe_get_atom(u, id);
        reach_graded_note_row(set, row);
        if (set->has_unnamed || set->overflow)
            return;
    }
}

static void reach_graded_compute(Space *space, ReachGradedHeadSet *out) {
    out->count = 0u;
    out->has_unnamed = false;
    out->overflow = false;
    out->incremental = false;
    if (!space || !space_has_graded_equations(space))
        return;
    if (space_theory_supports_native_alias_scan(space)) {
        reach_graded_scan_native_range(space, 0u, space->native.len, out);
        uint32_t dep_count = space_dependency_count(space);
        for (uint32_t d = 0u;
             d < dep_count && !out->has_unnamed && !out->overflow; d++) {
            Space *dep = space_dependency_at(space, d);
            if (!dep || !space_has_graded_equations(dep))
                continue;
            if (space_theory_supports_native_alias_scan(dep) &&
                dep->native.marked == 0u &&
                dep->imported_len <= dep->native.len) {
                reach_graded_scan_native_range(
                    dep, dep->imported_len, dep->native.len, out);
            } else {
                CettaIndex begin = space_imported_length(dep);
                CettaCount total = space_length64(dep);
                for (CettaIndex i = begin;
                     i < total && !out->has_unnamed && !out->overflow; i++) {
                    reach_graded_note_row(out, space_get_at64(dep, i));
                }
            }
        }
        out->prefix_epoch = space_prefix_epoch(space);
        out->marked = space->native.marked;
        out->scanned_len = space->native.len;
        out->universe_instance = space->native.universe->instance_id;
        out->universe_epoch = space->native.universe->storage_epoch;
        out->incremental = true;
    } else {
        CettaCount total = space_view_length64(space);
        for (CettaIndex i = 0u;
             i < total && !out->has_unnamed && !out->overflow; i++) {
            reach_graded_note_row(out, space_view_get_at64(space, i));
        }
    }
}

static const ReachGradedHeadSet *reach_graded_get(Space *space,
                                                  ReachGradedHeadSet *scratch) {
    if (!space) {
        scratch->count = 0u;
        scratch->has_unnamed = false;
        scratch->overflow = false;
        return scratch;
    }
    uint64_t sym_id = symbol_table_instance_id(g_symbols);
    ReachGradedHeadSet *last = &g_reach_graded_cache[g_reach_graded_last];
    if (last->valid && last->token.space == space &&
        last->symbol_table_id == sym_id &&
        space_theory_token_is_current(last->token) &&
        reach_dep_theory_matches(space, &last->dep_theory))
        return last;

    if (!space_has_graded_equations(space)) {
        scratch->count = 0u;
        scratch->has_unnamed = false;
        scratch->overflow = false;
        return scratch;
    }
    SpaceTheoryToken tok = space_theory_token(space);
    ReachDepSnap dep_theory;
    reach_dep_theory_capture(space, &dep_theory);
    if (space_theory_token_cacheable(tok) && dep_theory.cacheable) {
        ReachGradedHeadSet *inc_slot = NULL;
        uint32_t inc_idx = 0u;
        bool native_scan = space_theory_supports_native_alias_scan(space);
        for (uint32_t i = 0u; i < REACH_GRADED_CACHE_SLOTS; i++) {
            ReachGradedHeadSet *slot = &g_reach_graded_cache[i];
            if (!slot->valid || slot->symbol_table_id != sym_id ||
                !reach_dep_snap_eq(&slot->dep_theory, &dep_theory))
                continue;
            if (space_theory_token_eq(slot->token, tok)) {
                g_reach_graded_last = i;
                return slot;
            }
            if (!inc_slot && native_scan && slot->incremental &&
                slot->token.space == space &&
                slot->token.instance_id == tok.instance_id &&
                slot->universe_instance == space->native.universe->instance_id &&
                slot->universe_epoch == space->native.universe->storage_epoch &&
                slot->prefix_epoch == space_prefix_epoch(space) &&
                slot->marked == space->native.marked &&
                space->native.len >= slot->scanned_len) {
                inc_slot = slot;
                inc_idx = i;
            }
        }
        if (inc_slot) {
            reach_graded_scan_native_range(
                space, inc_slot->scanned_len, space->native.len, inc_slot);
            inc_slot->scanned_len = space->native.len;
            inc_slot->token = tok;
            ReachDepSnap after_dep;
            reach_dep_theory_capture(space, &after_dep);
            inc_slot->valid = space_theory_token_is_current(tok) &&
                              reach_dep_snap_eq(&dep_theory, &after_dep);
            if (inc_slot->valid)
                g_reach_graded_last = inc_idx;
            return inc_slot;
        }
        uint32_t idx = g_reach_graded_next++ % REACH_GRADED_CACHE_SLOTS;
        ReachGradedHeadSet *slot = &g_reach_graded_cache[idx];
        reach_graded_compute(space, slot);
        slot->token = tok;
        slot->symbol_table_id = sym_id;
        slot->dep_theory = dep_theory;
        ReachDepSnap after_dep;
        reach_dep_theory_capture(space, &after_dep);
        slot->valid = space_theory_token_is_current(tok) &&
                      reach_dep_snap_eq(&dep_theory, &after_dep);
        if (slot->valid)
            g_reach_graded_last = idx;
        return slot;
    }
    reach_graded_compute(space, scratch);
    return scratch;
}

bool space_theory_head_has_graded_equation(Space *space, SymbolId head) {
    if (!space)
        return false;
    if (head == SYMBOL_ID_NONE)
        return space_has_graded_equations(space);
    ReachGradedHeadSet *last = &g_reach_graded_cache[g_reach_graded_last];
    if (last->valid && last->token.space == space &&
        last->symbol_table_id == symbol_table_instance_id(g_symbols) &&
        space_theory_token_is_current(last->token) &&
        reach_dep_theory_matches(space, &last->dep_theory))
        return reach_graded_contains(last, head);
    if (!space_has_graded_equations(space))
        return false;
    ReachGradedHeadSet scratch;
    const ReachGradedHeadSet *set = reach_graded_get(space, &scratch);
    return reach_graded_contains(set, head);
}

static bool reach_is_weight_builtin(SymbolId sym, const ReachExtraSyms *extra) {
    return sym == extra->weight_where || sym == extra->weight_read ||
           sym == extra->weight_exact_rational;
}

static bool reach_is_eq_builtin(SymbolId sym, const ReachExtraSyms *extra) {
    return sym == g_builtin_syms.eq_norm || sym == g_builtin_syms.eq_same ||
           sym == g_builtin_syms.eq_class || sym == g_builtin_syms.eq_match ||
           sym == extra->eq_prove;
}

static bool reach_is_dynamic_apply_head(SymbolId sym,
                                        const ReachExtraSyms *extra) {
    return sym == g_builtin_syms.eval || sym == g_builtin_syms.evalc ||
           sym == g_builtin_syms.reduce || sym == g_builtin_syms.metta ||
           sym == g_builtin_syms.run || sym == g_builtin_syms.exec_saturate ||
           sym == g_builtin_syms.call_native || sym == g_builtin_syms.py_call ||
           sym == g_builtin_syms.py_dot || sym == g_builtin_syms.py_atom ||
           sym == g_builtin_syms.map_atom || sym == g_builtin_syms.filter_atom ||
           sym == g_builtin_syms.foldl_atom ||
           sym == g_builtin_syms.foldl_atom_in_space ||
           sym == g_builtin_syms.fold || sym == g_builtin_syms.fold_by_key ||
           sym == g_builtin_syms.minimal_map_atom ||
           sym == g_builtin_syms.minimal_foldl_atom ||
           sym == g_builtin_syms.minimal_foldl_llist ||
           sym == g_builtin_syms.compile_run ||
           sym == g_builtin_syms.compile_rule_program_run ||
           sym == g_builtin_syms.compile_rule_program_run_native ||
           sym == g_builtin_syms.lang_colon_step ||
           sym == g_builtin_syms.lib_prolog_query ||
           sym == extra->call_sym || sym == extra->call_fn_sym ||
           sym == extra->call_p_sym || sym == extra->apply_sym;
}

/* Pure syntax/type/value constants registered in CETTA_BUILTIN_SYMBOLS that
 * are NOT executable operations. */
static bool reach_is_pure_builtin_constant(SymbolId sym) {
    return sym == g_builtin_syms.empty || sym == g_builtin_syms.not_reducible ||
           sym == g_builtin_syms.error || sym == g_builtin_syms.equals ||
           sym == g_builtin_syms.atom || sym == g_builtin_syms.symbol ||
           sym == g_builtin_syms.variable || sym == g_builtin_syms.expression ||
           sym == g_builtin_syms.grounded || sym == g_builtin_syms.list_type ||
           sym == g_builtin_syms.undefined_type ||
           sym == g_builtin_syms.true_text || sym == g_builtin_syms.false_text ||
           sym == g_builtin_syms.bindings || sym == g_builtin_syms.bang ||
           sym == g_builtin_syms.colon || sym == g_builtin_syms.arrow ||
           sym == g_builtin_syms.self || sym == g_builtin_syms.amp_here ||
           sym == g_builtin_syms.amp_home || sym == g_builtin_syms.comma ||
           sym == g_builtin_syms.pipe || sym == g_builtin_syms.search_policy ||
           sym == g_builtin_syms.order || sym == g_builtin_syms.native ||
           sym == g_builtin_syms.mork_text || sym == g_builtin_syms.lex ||
           sym == g_builtin_syms.shortlex || sym == g_builtin_syms.auto_text ||
           sym == g_builtin_syms.native_handle || sym == g_builtin_syms.llist_nil ||
           sym == g_builtin_syms.llist_cons || sym == g_builtin_syms.prime_data ||
           sym == g_builtin_syms.prime_proc || sym == g_builtin_syms.equals_e ||
           sym == g_builtin_syms.equals_e_right ||
           sym == g_builtin_syms.equals_e_left ||
           sym == g_builtin_syms.equals_percent ||
           sym == g_builtin_syms.subtype || sym == g_builtin_syms.lang_hole_v1 ||
           sym == g_builtin_syms.lang_term_v1 ||
           sym == g_builtin_syms.lang_text_refused_v1 ||
           sym == g_builtin_syms.grounded_placeholder;
}

/* Whether `sym` can execute as a runtime builtin, grounded operation, or
 * library primitive (as opposed to an ordinary constructor or user function). */
static bool reach_symbol_is_executable_primitive(SymbolId sym,
                                                 const ReachExtraSyms *extra) {
    if (sym == SYMBOL_ID_NONE)
        return false;
    if (reach_is_pure_builtin_constant(sym))
        return false;
    uint32_t flags = symbol_flags(g_symbols, sym);
    if ((flags & (CETTA_SYMBOL_FLAG_BUILTIN |
                  CETTA_SYMBOL_FLAG_STATIC_GROUNDED_OP |
                  CETTA_SYMBOL_FLAG_LIBRARY_NATIVE_OP)) != 0u) {
        if ((flags & CETTA_SYMBOL_FLAG_BUILTIN_CONSTRUCTOR) != 0u &&
            (flags & (CETTA_SYMBOL_FLAG_STATIC_GROUNDED_OP |
                      CETTA_SYMBOL_FLAG_LIBRARY_NATIVE_OP)) == 0u)
            return false;
        return true;
    }
    if (symbol_library_form(sym) != CETTA_LIBRARY_FORM_NONE)
        return true;
    if (sym == g_builtin_syms.op_neq ||
        sym == extra->string_to_symbol || sym == extra->str_string_to_symbol ||
        sym == extra->sread || sym == extra->eq_prove ||
        sym == extra->progn || sym == extra->prog1 || sym == extra->id_sym ||
        sym == extra->if_decons_expr || sym == extra->if_error ||
        sym == extra->is_var || sym == extra->is_closed ||
        sym == extra->is_expr || sym == extra->is_space ||
        sym == extra->is_member || sym == extra->is_ground ||
        sym == extra->is_function || sym == extra->cons_sym ||
        sym == extra->append_sym || sym == extra->length_sym ||
        sym == extra->first_from_pair || sym == extra->second_from_pair ||
        sym == extra->lambda_bar)
        return true;
    const char *name = symbol_bytes(g_symbols, sym);
    if (name && strncmp(name, "__cetta_lib_", 12u) == 0)
        return true;
    extern bool is_grounded_op(SymbolId) __attribute__((weak));
    if (is_grounded_op && is_grounded_op(sym))
        return true;
    return false;
}

/* Explicit positive allowlist of executable primitives that NEVER synthesize
 * any symbol outside their input arguments (only subterms, rearrangements,
 * grounded numbers, or `()`). Every other executable primitive is treated as
 * a potential name source unless it is in `reach_is_bool_returning_builtin`. */
static bool reach_is_pure_name_preserving_builtin(SymbolId sym,
                                                  const ReachExtraSyms *extra) {
    return /* Pure control, binding, choice, and sequencing forms */
           sym == g_builtin_syms.if_text || sym == g_builtin_syms.if_equal ||
           sym == g_builtin_syms.let || sym == g_builtin_syms.let_star ||
           sym == g_builtin_syms.case_text || sym == g_builtin_syms.switch_text ||
           sym == g_builtin_syms.switch_minimal ||
           sym == g_builtin_syms.superpose || sym == g_builtin_syms.hyperpose ||
           sym == g_builtin_syms.collapse ||
           sym == g_builtin_syms.collapse_bind ||
           sym == g_builtin_syms.superpose_bind ||
           sym == g_builtin_syms.once || sym == g_builtin_syms.empty_form ||
           sym == g_builtin_syms.nop || sym == g_builtin_syms.chain ||
           sym == g_builtin_syms.function || sym == g_builtin_syms.return_text ||
           sym == g_builtin_syms.quote || sym == g_builtin_syms.unquote ||
           sym == g_builtin_syms.sealed_text ||
           sym == g_builtin_syms.trace_bang ||
           sym == g_builtin_syms.println_bang ||
           sym == g_builtin_syms.flush_output_bang ||
           sym == g_builtin_syms.print_alternatives_bang ||
           sym == g_builtin_syms.petta_transaction ||
           sym == g_builtin_syms.petta_with_mutex ||
           /* Higher-order dispatch / evaluation over existing argument ASTs:
            * tracked via `reach_is_dynamic_apply_head` (`has_computed_head`),
            * without minting symbols of their own. */
           sym == g_builtin_syms.eval || sym == g_builtin_syms.reduce ||
           sym == g_builtin_syms.map_atom ||
           sym == g_builtin_syms.filter_atom ||
           sym == g_builtin_syms.foldl_atom ||
           sym == g_builtin_syms.fold || sym == g_builtin_syms.fold_by_key ||
           sym == g_builtin_syms.minimal_map_atom ||
           sym == g_builtin_syms.minimal_foldl_atom ||
           sym == g_builtin_syms.minimal_foldl_llist ||
           sym == extra->lambda_bar || sym == extra->progn ||
           sym == extra->prog1 || sym == extra->id_sym ||
           sym == extra->if_decons_expr || sym == extra->if_error ||
           /* Numeric-only operations (produce grounded numbers, never symbols) */
           sym == g_builtin_syms.op_plus || sym == g_builtin_syms.op_minus ||
           sym == g_builtin_syms.op_mul || sym == g_builtin_syms.op_div ||
           sym == g_builtin_syms.op_floor_div || sym == g_builtin_syms.op_mod ||
           sym == g_builtin_syms.pow_math || sym == g_builtin_syms.sqrt_math ||
           sym == g_builtin_syms.abs_math || sym == g_builtin_syms.log_math ||
           sym == g_builtin_syms.ceil_math || sym == g_builtin_syms.floor_math ||
           sym == g_builtin_syms.round_math || sym == g_builtin_syms.trunc_math ||
           sym == g_builtin_syms.sin_math || sym == g_builtin_syms.cos_math ||
           sym == g_builtin_syms.tan_math || sym == g_builtin_syms.asin_math ||
           sym == g_builtin_syms.acos_math || sym == g_builtin_syms.atan_math ||
           sym == g_builtin_syms.size || sym == g_builtin_syms.size_atom ||
           sym == g_builtin_syms.min_atom || sym == g_builtin_syms.max_atom ||
           sym == g_builtin_syms.space_len || sym == g_builtin_syms.count_atoms ||
           sym == g_builtin_syms.petta_min || sym == g_builtin_syms.petta_max ||
           sym == g_builtin_syms.petta_exp ||
           sym == g_builtin_syms.petta_term_hash ||
           sym == g_builtin_syms.lib_math_quot ||
           sym == g_builtin_syms.lib_math_rem ||
           sym == g_builtin_syms.lib_math_div ||
           sym == g_builtin_syms.lib_math_mod ||
           sym == g_builtin_syms.lib_math_floor_div ||
           sym == g_builtin_syms.lib_math_floor_mod ||
           sym == g_builtin_syms.lib_math_exp ||
           sym == g_builtin_syms.lib_math_ln ||
           sym == g_builtin_syms.lib_math_min ||
           sym == g_builtin_syms.lib_math_max ||
           sym == g_builtin_syms.lib_math_clamp ||
           sym == extra->length_sym ||
           /* Pure structural / list projections and rearrangements */
           sym == g_builtin_syms.cons_atom ||
           sym == g_builtin_syms.decons_atom ||
           sym == g_builtin_syms.car_atom || sym == g_builtin_syms.cdr_atom ||
           sym == g_builtin_syms.union_atom ||
           sym == g_builtin_syms.intersection_atom ||
           sym == g_builtin_syms.subtraction_atom ||
           sym == g_builtin_syms.unique_atom ||
           sym == g_builtin_syms.index_atom ||
           sym == g_builtin_syms.sort_atom ||
           sym == g_builtin_syms.sort_numbers_atom ||
           sym == g_builtin_syms.sort_strings ||
           sym == g_builtin_syms.remove_all_atom ||
           sym == g_builtin_syms.petta_msort ||
           sym == g_builtin_syms.petta_sort ||
           sym == g_builtin_syms.petta_copy_term ||
           sym == g_builtin_syms.petta_decons ||
           sym == g_builtin_syms.petta_last ||
           sym == g_builtin_syms.petta_member ||
           sym == g_builtin_syms.petta_the ||
           sym == g_builtin_syms.petta_make_list ||
           sym == g_builtin_syms.reverse ||
           sym == g_builtin_syms.range_atom ||
           sym == g_builtin_syms.repeat_atom ||
           sym == extra->cons_sym || sym == extra->append_sym ||
           sym == extra->first_from_pair || sym == extra->second_from_pair;
}

/* Explicit allowlist of boolean-returning primitives: can emit ONLY `True`,
 * `False`, `true`, `false`, or `()`. Callers inspect those four symbols
 * explicitly so even a weighted/aliased `True` is caught soundly. */
static bool reach_is_bool_returning_builtin(SymbolId sym,
                                            const ReachExtraSyms *extra) {
    return sym == g_builtin_syms.op_eq || sym == g_builtin_syms.op_neq ||
           sym == g_builtin_syms.numeric_eq || sym == g_builtin_syms.alpha_eq ||
           sym == g_builtin_syms.prime_structural_eq ||
           sym == g_builtin_syms.op_lt || sym == g_builtin_syms.op_gt ||
           sym == g_builtin_syms.op_le || sym == g_builtin_syms.op_ge ||
           sym == g_builtin_syms.term_lt || sym == g_builtin_syms.term_gt ||
           sym == g_builtin_syms.term_le || sym == g_builtin_syms.term_ge ||
           sym == g_builtin_syms.op_and || sym == g_builtin_syms.op_or ||
           sym == g_builtin_syms.op_not || sym == g_builtin_syms.op_xor ||
           sym == g_builtin_syms.petta_implies ||
           sym == g_builtin_syms.petta_unifiable ||
           sym == g_builtin_syms.isnan_math || sym == g_builtin_syms.isinf_math ||
           sym == g_builtin_syms.add_atom || sym == g_builtin_syms.add_atoms ||
           sym == g_builtin_syms.add_atom_nodup ||
           sym == g_builtin_syms.add_reduct ||
           sym == g_builtin_syms.remove_atom ||
           sym == g_builtin_syms.change_state_bang ||
           sym == g_builtin_syms.eq_same ||
           sym == extra->is_var || sym == extra->is_closed ||
           sym == extra->is_expr || sym == extra->is_space ||
           sym == extra->is_member || sym == extra->is_ground ||
           sym == extra->is_function;
}

static bool reach_atom_is_self_space(const Space *space, const Atom *sp) {
    if (!sp)
        return false;
    if (atom_is_symbol_id(sp, g_builtin_syms.self))
        return true;
    return sp->kind == ATOM_GROUNDED && sp->ground.gkind == GV_SPACE &&
           (const Space *)sp->ground.ptr == space;
}

static bool reach_match_pattern_is_concrete_data(const Atom *pat,
                                                 const ReachExtraSyms *extra,
                                                 uint32_t depth) {
    if (!pat || depth > 16u || pat->kind != ATOM_EXPR || pat->expr.len == 0u)
        return false;
    const Atom *head = pat->expr.elems[0];
    if (!head || head->kind != ATOM_SYMBOL)
        return false;
    SymbolId h = atom_symbol_current_id(head);
    if (h == g_builtin_syms.comma && pat->expr.len >= 2u) {
        for (CettaExprLen i = 1u; i < pat->expr.len; i++) {
            if (!reach_match_pattern_is_concrete_data(
                    pat->expr.elems[i], extra, depth + 1u))
                return false;
        }
        return true;
    }
    return !space_theory_is_theory_head(h) && h != extra->equals_w;
}

static bool reach_lhs_is_nonlinear(const Atom *lhs) {
    if (!lhs || !atom_has_vars(lhs))
        return false;
    const Atom *stack[64];
    uint32_t sp = 0u;
    VarId seen[64];
    uint32_t seen_len = 0u;
    stack[sp++] = lhs;
    while (sp > 0u) {
        const Atom *cur = stack[--sp];
        if (!cur)
            continue;
        if (cur->kind == ATOM_VAR) {
            for (uint32_t i = 0u; i < seen_len; i++) {
                if (var_id_eq(seen[i], cur->var_id))
                    return true;
            }
            if (seen_len >= 64u)
                return true;
            seen[seen_len++] = cur->var_id;
        } else if (cur->kind == ATOM_EXPR) {
            for (CettaExprLen i = 0u; i < cur->expr.len; i++) {
                if (sp >= 64u)
                    return true;
                stack[sp++] = cur->expr.elems[i];
            }
        }
    }
    return false;
}

static bool reach_target_matches_symbol(Space *space, SymbolId sym,
                                        const SpaceTheoryReachTarget *target) {
    if (sym == SYMBOL_ID_NONE || !target)
        return false;
    for (size_t i = 0u; i < target->symbol_count; i++) {
        if (target->symbols[i] == sym)
            return true;
    }
    if (target->match_symbol && target->match_symbol(space, sym, target->ctx))
        return true;
    return false;
}

static bool reach_target_matches_atom(Space *space, const Atom *atom,
                                      const SpaceTheoryReachTarget *target) {
    if (!atom || !target || !target->match_atom)
        return false;
    return target->match_atom(space, atom, target->ctx);
}

typedef struct {
    const Atom *atom;
    uint8_t pos;
} ReachAtomItem;

typedef struct {
    uint8_t static_result;
    bool has_computed_head;
    bool reads_self_data;
    bool reads_raw_self;
    bool mints_or_external;
    bool uses_executable_primitive;
    bool has_nonlinear_lhs;
    bool arity_nonzero;
    bool is_defined;
    bool match_heads_overflow;
    uint8_t match_head_count;
    SymbolId match_heads[REACH_MATCH_HEAD_CAP];
} ReachWalkSummary;

static void reach_summary_add_match_head(ReachWalkSummary *s, SymbolId head) {
    if (!s || head == SYMBOL_ID_NONE || s->match_heads_overflow)
        return;
    for (uint8_t i = 0u; i < s->match_head_count; i++) {
        if (s->match_heads[i] == head)
            return;
    }
    if (s->match_head_count >= REACH_MATCH_HEAD_CAP) {
        s->match_heads_overflow = true;
        return;
    }
    s->match_heads[s->match_head_count++] = head;
}

static void reach_summary_merge_match_heads(ReachWalkSummary *dst,
                                            const ReachWalkSummary *src) {
    if (!dst || !src)
        return;
    if (src->match_heads_overflow) {
        dst->match_heads_overflow = true;
        return;
    }
    for (uint8_t i = 0u; i < src->match_head_count; i++)
        reach_summary_add_match_head(dst, src->match_heads[i]);
}

static void reach_record_concrete_match_heads(ReachWalkSummary *s,
                                              const Atom *pat,
                                              uint32_t depth) {
    if (!s || !pat || depth > 16u || pat->kind != ATOM_EXPR ||
        pat->expr.len == 0u || !pat->expr.elems[0] ||
        pat->expr.elems[0]->kind != ATOM_SYMBOL)
        return;
    SymbolId h = atom_symbol_current_id(pat->expr.elems[0]);
    if (h == g_builtin_syms.comma && pat->expr.len >= 2u) {
        for (CettaExprLen i = 1u; i < pat->expr.len; i++)
            reach_record_concrete_match_heads(s, pat->expr.elems[i], depth + 1u);
        return;
    }
    reach_summary_add_match_head(s, h);
}

/* Exact canonical filter key (sorted unique match heads) — never a digest. */
typedef struct {
    bool unfiltered;
    uint8_t count;
    SymbolId heads[REACH_MATCH_HEAD_CAP];
} ReachFilterKey;

static void reach_filter_key_capture(const ReachWalkSummary *s,
                                     ReachFilterKey *out) {
    if (!s || s->match_heads_overflow || s->match_head_count == 0u) {
        out->unfiltered = true;
        out->count = 0u;
        return;
    }
    out->unfiltered = false;
    out->count = s->match_head_count;
    for (uint8_t i = 0u; i < out->count; i++) {
        SymbolId v = s->match_heads[i];
        uint8_t j = i;
        while (j > 0u && out->heads[j - 1u] > v) {
            out->heads[j] = out->heads[j - 1u];
            j--;
        }
        out->heads[j] = v;
    }
}

static bool reach_filter_key_eq(const ReachFilterKey *a,
                                const ReachFilterKey *b) {
    if (a->unfiltered != b->unfiltered || a->count != b->count)
        return false;
    if (a->unfiltered)
        return true;
    for (uint8_t i = 0u; i < a->count; i++) {
        if (a->heads[i] != b->heads[i])
            return false;
    }
    return true;
}

typedef struct {
    SymbolId sym;
    uint8_t flags;
} ReachCleanSymSlot;

typedef struct {
    Space *space;
    const SpaceTheoryReachTarget *target;
    const ReachExtraSyms *extra;
    unsigned forms;
    unsigned plain_forms;
    bool check_alias_escape;
    bool check_eq_builtins;
    ReachWalkSummary summary;

    const ReachGradedHeadSet *graded_set;
    SymbolId last_clean_sym[3];
    SymbolId last_plain_expr_head;
    bool clean_syms_ready;

    const Atom **visited_atoms;
    uint8_t *visited_pos;
    uint32_t visited_cap;
    uint32_t visited_count;
    uint32_t expr_visited;
    uint32_t branching_exprs;

    ReachAtomItem *atom_stack;
    uint32_t atom_len;
    uint32_t atom_cap;
    uint32_t nodes_visited;

    SymbolId *heads;
    uint32_t head_len;
    uint32_t head_cap;
    uint32_t head_next;
    uint32_t eqs_visited;

    /* Kept at the end so reach_walker_init skips zeroing 5.5 KB of inline storage. */
    ReachAtomItem inline_atoms[256];
    SymbolId inline_heads[128];
    ReachCleanSymSlot clean_syms[REACH_CLEAN_SYM_SLOTS];
} ReachWalker;

static void reach_walker_init(ReachWalker *w, Space *space,
                              const SpaceTheoryReachTarget *target,
                              const ReachGradedHeadSet *graded_set,
                              bool check_alias_escape, bool check_eq_builtins) {
    memset(w, 0, offsetof(ReachWalker, inline_atoms));
    w->space = space;
    w->target = target;
    w->extra = reach_extra_syms();
    w->graded_set = graded_set;
    w->forms = (target && target->admitted_rule_forms != 0u)
        ? target->admitted_rule_forms
        : CETTA_RULE_SYNTAX_ORDINARY;
    w->plain_forms = w->forms & ~CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    if ((w->plain_forms & CETTA_RULE_SYNTAX_FORMS) == 0u)
        w->plain_forms |= CETTA_RULE_SYNTAX_ORDINARY;
    w->check_alias_escape = check_alias_escape;
    w->check_eq_builtins = check_eq_builtins;
    w->last_clean_sym[0] = SYMBOL_ID_NONE;
    w->last_clean_sym[1] = SYMBOL_ID_NONE;
    w->last_clean_sym[2] = SYMBOL_ID_NONE;
    w->last_plain_expr_head = SYMBOL_ID_NONE;
    w->atom_stack = w->inline_atoms;
    w->atom_cap = 256u;
    w->heads = w->inline_heads;
    w->head_cap = 128u;
}

static void reach_walker_free(ReachWalker *w) {
    if (w->atom_stack != w->inline_atoms)
        free(w->atom_stack);
    if (w->heads != w->inline_heads)
        free(w->heads);
    free(w->visited_atoms);
    free(w->visited_pos);
}

static bool reach_walker_mark_expr_visited(ReachWalker *w, const Atom *atom,
                                           uint8_t pos) {
    uint8_t bit = (uint8_t)(1u << pos);
    if (w->visited_cap == 0u) {
        uint32_t cap = 512u;
        const Atom **atoms = calloc(cap, sizeof(*atoms));
        uint8_t *masks = calloc(cap, sizeof(*masks));
        if (!atoms || !masks) {
            free(atoms);
            free(masks);
            return false;
        }
        w->visited_atoms = atoms;
        w->visited_pos = masks;
        w->visited_cap = cap;
    } else if ((w->visited_count + 1u) * 2u >= w->visited_cap) {
        uint32_t new_cap = w->visited_cap * 2u;
        if (new_cap > REACH_NODE_BUDGET * 2u)
            return false;
        const Atom **atoms = calloc(new_cap, sizeof(*atoms));
        uint8_t *masks = calloc(new_cap, sizeof(*masks));
        if (!atoms || !masks) {
            free(atoms);
            free(masks);
            return false;
        }
        uint32_t mask = new_cap - 1u;
        for (uint32_t i = 0u; i < w->visited_cap; i++) {
            const Atom *a = w->visited_atoms[i];
            if (!a)
                continue;
            uint32_t idx = (uint32_t)(((uintptr_t)a >> 4) * UINT64_C(2654435761)) & mask;
            while (atoms[idx])
                idx = (idx + 1u) & mask;
            atoms[idx] = a;
            masks[idx] = w->visited_pos[i];
        }
        free(w->visited_atoms);
        free(w->visited_pos);
        w->visited_atoms = atoms;
        w->visited_pos = masks;
        w->visited_cap = new_cap;
    }
    uint32_t mask = w->visited_cap - 1u;
    uint32_t idx = (uint32_t)(((uintptr_t)atom >> 4) * UINT64_C(2654435761)) & mask;
    for (;;) {
        const Atom *cur = w->visited_atoms[idx];
        if (!cur) {
            w->visited_atoms[idx] = atom;
            w->visited_pos[idx] = bit;
            w->visited_count++;
            return false;
        }
        if (cur == atom) {
            if ((w->visited_pos[idx] & bit) != 0u)
                return true;
            w->visited_pos[idx] |= bit;
            return false;
        }
        idx = (idx + 1u) & mask;
    }
}

static bool reach_is_special_expr_head(SymbolId h, const ReachExtraSyms *ex) {
    return reach_is_dynamic_apply_head(h, ex) ||
           h == g_builtin_syms.quote ||
           h == g_builtin_syms.let || h == g_builtin_syms.let_star ||
           h == g_builtin_syms.chain ||
           h == g_builtin_syms.case_text || h == g_builtin_syms.switch_text ||
           h == g_builtin_syms.switch_minimal ||
           h == g_builtin_syms.superpose || h == g_builtin_syms.hyperpose ||
           h == g_builtin_syms.sealed_text || h == ex->lambda_bar ||
           h == g_builtin_syms.match || h == g_builtin_syms.mork_match_syntax ||
           h == g_builtin_syms.eq_match || h == g_builtin_syms.unify ||
           h == g_builtin_syms.get_atoms ||
           h == g_builtin_syms.mork_get_atoms_syntax ||
           h == g_builtin_syms.add_atom || h == g_builtin_syms.add_atoms ||
           h == g_builtin_syms.add_atom_nodup ||
           h == g_builtin_syms.mork_add_atom ||
           h == g_builtin_syms.mork_add_atoms ||
           h == g_builtin_syms.add_reduct ||
           h == g_builtin_syms.remove_atom ||
           h == g_builtin_syms.remove_all_atom ||
           h == g_builtin_syms.mork_remove_atom;
}

static bool reach_walker_push_atom(ReachWalker *w, const Atom *atom,
                                   uint8_t pos) {
    if (!atom || atom->kind == ATOM_VAR)
        return true;
    if (atom->kind == ATOM_GROUNDED && !w->target->match_atom)
        return true;
    if (atom->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(atom) == w->last_clean_sym[pos])
        return true;
    if (w->atom_len >= w->atom_cap) {
        if (w->atom_cap >= REACH_NODE_BUDGET) {
            w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
            return false;
        }
        uint32_t next_cap = w->atom_cap * 2u;
        if (next_cap > REACH_NODE_BUDGET)
            next_cap = REACH_NODE_BUDGET;
        ReachAtomItem *next = malloc((size_t)next_cap * sizeof(*next));
        if (!next) {
            w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
            return false;
        }
        memcpy(next, w->atom_stack, (size_t)w->atom_len * sizeof(*next));
        if (w->atom_stack != w->inline_atoms)
            free(w->atom_stack);
        w->atom_stack = next;
        w->atom_cap = next_cap;
    }
    w->atom_stack[w->atom_len++] = (ReachAtomItem){atom, pos};
    return true;
}

static bool reach_walker_note_head(ReachWalker *w, SymbolId sym) {
    if (sym == SYMBOL_ID_NONE)
        return true;
    for (uint32_t i = 0u; i < w->head_len; i++) {
        if (w->heads[i] == sym)
            return true;
    }
    if (!space_rules_may_match_known_head(w->space, sym, w->plain_forms) &&
        !(w->target->include_graded &&
          (w->graded_set
               ? reach_graded_contains(w->graded_set, sym)
               : space_theory_head_has_graded_equation(w->space, sym)))) {
        return true;
    }
    if (w->head_len >= REACH_HEAD_BUDGET) {
        w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
        return false;
    }
    if (w->head_len >= w->head_cap) {
        uint32_t next_cap = w->head_cap * 2u;
        if (next_cap > REACH_HEAD_BUDGET)
            next_cap = REACH_HEAD_BUDGET;
        SymbolId *next = malloc((size_t)next_cap * sizeof(*next));
        if (!next) {
            w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
            return false;
        }
        memcpy(next, w->heads, (size_t)w->head_len * sizeof(*next));
        if (w->heads != w->inline_heads)
            free(w->heads);
        w->heads = next;
        w->head_cap = next_cap;
    }
    w->heads[w->head_len++] = sym;
    return true;
}

static bool reach_walker_inspect_bool_output_sym(ReachWalker *w, SymbolId sym) {
    if (sym == SYMBOL_ID_NONE)
        return true;
    if (reach_target_matches_symbol(w->space, sym, w->target)) {
        w->summary.static_result = SPACE_THEORY_REACH_YES;
        return false;
    }
    if (w->check_alias_escape &&
        (w->forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(w->space, sym)) {
        w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
        return false;
    }
    return reach_walker_note_head(w, sym);
}

static bool reach_walker_inspect_symbol_ex(ReachWalker *w, SymbolId sym,
                                           uint8_t pos,
                                           bool classified_space_read) {
    if (sym == SYMBOL_ID_NONE)
        return true;
    uint8_t pos_bit = (uint8_t)(1u << pos);
    if (!classified_space_read) {
        if (sym == w->last_clean_sym[pos])
            return true;
        if (w->clean_syms_ready) {
            ReachCleanSymSlot *slot =
                &w->clean_syms[(sym * UINT32_C(2654435761)) &
                               (REACH_CLEAN_SYM_SLOTS - 1u)];
            if (slot->sym == sym && (slot->flags & pos_bit) != 0u) {
                w->last_clean_sym[pos] = sym;
                return true;
            }
        }
    }
    if (reach_target_matches_symbol(w->space, sym, w->target)) {
        w->summary.static_result = SPACE_THEORY_REACH_YES;
        return false;
    }
    if (w->target->include_graded && reach_is_weight_builtin(sym, w->extra)) {
        w->summary.static_result = SPACE_THEORY_REACH_YES;
        return false;
    }
    if (w->check_eq_builtins && reach_is_eq_builtin(sym, w->extra)) {
        w->summary.static_result = SPACE_THEORY_REACH_YES;
        return false;
    }
    if (w->check_alias_escape &&
        (w->forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(w->space, sym)) {
        w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
        return false;
    }
    if (pos != REACH_POS_LHS) {
        if (reach_symbol_is_executable_primitive(sym, w->extra)) {
            w->summary.uses_executable_primitive = true;
            if (classified_space_read) {
                /* Space query head whose space/pattern is classified below. */
            } else if (reach_is_pure_name_preserving_builtin(sym, w->extra)) {
                /* Only subterms, rearrangements, grounded numbers, or (). */
            } else if (reach_is_bool_returning_builtin(sym, w->extra)) {
                if (!reach_walker_inspect_bool_output_sym(
                        w, g_builtin_syms.true_text) ||
                    !reach_walker_inspect_bool_output_sym(
                        w, g_builtin_syms.false_text) ||
                    !reach_walker_inspect_bool_output_sym(
                        w, w->extra->true_lower) ||
                    !reach_walker_inspect_bool_output_sym(
                        w, w->extra->false_lower))
                    return false;
            } else {
                w->summary.mints_or_external = true;
            }
        }
        if (sym == g_builtin_syms.get_atoms ||
            sym == g_builtin_syms.mork_get_atoms_syntax)
            w->summary.reads_raw_self = true;
        if (pos == REACH_POS_DATA &&
            (sym == g_builtin_syms.match ||
             sym == g_builtin_syms.mork_match_syntax ||
             sym == g_builtin_syms.eq_match ||
             sym == g_builtin_syms.unify))
            w->summary.reads_raw_self = true;
        if (!reach_walker_note_head(w, sym))
            return false;
    }
    if (!classified_space_read) {
        if (!w->clean_syms_ready && w->nodes_visited >= 4u) {
            memset(w->clean_syms, 0, sizeof(w->clean_syms));
            w->clean_syms_ready = true;
        }
        if (w->clean_syms_ready) {
            ReachCleanSymSlot *slot =
                &w->clean_syms[(sym * UINT32_C(2654435761)) &
                               (REACH_CLEAN_SYM_SLOTS - 1u)];
            if (slot->sym == sym)
                slot->flags |= pos_bit;
            else {
                slot->sym = sym;
                slot->flags = pos_bit;
            }
        }
        w->last_clean_sym[pos] = sym;
    }
    return true;
}

static bool reach_walker_inspect_symbol(ReachWalker *w, SymbolId sym,
                                        uint8_t pos) {
    return reach_walker_inspect_symbol_ex(w, sym, pos, false);
}

static bool reach_walker_drain_atoms(ReachWalker *w) {
    while (w->atom_len > 0u) {
        ReachAtomItem item = w->atom_stack[--w->atom_len];
        const Atom *atom = item.atom;
        uint8_t pos = item.pos;
        if (!atom)
            continue;
        if (atom->kind == ATOM_SYMBOL) {
            if (++w->nodes_visited > REACH_NODE_BUDGET) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            if (!reach_walker_inspect_symbol(
                    w, atom_symbol_current_id(atom), pos))
                return false;
            continue;
        }
        if (atom->kind == ATOM_VAR)
            continue;
        if (atom->kind == ATOM_GROUNDED) {
            if (++w->nodes_visited > REACH_NODE_BUDGET) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            if (reach_target_matches_atom(w->space, atom, w->target)) {
                w->summary.static_result = SPACE_THEORY_REACH_YES;
                return false;
            }
            continue;
        }
        /* ATOM_EXPR */
        if (atom->expr.len == 0u) {
            if (++w->nodes_visited > REACH_NODE_BUDGET) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            if (reach_target_matches_atom(w->space, atom, w->target)) {
                w->summary.static_result = SPACE_THEORY_REACH_YES;
                return false;
            }
            continue;
        }
        w->expr_visited++;
        if (w->branching_exprs > 0u && w->expr_visited > 16u &&
            reach_walker_mark_expr_visited(w, atom, pos))
            continue;
        if (++w->nodes_visited > REACH_NODE_BUDGET) {
            w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
            return false;
        }
        if (w->target->match_expr &&
            w->target->match_expr(w->space, atom, pos == REACH_POS_EVAL,
                                  w->target->ctx)) {
            w->summary.static_result = SPACE_THEORY_REACH_YES;
            return false;
        }
        if (w->target->include_graded && atom->expr.len >= 5u &&
            space_match_where_grade(atom)) {
            w->summary.static_result = SPACE_THEORY_REACH_YES;
            return false;
        }
        if (w->target->skip_expr &&
            w->target->skip_expr(w->space, atom, w->target->ctx)) {
            continue;
        }
        const Atom *head_atom = atom->expr.elems[0];
        if (pos == REACH_POS_DATA && head_atom &&
            head_atom->kind == ATOM_SYMBOL) {
            SymbolId dh = atom_symbol_current_id(head_atom);
            if ((dh == g_builtin_syms.match ||
                 dh == g_builtin_syms.mork_match_syntax ||
                 dh == g_builtin_syms.eq_match) &&
                atom->expr.len >= 4u) {
                /* Quoted/data `(match sp pat tmpl)` can be evaluated later via
                 * `eval`; classify its space & pattern precisely instead of
                 * either dropping the read or blindly flagging raw self. */
                if (!reach_walker_inspect_symbol_ex(w, dh, REACH_POS_EVAL, true))
                    return false;
                const Atom *sp = atom->expr.elems[1];
                const Atom *pat = atom->expr.elems[2];
                if (reach_atom_is_self_space(w->space, sp)) {
                    if (reach_match_pattern_is_concrete_data(pat, w->extra, 0u)) {
                        w->summary.reads_self_data = true;
                        reach_record_concrete_match_heads(&w->summary, pat, 0u);
                    } else {
                        w->summary.reads_raw_self = true;
                    }
                } else {
                    w->summary.mints_or_external = true;
                }
                for (CettaExprLen i = atom->expr.len; i > 1u; i--) {
                    if (!reach_walker_push_atom(
                            w, atom->expr.elems[i - 1u], REACH_POS_DATA))
                        return false;
                }
                continue;
            }
            if (dh == g_builtin_syms.unify && atom->expr.len == 5u) {
                if (!reach_walker_inspect_symbol_ex(w, dh, REACH_POS_EVAL, true))
                    return false;
                const Atom *first = atom->expr.elems[1];
                const Atom *pat = atom->expr.elems[2];
                if (reach_atom_is_self_space(w->space, first)) {
                    if (reach_match_pattern_is_concrete_data(pat, w->extra, 0u)) {
                        w->summary.reads_self_data = true;
                        reach_record_concrete_match_heads(&w->summary, pat, 0u);
                    } else {
                        w->summary.reads_raw_self = true;
                    }
                } else if (!first || first->kind == ATOM_VAR ||
                           (first->kind == ATOM_GROUNDED &&
                            first->ground.gkind == GV_SPACE) ||
                           (first->kind == ATOM_SYMBOL &&
                            symbol_bytes(g_symbols,
                                         atom_symbol_current_id(first))[0] == '&')) {
                    w->summary.mints_or_external = true;
                }
                for (CettaExprLen i = atom->expr.len; i > 1u; i--) {
                    if (!reach_walker_push_atom(
                            w, atom->expr.elems[i - 1u], REACH_POS_DATA))
                        return false;
                }
                continue;
            }
        }
        if (pos != REACH_POS_EVAL || !head_atom ||
            head_atom->kind != ATOM_SYMBOL) {
            if (pos == REACH_POS_EVAL &&
                (!head_atom || head_atom->kind != ATOM_SYMBOL)) {
                w->summary.has_computed_head = true;
            }
            uint32_t expr_children = 0u;
            for (CettaExprLen i = atom->expr.len; i > 0u; i--) {
                const Atom *c = atom->expr.elems[i - 1u];
                if (c && c->kind == ATOM_EXPR)
                    expr_children++;
                if (!reach_walker_push_atom(w, c, pos))
                    return false;
            }
            if (expr_children >= 2u)
                w->branching_exprs++;
            continue;
        }

        SymbolId h = atom_symbol_current_id(head_atom);
        bool is_plain_cached = (h == w->last_plain_expr_head);
        if (!is_plain_cached && w->clean_syms_ready) {
            ReachCleanSymSlot *slot =
                &w->clean_syms[(h * UINT32_C(2654435761)) &
                               (REACH_CLEAN_SYM_SLOTS - 1u)];
            if (slot->sym == h && (slot->flags & REACH_CLEAN_PLAIN_EXPR) != 0u) {
                w->last_plain_expr_head = h;
                is_plain_cached = true;
            }
        }
        if (is_plain_cached) {
            uint32_t expr_children = 0u;
            for (CettaExprLen i = atom->expr.len; i > 1u; i--) {
                const Atom *c = atom->expr.elems[i - 1u];
                if (c && c->kind == ATOM_EXPR)
                    expr_children++;
                if (!reach_walker_push_atom(w, c, REACH_POS_EVAL))
                    return false;
            }
            if (expr_children >= 2u)
                w->branching_exprs++;
            continue;
        }
        bool classified_space_read =
            (((h == g_builtin_syms.match ||
               h == g_builtin_syms.mork_match_syntax ||
               h == g_builtin_syms.eq_match) &&
              atom->expr.len >= 4u) ||
             (h == g_builtin_syms.unify && atom->expr.len == 5u) ||
             ((h == g_builtin_syms.get_atoms ||
               h == g_builtin_syms.mork_get_atoms_syntax) &&
              atom->expr.len >= 2u));
        if (!reach_walker_inspect_symbol_ex(
                w, h, REACH_POS_EVAL, classified_space_read))
            return false;

        if (reach_is_dynamic_apply_head(h, w->extra))
            w->summary.has_computed_head = true;

        /* Syntax containers: preserve symbol/data inspection without falsely
         * treating binding lists, pattern arms, or literal tuples as computed
         * heads. */
        if (h == g_builtin_syms.quote && atom->expr.len == 2u) {
            if (!reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_DATA))
                return false;
            continue;
        }
        if (h == g_builtin_syms.let && atom->expr.len == 4u) {
            if (!reach_walker_push_atom(w, atom->expr.elems[3], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, atom->expr.elems[2], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_DATA))
                return false;
            continue;
        }
        if (h == g_builtin_syms.let_star && atom->expr.len == 3u) {
            if (!reach_walker_push_atom(w, atom->expr.elems[2], REACH_POS_EVAL))
                return false;
            const Atom *binds = atom->expr.elems[1];
            if (binds && binds->kind == ATOM_EXPR) {
                for (CettaExprLen i = binds->expr.len; i > 0u; i--) {
                    const Atom *pair = binds->expr.elems[i - 1u];
                    if (pair && pair->kind == ATOM_EXPR && pair->expr.len == 2u) {
                        if (!reach_walker_push_atom(
                                w, pair->expr.elems[1], REACH_POS_EVAL) ||
                            !reach_walker_push_atom(
                                w, pair->expr.elems[0], REACH_POS_DATA))
                            return false;
                    } else if (!reach_walker_push_atom(w, pair, REACH_POS_DATA)) {
                        return false;
                    }
                }
            } else if (!reach_walker_push_atom(w, binds, REACH_POS_DATA)) {
                return false;
            }
            continue;
        }
        if (h == g_builtin_syms.chain && atom->expr.len == 4u) {
            if (!reach_walker_push_atom(w, atom->expr.elems[3], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, atom->expr.elems[2], REACH_POS_DATA) ||
                !reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_EVAL))
                return false;
            continue;
        }
        if ((h == g_builtin_syms.case_text || h == g_builtin_syms.switch_text ||
             h == g_builtin_syms.switch_minimal) &&
            atom->expr.len == 3u) {
            const Atom *arms = atom->expr.elems[2];
            if (arms && arms->kind == ATOM_EXPR) {
                for (CettaExprLen i = arms->expr.len; i > 0u; i--) {
                    const Atom *arm = arms->expr.elems[i - 1u];
                    if (arm && arm->kind == ATOM_EXPR && arm->expr.len == 2u) {
                        if (!reach_walker_push_atom(
                                w, arm->expr.elems[1], REACH_POS_EVAL) ||
                            !reach_walker_push_atom(
                                w, arm->expr.elems[0], REACH_POS_DATA))
                            return false;
                    } else if (!reach_walker_push_atom(w, arm, REACH_POS_DATA)) {
                        return false;
                    }
                }
            } else if (!reach_walker_push_atom(w, arms, REACH_POS_DATA)) {
                return false;
            }
            if (!reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_EVAL))
                return false;
            continue;
        }
        if ((h == g_builtin_syms.superpose || h == g_builtin_syms.hyperpose) &&
            atom->expr.len == 2u) {
            const Atom *alts = atom->expr.elems[1];
            if (alts && alts->kind == ATOM_EXPR) {
                for (CettaExprLen i = alts->expr.len; i > 0u; i--) {
                    if (!reach_walker_push_atom(
                            w, alts->expr.elems[i - 1u], REACH_POS_EVAL))
                        return false;
                }
            } else if (!reach_walker_push_atom(w, alts, REACH_POS_EVAL)) {
                return false;
            }
            continue;
        }
        if ((h == g_builtin_syms.sealed_text || h == w->extra->lambda_bar) &&
            atom->expr.len == 3u) {
            if (!reach_walker_push_atom(w, atom->expr.elems[2], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_DATA))
                return false;
            continue;
        }
        if ((h == g_builtin_syms.match ||
             h == g_builtin_syms.mork_match_syntax ||
             h == g_builtin_syms.eq_match) &&
            atom->expr.len >= 4u) {
            const Atom *sp = atom->expr.elems[1];
            const Atom *pat = atom->expr.elems[2];
            if (reach_atom_is_self_space(w->space, sp)) {
                if (reach_match_pattern_is_concrete_data(pat, w->extra, 0u)) {
                    w->summary.reads_self_data = true;
                    reach_record_concrete_match_heads(&w->summary, pat, 0u);
                } else {
                    w->summary.reads_raw_self = true;
                }
            } else {
                w->summary.mints_or_external = true;
            }
            for (CettaExprLen i = atom->expr.len; i > 3u; i--) {
                if (!reach_walker_push_atom(
                        w, atom->expr.elems[i - 1u], REACH_POS_EVAL))
                    return false;
            }
            if (!reach_walker_push_atom(w, pat, REACH_POS_DATA) ||
                !reach_walker_push_atom(w, sp, REACH_POS_EVAL))
                return false;
            continue;
        }
        if (h == g_builtin_syms.unify && atom->expr.len == 5u) {
            const Atom *first = atom->expr.elems[1];
            const Atom *pat = atom->expr.elems[2];
            if (reach_atom_is_self_space(w->space, first)) {
                if (reach_match_pattern_is_concrete_data(pat, w->extra, 0u)) {
                    w->summary.reads_self_data = true;
                    reach_record_concrete_match_heads(&w->summary, pat, 0u);
                } else {
                    w->summary.reads_raw_self = true;
                }
            } else if (!first || first->kind == ATOM_VAR ||
                       (first->kind == ATOM_GROUNDED &&
                        first->ground.gkind == GV_SPACE) ||
                       (first->kind == ATOM_SYMBOL &&
                        symbol_bytes(g_symbols,
                                     atom_symbol_current_id(first))[0] == '&')) {
                w->summary.mints_or_external = true;
            }
            if (!reach_walker_push_atom(w, atom->expr.elems[4], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, atom->expr.elems[3], REACH_POS_EVAL) ||
                !reach_walker_push_atom(w, pat, REACH_POS_DATA) ||
                !reach_walker_push_atom(w, first, REACH_POS_EVAL))
                return false;
            continue;
        }
        if ((h == g_builtin_syms.get_atoms ||
             h == g_builtin_syms.mork_get_atoms_syntax) &&
            atom->expr.len >= 2u) {
            const Atom *sp = atom->expr.elems[1];
            if (reach_atom_is_self_space(w->space, sp))
                w->summary.reads_raw_self = true;
            else
                w->summary.mints_or_external = true;
            for (CettaExprLen i = atom->expr.len; i > 1u; i--) {
                if (!reach_walker_push_atom(
                        w, atom->expr.elems[i - 1u], REACH_POS_EVAL))
                    return false;
            }
            continue;
        }
        if ((h == g_builtin_syms.add_atom || h == g_builtin_syms.add_atoms ||
             h == g_builtin_syms.add_atom_nodup ||
             h == g_builtin_syms.mork_add_atom ||
             h == g_builtin_syms.mork_add_atoms ||
             h == g_builtin_syms.add_reduct) &&
            atom->expr.len >= 3u) {
            const Atom *added = atom->expr.elems[2];
            bool may_add_theory = (h == g_builtin_syms.add_reduct) || !added ||
                                  added->kind == ATOM_VAR;
            if (!may_add_theory && added->kind == ATOM_EXPR &&
                added->expr.len > 0u) {
                const Atom *ah = added->expr.elems[0];
                if (!ah || ah->kind != ATOM_SYMBOL) {
                    may_add_theory = true;
                } else {
                    SymbolId ahs = atom_symbol_current_id(ah);
                    if (space_theory_is_theory_head(ahs) ||
                        ahs == w->extra->equals_w)
                        may_add_theory = true;
                }
            }
            if (may_add_theory)
                w->summary.mints_or_external = true;
            uint8_t arg_pos = (h == g_builtin_syms.add_reduct)
                ? REACH_POS_EVAL : REACH_POS_DATA;
            for (CettaExprLen i = atom->expr.len; i > 2u; i--) {
                if (!reach_walker_push_atom(
                        w, atom->expr.elems[i - 1u], arg_pos))
                    return false;
            }
            if (!reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_EVAL))
                return false;
            continue;
        }
        if ((h == g_builtin_syms.remove_atom ||
             h == g_builtin_syms.remove_all_atom ||
             h == g_builtin_syms.mork_remove_atom) &&
            atom->expr.len >= 3u) {
            for (CettaExprLen i = atom->expr.len; i > 2u; i--) {
                if (!reach_walker_push_atom(
                        w, atom->expr.elems[i - 1u], REACH_POS_DATA))
                    return false;
            }
            if (!reach_walker_push_atom(w, atom->expr.elems[1], REACH_POS_EVAL))
                return false;
            continue;
        }

        if (!reach_is_special_expr_head(h, w->extra)) {
            if (w->clean_syms_ready) {
                ReachCleanSymSlot *slot =
                    &w->clean_syms[(h * UINT32_C(2654435761)) &
                                   (REACH_CLEAN_SYM_SLOTS - 1u)];
                if (slot->sym == h)
                    slot->flags |= REACH_CLEAN_PLAIN_EXPR;
            }
            w->last_plain_expr_head = h;
        }
        uint32_t expr_children = 0u;
        for (CettaExprLen i = atom->expr.len; i > 1u; i--) {
            const Atom *c = atom->expr.elems[i - 1u];
            if (c && c->kind == ATOM_EXPR)
                expr_children++;
            if (!reach_walker_push_atom(w, c, REACH_POS_EVAL))
                return false;
        }
        if (expr_children >= 2u)
            w->branching_exprs++;
    }
    return true;
}

static bool reach_walker_expand_heads(ReachWalker *w, SymbolId root_head) {
    while (w->head_next < w->head_len) {
        SymbolId h = w->heads[w->head_next++];
        if (w->target->on_defined_head &&
            !w->target->on_defined_head(w->space, h, w->target->ctx)) {
            w->summary.static_result = SPACE_THEORY_REACH_YES;
            return false;
        }
        if (w->target->include_graded &&
            (w->graded_set
                 ? reach_graded_contains(w->graded_set, h)
                 : space_theory_head_has_graded_equation(w->space, h))) {
            w->summary.static_result = SPACE_THEORY_REACH_YES;
            return false;
        }
        SpaceEquationCursor cursor;
        if (!space_rule_cursor_init_view(
                w->space, h, w->plain_forms, w->target->include_graded,
                &cursor)) {
            w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
            return false;
        }
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step =
                space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            if (step != SPACE_EQUATION_CURSOR_ITEM) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            if (++w->eqs_visited > REACH_EQ_BUDGET) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            SpaceEquationOccurrence occ = {0};
            if (!space_rule_occurrence_resolve_view(
                    id, w->plain_forms, w->target->include_graded, &occ)) {
                w->summary.static_result = SPACE_THEORY_REACH_UNKNOWN;
                return false;
            }
            if (w->target->inspect_rule &&
                !w->target->inspect_rule(w->space, h, occ.equation,
                                         w->target->ctx)) {
                w->summary.static_result = SPACE_THEORY_REACH_YES;
                return false;
            }
            if (w->target->include_graded) {
                Atom *grade = NULL;
                if (space_equation_view(
                        occ.equation, true, NULL, NULL, &grade) &&
                    grade) {
                    w->summary.static_result = SPACE_THEORY_REACH_YES;
                    return false;
                }
            }
            if (h == root_head) {
                w->summary.is_defined = true;
                if (occ.lhs && occ.lhs->kind == ATOM_EXPR &&
                    occ.lhs->expr.len > 1u)
                    w->summary.arity_nonzero = true;
            }
            if (w->target->nonlinear_lhs_unknown &&
                reach_lhs_is_nonlinear(occ.lhs)) {
                w->summary.has_nonlinear_lhs = true;
            }
            if (w->target->walk_lhs && occ.lhs) {
                if (!reach_walker_push_atom(w, occ.lhs, REACH_POS_LHS))
                    return false;
            }
            if (occ.rhs) {
                if (!reach_walker_push_atom(w, occ.rhs, REACH_POS_EVAL))
                    return false;
            }
            if (!reach_walker_drain_atoms(w))
                return false;
        }
    }
    return true;
}

/* Per-head summary cache for graded (`=w`) and equational (`=e`) modes. */
typedef struct {
    SpaceTheoryToken token;
    uint64_t symbol_table_id;
    uint64_t equational_revision;
    ReachDepSnap dep_theory;
    unsigned admitted_forms;
    uint8_t mode;
    SymbolId head;
    ReachWalkSummary summary;
    bool valid;
} ReachHeadCacheSlot;

static _Thread_local ReachHeadCacheSlot g_reach_head_cache[REACH_HEAD_CACHE_SLOTS];

typedef struct {
    SpaceTheoryToken theory_token;
    SpaceReadToken read_token;
    uint64_t symbol_table_id;
    uint64_t equational_revision;
    ReachDepSnap dep_theory;
    ReachDepSnap dep_data;
    ReachFilterKey filter_key;
    uint64_t prefix_epoch;
    CettaIndex marked;
    CettaCount scanned_len;
    uint64_t universe_instance;
    uint64_t universe_epoch;
    unsigned admitted_forms;
    uint8_t mode;
    uint8_t result;
    bool plain_incremental;
    bool valid;
} ReachDataCacheSlot;

static _Thread_local ReachDataCacheSlot g_reach_data_cache[REACH_DATA_CACHE_SLOTS];
static _Thread_local uint32_t g_reach_data_next = 0u;

static bool reach_graded_match_sym(Space *space, SymbolId sym, void *ctx) {
    (void)space;
    return reach_graded_contains((const ReachGradedHeadSet *)ctx, sym);
}

static bool reach_eq_match_sym(Space *space, SymbolId sym, void *ctx) {
    (void)ctx;
    return space_alias_head_in_carrier_slow(space, sym);
}

static bool reach_eq_match_atom(Space *space, const Atom *atom, void *ctx) {
    (void)ctx;
    return space_alias_term_touches_carrier_slow(space, atom);
}

static uint32_t reach_head_cache_index(SymbolId head, unsigned forms,
                                       uint8_t mode) {
    uint32_t h = (uint32_t)head * UINT32_C(2654435761);
    h ^= (uint32_t)forms * UINT32_C(2246822519);
    h ^= (uint32_t)mode * UINT32_C(3266489917);
    return (h ^ (h >> 16)) & (REACH_HEAD_CACHE_SLOTS - 1u);
}

static ReachWalkSummary reach_head_summary_cached_with_set(
        Space *space, SymbolId head, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target,
        const ReachGradedHeadSet *graded_set) {
    uint64_t sym_id = symbol_table_instance_id(g_symbols);
    uint64_t eq_rev = space_equational_revision(space);
    ReachHeadCacheSlot *slot =
        &g_reach_head_cache[reach_head_cache_index(head, forms, mode)];
    if (slot->valid && slot->head == head && slot->mode == mode &&
        slot->admitted_forms == forms && slot->token.space == space &&
        slot->symbol_table_id == sym_id &&
        slot->equational_revision == eq_rev &&
        space_theory_token_is_current(slot->token) &&
        reach_dep_theory_matches(space, &slot->dep_theory)) {
        return slot->summary;
    }

    SpaceTheoryToken tok = space_theory_token(space);
    ReachDepSnap dep_theory;
    reach_dep_theory_capture(space, &dep_theory);
    bool cacheable = space_theory_token_cacheable(tok) && dep_theory.cacheable;

    ReachWalker w;
    reach_walker_init(&w, space, target, graded_set,
                      mode == REACH_MODE_GRADED, mode == REACH_MODE_EQUATIONAL);
    if (reach_walker_inspect_symbol(&w, head, REACH_POS_EVAL)) {
        (void)reach_walker_expand_heads(&w, head);
    }
    ReachWalkSummary result = w.summary;
    reach_walker_free(&w);

    if (cacheable && space_theory_token_is_current(tok) &&
        eq_rev == space_equational_revision(space)) {
        ReachDepSnap after_dep;
        reach_dep_theory_capture(space, &after_dep);
        if (reach_dep_snap_eq(&dep_theory, &after_dep)) {
            *slot = (ReachHeadCacheSlot){
                .token = tok,
                .symbol_table_id = sym_id,
                .equational_revision = eq_rev,
                .dep_theory = dep_theory,
                .admitted_forms = forms,
                .mode = mode,
                .head = head,
                .summary = result,
                .valid = true,
            };
        }
    }
    return result;
}

static ReachWalkSummary reach_head_summary_cached(Space *space, SymbolId head,
                                                  unsigned forms,
                                                  uint8_t mode,
                                                  const SpaceTheoryReachTarget *target) {
    const ReachGradedHeadSet *graded_set =
        (target && target->include_graded &&
         target->match_symbol == reach_graded_match_sym)
            ? (const ReachGradedHeadSet *)target->ctx
            : NULL;
    return reach_head_summary_cached_with_set(
        space, head, forms, mode, target, graded_set);
}

typedef struct {
    SymbolId slots[2048];
    uint32_t used;
    bool overflow;
} ReachSymSeen;

static bool reach_sym_seen_insert(ReachSymSeen *seen, SymbolId sym) {
    if (sym == SYMBOL_ID_NONE)
        return false;
    uint32_t mask = 2047u;
    for (uint32_t slot = space_theory_symbol_id_mix(sym) & mask;;
         slot = (slot + 1u) & mask) {
        if (seen->slots[slot] == sym)
            return false;
        if (seen->slots[slot] == SYMBOL_ID_NONE) {
            if (seen->used >= 1024u) {
                seen->overflow = true;
                return true;
            }
            seen->slots[slot] = sym;
            seen->used++;
            return true;
        }
    }
}

static bool reach_data_filter_accepts_head(const ReachWalkSummary *filter,
                                           SymbolId outer_head, bool is_open) {
    if (!filter || filter->match_heads_overflow || filter->match_head_count == 0u)
        return true;
    if (is_open)
        return true;
    if (outer_head == SYMBOL_ID_NONE)
        return false;
    for (uint8_t i = 0u; i < filter->match_head_count; i++) {
        if (filter->match_heads[i] == outer_head)
            return true;
    }
    return false;
}

static bool reach_data_filter_accepts_atom(const ReachWalkSummary *filter,
                                           const Atom *atom) {
    if (!filter || filter->match_heads_overflow || filter->match_head_count == 0u)
        return true;
    if (!atom)
        return false;
    if (atom_is_outer_open(atom))
        return true;
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        !atom->expr.elems[0] || atom->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    return reach_data_filter_accepts_head(
        filter, atom_symbol_current_id(atom->expr.elems[0]), false);
}

static SpaceTheoryReachResult reach_data_check_symbol(
        Space *space, SymbolId sym, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target, ReachSymSeen *seen) {
    if (!reach_sym_seen_insert(seen, sym))
        return SPACE_THEORY_REACH_NO;
    if (seen->overflow)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (reach_target_matches_symbol(space, sym, target))
        return SPACE_THEORY_REACH_YES;
    const ReachExtraSyms *extra = reach_extra_syms();
    if (target->include_graded && reach_is_weight_builtin(sym, extra))
        return SPACE_THEORY_REACH_YES;
    if (mode == REACH_MODE_EQUATIONAL && reach_is_eq_builtin(sym, extra))
        return SPACE_THEORY_REACH_YES;
    if (mode == REACH_MODE_GRADED &&
        (forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(space, sym))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (reach_symbol_is_executable_primitive(sym, extra)) {
        if (mode == REACH_MODE_EQUATIONAL && target->match_atom != NULL)
            return SPACE_THEORY_REACH_UNKNOWN;
        if (reach_is_pure_name_preserving_builtin(sym, extra)) {
            /* Safe in data unless also user-defined below. */
        } else if (reach_is_bool_returning_builtin(sym, extra)) {
            SymbolId bools[4] = {
                g_builtin_syms.true_text, g_builtin_syms.false_text,
                extra->true_lower, extra->false_lower,
            };
            for (int bi = 0; bi < 4; bi++) {
                SpaceTheoryReachResult br = reach_data_check_symbol(
                    space, bools[bi], forms, mode, target, seen);
                if (br != SPACE_THEORY_REACH_NO)
                    return br;
            }
        } else {
            return SPACE_THEORY_REACH_UNKNOWN;
        }
    }

    unsigned plain_forms = forms & ~CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    if ((plain_forms & CETTA_RULE_SYNTAX_FORMS) == 0u)
        plain_forms |= CETTA_RULE_SYNTAX_ORDINARY;
    bool defined = space_rules_may_match_known_head(space, sym, plain_forms) ||
                   (target->include_graded &&
                    space_theory_head_has_graded_equation(space, sym));
    if (!defined)
        return SPACE_THEORY_REACH_NO;

    ReachWalkSummary s;
    if (mode == REACH_MODE_GRADED || mode == REACH_MODE_EQUATIONAL) {
        s = reach_head_summary_cached(space, sym, forms, mode, target);
    } else {
        ReachWalker w;
        reach_walker_init(&w, space, target, NULL, false, false);
        if (reach_walker_inspect_symbol(&w, sym, REACH_POS_EVAL))
            (void)reach_walker_expand_heads(&w, sym);
        s = w.summary;
        reach_walker_free(&w);
    }
    if (s.static_result != SPACE_THEORY_REACH_NO || s.reads_self_data ||
        s.reads_raw_self || s.mints_or_external ||
        (target->nonlinear_lhs_unknown && s.has_nonlinear_lhs))
        return SPACE_THEORY_REACH_UNKNOWN;
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_data_scan_atom(
        Space *space, const Atom *atom, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target, ReachSymSeen *seen,
        uint32_t *nodes) {
    if (!atom)
        return SPACE_THEORY_REACH_NO;
    const Atom *stack[256];
    uint32_t sp = 0u;
    stack[sp++] = atom;
    while (sp > 0u) {
        const Atom *cur = stack[--sp];
        if (!cur)
            continue;
        if (++(*nodes) > REACH_DATA_NODE_BUDGET)
            return SPACE_THEORY_REACH_UNKNOWN;
        if (cur->kind == ATOM_SYMBOL) {
            SpaceTheoryReachResult r = reach_data_check_symbol(
                space, atom_symbol_current_id(cur), forms, mode, target, seen);
            if (r != SPACE_THEORY_REACH_NO)
                return r;
        } else if (cur->kind == ATOM_GROUNDED) {
            if (reach_target_matches_atom(space, cur, target))
                return SPACE_THEORY_REACH_YES;
        } else if (cur->kind == ATOM_EXPR) {
            if (cur->expr.len == 0u) {
                if (reach_target_matches_atom(space, cur, target))
                    return SPACE_THEORY_REACH_YES;
            } else {
                if (target->match_expr &&
                    target->match_expr(space, cur, false, target->ctx))
                    return SPACE_THEORY_REACH_YES;
                if (target->include_graded && space_match_where_grade(cur))
                    return SPACE_THEORY_REACH_YES;
                if (target->skip_expr &&
                    target->skip_expr(space, cur, target->ctx))
                    continue;
                for (CettaExprLen i = 0u; i < cur->expr.len; i++) {
                    if (sp >= 256u)
                        return SPACE_THEORY_REACH_UNKNOWN;
                    stack[sp++] = cur->expr.elems[i];
                }
            }
        }
    }
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_data_scan_native_id(
        Space *space, const TermUniverse *u, AtomId root_id, unsigned forms,
        uint8_t mode, const SpaceTheoryReachTarget *target,
        const ReachWalkSummary *filter, bool has_graded,
        SymbolId *last_ok_sym, ReachSymSeen *seen, uint32_t *nodes) {
    const CettaTermHdr *hdr = tu_hdr(u, root_id);
    if (!hdr) {
        Atom *atom = term_universe_get_atom(u, root_id);
        if (!atom ||
            space_theory_classify_atom(atom, NULL, NULL) !=
                SPACE_THEORY_ATOM_DATA)
            return SPACE_THEORY_REACH_NO;
        if (has_graded) {
            Atom *grade = NULL;
            if (space_equation_view(atom, true, NULL, NULL, &grade) && grade)
                return SPACE_THEORY_REACH_NO;
        }
        if (!reach_data_filter_accepts_atom(filter, atom))
            return SPACE_THEORY_REACH_NO;
        return reach_data_scan_atom(space, atom, forms, mode, target, seen,
                                    nodes);
    }

    bool has_concrete_filter =
        filter && !filter->match_heads_overflow && filter->match_head_count > 0u;
    bool known_plain_data = false;
    if (has_concrete_filter) {
        if (hdr->tag == ATOM_EXPR) {
            if (hdr->sym_or_head != SYMBOL_ID_NONE) {
                if (!reach_data_filter_accepts_head(
                        filter, hdr->sym_or_head, false))
                    return SPACE_THEORY_REACH_NO;
                /* Heads recorded by reach_match_pattern_is_concrete_data are
                 * never theory heads (=, :, =e, ...) or =w. */
                known_plain_data = true;
            }
        } else if (hdr->tag != ATOM_VAR) {
            return SPACE_THEORY_REACH_NO;
        }
    }

    if (!known_plain_data) {
        SymbolId target_head = SYMBOL_ID_NONE;
        bool is_open = false;
        if (space_theory_classify_header(u, root_id, hdr, &target_head,
                                         &is_open) != SPACE_THEORY_ATOM_DATA)
            return SPACE_THEORY_REACH_NO;
        if (has_graded && space_graded_equation_id(u, root_id))
            return SPACE_THEORY_REACH_NO;
        if (has_concrete_filter && !is_open) {
            if (hdr->tag != ATOM_EXPR ||
                !reach_data_filter_accepts_head(filter, target_head, false))
                return SPACE_THEORY_REACH_NO;
        }
    }

    if (target->match_atom || target->match_expr || target->skip_expr) {
        Atom *atom = term_universe_get_atom(u, root_id);
        return reach_data_scan_atom(space, atom, forms, mode, target, seen,
                                    nodes);
    }

    /* Fast TermUniverse header-only scan: skips grounded numbers, variables,
     * and repeats of already-checked data symbols without decoding Atoms. */
    if (hdr->tag == ATOM_GROUNDED || hdr->tag == ATOM_VAR)
        return SPACE_THEORY_REACH_NO;
    if (hdr->tag == ATOM_SYMBOL) {
        if (++(*nodes) > REACH_DATA_NODE_BUDGET)
            return SPACE_THEORY_REACH_UNKNOWN;
        if (hdr->sym_or_head != *last_ok_sym) {
            SpaceTheoryReachResult r = reach_data_check_symbol(
                space, hdr->sym_or_head, forms, mode, target, seen);
            if (r != SPACE_THEORY_REACH_NO)
                return r;
            *last_ok_sym = hdr->sym_or_head;
        }
        return SPACE_THEORY_REACH_NO;
    }

    AtomId stack[256];
    uint32_t sp = 0u;
    if (hdr->tag == ATOM_EXPR) {
        CettaExprLen arity = hdr->aux32 & CETTA_TERM_HDR_DATA_MASK;
        *nodes += arity + 1u;
        if (*nodes > REACH_DATA_NODE_BUDGET)
            return SPACE_THEORY_REACH_UNKNOWN;
        if (target->include_graded && arity == 5u &&
            hdr->sym_or_head == g_builtin_syms.match) {
            Atom *atom = term_universe_get_atom(u, root_id);
            if (atom && space_match_where_grade(atom))
                return SPACE_THEORY_REACH_YES;
        }
        CettaExprLen start = 0u;
        if (hdr->sym_or_head != SYMBOL_ID_NONE) {
            if (hdr->sym_or_head != *last_ok_sym) {
                SpaceTheoryReachResult r = reach_data_check_symbol(
                    space, hdr->sym_or_head, forms, mode, target, seen);
                if (r != SPACE_THEORY_REACH_NO)
                    return r;
                *last_ok_sym = hdr->sym_or_head;
            }
            start = 1u;
        }
        for (CettaExprLen i = start; i < arity; i++) {
            AtomId cid = tu_child_from_header(u, hdr, i);
            const CettaTermHdr *ch = tu_hdr(u, cid);
            if (!ch) {
                Atom *atom = term_universe_get_atom(u, cid);
                SpaceTheoryReachResult r = reach_data_scan_atom(
                    space, atom, forms, mode, target, seen, nodes);
                if (r != SPACE_THEORY_REACH_NO)
                    return r;
                continue;
            }
            if (ch->tag == ATOM_GROUNDED || ch->tag == ATOM_VAR)
                continue;
            if (ch->tag == ATOM_SYMBOL) {
                if (ch->sym_or_head != *last_ok_sym) {
                    SpaceTheoryReachResult r = reach_data_check_symbol(
                        space, ch->sym_or_head, forms, mode, target, seen);
                    if (r != SPACE_THEORY_REACH_NO)
                        return r;
                    *last_ok_sym = ch->sym_or_head;
                }
            } else if (ch->tag == ATOM_EXPR) {
                if (sp >= 256u)
                    return SPACE_THEORY_REACH_UNKNOWN;
                stack[sp++] = cid;
            }
        }
        if (sp == 0u)
            return SPACE_THEORY_REACH_NO;
    } else {
        stack[sp++] = root_id;
    }

    while (sp > 0u) {
        AtomId id = stack[--sp];
        if (++(*nodes) > REACH_DATA_NODE_BUDGET)
            return SPACE_THEORY_REACH_UNKNOWN;
        const CettaTermHdr *h = tu_hdr(u, id);
        if (!h) {
            Atom *atom = term_universe_get_atom(u, id);
            SpaceTheoryReachResult r = reach_data_scan_atom(
                space, atom, forms, mode, target, seen, nodes);
            if (r != SPACE_THEORY_REACH_NO)
                return r;
            continue;
        }
        if (h->tag == ATOM_SYMBOL) {
            if (h->sym_or_head != *last_ok_sym) {
                SpaceTheoryReachResult r = reach_data_check_symbol(
                    space, h->sym_or_head, forms, mode, target, seen);
                if (r != SPACE_THEORY_REACH_NO)
                    return r;
                *last_ok_sym = h->sym_or_head;
            }
        } else if (h->tag == ATOM_EXPR) {
            CettaExprLen arity = h->aux32 & CETTA_TERM_HDR_DATA_MASK;
            if (target->include_graded && arity == 5u &&
                h->sym_or_head == g_builtin_syms.match) {
                Atom *atom = term_universe_get_atom(u, id);
                if (atom && space_match_where_grade(atom))
                    return SPACE_THEORY_REACH_YES;
            }
            for (CettaExprLen i = 0u; i < arity; i++) {
                if (sp >= 256u)
                    return SPACE_THEORY_REACH_UNKNOWN;
                stack[sp++] = tu_child_from_header(u, h, i);
            }
        }
    }
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_data_scan_native_range(
        Space *root_space, const Space *member, CettaIndex from, CettaIndex to,
        unsigned forms, uint8_t mode, const SpaceTheoryReachTarget *target,
        const ReachWalkSummary *filter, ReachSymSeen *seen, uint32_t *nodes) {
    if (!member || from >= to)
        return SPACE_THEORY_REACH_NO;
    if ((uint64_t)(to - from) > REACH_DATA_ATOM_BUDGET)
        return SPACE_THEORY_REACH_UNKNOWN;
    const TermUniverse *u = member->native.universe;
    size_t width = cetta_atom_id_storage_width_bytes_from_bits(
        member->native.atom_id_width_bits);
    const uint64_t *marks = member->native.marked ? member->native.marks : NULL;
    bool has_graded = space_has_graded_equations(root_space);
    SymbolId last_ok_sym = SYMBOL_ID_NONE;
    for (CettaIndex idx = from; idx < to; idx++) {
        if (marks && idx < member->native.mark_occurrences &&
            ((marks[idx >> 6] >> (idx & 63u)) & 1u) != 0u)
            continue;
        AtomId id = cetta_atom_id_storage_load_bits(
            member->native.atom_ids + (size_t)idx * width,
            member->native.atom_id_width_bits);
        SpaceTheoryReachResult r = reach_data_scan_native_id(
            root_space, u, id, forms, mode, target, filter, has_graded,
            &last_ok_sym, seen, nodes);
        if (r != SPACE_THEORY_REACH_NO)
            return r;
    }
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_data_scan_uncached(
        Space *space, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target,
        const ReachWalkSummary *filter) {
    ReachSymSeen seen = {0};
    uint32_t nodes = 0u;
    if (space_theory_supports_native_data_scan(space)) {
        SpaceTheoryReachResult r = reach_data_scan_native_range(
            space, space, 0u, space->native.len, forms, mode, target, filter,
            &seen, &nodes);
        if (r != SPACE_THEORY_REACH_NO)
            return r;
        uint32_t dep_count = space_dependency_count(space);
        for (uint32_t d = 0u; d < dep_count; d++) {
            const Space *dep = space_dependency_at(space, d);
            if (!dep)
                continue;
            if (space_theory_supports_native_data_scan(dep) &&
                dep->native.marked == 0u &&
                dep->imported_len <= dep->native.len) {
                r = reach_data_scan_native_range(
                    space, dep, dep->imported_len, dep->native.len, forms, mode,
                    target, filter, &seen, &nodes);
            } else {
                CettaIndex begin = space_imported_length(dep);
                CettaCount total = space_length64(dep);
                if (total > begin &&
                    (uint64_t)(total - begin) > REACH_DATA_ATOM_BUDGET)
                    return SPACE_THEORY_REACH_UNKNOWN;
                for (CettaIndex i = begin; i < total; i++) {
                    Atom *atom = space_get_at64(dep, i);
                    if (!atom ||
                        space_theory_classify_atom(atom, NULL, NULL) !=
                            SPACE_THEORY_ATOM_DATA)
                        continue;
                    Atom *grade = NULL;
                    if (space_equation_view(atom, true, NULL, NULL, &grade) &&
                        grade)
                        continue;
                    if (!reach_data_filter_accepts_atom(filter, atom))
                        continue;
                    r = reach_data_scan_atom(
                        space, atom, forms, mode, target, &seen, &nodes);
                    if (r != SPACE_THEORY_REACH_NO)
                        return r;
                }
            }
            if (r != SPACE_THEORY_REACH_NO)
                return r;
        }
        return SPACE_THEORY_REACH_NO;
    }

    CettaCount total = space_view_length64(space);
    if (total > REACH_DATA_ATOM_BUDGET)
        return SPACE_THEORY_REACH_UNKNOWN;
    for (CettaIndex i = 0u; i < total; i++) {
        Atom *atom = space_view_get_at64(space, i);
        if (!atom ||
            space_theory_classify_atom(atom, NULL, NULL) !=
                SPACE_THEORY_ATOM_DATA)
            continue;
        Atom *grade = NULL;
        if (space_equation_view(atom, true, NULL, NULL, &grade) && grade)
            continue;
        if (!reach_data_filter_accepts_atom(filter, atom))
            continue;
        SpaceTheoryReachResult r = reach_data_scan_atom(
            space, atom, forms, mode, target, &seen, &nodes);
        if (r != SPACE_THEORY_REACH_NO)
            return r;
    }
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_data_scan_cached(
        Space *space, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target,
        const ReachWalkSummary *filter) {
    SpaceTheoryToken ttok = space_theory_token(space);
    SpaceReadToken rtok = space_read_token(space);
    uint64_t sym_id = symbol_table_instance_id(g_symbols);
    uint64_t eq_rev = space_equational_revision(space);
    ReachDepSnap dep_theory;
    ReachDepSnap dep_data;
    ReachFilterKey filter_key;
    reach_dep_theory_capture(space, &dep_theory);
    reach_dep_data_capture(space, &dep_data);
    reach_filter_key_capture(filter, &filter_key);
    bool cacheable = space_theory_token_cacheable(ttok) &&
                     dep_theory.cacheable && dep_data.cacheable;
    bool plain_no_deps = space_theory_supports_native_data_scan(space) &&
                         space_dependency_count(space) == 0u;
    ReachDataCacheSlot *hit = NULL;
    if (cacheable) {
        for (uint32_t i = 0u; i < REACH_DATA_CACHE_SLOTS; i++) {
            ReachDataCacheSlot *slot = &g_reach_data_cache[i];
            if (!slot->valid || slot->mode != mode ||
                slot->admitted_forms != forms ||
                slot->symbol_table_id != sym_id ||
                slot->equational_revision != eq_rev ||
                !space_theory_token_eq(slot->theory_token, ttok) ||
                !reach_dep_snap_eq(&slot->dep_theory, &dep_theory) ||
                !reach_filter_key_eq(&slot->filter_key, &filter_key))
                continue;
            if (reach_dep_snap_eq(&slot->dep_data, &dep_data) &&
                space_read_token_unmoved(slot->read_token, space))
                return (SpaceTheoryReachResult)slot->result;
            if (plain_no_deps && slot->plain_incremental &&
                slot->prefix_epoch == space_prefix_epoch(space) &&
                slot->marked == space->native.marked &&
                slot->universe_instance == space->native.universe->instance_id &&
                slot->universe_epoch == space->native.universe->storage_epoch &&
                slot->scanned_len <= space->native.len) {
                hit = slot;
                break;
            }
        }
    }

    if (hit) {
        if (hit->result != SPACE_THEORY_REACH_NO) {
            hit->read_token = rtok;
            hit->scanned_len = space->native.len;
            return (SpaceTheoryReachResult)hit->result;
        }
        ReachSymSeen seen = {0};
        uint32_t nodes = 0u;
        SpaceTheoryReachResult delta = reach_data_scan_native_range(
            space, space, hit->scanned_len, space->native.len, forms, mode,
            target, filter, &seen, &nodes);
        if (space_read_token_unmoved(rtok, space)) {
            hit->read_token = rtok;
            hit->scanned_len = space->native.len;
            hit->result = (uint8_t)delta;
        }
        return delta;
    }

    SpaceTheoryReachResult r = reach_data_scan_uncached(space, forms, mode,
                                                        target, filter);
    if (cacheable && space_theory_token_is_current(ttok) &&
        space_read_token_unmoved(rtok, space) &&
        eq_rev == space_equational_revision(space)) {
        ReachDepSnap after_theory;
        ReachDepSnap after_data;
        reach_dep_theory_capture(space, &after_theory);
        reach_dep_data_capture(space, &after_data);
        if (reach_dep_snap_eq(&dep_theory, &after_theory) &&
            reach_dep_snap_eq(&dep_data, &after_data)) {
            ReachDataCacheSlot *slot =
                &g_reach_data_cache[g_reach_data_next++ % REACH_DATA_CACHE_SLOTS];
            *slot = (ReachDataCacheSlot){
                .theory_token = ttok,
                .read_token = rtok,
                .symbol_table_id = sym_id,
                .equational_revision = eq_rev,
                .dep_theory = dep_theory,
                .dep_data = dep_data,
                .filter_key = filter_key,
                .prefix_epoch = plain_no_deps ? space_prefix_epoch(space) : 0u,
                .marked = plain_no_deps ? space->native.marked : 0u,
                .scanned_len = plain_no_deps ? space->native.len : 0u,
                .universe_instance =
                    plain_no_deps ? space->native.universe->instance_id : 0u,
                .universe_epoch =
                    plain_no_deps ? space->native.universe->storage_epoch : 0u,
                .admitted_forms = forms,
                .mode = mode,
                .result = (uint8_t)r,
                .plain_incremental = plain_no_deps,
                .valid = true,
            };
        }
    }
    return r;
}

SpaceTheoryReachResult space_theory_term_reaches(
        Space *space, const Atom *term, const SpaceTheoryReachTarget *target) {
    if (!space || !term || !target)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;
    ReachGradedHeadSet scratch;
    const ReachGradedHeadSet *graded_set = NULL;
    if (target->include_graded && space_has_graded_equations(space)) {
        graded_set = reach_graded_get(space, &scratch);
        if (graded_set->has_unnamed || graded_set->overflow)
            return SPACE_THEORY_REACH_UNKNOWN;
    }

    ReachWalker w;
    reach_walker_init(&w, space, target, graded_set, false, false);
    if (reach_walker_push_atom(&w, term, REACH_POS_EVAL) &&
        reach_walker_drain_atoms(&w)) {
        (void)reach_walker_expand_heads(&w, SYMBOL_ID_NONE);
    }
    ReachWalkSummary s = w.summary;
    unsigned forms = w.forms;
    reach_walker_free(&w);

    if (s.static_result != SPACE_THEORY_REACH_NO)
        return (SpaceTheoryReachResult)s.static_result;
    if (!target->allow_dynamic_calls && atom_has_vars(term) && s.has_computed_head)
        return SPACE_THEORY_REACH_UNKNOWN;
    bool need_dynamic =
        (!target->allow_dynamic_calls && s.has_computed_head) ||
        target->check_data_on_match;
    if (need_dynamic &&
        (s.reads_raw_self ||
         (!target->allow_dynamic_calls && s.mints_or_external)))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (need_dynamic && s.reads_self_data) {
        SpaceTheoryReachResult dr = reach_data_scan_uncached(
            space, forms, REACH_MODE_CUSTOM, target, &s);
        if (dr != SPACE_THEORY_REACH_NO)
            return SPACE_THEORY_REACH_UNKNOWN;
    }
    return SPACE_THEORY_REACH_NO;
}

SpaceTheoryReachResult space_theory_head_reaches(
        Space *space, SymbolId head, const SpaceTheoryReachTarget *target) {
    if (!space || head == SYMBOL_ID_NONE || !target)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;
    ReachGradedHeadSet scratch;
    const ReachGradedHeadSet *graded_set = NULL;
    if (target->include_graded && space_has_graded_equations(space)) {
        graded_set = reach_graded_get(space, &scratch);
        if (graded_set->has_unnamed || graded_set->overflow)
            return SPACE_THEORY_REACH_UNKNOWN;
    }

    ReachWalker w;
    reach_walker_init(&w, space, target, graded_set, false, false);
    if (reach_walker_inspect_symbol(&w, head, REACH_POS_EVAL)) {
        (void)reach_walker_expand_heads(&w, head);
    }
    ReachWalkSummary s = w.summary;
    unsigned forms = w.forms;
    reach_walker_free(&w);

    if (s.static_result != SPACE_THEORY_REACH_NO)
        return (SpaceTheoryReachResult)s.static_result;
    if (target->nonlinear_lhs_unknown && s.has_nonlinear_lhs)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (!target->allow_dynamic_calls && s.has_computed_head && s.arity_nonzero)
        return SPACE_THEORY_REACH_UNKNOWN;
    bool need_dynamic =
        (!target->allow_dynamic_calls && s.has_computed_head) ||
        target->check_data_on_match;
    if (need_dynamic &&
        (s.reads_raw_self ||
         (!target->allow_dynamic_calls && s.mints_or_external)))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (need_dynamic && s.reads_self_data) {
        SpaceTheoryReachResult dr = reach_data_scan_uncached(
            space, forms, REACH_MODE_CUSTOM, target, &s);
        if (dr != SPACE_THEORY_REACH_NO)
            return SPACE_THEORY_REACH_UNKNOWN;
    }
    return SPACE_THEORY_REACH_NO;
}

/* Walk a concrete term using the per-head summary cache for `mode` (`GRADED`
 * or `EQUATIONAL`) instead of re-expanding equations of every head on each
 * call. */
static SpaceTheoryReachResult reach_term_with_head_cache(
        Space *space, const Atom *term, unsigned forms, uint8_t mode,
        const SpaceTheoryReachTarget *target,
        const ReachGradedHeadSet *graded_set) {
    ReachWalker w;
    reach_walker_init(&w, space, target, graded_set, mode == REACH_MODE_GRADED,
                      mode == REACH_MODE_EQUATIONAL);
    if (!reach_walker_push_atom(&w, term, REACH_POS_EVAL) ||
        !reach_walker_drain_atoms(&w)) {
        SpaceTheoryReachResult res =
            (SpaceTheoryReachResult)w.summary.static_result;
        reach_walker_free(&w);
        return res;
    }

    ReachWalkSummary acc = w.summary;
    for (uint32_t i = 0u; i < w.head_len; i++) {
        ReachWalkSummary hs = reach_head_summary_cached_with_set(
            space, w.heads[i], forms, mode, target, graded_set);
        if (hs.static_result != SPACE_THEORY_REACH_NO) {
            reach_walker_free(&w);
            return (SpaceTheoryReachResult)hs.static_result;
        }
        acc.has_computed_head |= hs.has_computed_head;
        acc.reads_self_data |= hs.reads_self_data;
        acc.reads_raw_self |= hs.reads_raw_self;
        acc.mints_or_external |= hs.mints_or_external;
        acc.uses_executable_primitive |= hs.uses_executable_primitive;
        acc.has_nonlinear_lhs |= hs.has_nonlinear_lhs;
        reach_summary_merge_match_heads(&acc, &hs);
    }
    reach_walker_free(&w);

    if (mode == REACH_MODE_EQUATIONAL && target->match_atom != NULL &&
        (acc.uses_executable_primitive || acc.has_nonlinear_lhs ||
         acc.has_computed_head || acc.reads_self_data ||
         acc.reads_raw_self || acc.mints_or_external))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (atom_has_vars(term) &&
        (acc.has_computed_head ||
         (mode == REACH_MODE_EQUATIONAL && acc.has_nonlinear_lhs)))
        return SPACE_THEORY_REACH_UNKNOWN;
    bool need_dynamic = acc.has_computed_head || target->check_data_on_match;
    if (need_dynamic && (acc.reads_raw_self || acc.mints_or_external))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (need_dynamic && acc.reads_self_data) {
        SpaceTheoryReachResult dr =
            reach_data_scan_cached(space, forms, mode, target, &acc);
        if (dr != SPACE_THEORY_REACH_NO)
            return SPACE_THEORY_REACH_UNKNOWN;
    }
    return SPACE_THEORY_REACH_NO;
}

static SpaceTheoryReachResult reach_head_graded_with_set(
        Space *space, SymbolId head, unsigned forms,
        const ReachGradedHeadSet *set, bool from_head_api, bool term_has_vars) {
    const ReachExtraSyms *ex = reach_extra_syms();
    if (reach_graded_contains(set, head) || reach_is_weight_builtin(head, ex))
        return SPACE_THEORY_REACH_YES;
    if ((forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(space, head))
        return SPACE_THEORY_REACH_UNKNOWN;
    unsigned plain_forms = forms & ~CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    if ((plain_forms & CETTA_RULE_SYNTAX_FORMS) == 0u)
        plain_forms |= CETTA_RULE_SYNTAX_ORDINARY;
    if (!space_rules_may_match_known_head(space, head, plain_forms)) {
        if (!reach_symbol_is_executable_primitive(head, ex) ||
            reach_is_pure_name_preserving_builtin(head, ex))
            return SPACE_THEORY_REACH_NO;
    }
    SpaceTheoryReachTarget target = {
        .match_symbol = reach_graded_match_sym,
        .ctx = (void *)set,
        .admitted_rule_forms = forms,
        .include_graded = true,
        .walk_lhs = false,
        .nonlinear_lhs_unknown = false,
        .check_data_on_match = (forms & CETTA_RULE_SYNTAX_NAMED_HEAD) == 0u,
    };
    ReachWalkSummary hs = reach_head_summary_cached_with_set(
        space, head, forms, REACH_MODE_GRADED, &target, set);
    if (hs.static_result != SPACE_THEORY_REACH_NO)
        return (SpaceTheoryReachResult)hs.static_result;
    if (hs.has_computed_head &&
        (from_head_api ? hs.arity_nonzero : term_has_vars))
        return SPACE_THEORY_REACH_UNKNOWN;
    bool need_dynamic = hs.has_computed_head || target.check_data_on_match;
    if (need_dynamic && (hs.reads_raw_self || hs.mints_or_external))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (need_dynamic && hs.reads_self_data) {
        SpaceTheoryReachResult dr = reach_data_scan_cached(
            space, forms, REACH_MODE_GRADED, &target, &hs);
        if (dr != SPACE_THEORY_REACH_NO)
            return SPACE_THEORY_REACH_UNKNOWN;
    }
    return SPACE_THEORY_REACH_NO;
}

SpaceTheoryReachResult space_theory_head_reaches_graded(
        Space *space, SymbolId head, unsigned admitted_rule_forms) {
    if (!space || head == SYMBOL_ID_NONE)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (!space_has_graded_equations(space))
        return SPACE_THEORY_REACH_NO;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;
    ReachGradedHeadSet scratch;
    const ReachGradedHeadSet *set = reach_graded_get(space, &scratch);
    if (set->has_unnamed || set->overflow)
        return SPACE_THEORY_REACH_UNKNOWN;
    unsigned forms = admitted_rule_forms != 0u
        ? admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY;
    return reach_head_graded_with_set(space, head, forms, set, true, false);
}

SpaceTheoryReachResult space_theory_term_reaches_graded(
        Space *space, const Atom *term, unsigned admitted_rule_forms) {
    if (!space || !term)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (!space_has_graded_equations(space))
        return SPACE_THEORY_REACH_NO;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;

    ReachGradedHeadSet scratch;
    const ReachGradedHeadSet *set = reach_graded_get(space, &scratch);
    if (set->has_unnamed || set->overflow)
        return SPACE_THEORY_REACH_UNKNOWN;

    unsigned forms = admitted_rule_forms != 0u
        ? admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY;
    if (term->kind == ATOM_EXPR && term->expr.len >= 1u &&
        term->expr.elems[0] && term->expr.elems[0]->kind == ATOM_SYMBOL) {
        bool simple_operands = true;
        for (CettaExprLen i = 1u; i < term->expr.len; i++) {
            const Atom *c = term->expr.elems[i];
            if (c && c->kind != ATOM_VAR && c->kind != ATOM_GROUNDED) {
                simple_operands = false;
                break;
            }
        }
        if (simple_operands) {
            SymbolId h = atom_symbol_current_id(term->expr.elems[0]);
            const ReachExtraSyms *ex = reach_extra_syms();
            if (!reach_is_dynamic_apply_head(h, ex) &&
                !reach_is_special_expr_head(h, ex)) {
                return reach_head_graded_with_set(
                    space, h, forms, set, false, atom_has_vars(term));
            }
        }
    }
    SpaceTheoryReachTarget target = {
        .match_symbol = reach_graded_match_sym,
        .ctx = (void *)set,
        .admitted_rule_forms = forms,
        .include_graded = true,
        .walk_lhs = false,
        .nonlinear_lhs_unknown = false,
        .check_data_on_match = (forms & CETTA_RULE_SYNTAX_NAMED_HEAD) == 0u,
    };
    return reach_term_with_head_cache(
        space, term, forms, REACH_MODE_GRADED, &target, set);
}

SpaceTheoryReachResult space_theory_head_reaches_equational(
        Space *space, SymbolId head, unsigned admitted_rule_forms) {
    if (!space || head == SYMBOL_ID_NONE)
        return SPACE_THEORY_REACH_UNKNOWN;
    unsigned forms = admitted_rule_forms != 0u
        ? admitted_rule_forms
        : (CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS);
    if (!(forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) ||
        !space_may_have_equational_aliases(space) ||
        !space_has_active_equations_slow(space))
        return SPACE_THEORY_REACH_NO;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (space_alias_head_in_carrier_slow(space, head))
        return SPACE_THEORY_REACH_YES;

    bool has_non_sym = space_alias_has_non_symbol_carrier(space);
    SpaceTheoryReachTarget target = {
        .match_symbol = reach_eq_match_sym,
        .match_atom = has_non_sym ? reach_eq_match_atom : NULL,
        .admitted_rule_forms = forms,
        .include_graded = false,
        .walk_lhs = true,
        .nonlinear_lhs_unknown = true,
        .check_data_on_match = true,
    };
    ReachWalkSummary s = reach_head_summary_cached(
        space, head, forms, REACH_MODE_EQUATIONAL, &target);
    if (s.static_result != SPACE_THEORY_REACH_NO)
        return (SpaceTheoryReachResult)s.static_result;
    if (has_non_sym &&
        (s.uses_executable_primitive || s.has_nonlinear_lhs ||
         s.has_computed_head || s.reads_self_data ||
         s.reads_raw_self || s.mints_or_external))
        return SPACE_THEORY_REACH_UNKNOWN;
    if (s.has_nonlinear_lhs)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (s.has_computed_head && s.arity_nonzero)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (s.reads_raw_self || s.mints_or_external)
        return SPACE_THEORY_REACH_UNKNOWN;
    if (s.reads_self_data) {
        SpaceTheoryReachResult dr = reach_data_scan_cached(
            space, forms, REACH_MODE_EQUATIONAL, &target, &s);
        if (dr != SPACE_THEORY_REACH_NO)
            return SPACE_THEORY_REACH_UNKNOWN;
    }
    return SPACE_THEORY_REACH_NO;
}

SpaceTheoryReachResult space_theory_term_reaches_equational(
        Space *space, const Atom *term, unsigned admitted_rule_forms) {
    if (!space || !term)
        return SPACE_THEORY_REACH_UNKNOWN;
    unsigned forms = admitted_rule_forms != 0u
        ? admitted_rule_forms
        : (CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS);
    if (!(forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) ||
        !space_may_have_equational_aliases(space) ||
        !space_has_active_equations_slow(space))
        return SPACE_THEORY_REACH_NO;
    if (space_equations_may_match_unnamed_head(space))
        return SPACE_THEORY_REACH_UNKNOWN;

    bool has_non_sym = space_alias_has_non_symbol_carrier(space);
    SpaceTheoryReachTarget target = {
        .match_symbol = reach_eq_match_sym,
        .match_atom = has_non_sym ? reach_eq_match_atom : NULL,
        .admitted_rule_forms = forms,
        .include_graded = false,
        .walk_lhs = true,
        .nonlinear_lhs_unknown = true,
        .check_data_on_match = true,
    };
    return reach_term_with_head_cache(
        space, term, forms, REACH_MODE_EQUATIONAL, &target, NULL);
}
