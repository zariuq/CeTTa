#include "abt.h"
#include "abt_places.h"
#include "atom_blob.h"

#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef CETTA_NO_STDLIB
#include "abt_default_signatures_blob.h"
#endif

#ifndef CETTA_ABT_MUTATION
#define CETTA_ABT_MUTATION 0
#endif

/* Mutation ids used only by the destructive test target.
   1: subst without lifting under binders
   2: subst without decrementing higher indices
   3: shift without increasing cutoff under binders
   4: shift cutoff off by one
   5: Pi codomain does not bind
   6: Lam body does not bind
   7: App argument spuriously binds
   8: ArgsCons head spuriously binds
   9: Case body spuriously binds
  10: structurally duplicate fields are admitted
  11: BindPi codomain does not bind
  12: incomplete BindFields defaults missing fields to depth zero
  13: Bind1 accepts an undeclared field
  14: a negative field depth defaults to zero
  15: duplicate head/arity declarations are admitted
  16: a failed signature-set admission does not roll back
  17: open/close accept a loose canonical replacement/name
  18: transformed DAG memoization ignores binder depth
  19: named readback reverses de Bruijn index/level conversion
  20: named parsing ignores declared field depth
  21: named readback does not avoid free-name capture
  22: named parsing admits duplicate binders
  23: bind does not close the selected name
  24: negative shift ignores the cutoff when checking underflow
  25: telescope declarations are not in scope of earlier declarations
  26: pattern names are not bound in the pattern's scope
  27: substitution does not rename a capturing binder
  28: substitution replaces occurrences shadowed by a binder
  29: named alpha equality compares binder names
  30: an (Each field position) scope does not bind
  31: binders renamed apart may repeat an earlier binder's name
  32: a parameter span reverses replacement order
  33: a parameter span ignores its inner binders
  34: a parameter span does not lower outer indices */

/* A failure after refused memory says nothing about the terms. */
static bool abt_memory_refused(void) {
    return cetta_native_memory_failed && cetta_native_memory_failed();
}

/* Room for twice as many items, which first leave their inline storage.
 * NULL without memory, and then the items are where they were. */
static void *abt_grow(void *items, const void *inline_items, size_t len,
                      size_t *cap, size_t item_size) {
    if (*cap > SIZE_MAX / 2u / item_size) return NULL;
    size_t bytes = *cap * 2u * item_size;
    void *next = items == inline_items
        ? cetta_malloc(bytes) : cetta_realloc(items, bytes);
    if (!next) return NULL;
    if (items == inline_items) memcpy(next, inline_items, len * item_size);
    *cap *= 2u;
    return next;
}

void abt_signature_init(AbtSignature *signature) {
    signature->entries = NULL;
    signature->len = 0;
    signature->cap = 0;
    signature->in_term_binders = 0;
    signature->names = NULL;
    signature->names_len = 0;
    signature->names_cap = 0;
}

static void abt_entry_release(AbtSignatureEntry *entry) {
    free(entry->depths);
    free(entry->prefix);
    free(entry->scoped);
    free(entry->each);
    free(entry->annotation_prefix);
    entry->depths = NULL;
    entry->prefix = NULL;
    entry->scoped = NULL;
    entry->each = NULL;
    entry->annotation_prefix = NULL;
}

void abt_signature_free(AbtSignature *signature) {
    if (!signature) return;
    for (uint32_t i = 0; i < signature->len; i++)
        abt_entry_release(&signature->entries[i]);
    free(signature->entries);
    for (uint32_t i = 0; i < signature->names_len; i++)
        free(signature->names[i].prefix);
    free(signature->names);
    abt_signature_init(signature);
}

static void abt_signature_truncate(AbtSignature *signature, uint32_t len) {
    assert(signature && len <= signature->len);
    while (signature->len > len) {
        AbtSignatureEntry *entry = &signature->entries[--signature->len];
        if (entry->kind != ABT_ENTRY_FIXED) signature->in_term_binders--;
        abt_entry_release(entry);
    }
}

const AbtSignatureEntry *abt_signature_lookup(const AbtSignature *signature,
                                              SymbolId head,
                                              uint32_t arity) {
    if (!signature) return NULL;
    for (uint32_t i = 0; i < signature->len; i++) {
        const AbtSignatureEntry *entry = &signature->entries[i];
        if (entry->kind == ABT_ENTRY_FIXED && entry->head == head &&
            entry->arity == arity)
            return entry;
    }
    return NULL;
}

static bool abt_entries_overlap(const AbtSignatureEntry *left,
                                const AbtSignatureEntry *right);

/* Room for one more entry. */
static bool abt_signature_reserve(AbtSignature *signature) {
    if (signature->len < signature->cap) return true;
    uint32_t next_cap = signature->cap ? signature->cap * 2u : 16u;
    if (next_cap < signature->cap ||
        (size_t)next_cap > SIZE_MAX / sizeof(*signature->entries))
        return false;
    AbtSignatureEntry *next = cetta_realloc(
        signature->entries, sizeof(*next) * (size_t)next_cap);
    if (!next) return false;
    signature->entries = next;
    signature->cap = next_cap;
    return true;
}

bool abt_signature_add_fixed(AbtSignature *signature, SymbolId head,
                             uint32_t arity, const uint32_t *depths) {
    if (!signature || head == SYMBOL_ID_NONE || (arity > 0u && !depths) ||
        (CETTA_ABT_MUTATION != 15 &&
         abt_signature_lookup(signature, head, arity)))
        return false;
    AbtSignatureEntry probe;
    memset(&probe, 0, sizeof(probe));
    probe.head = head;
    probe.arity = arity;
    probe.prefix_len = 1u;
    for (uint32_t i = 0; i < signature->len; i++)
        if (signature->entries[i].kind != ABT_ENTRY_FIXED &&
            abt_entries_overlap(&signature->entries[i], &probe))
            return false;
    if (!abt_signature_reserve(signature)) return false;
    AbtSignatureEntry *entry = &signature->entries[signature->len];
    memset(entry, 0, sizeof(*entry));
    entry->kind = ABT_ENTRY_FIXED;
    entry->prefix_len = 1u;
    entry->head = head;
    entry->arity = arity;
    entry->depths = arity
        ? cetta_malloc(sizeof(*entry->depths) * (size_t)arity) : NULL;
    if (arity && !entry->depths) return false;
    if (arity)
        memcpy(entry->depths, depths, sizeof(*entry->depths) * (size_t)arity);
    signature->len++;
    return true;
}

#ifndef CETTA_NO_STDLIB
static bool abt_default_equation(Atom *atom, Atom **set_out) {
    if (!atom || !set_out || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u ||
        !atom_is_symbol(atom->expr.elems[0], "="))
        return false;
    Atom *lhs = atom->expr.elems[1];
    Atom *set = atom->expr.elems[2];
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != 1u ||
        !atom_is_symbol(lhs->expr.elems[0], "abt-default-signatures") ||
        !set || set->kind != ATOM_EXPR || set->expr.len == 0u ||
        !atom_is_symbol(set->expr.elems[0], "AbtSignatures"))
        return false;
    *set_out = set;
    return true;
}
#endif

Atom *abt_default_signature_set(Arena *arena) {
#ifdef CETTA_NO_STDLIB
    (void)arena;
    return NULL;
#else
    AtomBlobStatus status = ATOM_BLOB_OK;
    Atom *equation = atom_blob_decode_single_ground(
        arena, ABT_DEFAULT_SIGNATURES_BLOB,
        ABT_DEFAULT_SIGNATURES_BLOB_LEN, &status);
    Atom *set = NULL;
    return status == ATOM_BLOB_OK && abt_default_equation(equation, &set)
        ? set : NULL;
#endif
}

static bool abt_mutate_default_depth(AbtSignature *signature,
                                     const char *head_name,
                                     uint32_t arity, uint32_t field,
                                     uint32_t depth) {
    if (!signature || field >= arity) return false;
    SymbolId head = symbol_intern_cstr(g_symbols, head_name);
    for (uint32_t i = 0; i < signature->len; i++) {
        AbtSignatureEntry *entry = &signature->entries[i];
        if (entry->head == head && entry->arity == arity) {
            entry->depths[field] = depth;
            return true;
        }
    }
    return false;
}

bool abt_signature_add_defaults(AbtSignature *signature, Arena *arena) {
    uint32_t original_len = signature ? signature->len : 0u;
    Atom *set = arena ? abt_default_signature_set(arena) : NULL;
    bool ok = signature && set && abt_signature_add_set(signature, set);
    if (ok && CETTA_ABT_MUTATION == 5)
        ok = abt_mutate_default_depth(signature, "Pi", 2u, 1u, 0u);
    if (ok && CETTA_ABT_MUTATION == 6)
        ok = abt_mutate_default_depth(signature, "Lam", 2u, 1u, 0u);
    if (ok && CETTA_ABT_MUTATION == 7)
        ok = abt_mutate_default_depth(signature, "App", 2u, 1u, 1u);
    if (ok && CETTA_ABT_MUTATION == 8)
        ok = abt_mutate_default_depth(signature, "ArgsCons", 2u, 0u, 1u);
    if (ok && CETTA_ABT_MUTATION == 9)
        ok = abt_mutate_default_depth(signature, "Case", 2u, 1u, 1u);
    if (!ok && signature) abt_signature_truncate(signature, original_len);
    return ok;
}

static bool abt_expr_head(Atom *atom, const char *name, CettaExprLen arity) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len == arity + 1u &&
           atom_is_symbol(atom->expr.elems[0], name);
}

static int32_t abt_field_index(Atom *const *fields, uint32_t arity,
                               Atom *field) {
    if (!field || !abt_alpha_eq(field, field)) return -1;
    for (uint32_t i = 0; i < arity; i++)
        if (abt_alpha_eq(fields[i], field)) return (int32_t)i;
    return -1;
}

static bool abt_parse_depth(Atom *atom, uint32_t *depth) {
    if (CETTA_ABT_MUTATION == 14 && atom &&
        atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT &&
        atom->ground.ival < 0) {
        *depth = 0u;
        return true;
    }
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_INT || atom->ground.ival < 0 ||
        (uint64_t)atom->ground.ival > UINT32_MAX)
        return false;
    *depth = (uint32_t)atom->ground.ival;
    return true;
}

/* ── Binders whose names occur in the term ─────────────────────────────── */

static bool abt_closed_atom(Atom *atom) {
    return atom && !atom_has_vars(atom);
}

/* A symbol, or (Head atom ...) of closed atoms. */
static bool abt_parse_head_prefix(Atom *head, Atom ***prefix_out,
                                  uint32_t *len_out) {
    *prefix_out = NULL;
    *len_out = 0u;
    if (head && head->kind == ATOM_SYMBOL) {
        Atom **prefix = cetta_malloc(sizeof(*prefix));
        if (!prefix) return false;
        prefix[0] = head;
        *prefix_out = prefix;
        *len_out = 1u;
        return true;
    }
    if (!head || head->kind != ATOM_EXPR || head->expr.len < 2u ||
        !atom_is_symbol(head->expr.elems[0], "Head") ||
        !cetta_expr_len_fits_u32(head->expr.len - 1u))
        return false;
    uint32_t len = (uint32_t)(head->expr.len - 1u);
    for (uint32_t i = 0; i < len; i++)
        if (!abt_closed_atom(head->expr.elems[i + 1u])) return false;
    Atom **prefix = cetta_malloc(sizeof(*prefix) * (size_t)len);
    if (!prefix) return false;
    for (uint32_t i = 0; i < len; i++) prefix[i] = head->expr.elems[i + 1u];
    *prefix_out = prefix;
    *len_out = len;
    return true;
}

static bool abt_parse_index(Atom *atom, uint32_t *index) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_INT || atom->ground.ival < 0 ||
        (uint64_t)atom->ground.ival > UINT32_MAX)
        return false;
    *index = (uint32_t)atom->ground.ival;
    return true;
}

static uint32_t abt_entry_total_len(const AbtSignatureEntry *entry) {
    return entry->prefix_len + entry->arity;
}

/* Some term can be an instance of both entries. */
static bool abt_entries_overlap(const AbtSignatureEntry *left,
                                const AbtSignatureEntry *right) {
    if (abt_entry_total_len(left) != abt_entry_total_len(right)) return false;
    uint32_t common = left->prefix_len < right->prefix_len
        ? left->prefix_len : right->prefix_len;
    for (uint32_t i = 0; i < common; i++) {
        if (!left->prefix && !right->prefix) {
            if (left->head != right->head) return false;
        } else if (!left->prefix || !right->prefix) {
            const AbtSignatureEntry *fixed = left->prefix ? right : left;
            const AbtSignatureEntry *named = left->prefix ? left : right;
            Atom *atom = named->prefix[0];
            if (atom->kind != ATOM_SYMBOL || atom_symbol_current_id(atom) != fixed->head)
                return false;
        } else if (!atom_eq(left->prefix[i], right->prefix[i])) {
            return false;
        }
    }
    return true;
}

static bool abt_parse_scopes(Atom *scope_expr, Atom *const *fields,
                             uint32_t arity, uint32_t binder_field,
                             bool *scoped, AbtEachScope **each_out,
                             uint32_t *each_len_out) {
    *each_out = NULL;
    *each_len_out = 0u;
    if (!scope_expr || scope_expr->kind != ATOM_EXPR ||
        scope_expr->expr.len < 2u ||
        !atom_is_symbol(scope_expr->expr.elems[0], "Scope") ||
        !cetta_expr_len_fits_u32(scope_expr->expr.len - 1u))
        return false;
    uint32_t count = (uint32_t)(scope_expr->expr.len - 1u);
    AbtEachScope *each = cetta_malloc(sizeof(*each) * (size_t)count);
    if (!each) return false;
    uint32_t each_len = 0u;
    for (uint32_t i = 0; i < count; i++) {
        Atom *item = scope_expr->expr.elems[i + 1u];
        if (abt_expr_head(item, "Each", 2u)) {
            int32_t field = abt_field_index(fields, arity, item->expr.elems[1]);
            uint32_t position = 0u;
            if (field < 0 || (uint32_t)field == binder_field ||
                scoped[(uint32_t)field] ||
                !abt_parse_index(item->expr.elems[2], &position))
                goto fail;
            for (uint32_t j = 0; j < each_len; j++)
                if (each[j].field == (uint32_t)field &&
                    each[j].position == position)
                    goto fail;
            each[each_len].field = (uint32_t)field;
            each[each_len].position = position;
            each_len++;
            continue;
        }
        int32_t field = abt_field_index(fields, arity, item);
        if (field < 0 || (uint32_t)field == binder_field ||
            scoped[(uint32_t)field])
            goto fail;
        for (uint32_t j = 0; j < each_len; j++)
            if (each[j].field == (uint32_t)field) goto fail;
        scoped[(uint32_t)field] = true;
    }
    if (each_len == 0u) {
        free(each);
        each = NULL;
    }
    *each_out = each;
    *each_len_out = each_len;
    return true;

fail:
    free(each);
    return false;
}

static bool abt_signature_push_entry(AbtSignature *signature,
                                     AbtSignatureEntry *entry) {
    for (uint32_t i = 0; i < signature->len; i++)
        if (abt_entries_overlap(&signature->entries[i], entry)) return false;
    if (!abt_signature_reserve(signature)) return false;
    signature->entries[signature->len++] = *entry;
    signature->in_term_binders++;
    return true;
}

static bool abt_signature_add_named_decl(AbtSignature *signature,
                                         Atom *head, Atom *field_expr,
                                         Atom *decl) {
    AbtSignatureEntry entry;
    memset(&entry, 0, sizeof(entry));
    if (!field_expr || field_expr->kind != ATOM_EXPR ||
        field_expr->expr.len == 0u ||
        !atom_is_symbol(field_expr->expr.elems[0], "Fields") ||
        !cetta_expr_len_fits_u32(field_expr->expr.len - 1u))
        return false;
    uint32_t arity = (uint32_t)(field_expr->expr.len - 1u);
    Atom *const *fields = field_expr->expr.elems + 1;
    for (uint32_t i = 0; i < arity; i++)
        for (uint32_t j = 0; j < i; j++)
            if (abt_alpha_eq(fields[i], fields[j])) return false;
    if (!abt_parse_head_prefix(head, &entry.prefix, &entry.prefix_len))
        return false;
    entry.head = entry.prefix[0]->kind == ATOM_SYMBOL
        ? atom_symbol_current_id(entry.prefix[0]) : SYMBOL_ID_NONE;
    entry.arity = arity;
    entry.scoped = arity ? cetta_malloc(sizeof(*entry.scoped) * (size_t)arity)
                         : NULL;
    if (arity && !entry.scoped) goto fail;
    for (uint32_t i = 0; i < arity; i++) entry.scoped[i] = false;

    bool telescope = abt_expr_head(decl, "BindTelescope", 3u);
    bool pattern = abt_expr_head(decl, "BindPattern", 2u);
    if (!telescope && !pattern) goto fail;
    entry.kind = telescope ? ABT_ENTRY_TELESCOPE : ABT_ENTRY_PATTERN;
    Atom *binder_ref = decl->expr.elems[1];
    entry.binder_within = UINT32_MAX;
    if (telescope && abt_expr_head(binder_ref, "In", 2u)) {
        /* (In field k): the declarations sit at element k of the field. */
        if (!abt_parse_index(binder_ref->expr.elems[2], &entry.binder_within) ||
            entry.binder_within == UINT32_MAX)
            goto fail;
        binder_ref = binder_ref->expr.elems[1];
    }
    int32_t binder = abt_field_index(fields, arity, binder_ref);
    if (binder < 0) goto fail;
    entry.binder_field = (uint32_t)binder;
    if (!abt_parse_scopes(decl->expr.elems[2], fields, arity,
                          entry.binder_field, entry.scoped, &entry.each,
                          &entry.each_len))
        goto fail;
    if (telescope) {
        Atom *forms = decl->expr.elems[3];
        if (atom_is_symbol(forms, "Names")) {
            entry.annotation_prefix = NULL;
            entry.annotation_prefix_len = 0u;
        } else if (abt_expr_head(forms, "Annotated", 3u)) {
            if (!abt_parse_head_prefix(forms->expr.elems[1],
                                       &entry.annotation_prefix,
                                       &entry.annotation_prefix_len) ||
                !abt_parse_index(forms->expr.elems[2], &entry.annotation_name) ||
                !abt_parse_index(forms->expr.elems[3], &entry.annotation_body) ||
                entry.annotation_name == entry.annotation_body ||
                entry.annotation_name < entry.annotation_prefix_len ||
                entry.annotation_body < entry.annotation_prefix_len)
                goto fail;
        } else {
            goto fail;
        }
    }
    if (!abt_signature_push_entry(signature, &entry)) goto fail;
    return true;

fail:
    abt_entry_release(&entry);
    return false;
}

static bool abt_parse_name_class(Atom *atom, AbtNameClass *out) {
    memset(out, 0, sizeof(*out));
    if (atom_is_symbol(atom, "Variables")) {
        out->kind = ABT_NAME_LOGICAL_VARIABLE;
        return true;
    }
    if (abt_expr_head(atom, "Form", 1u)) {
        out->kind = ABT_NAME_FORM;
        return abt_parse_head_prefix(atom->expr.elems[1], &out->prefix,
                                     &out->prefix_len);
    }
    bool symbol_initial = abt_expr_head(atom, "SymbolInitial", 2u);
    if (symbol_initial || abt_expr_head(atom, "StringInitial", 2u)) {
        Atom *low = atom->expr.elems[1];
        Atom *high = atom->expr.elems[2];
        if (low->kind != ATOM_GROUNDED || low->ground.gkind != GV_STRING ||
            high->kind != ATOM_GROUNDED || high->ground.gkind != GV_STRING ||
            low->ground.slen != 1u || high->ground.slen != 1u)
            return false;
        out->kind = symbol_initial ? ABT_NAME_SYMBOL_INITIAL
                                   : ABT_NAME_STRING_INITIAL;
        out->low = (unsigned char)low->ground.sval[0];
        out->high = (unsigned char)high->ground.sval[0];
        return out->low <= out->high;
    }
    if (abt_expr_head(atom, "SymbolPrefix", 1u)) {
        Atom *text = atom->expr.elems[1];
        if (text->kind != ATOM_GROUNDED || text->ground.gkind != GV_STRING ||
            text->ground.slen == 0u)
            return false;
        out->kind = ABT_NAME_SYMBOL_PREFIX;
        out->text = text->ground.sval;
        out->text_len = text->ground.slen;
        return true;
    }
    return false;
}

static bool abt_signature_add_names(AbtSignature *signature, Atom *names) {
    if (signature->names_len > 0u || names->expr.len < 2u ||
        !cetta_expr_len_fits_u32(names->expr.len - 1u))
        return false;
    uint32_t count = (uint32_t)(names->expr.len - 1u);
    AbtNameClass *classes = cetta_malloc(sizeof(*classes) * (size_t)count);
    if (!classes) return false;
    for (uint32_t i = 0; i < count; i++) {
        if (!abt_parse_name_class(names->expr.elems[i + 1u], &classes[i])) {
            for (uint32_t j = 0; j <= i; j++) free(classes[j].prefix);
            free(classes);
            return false;
        }
    }
    signature->names = classes;
    signature->names_len = count;
    signature->names_cap = count;
    return true;
}

bool abt_signature_add_decl(AbtSignature *signature, Atom *declaration) {
    if (!signature || !abt_expr_head(declaration, "AbtSignature", 3u))
        return false;
    Atom *head = declaration->expr.elems[1];
    Atom *field_expr = declaration->expr.elems[2];
    Atom *decl = declaration->expr.elems[3];
    if (abt_expr_head(decl, "BindTelescope", 3u) ||
        abt_expr_head(decl, "BindPattern", 2u))
        return abt_signature_add_named_decl(signature, head, field_expr, decl);
    if (head->kind != ATOM_SYMBOL || field_expr->kind != ATOM_EXPR ||
        field_expr->expr.len == 0 ||
        !atom_is_symbol(field_expr->expr.elems[0], "Fields") ||
        !cetta_expr_len_fits_u32(field_expr->expr.len - 1u))
        return false;
    uint32_t arity = (uint32_t)(field_expr->expr.len - 1u);
    Atom **fields = arity
        ? cetta_malloc(sizeof(*fields) * (size_t)arity) : NULL;
    uint32_t *depths = arity
        ? cetta_malloc(sizeof(*depths) * (size_t)arity) : NULL;
    bool *seen = arity
        ? cetta_malloc(sizeof(*seen) * (size_t)arity) : NULL;
    bool ok = !arity || (fields && depths && seen);
    for (uint32_t i = 0; ok && i < arity; i++) {
        Atom *field = field_expr->expr.elems[i + 1u];
        fields[i] = field;
        depths[i] = 0u;
        seen[i] = false;
        if (!abt_alpha_eq(fields[i], fields[i])) ok = false;
        for (uint32_t j = 0; j < i; j++)
            if (CETTA_ABT_MUTATION != 10 &&
                abt_alpha_eq(fields[i], fields[j]))
                ok = false;
    }
    if (!ok) goto done;

    if (atom_is_symbol(decl, "Bind0")) {
        /* Every field is explicitly non-binding. */
    } else if (abt_expr_head(decl, "Bind1", 1u)) {
        int32_t field = abt_field_index(fields, arity, decl->expr.elems[1]);
        if (field < 0 && CETTA_ABT_MUTATION != 13) {
            ok = false;
            goto done;
        }
        if (field >= 0) depths[(uint32_t)field] = 1u;
    } else if (abt_expr_head(decl, "BindPi", 2u)) {
        int32_t domain = abt_field_index(fields, arity, decl->expr.elems[1]);
        int32_t codomain = abt_field_index(fields, arity, decl->expr.elems[2]);
        if (domain < 0 || codomain < 0 || domain == codomain) {
            ok = false;
            goto done;
        }
        depths[(uint32_t)domain] = 0u;
        depths[(uint32_t)codomain] =
            CETTA_ABT_MUTATION == 11 ? 0u : 1u;
    } else if (abt_expr_head(decl, "BindFields", 1u)) {
        Atom *list = decl->expr.elems[1];
        uint32_t count = 0;
        while (!atom_is_symbol(list, "BNil")) {
            if (count >= arity || !abt_expr_head(list, "BCons", 2u) ||
                !abt_expr_head(list->expr.elems[1], "BField", 2u)) {
                ok = false;
                goto done;
            }
            Atom *binding_field = list->expr.elems[1];
            int32_t field = abt_field_index(
                fields, arity, binding_field->expr.elems[1]);
            uint32_t depth = 0;
            if (field < 0 || seen[(uint32_t)field] ||
                !abt_parse_depth(binding_field->expr.elems[2], &depth)) {
                ok = false;
                goto done;
            }
            seen[(uint32_t)field] = true;
            depths[(uint32_t)field] = depth;
            count++;
            list = list->expr.elems[2];
        }
        if (count != arity && CETTA_ABT_MUTATION != 12) {
            ok = false;
            goto done;
        }
    } else {
        ok = false;
        goto done;
    }

    ok = abt_signature_add_fixed(signature, atom_symbol_current_id(head), arity, depths);

done:
    free(seen);
    free(depths);
    free(fields);
    return ok;
}

bool abt_signature_add_set(AbtSignature *signature, Atom *set) {
    if (!signature || !set || set->kind != ATOM_EXPR || set->expr.len == 0 ||
        !atom_is_symbol(set->expr.elems[0], "AbtSignatures"))
        return false;
    uint32_t original_len = signature->len;
    uint32_t original_names = signature->names_len;
    for (CettaExprIndex i = 1; i < set->expr.len; i++) {
        Atom *item = set->expr.elems[i];
        bool added = item && item->kind == ATOM_EXPR && item->expr.len > 0u &&
                atom_is_symbol(item->expr.elems[0], "AbtNames")
            ? abt_signature_add_names(signature, item)
            : abt_signature_add_decl(signature, item);
        if (added) continue;
        if (CETTA_ABT_MUTATION != 16) {
            abt_signature_truncate(signature, original_len);
            if (original_names == 0u && signature->names_len > 0u) {
                for (uint32_t j = 0; j < signature->names_len; j++)
                    free(signature->names[j].prefix);
                free(signature->names);
                signature->names = NULL;
                signature->names_len = 0u;
                signature->names_cap = 0u;
            }
        }
        return false;
    }
    return true;
}

/* The expressions a traversal has entered. Meeting an active one again is a
 * cycle. One that was left is done for the depth it was entered at, so a
 * shared subterm need not be walked once for each path to it. A slot
 * with a term but no result is active. Readers that only need the
 * visit mark leave the term itself as the result. */
typedef struct {
    Atom *term;
    uint64_t depth;
    Atom *result;
} AbtActiveSlot;

typedef struct {
    AbtActiveSlot inline_slots[32];
    AbtActiveSlot *slots;
    size_t cap;
    size_t used;
} AbtActiveSet;

static size_t abt_pointer_hash(Atom *term) {
    uintptr_t x = (uintptr_t)term >> 4;
    x ^= x >> 17;
    x *= (uintptr_t)0xed5ad4bbu;
    x ^= x >> 11;
    return (size_t)x;
}

static void abt_active_init(AbtActiveSet *set) {
    set->slots = set->inline_slots;
    set->cap = sizeof(set->inline_slots) / sizeof(set->inline_slots[0]);
    set->used = 0;
    memset(set->slots, 0, sizeof(set->inline_slots));
}

static void abt_active_free(AbtActiveSet *set) {
    if (set->slots != set->inline_slots) free(set->slots);
}

/* The slot of term, or the empty one where it belongs. */
static AbtActiveSlot *abt_active_slot(const AbtActiveSet *set, Atom *term) {
    size_t mask = set->cap - 1u;
    size_t pos = abt_pointer_hash(term) & mask;
    while (set->slots[pos].term && set->slots[pos].term != term)
        pos = (pos + 1u) & mask;
    return &set->slots[pos];
}

static bool abt_active_grow(AbtActiveSet *set) {
    if (set->cap > SIZE_MAX / 2u / sizeof(*set->slots)) return false;
    AbtActiveSlot *old_slots = set->slots;
    size_t old_cap = set->cap;
    AbtActiveSlot *next = cetta_malloc(sizeof(*next) * old_cap * 2u);
    if (!next) return false;
    memset(next, 0, sizeof(*next) * old_cap * 2u);
    set->slots = next;
    set->cap = old_cap * 2u;
    for (size_t i = 0; i < old_cap; i++)
        if (old_slots[i].term)
            *abt_active_slot(set, old_slots[i].term) = old_slots[i];
    if (old_slots != set->inline_slots) free(old_slots);
    return true;
}

static bool abt_active_enter(AbtActiveSet *set, Atom *term, uint64_t depth) {
    if ((set->used + 1u) * 4u >= set->cap * 3u && !abt_active_grow(set))
        return false;
    AbtActiveSlot *slot = abt_active_slot(set, term);
    if (slot->term && !slot->result) return false;
    if (!slot->term) set->used++;
    *slot = (AbtActiveSlot){term, depth, NULL};
    return true;
}

static void abt_active_leave(AbtActiveSet *set, Atom *term) {
    AbtActiveSlot *slot = abt_active_slot(set, term);
    assert(slot->term == term && !slot->result);
    slot->result = term;
}

/* Whether term was left at this depth or a smaller one. */
static bool abt_active_done(const AbtActiveSet *set, Atom *term,
                            uint64_t depth) {
    const AbtActiveSlot *slot = abt_active_slot(set, term);
    return slot->result && slot->depth <= depth;
}

typedef struct {
    Atom *term;
    uint64_t depth;
    void *result;
} AbtTransformMemoSlot;

typedef struct {
    AbtTransformMemoSlot inline_slots[64];
    AbtTransformMemoSlot *slots;
    size_t cap;
    size_t used;
} AbtTransformMemo;

static size_t abt_transform_memo_hash(Atom *term, uint64_t depth) {
    if (CETTA_ABT_MUTATION == 18) depth = 0u;
    uint64_t mixed_depth = depth;
    mixed_depth ^= mixed_depth >> 30;
    mixed_depth *= UINT64_C(0xbf58476d1ce4e5b9);
    mixed_depth ^= mixed_depth >> 27;
    mixed_depth *= UINT64_C(0x94d049bb133111eb);
    mixed_depth ^= mixed_depth >> 31;
    return abt_pointer_hash(term) ^ (size_t)mixed_depth;
}

static void abt_transform_memo_init(AbtTransformMemo *memo) {
    memo->slots = memo->inline_slots;
    memo->cap = sizeof(memo->inline_slots) / sizeof(memo->inline_slots[0]);
    memo->used = 0u;
    memset(memo->slots, 0, sizeof(memo->inline_slots));
}

static void abt_transform_memo_free(AbtTransformMemo *memo) {
    if (memo->slots != memo->inline_slots) free(memo->slots);
}

static void *abt_transform_memo_lookup(const AbtTransformMemo *memo,
                                       Atom *term, uint64_t depth) {
    if (CETTA_ABT_MUTATION == 18) depth = 0u;
    size_t mask = memo->cap - 1u;
    size_t pos = abt_transform_memo_hash(term, depth) & mask;
    for (;;) {
        const AbtTransformMemoSlot *slot = &memo->slots[pos];
        if (!slot->term) return NULL;
        if (slot->term == term && slot->depth == depth) return slot->result;
        pos = (pos + 1u) & mask;
    }
}

static bool abt_transform_memo_grow(AbtTransformMemo *memo) {
    if (memo->cap > SIZE_MAX / 2u ||
        memo->cap * 2u > SIZE_MAX / sizeof(*memo->slots))
        return false;
    size_t old_cap = memo->cap;
    size_t next_cap = old_cap * 2u;
    AbtTransformMemoSlot *old_slots = memo->slots;
    AbtTransformMemoSlot *next = cetta_malloc(sizeof(*next) * next_cap);
    if (!next) return false;
    memset(next, 0, sizeof(*next) * next_cap);
    memo->slots = next;
    memo->cap = next_cap;
    memo->used = 0u;
    for (size_t i = 0; i < old_cap; i++) {
        AbtTransformMemoSlot *old = &old_slots[i];
        if (!old->term) continue;
        size_t mask = next_cap - 1u;
        size_t pos = abt_transform_memo_hash(old->term, old->depth) & mask;
        while (next[pos].term) pos = (pos + 1u) & mask;
        next[pos] = *old;
        memo->used++;
    }
    if (old_slots != memo->inline_slots) free(old_slots);
    return true;
}

static bool abt_transform_memo_store(AbtTransformMemo *memo, Atom *term,
                                     uint64_t depth, void *result) {
    if (!term || !result) return false;
    if (CETTA_ABT_MUTATION == 18) depth = 0u;
    if ((memo->used + 1u) * 4u >= memo->cap * 3u &&
        !abt_transform_memo_grow(memo))
        return false;
    size_t mask = memo->cap - 1u;
    size_t pos = abt_transform_memo_hash(term, depth) & mask;
    for (;;) {
        AbtTransformMemoSlot *slot = &memo->slots[pos];
        if (!slot->term) {
            slot->term = term;
            slot->depth = depth;
            slot->result = result;
            memo->used++;
            return true;
        }
        if (slot->term == term && slot->depth == depth) {
            slot->result = result;
            return true;
        }
        pos = (pos + 1u) & mask;
    }
}

/* Keep the result at the most recently visited depth in the traversal's
 * cycle table. Only a subterm shared across different binder depths needs
 * the second table. An active occurrence is a cycle at any depth. */
static AbtActiveSlot *abt_edit_slot(AbtActiveSet *active, AbtTransformMemo *other,
                                    Atom *term, uint64_t depth, Atom **found) {
    AbtActiveSlot *slot = abt_active_slot(active, term);
    if (slot->term) {
        if (!slot->result) return NULL;
        if (slot->depth == depth || CETTA_ABT_MUTATION == 18) {
            *found = slot->result;
            return slot;
        }
        if (!other->slots) abt_transform_memo_init(other);
        else if ((*found = abt_transform_memo_lookup(other, term, depth))) return slot;
        if (!abt_transform_memo_store(other, term, slot->depth, slot->result)) return NULL;
    } else {
        if ((active->used + 1u) * 4u >= active->cap * 3u) {
            if (!abt_active_grow(active)) return NULL;
            slot = abt_active_slot(active, term);
        }
        active->used++;
    }
    *slot = (AbtActiveSlot){term, depth, NULL};
    *found = NULL;
    return slot;
}

typedef enum {
    ABT_TRANSFORM_SHIFT,
    ABT_TRANSFORM_SUBST,
    ABT_TRANSFORM_CLOSE,
    ABT_TRANSFORM_OPEN,
    ABT_TRANSFORM_BIND,
    ABT_TRANSFORM_ABSTRACT,
    ABT_TRANSFORM_PREFIX,
} AbtTransformKind;

typedef struct {
    Atom *(*force)(void *);
    void *context;
    Atom *value;
} AbtDemand;

typedef struct {
    AbtTransformKind kind;
    int64_t delta;
    uint64_t index;
    Atom *replacement;
    /* A quotation is sealed code (atom_is_quotation): no transform enters
       it.  Set by abt_subst_sealed. */
    bool seal_quotations;
    Atom *const *parameters;
    const CettaMamPlace *slots;
    CettaExprLen parameter_count;
    AbtDemand *demand;
} AbtTransform;

typedef enum { ABT_TASK_VISIT, ABT_TASK_BUILD, ABT_TASK_WRAP_REFERENCE } AbtTaskKind;

typedef struct {
    AbtTaskKind kind;
    Atom *term;
    uint64_t depth;
    Atom **destination;
    Atom **elems;
} AbtTask;

typedef struct {
    AbtTask inline_tasks[64];
    AbtTask *tasks;
    size_t len;
    size_t cap;
} AbtTaskStack;

static void abt_tasks_init(AbtTaskStack *stack) {
    stack->tasks = stack->inline_tasks;
    stack->len = 0;
    stack->cap = sizeof(stack->inline_tasks) / sizeof(stack->inline_tasks[0]);
}

static void abt_tasks_free(AbtTaskStack *stack) {
    if (stack->tasks != stack->inline_tasks) free(stack->tasks);
}

static bool abt_task_push(AbtTaskStack *stack, AbtTask task) {
    if (stack->len == stack->cap) {
        AbtTask *next = abt_grow(stack->tasks, stack->inline_tasks, stack->len,
                                 &stack->cap, sizeof(*next));
        if (!next) return false;
        stack->tasks = next;
    }
    stack->tasks[stack->len++] = task;
    return true;
}

/* `(unquote (quote r))` with r a variable or a canonical index. */
static int abt_idx_form(Atom *term, uint64_t *index);
static bool abt_is_drop_of_quoted_reference(Atom *term) {
    if (atom_is_drop_of_quoted_variable(term)) return true;
    uint64_t index = 0u;
    return term && term->kind == ATOM_EXPR && term->expr.len == 2u &&
           atom_is_symbol_id(term->expr.elems[0], g_builtin_syms.unquote) &&
           atom_is_quotation(term->expr.elems[1]) &&
           abt_idx_form(term->expr.elems[1]->expr.elems[1], &index) > 0;
}

static bool abt_is_quote_form(Atom *term) {
    return term && term->kind == ATOM_EXPR && term->expr.len == 2u &&
           atom_is_symbol(term->expr.elems[0], "quote");
}

/* 0 is not an index, 1 is a canonical index, and -1 is malformed. */
static int abt_idx_form(Atom *term, uint64_t *index) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u ||
        !atom_is_symbol(term->expr.elems[0], "idx"))
        return 0;
    if (term->expr.len != 2u) return -1;
    Atom *payload = term->expr.elems[1];
    if (payload->kind == ATOM_GROUNDED &&
        payload->ground.gkind == GV_INT) {
        if (payload->ground.ival < 0) return -1;
        *index = (uint64_t)payload->ground.ival;
        return 1;
    }
    return -1;
}

static bool abt_closed_stable_graph(Atom *root) {
    if (!root || atom_has_vars(root) ||
        (root->flags & ATOM_FLAG_HASH_STABLE) == 0u)
        return false;
    AbtTaskStack stack;
    AbtActiveSet active;
    abt_tasks_init(&stack);
    abt_active_init(&active);
    if (!abt_task_push(&stack, (AbtTask){
            ABT_TASK_VISIT, root, 0u, NULL, NULL}))
        goto fail;
    while (stack.len > 0u) {
        AbtTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_TASK_BUILD) {
            abt_active_leave(&active, task.term);
            continue;
        }
        Atom *current = task.term;
        if (!current || current->kind == ATOM_VAR ||
            (current->flags & ATOM_FLAG_HASH_STABLE) == 0u)
            goto fail;
        if (current->kind != ATOM_EXPR ||
            abt_active_done(&active, current, 0u)) continue;
        if (!abt_active_enter(&active, current, 0u) ||
            !abt_task_push(&stack, (AbtTask){
                ABT_TASK_BUILD, current, 0u, NULL, NULL}))
            goto fail;
        for (CettaExprIndex i = current->expr.len; i > 0u; i--)
            if (!abt_task_push(&stack, (AbtTask){
                    ABT_TASK_VISIT, current->expr.elems[i - 1u],
                    0u, NULL, NULL}))
                goto fail;
    }
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return true;

fail:
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return false;
}

/* Keys accepted by close/open/bind are closed structural atoms.  Canonical
   loose indices remain forbidden; quote makes a structural name explicit. */
static bool abt_key_admitted(const AbtSignature *signature, Atom *name) {
    uint64_t ignored = 0u;
    int form = abt_idx_form(name, &ignored);
    if (form != 0) return false;
    if (abt_is_quote_form(name))
        return abt_closed_stable_graph(name) &&
               abt_scope_check(signature, 0u, name);
    return abt_scope_check(signature, 0u, name);
}

static bool abt_syntax_binder_name(Atom *name) {
    if (name && name->kind == ATOM_SYMBOL) return true;
    if (abt_is_quote_form(name))
        return abt_closed_stable_graph(name);
    return false;
}

static int abt_idx_index(Atom *term, uint64_t *index) {
    return abt_idx_form(term, index);
}

/* (head index) */
static Atom *abt_make_indexed(Arena *arena, const char *head, uint64_t index) {
    if (index > INT64_MAX) return NULL;
    Atom *name = atom_symbol(arena, head);
    Atom *number = atom_int(arena, (int64_t)index);
    return name && number ? atom_expr2(arena, name, number) : NULL;
}

static Atom *abt_make_idx(Arena *arena, uint64_t index) {
    return abt_make_indexed(arena, "idx", index);
}

static bool abt_depth_add(uint64_t depth, uint32_t increment,
                          uint64_t *result) {
    if (depth > UINT64_MAX - (uint64_t)increment) return false;
    *result = depth + (uint64_t)increment;
    return true;
}

static Atom *abt_transform_term(const AbtSignature *signature, Arena *arena,
                                const AbtTransform *transform, Atom *term);

static Atom *abt_transform_var(const AbtSignature *signature, Arena *arena,
                               const AbtTransform *transform,
                               Atom *original, uint64_t depth,
                               uint64_t variable) {
    uint64_t target = 0;
    switch (transform->kind) {
    case ABT_TRANSFORM_PREFIX: {
        if (CETTA_ABT_MUTATION == 33) depth = 0u;
        if (variable < depth) return original;
        uint64_t offset = variable - depth;
        if (offset < transform->parameter_count) {
            if (transform->slots) {
                Atom *value = (Atom *)(uintptr_t)transform->slots[offset].syntax;
                if (!depth) return value;
                if (depth > INT64_MAX) return NULL;
                return abt_shift(signature, arena, (int64_t)depth, 0u, value);
            }
            CettaExprIndex position = CETTA_ABT_MUTATION == 32
                ? offset : transform->parameter_count - 1u - offset;
            return transform->parameters[position];
        }
        return CETTA_ABT_MUTATION == 34 ? original
            : abt_make_idx(arena, variable - transform->parameter_count);
    }
    case ABT_TRANSFORM_SHIFT: {
        if (transform->index > UINT64_MAX - depth) return NULL;
        target = transform->index + depth;
        bool should_shift = CETTA_ABT_MUTATION == 4
            ? variable > target : variable >= target;
        if (!should_shift || transform->delta == 0) return original;
        if (transform->delta >= 0) {
            uint64_t amount = (uint64_t)transform->delta;
            if (variable > (uint64_t)INT64_MAX - amount) return NULL;
            return abt_make_idx(arena, variable + amount);
        }
        uint64_t amount = (uint64_t)(-(transform->delta + 1)) + 1u;
        if (CETTA_ABT_MUTATION == 24) {
            if (variable < amount) return NULL;
        } else {
            if (target > UINT64_MAX - amount ||
                variable < target + amount)
                return NULL;
        }
        return abt_make_idx(arena, variable - amount);
    }
    case ABT_TRANSFORM_SUBST:
        if (transform->index > UINT64_MAX - depth) return NULL;
        target = transform->index + depth;
        if (variable == target) {
            Atom *replacement = transform->replacement;
            AbtDemand *d = transform->demand;
            if (d) {
                if (!d->value) {
                    d->value = d->force(d->context);
                    if (!d->value || !abt_alpha_eq(d->value, d->value)) return NULL;
                }
                replacement = d->value;
            }
            if (CETTA_ABT_MUTATION == 1 || depth == 0u)
                return replacement;
            if (depth > INT64_MAX) return NULL;
            /* abt_shift, sealed as the substitution is. */
            AbtTransform shift = {
                .kind = ABT_TRANSFORM_SHIFT,
                .delta = (int64_t)depth,
                .index = 0u,
                .replacement = NULL,
                .seal_quotations = transform->seal_quotations,
            };
            return abt_transform_term(signature, arena, &shift,
                                      replacement);
        }
        if (variable > target && CETTA_ABT_MUTATION != 2)
            return abt_make_idx(arena, variable - 1u);
        return original;
    case ABT_TRANSFORM_OPEN:
        if (variable == depth) return transform->replacement;
        return original;
    case ABT_TRANSFORM_CLOSE:
        return original;
    case ABT_TRANSFORM_ABSTRACT:
    case ABT_TRANSFORM_BIND: {
        if (CETTA_ABT_MUTATION == 36 && transform->kind == ABT_TRANSFORM_ABSTRACT)
            return original;
        if (variable < depth) return original;
        if (variable == UINT64_MAX) return NULL;
        return abt_make_idx(arena, variable + 1u);
    }
    }
    return NULL;
}

static uint32_t abt_entry_max_depth(const AbtSignatureEntry *entry) {
    uint32_t maximum = 0u;
    if (!entry) return maximum;
    for (uint32_t i = 0; i < entry->arity; i++)
        if (entry->depths[i] > maximum) maximum = entry->depths[i];
    return maximum;
}

static Atom *abt_transform_term(const AbtSignature *signature, Arena *arena,
                                const AbtTransform *transform, Atom *term) {
    if (!signature || !arena || !transform || !term ||
        signature->in_term_binders > 0u)
        return NULL;
    if (transform->kind == ABT_TRANSFORM_SUBST && !transform->demand &&
        (!transform->replacement ||
         !abt_alpha_eq(transform->replacement, transform->replacement)))
        return NULL;
    if ((transform->kind == ABT_TRANSFORM_CLOSE ||
         transform->kind == ABT_TRANSFORM_OPEN ||
         transform->kind == ABT_TRANSFORM_BIND) &&
        !(CETTA_ABT_MUTATION == 17 &&
          transform->kind != ABT_TRANSFORM_BIND) &&
        !abt_key_admitted(signature, transform->replacement))
        return NULL;

    /* A name is stable under every binder. An open subterm must be
     * compared in the context in which this occurrence was found. */
    bool abstracting = transform->kind == ABT_TRANSFORM_ABSTRACT;
    Atom *name = transform->kind == ABT_TRANSFORM_CLOSE ||
                 abstracting ||
                 (transform->kind == ABT_TRANSFORM_BIND &&
                  CETTA_ABT_MUTATION != 23)
        ? transform->replacement : NULL;
    uint64_t name_depth = 0;
    Atom *result = NULL;
    AbtTaskStack stack;
    AbtActiveSet active;
    AbtTransformMemo memo;
    abt_tasks_init(&stack);
    abt_active_init(&active);
    memo.slots = NULL;
    if (!abt_task_push(&stack, (AbtTask){
            ABT_TASK_VISIT, term, 0u, &result, NULL}))
        goto fail;

    while (stack.len > 0) {
        AbtTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_TASK_BUILD || task.kind == ABT_TASK_WRAP_REFERENCE) {
            bool unchanged = true;
            for (CettaExprIndex i = 0; i < task.term->expr.len; i++)
                if (task.elems[i] != task.term->expr.elems[i]) {
                    unchanged = false;
                    break;
                }
            Atom *built = unchanged
                ? task.term
                : atom_expr(arena, task.elems, task.term->expr.len);
            if (!built) goto fail;
            *task.destination = built;
            /* A quoted reference inside a drop is only a wrapper.
             * The very same node elsewhere is closed data. */
            if (task.kind == ABT_TASK_BUILD)
                abt_active_slot(&active, task.term)->result = built;
            continue;
        }

        Atom *current = task.term;
        if (!name && !atom_may_mention_binder(current)) {
            *task.destination = current;
            continue;
        }
        Atom *memoized;
        AbtActiveSlot *slot = abt_edit_slot(&active, &memo, current, task.depth, &memoized);
        if (!slot) goto fail;
        if (memoized) {
            *task.destination = memoized;
            continue;
        }
        if (abstracting && task.depth != name_depth && CETTA_ABT_MUTATION != 35) {
            if (task.depth > INT64_MAX) goto fail;
            name = task.depth ? abt_shift(signature, arena, (int64_t)task.depth, 0,
                                          transform->replacement) : transform->replacement;
            if (!name) goto fail;
            name_depth = task.depth;
        }
        if (name && atom_eq(current, name)) {
            *task.destination = abt_make_idx(arena, task.depth);
            if (!*task.destination) goto fail;
            slot->result = *task.destination;
            continue;
        }

        /* The drop of a quoted variable or index, *@x, refers to its
           binder (atom_is_drop_of_quoted_variable): its operand is read
           as unquoted. */
        if (transform->seal_quotations && abt_is_drop_of_quoted_reference(current)) {
            Atom *quoted = current->expr.elems[1];
            Atom **outer = arena_alloc(arena, sizeof(*outer) * 2u);
            Atom **inner = arena_alloc(arena, sizeof(*inner) * 2u);
            if (!outer || !inner) goto fail;
            outer[0] = current->expr.elems[0];
            inner[0] = quoted->expr.elems[0];
            if (!abt_task_push(&stack, (AbtTask){
                    ABT_TASK_BUILD, current, task.depth, task.destination,
                    outer}) ||
                !abt_task_push(&stack, (AbtTask){
                    ABT_TASK_WRAP_REFERENCE, quoted, task.depth, &outer[1], inner}) ||
                !abt_task_push(&stack, (AbtTask){
                    ABT_TASK_VISIT, quoted->expr.elems[1], task.depth,
                    &inner[1], NULL}))
                goto fail;
            continue;
        }

        /* A sealed quotation is closed code: it holds no reference to a
           binder and receives no substitution (abt_subst_sealed). */
        if (transform->seal_quotations && atom_is_quotation(current)) {
            *task.destination = slot->result = current;
            continue;
        }

        /* Otherwise quotation suspends evaluation, not lexical binding. Its
           field has the same scope as its surroundings; only declared
           binders change depth. Whole quoted names were handled by the
           equality case. */
        uint64_t variable = 0;
        int var_status = abt_idx_form(current, &variable);
        if (var_status < 0) goto fail;
        if (var_status > 0) {
            *task.destination = abt_transform_var(
                signature, arena, transform, current, task.depth, variable);
            if (!*task.destination) goto fail;
            slot->result = *task.destination;
            continue;
        }
        if (current->kind != ATOM_EXPR) {
            *task.destination = slot->result = current;
            continue;
        }
        if (!cetta_expr_len_mul_fits_size(current->expr.len, sizeof(Atom *)))
            goto fail;
        Atom **elems = current->expr.len
            ? arena_alloc(arena, sizeof(*elems) * (size_t)current->expr.len)
            : NULL;
        if ((current->expr.len && !elems) ||
            !abt_task_push(&stack, (AbtTask){
                ABT_TASK_BUILD, current, task.depth, task.destination, elems}))
            goto fail;

        bool symbolic_head = current->expr.len > 0 &&
            current->expr.elems[0]->kind == ATOM_SYMBOL;
        const AbtSignatureEntry *entry = NULL;
        uint32_t arity = 0;
        if (symbolic_head) {
            if (!cetta_expr_len_fits_u32(current->expr.len - 1u)) goto fail;
            arity = (uint32_t)(current->expr.len - 1u);
            entry = abt_signature_lookup(
                signature, atom_symbol_current_id(current->expr.elems[0]), arity);
            /* The name is a use in operator position too, unless the
             * signature declares it as a binder of this arity. */
            elems[0] = name && !abstracting && atom_eq(current->expr.elems[0], name) &&
                       abt_entry_max_depth(entry) == 0u
                ? abt_make_idx(arena, task.depth) : current->expr.elems[0];
            if (!elems[0]) goto fail;
        }
        /* In each traversal the loop includes child zero exactly when
         * it is a term. A symbolic head has already been handled here. */
        CettaExprIndex first = symbolic_head ? 1u : 0u;
        for (CettaExprIndex i = current->expr.len; i > first; i--) {
            CettaExprIndex child = i - 1u;
            uint32_t field_depth = entry
                ? entry->depths[(uint32_t)(child - 1u)] : 0u;
            if (CETTA_ABT_MUTATION == 3 &&
                transform->kind == ABT_TRANSFORM_SHIFT)
                field_depth = 0u;
            uint64_t child_depth = 0;
            if (!abt_depth_add(task.depth, field_depth, &child_depth) ||
                !abt_task_push(&stack, (AbtTask){
                    ABT_TASK_VISIT, current->expr.elems[child], child_depth,
                    &elems[child], NULL}))
                goto fail;
        }
    }

    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return result;

fail:
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return NULL;
}

Atom *abt_shift(const AbtSignature *signature, Arena *arena,
                int64_t delta, uint64_t cutoff, Atom *term) {
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_SHIFT,
        .delta = delta,
        .index = cutoff,
        .replacement = NULL,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_subst(const AbtSignature *signature, Arena *arena,
                uint64_t index, Atom *substitution, Atom *term) {
    if (!substitution) return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_SUBST,
        .delta = 0,
        .index = index,
        .replacement = substitution,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_subst_demand(const AbtSignature *signature, Arena *arena,
                       uint64_t index, Atom *(*force)(void *), void *context, Atom *term) {
    if (!force) return NULL;
    AbtDemand demand = {force, context, NULL};
    AbtTransform transform = {.kind = ABT_TRANSFORM_SUBST, .index = index, .demand = &demand};
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_subst_vars(const AbtSignature *signature, Arena *arena,
                     Atom *const *parameters, CettaExprLen count, Atom *term) {
    if (!signature || !arena || !term || signature->in_term_binders > 0u ||
        (count && !parameters) || count > INT64_MAX)
        return NULL;
    for (CettaExprIndex index = 0u; index < count; index++)
        if (!parameters[index] || parameters[index]->kind != ATOM_VAR)
            return NULL;
    if (!count) return term;
    if (count == 1u)
        return abt_subst(signature, arena, 0u, parameters[0], term);
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_PREFIX,
        .parameters = parameters,
        .parameter_count = count,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_instantiate_places(const AbtSignature *signature, Arena *arena,
                             const CettaMamPlace *slots, unsigned count, Atom *term) {
    if (!count) return term;
    if (!slots || !term) return NULL;
    for (unsigned i = 0; i < count; ++i)
        if (slots[i].context || !slots[i].syntax) return NULL;
    if (count == 1)
        return abt_subst(signature, arena, 0, (Atom *)(uintptr_t)slots->syntax, term);
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_PREFIX,
        .slots = slots,
        .parameter_count = count,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_close(const AbtSignature *signature, Arena *arena,
                Atom *name, Atom *term) {
    if (CETTA_ABT_MUTATION != 17 && !abt_key_admitted(signature, name))
        return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_CLOSE,
        .delta = 0,
        .index = 0,
        .replacement = name,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_open(const AbtSignature *signature, Arena *arena,
               Atom *fresh_name, Atom *term) {
    if (CETTA_ABT_MUTATION != 17 &&
        !abt_key_admitted(signature, fresh_name))
        return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_OPEN,
        .delta = 0,
        .index = 0,
        .replacement = fresh_name,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_bind(const AbtSignature *signature, Arena *arena,
               Atom *name, Atom *term) {
    if (!abt_key_admitted(signature, name)) return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_BIND,
        .delta = 0,
        .index = 0,
        .replacement = name,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_subst_sealed(const AbtSignature *signature, Arena *arena,
                       uint64_t index, Atom *substitution, Atom *term) {
    if (!substitution) return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_SUBST,
        .delta = 0,
        .index = index,
        .replacement = substitution,
        .seal_quotations = true,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

Atom *abt_abstract_at(const AbtSignature *signature, Arena *arena, uint64_t ambient,
                      Atom *argument, Atom *term) {
    if (!abt_scope_check(signature, ambient, argument) ||
        !abt_scope_check(signature, ambient, term)) return NULL;
    AbtTransform transform = {
        .kind = ABT_TRANSFORM_ABSTRACT,
        .replacement = argument,
    };
    return abt_transform_term(signature, arena, &transform, term);
}

/* 0 is not a generated name, 1 is a canonical a<decimal> name, and -1 is
   syntactically generated but outside the representable counter range. */
static int abt_generated_name_index(SymbolId symbol, uint64_t *index) {
    if (!g_symbols || symbol == SYMBOL_ID_NONE || !index) return 0;
    const char *bytes = symbol_bytes(g_symbols, symbol);
    uint32_t len = symbol_len(g_symbols, symbol);
    if (!bytes || len < 2u || bytes[0] != 'a') return 0;
    if (len > 2u && bytes[1] == '0') return 0;
    uint64_t value = 0u;
    for (uint32_t i = 1u; i < len; i++) {
        unsigned char ch = (unsigned char)bytes[i];
        if (ch < (unsigned char)'0' || ch > (unsigned char)'9') return 0;
        uint64_t digit = (uint64_t)(ch - (unsigned char)'0');
        if (value > (UINT64_MAX - digit) / 10u) return -1;
        value = value * 10u + digit;
    }
    *index = value;
    return 1;
}

static bool abt_print_fresh_offset(Atom *term, uint64_t *offset) {
    AbtTaskStack stack;
    AbtTransformMemo seen;
    bool found = false;
    uint64_t maximum = 0u;
    abt_tasks_init(&stack);
    abt_transform_memo_init(&seen);
    if (!abt_task_push(&stack, (AbtTask){
            ABT_TASK_VISIT, term, 0u, NULL, NULL}))
        goto fail;
    while (stack.len > 0u) {
        AbtTask task = stack.tasks[--stack.len];
        Atom *current = task.term;
        if (abt_transform_memo_lookup(&seen, current, 0u)) continue;
        if (!abt_transform_memo_store(&seen, current, 0u, current)) goto fail;
        if (current->kind == ATOM_SYMBOL) {
            uint64_t value = 0u;
            int status = abt_generated_name_index(atom_symbol_current_id(current), &value);
            if (status < 0) goto fail;
            if (status > 0 && (!found || value > maximum)) {
                maximum = value;
                found = true;
            }
            continue;
        }
        if (current->kind != ATOM_EXPR) continue;
        for (CettaExprIndex i = current->expr.len; i > 0u; i--)
            if (!abt_task_push(&stack, (AbtTask){
                    ABT_TASK_VISIT, current->expr.elems[i - 1u], 0u,
                    NULL, NULL}))
                goto fail;
    }
    if (CETTA_ABT_MUTATION == 21) {
        *offset = 0u;
    } else if (!found) {
        *offset = 0u;
    } else {
        if (maximum == UINT64_MAX) goto fail;
        *offset = maximum + 1u;
    }
    abt_transform_memo_free(&seen);
    abt_tasks_free(&stack);
    return true;

fail:
    abt_transform_memo_free(&seen);
    abt_tasks_free(&stack);
    return false;
}

static Atom *abt_print_name(Arena *arena, uint64_t index) {
    char name[32];
    int written = snprintf(name, sizeof(name), "a%llu",
                           (unsigned long long)index);
    if (written < 0 || (size_t)written >= sizeof(name)) return NULL;
    return atom_symbol(arena, name);
}

typedef enum {
    ABT_PRINT_VISIT,
    ABT_PRINT_BUILD,
} AbtPrintTaskKind;

typedef struct {
    AbtPrintTaskKind kind;
    Atom *term;
    uint64_t depth;
    Atom **destination;
    Atom **elems;
    CettaExprLen result_len;
    bool wrapped;
} AbtPrintTask;

typedef struct {
    AbtPrintTask inline_tasks[64];
    AbtPrintTask *tasks;
    size_t len;
    size_t cap;
} AbtPrintStack;

static void abt_print_stack_init(AbtPrintStack *stack) {
    stack->tasks = stack->inline_tasks;
    stack->len = 0u;
    stack->cap = sizeof(stack->inline_tasks) / sizeof(stack->inline_tasks[0]);
}

static void abt_print_stack_free(AbtPrintStack *stack) {
    if (stack->tasks != stack->inline_tasks) free(stack->tasks);
}

static bool abt_print_stack_push(AbtPrintStack *stack, AbtPrintTask task) {
    if (stack->len == stack->cap) {
        AbtPrintTask *next = abt_grow(stack->tasks, stack->inline_tasks, stack->len,
                                      &stack->cap, sizeof(*next));
        if (!next) return false;
        stack->tasks = next;
    }
    stack->tasks[stack->len++] = task;
    return true;
}

Atom *abt_print(const AbtSignature *signature, Arena *arena, Atom *term) {
    if (!signature || !arena || !term || signature->in_term_binders > 0u ||
        !abt_scope_check(signature, 0u, term))
        return NULL;
    uint64_t name_offset = 0u;
    if (!abt_print_fresh_offset(term, &name_offset)) return NULL;

    Atom *result = NULL;
    AbtPrintStack stack;
    AbtActiveSet active;
    AbtTransformMemo memo;
    abt_print_stack_init(&stack);
    abt_active_init(&active);
    abt_transform_memo_init(&memo);
    if (!abt_print_stack_push(&stack, (AbtPrintTask){
            ABT_PRINT_VISIT, term, 0u, &result, NULL, 0u, false}))
        goto fail;

    while (stack.len > 0u) {
        AbtPrintTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_PRINT_BUILD) {
            Atom *built = NULL;
            if (!task.wrapped) {
                bool unchanged = true;
                for (CettaExprIndex i = 0u; i < task.term->expr.len; i++)
                    if (task.elems[i] != task.term->expr.elems[i]) {
                        unchanged = false;
                        break;
                    }
                built = unchanged
                    ? task.term
                    : atom_expr(arena, task.elems, task.result_len);
            } else {
                built = atom_expr(arena, task.elems, task.result_len);
            }
            *task.destination = built;
            if (!built || !abt_transform_memo_store(
                    &memo, task.term, task.depth, built))
                goto fail;
            abt_active_leave(&active, task.term);
            continue;
        }

        Atom *current = task.term;
        Atom *memoized = abt_transform_memo_lookup(
            &memo, current, task.depth);
        if (memoized) {
            *task.destination = memoized;
            continue;
        }
        uint64_t variable = 0u;
        int var_status = abt_idx_index(current, &variable);
        if (var_status < 0 || (var_status > 0 && variable >= task.depth))
            goto fail;
        if (var_status > 0) {
            uint64_t level = CETTA_ABT_MUTATION == 19
                ? variable : task.depth - variable - 1u;
            if (name_offset > UINT64_MAX - level) goto fail;
            Atom *name = abt_print_name(arena, name_offset + level);
            if (!name || !abt_transform_memo_store(
                    &memo, current, task.depth, name))
                goto fail;
            *task.destination = name;
            continue;
        }
        if (current->kind != ATOM_EXPR) {
            *task.destination = current;
            if (!abt_transform_memo_store(
                    &memo, current, task.depth, current))
                goto fail;
            continue;
        }
        if (current->expr.len > 0u &&
            atom_is_symbol(current->expr.elems[0], "ABTBind"))
            goto fail;
        if (!abt_active_enter(&active, current, task.depth)) goto fail;

        bool symbolic_head = current->expr.len > 0u &&
            current->expr.elems[0]->kind == ATOM_SYMBOL;
        const AbtSignatureEntry *entry = NULL;
        uint32_t arity = 0u;
        if (symbolic_head) {
            if (!cetta_expr_len_fits_u32(current->expr.len - 1u)) goto fail;
            arity = (uint32_t)(current->expr.len - 1u);
            entry = abt_signature_lookup(
                signature, atom_symbol_current_id(current->expr.elems[0]), arity);
        }
        uint32_t binder_count = abt_entry_max_depth(entry);
        bool wrapped = binder_count > 0u;
        CettaExprLen result_len = current->expr.len;
        if (wrapped) {
            if (result_len > UINT64_MAX - 2u) goto fail;
            result_len += 2u;
        }
        if (!cetta_expr_len_mul_fits_size(result_len, sizeof(Atom *)))
            goto fail;
        Atom **elems = result_len
            ? arena_alloc(arena, sizeof(*elems) * (size_t)result_len)
            : NULL;
        if (result_len && !elems) goto fail;
        if (wrapped) {
            if ((uint64_t)binder_count + 1u > UINT64_MAX ||
                !cetta_expr_len_mul_fits_size(
                    (CettaExprLen)binder_count + 1u, sizeof(Atom *)))
                goto fail;
            Atom **names = arena_alloc(
                arena, sizeof(*names) * ((size_t)binder_count + 1u));
            if (!names) goto fail;
            names[0] = atom_symbol(arena, "Binders");
            for (uint32_t i = 0u; i < binder_count; i++) {
                if (task.depth > UINT64_MAX - (uint64_t)i ||
                    name_offset > UINT64_MAX - (task.depth + (uint64_t)i))
                    goto fail;
                names[i + 1u] = abt_print_name(
                    arena, name_offset + task.depth + (uint64_t)i);
                if (!names[i + 1u]) goto fail;
            }
            elems[0] = atom_symbol(arena, "ABTBind");
            elems[1] = current->expr.elems[0];
            elems[2] = atom_expr(
                arena, names, (CettaExprLen)binder_count + 1u);
            if (!names[0] || !elems[0] || !elems[2]) goto fail;
        } else if (symbolic_head) {
            elems[0] = current->expr.elems[0];
        }
        if (!abt_print_stack_push(&stack, (AbtPrintTask){
                ABT_PRINT_BUILD, current, task.depth, task.destination,
                elems, result_len, wrapped}))
            goto fail;

        CettaExprIndex first = symbolic_head ? 1u : 0u;
        for (CettaExprIndex i = current->expr.len; i > first; i--) {
            CettaExprIndex child = i - 1u;
            uint32_t field_depth = entry
                ? entry->depths[(uint32_t)(child - 1u)] : 0u;
            uint64_t child_depth = 0u;
            if (!abt_depth_add(task.depth, field_depth, &child_depth)) goto fail;
            CettaExprIndex destination = wrapped ? child + 2u : child;
            if (!abt_print_stack_push(&stack, (AbtPrintTask){
                    ABT_PRINT_VISIT, current->expr.elems[child], child_depth,
                    &elems[destination], NULL, 0u, false}))
                goto fail;
        }
    }

    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_print_stack_free(&stack);
    return result;

fail:
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_print_stack_free(&stack);
    return NULL;
}

typedef struct AbtNameBinding AbtNameBinding;
struct AbtNameBinding {
    Atom *name;
    uint64_t level;
    AbtNameBinding *previous_same;
    AbtNameBinding *outer;
};

typedef struct {
    Atom *name;
    AbtNameBinding *top;
} AbtNameSlot;

typedef struct {
    AbtNameSlot inline_slots[64];
    AbtNameSlot *slots;
    size_t cap;
    size_t used;
    uint64_t depth;
    AbtNameBinding *innermost;
    /* The binding of a name directly inside another binding is made once.
     * So one innermost binding stands for one scope, however often a path
     * to a shared term enters it. */
    AbtTransformMemo bindings;
} AbtNameEnv;

static size_t abt_name_hash(Atom *name) {
    return (size_t)atom_hash(name);
}

static void abt_name_env_init(AbtNameEnv *env) {
    env->slots = env->inline_slots;
    env->cap = sizeof(env->inline_slots) / sizeof(env->inline_slots[0]);
    env->used = 0u;
    env->depth = 0u;
    env->innermost = NULL;
    abt_transform_memo_init(&env->bindings);
    memset(env->slots, 0, sizeof(env->inline_slots));
}

static void abt_name_env_free(AbtNameEnv *env) {
    abt_transform_memo_free(&env->bindings);
    if (env->slots != env->inline_slots) free(env->slots);
}

static bool abt_name_env_grow(AbtNameEnv *env) {
    if (env->cap > SIZE_MAX / 2u ||
        env->cap * 2u > SIZE_MAX / sizeof(*env->slots))
        return false;
    size_t old_cap = env->cap;
    size_t next_cap = old_cap * 2u;
    AbtNameSlot *old_slots = env->slots;
    AbtNameSlot *next = cetta_malloc(sizeof(*next) * next_cap);
    if (!next) return false;
    memset(next, 0, sizeof(*next) * next_cap);
    env->slots = next;
    env->cap = next_cap;
    for (size_t i = 0u; i < old_cap; i++) {
        if (!old_slots[i].name) continue;
        size_t pos = abt_name_hash(old_slots[i].name) & (next_cap - 1u);
        while (next[pos].name)
            pos = (pos + 1u) & (next_cap - 1u);
        next[pos] = old_slots[i];
    }
    if (old_slots != env->inline_slots) free(old_slots);
    return true;
}

static AbtNameSlot *abt_name_env_slot(AbtNameEnv *env, Atom *name,
                                      bool create) {
    if (!name) return NULL;
    if (create && (env->used + 1u) * 4u >= env->cap * 3u &&
        !abt_name_env_grow(env))
        return NULL;
    size_t mask = env->cap - 1u;
    size_t pos = abt_name_hash(name) & mask;
    for (;;) {
        AbtNameSlot *slot = &env->slots[pos];
        if (slot->name && atom_eq(slot->name, name)) return slot;
        if (!slot->name) {
            if (!create) return NULL;
            slot->name = name;
            slot->top = NULL;
            env->used++;
            return slot;
        }
        pos = (pos + 1u) & mask;
    }
}

static bool abt_name_env_enter(AbtNameEnv *env, Arena *arena,
                               Atom *names, uint32_t count) {
    if (env->depth > UINT64_MAX - (uint64_t)count) return false;
    for (uint32_t i = 0u; i < count; i++) {
        Atom *name = names->expr.elems[i + 1u];
        AbtNameSlot *slot = abt_name_env_slot(env, name, true);
        if (!slot) return false;
        uint64_t outer = (uint64_t)(uintptr_t)env->innermost;
        AbtNameBinding *binding =
            abt_transform_memo_lookup(&env->bindings, slot->name, outer);
        if (!binding) {
            binding = arena_alloc(arena, sizeof(*binding));
            if (!binding || !abt_transform_memo_store(
                    &env->bindings, slot->name, outer, binding))
                return false;
            *binding = (AbtNameBinding){
                name, env->depth, slot->top, env->innermost};
        }
        slot->top = env->innermost = binding;
        env->depth++;
    }
    return true;
}

static bool abt_name_env_leave(AbtNameEnv *env, Atom *names,
                               uint32_t count) {
    if (env->depth < (uint64_t)count) return false;
    for (uint32_t i = count; i > 0u; i--) {
        Atom *name = names->expr.elems[i];
        AbtNameSlot *slot = abt_name_env_slot(env, name, false);
        env->depth--;
        if (!slot || !slot->top || !atom_eq(slot->top->name, name) ||
            slot->top->level != env->depth)
            return false;
        env->innermost = slot->top->outer;
        slot->top = slot->top->previous_same;
    }
    return true;
}

static AbtNameBinding *abt_name_env_lookup(AbtNameEnv *env, Atom *name) {
    AbtNameSlot *slot = abt_name_env_slot(env, name, false);
    return slot ? slot->top : NULL;
}

typedef enum {
    ABT_PARSE_VISIT,
    ABT_PARSE_BUILD_PLAIN,
    ABT_PARSE_BUILD_BIND,
    ABT_PARSE_ENTER,
    ABT_PARSE_LEAVE,
} AbtParseTaskKind;

typedef struct {
    AbtParseTaskKind kind;
    Atom *term;
    Atom **destination;
    Atom **elems;
    Atom *names;
    uint32_t count;
    CettaExprLen result_len;
} AbtParseTask;

typedef struct {
    AbtParseTask inline_tasks[64];
    AbtParseTask *tasks;
    size_t len;
    size_t cap;
} AbtParseStack;

static void abt_parse_stack_init(AbtParseStack *stack) {
    stack->tasks = stack->inline_tasks;
    stack->len = 0u;
    stack->cap = sizeof(stack->inline_tasks) / sizeof(stack->inline_tasks[0]);
}

static void abt_parse_stack_free(AbtParseStack *stack) {
    if (stack->tasks != stack->inline_tasks) free(stack->tasks);
}

static bool abt_parse_stack_push(AbtParseStack *stack, AbtParseTask task) {
    if (stack->len == stack->cap) {
        AbtParseTask *next = abt_grow(stack->tasks, stack->inline_tasks, stack->len,
                                      &stack->cap, sizeof(*next));
        if (!next) return false;
        stack->tasks = next;
    }
    stack->tasks[stack->len++] = task;
    return true;
}

static bool abt_parse_binders(Atom *names, uint32_t count) {
    if (!names || names->kind != ATOM_EXPR ||
        names->expr.len != (CettaExprLen)count + 1u ||
        !atom_is_symbol(names->expr.elems[0], "Binders"))
        return false;
    for (uint32_t i = 0u; i < count; i++) {
        Atom *name = names->expr.elems[i + 1u];
        if (!abt_syntax_binder_name(name)) return false;
        if (CETTA_ABT_MUTATION == 22) continue;
        for (uint32_t j = 0u; j < i; j++)
            if (atom_eq(names->expr.elems[j + 1u], name))
                return false;
    }
    return true;
}

Atom *abt_parse(const AbtSignature *signature, Arena *arena, Atom *syntax) {
    return abt_parse_notation(signature, arena, syntax, NULL, NULL, NULL);
}

Atom *abt_parse_notation(const AbtSignature *signature, Arena *arena, Atom *syntax,
                         AbtNotation expand, void *context, AbtIndexedSyntax indexed) {
    if (!signature || !arena || !syntax || signature->in_term_binders > 0u)
        return NULL;
    Atom *result = NULL;
    AbtParseStack stack;
    AbtActiveSet active;
    AbtTransformMemo memo;
    AbtNameEnv env;
    abt_parse_stack_init(&stack);
    abt_active_init(&active);
    abt_transform_memo_init(&memo);
    abt_name_env_init(&env);
    if (!abt_parse_stack_push(&stack, (AbtParseTask){
            ABT_PARSE_VISIT, syntax, &result, NULL, NULL, 0u, 0u}))
        goto fail;

    while (stack.len > 0u) {
        AbtParseTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_PARSE_ENTER) {
            if (!abt_name_env_enter(&env, arena, task.names, task.count))
                goto fail;
            continue;
        }
        if (task.kind == ABT_PARSE_LEAVE) {
            if (!abt_name_env_leave(&env, task.names, task.count)) goto fail;
            continue;
        }
        if (task.kind == ABT_PARSE_BUILD_PLAIN ||
            task.kind == ABT_PARSE_BUILD_BIND) {
            Atom *built = NULL;
            if (task.kind == ABT_PARSE_BUILD_PLAIN) {
                bool unchanged = true;
                for (CettaExprIndex i = 0u; i < task.term->expr.len; i++)
                    if (task.elems[i] != task.term->expr.elems[i]) {
                        unchanged = false;
                        break;
                    }
                built = unchanged
                    ? task.term
                    : atom_expr(arena, task.elems, task.result_len);
            } else {
                built = atom_expr(arena, task.elems, task.result_len);
            }
            if (!built || !abt_transform_memo_store(&memo, task.term,
                    (uint64_t)(uintptr_t)env.innermost, built))
                goto fail;
            *task.destination = built;
            abt_active_leave(&active, task.term);
            continue;
        }

        Atom *current = task.term;
        if (abt_syntax_binder_name(current)) {
            AbtNameBinding *binding = abt_name_env_lookup(&env, current);
            if (!binding) {
                if (current->kind == ATOM_SYMBOL) {
                    *task.destination = current;
                    continue;
                }
            } else {
                if (binding->level >= env.depth) goto fail;
                *task.destination = abt_make_idx(
                    arena, env.depth - binding->level - 1u);
                if (!*task.destination) goto fail;
                continue;
            }
        }
        if (current->kind != ATOM_EXPR) {
            *task.destination = current;
            continue;
        }
        uint64_t forbidden_index = 0u;
        if (abt_idx_index(current, &forbidden_index) != 0) goto fail;
        Atom *memoized = abt_transform_memo_lookup(
            &memo, current, (uint64_t)(uintptr_t)env.innermost);
        if (memoized) {
            *task.destination = memoized;
            continue;
        }

        if (expand) {
            current = expand(arena, current, context);
            if (!current || current->kind != ATOM_EXPR) goto fail;
        }
        bool is_bind = current->expr.len > 0u &&
            atom_is_symbol(current->expr.elems[0], "ABTBind");
        if (is_bind) {
            if (current->expr.len < 3u ||
                current->expr.elems[1]->kind != ATOM_SYMBOL ||
                !cetta_expr_len_fits_u32(current->expr.len - 3u))
                goto fail;
            uint32_t arity = (uint32_t)(current->expr.len - 3u);
            const AbtSignatureEntry *entry = abt_signature_lookup(
                signature, atom_symbol_current_id(current->expr.elems[1]), arity);
            uint32_t binder_count = abt_entry_max_depth(entry);
            Atom *names = current->expr.elems[2];
            if (!entry || binder_count == 0u ||
                !abt_parse_binders(names, binder_count) ||
                !abt_active_enter(&active, task.term, 0u) ||
                !cetta_expr_len_mul_fits_size(
                    (CettaExprLen)arity + 1u, sizeof(Atom *)))
                goto fail;
            Atom **elems = arena_alloc(
                arena, sizeof(*elems) * ((size_t)arity + 1u));
            if (!elems) goto fail;
            elems[0] = current->expr.elems[1];
            if (!abt_parse_stack_push(&stack, (AbtParseTask){
                    ABT_PARSE_BUILD_BIND, task.term, task.destination, elems,
                    NULL, 0u, (CettaExprLen)arity + 1u}))
                goto fail;
            for (uint32_t i = arity; i > 0u; i--) {
                uint32_t child = i - 1u;
                uint32_t field_depth = CETTA_ABT_MUTATION == 20
                    ? 0u : entry->depths[child];
                if (!abt_parse_stack_push(&stack, (AbtParseTask){
                        ABT_PARSE_LEAVE, NULL, NULL, NULL, names,
                        field_depth, 0u}) ||
                    !abt_parse_stack_push(&stack, (AbtParseTask){
                        ABT_PARSE_VISIT, current->expr.elems[child + 3u],
                        &elems[child + 1u], NULL, NULL, 0u, 0u}) ||
                    !abt_parse_stack_push(&stack, (AbtParseTask){
                        ABT_PARSE_ENTER, NULL, NULL, NULL, names,
                        field_depth, 0u}))
                    goto fail;
            }
            continue;
        }

        if (current != task.term) goto fail;
        /* A bound name in operator position is a use, including in
         * structural ABTBind syntax with no notation to expand. */
        bool symbolic_head = current->expr.len > 0u &&
            current->expr.elems[0]->kind == ATOM_SYMBOL &&
            (!env.depth || !abt_name_env_lookup(&env, current->expr.elems[0]));
        if (symbolic_head) {
            if (!cetta_expr_len_fits_u32(current->expr.len - 1u)) goto fail;
            const AbtSignatureEntry *entry = abt_signature_lookup(
                signature, atom_symbol_current_id(current->expr.elems[0]),
                (uint32_t)(current->expr.len - 1u));
            if (abt_entry_max_depth(entry) > 0u) {
                /* A value and its newly written neighbour have disjoint
                 * scopes. Never let a raw index refer to a written name. */
                if (env.depth || !indexed || !indexed(current) ||
                    !abt_transform_memo_store(&memo, current, 0u, current))
                    goto fail;
                *task.destination = current;
                continue;
            }
        }
        if (!abt_active_enter(&active, current, 0u) ||
            !cetta_expr_len_mul_fits_size(current->expr.len, sizeof(Atom *)))
            goto fail;
        Atom **elems = current->expr.len
            ? arena_alloc(arena, sizeof(*elems) * (size_t)current->expr.len)
            : NULL;
        if (current->expr.len && !elems) goto fail;
        if (symbolic_head) elems[0] = current->expr.elems[0];
        if (!abt_parse_stack_push(&stack, (AbtParseTask){
                ABT_PARSE_BUILD_PLAIN, current, task.destination, elems,
                NULL, 0u, current->expr.len}))
            goto fail;
        CettaExprIndex first = symbolic_head ? 1u : 0u;
        for (CettaExprIndex i = current->expr.len; i > first; i--)
            if (!abt_parse_stack_push(&stack, (AbtParseTask){
                    ABT_PARSE_VISIT, current->expr.elems[i - 1u],
                    &elems[i - 1u], NULL, NULL, 0u, 0u}))
                goto fail;
    }

    if (env.depth != 0u || !result ||
        !abt_scope_check(signature, 0u, result) || abt_memory_refused())
        goto fail;
    abt_name_env_free(&env);
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_parse_stack_free(&stack);
    return result;

fail:
    abt_name_env_free(&env);
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_parse_stack_free(&stack);
    return NULL;
}

static bool abt_scope_scan(const AbtSignature *signature, uint64_t initial_depth,
                          Atom *term, bool *has_notation, const AbtScopeMemo *memo) {
    if (!signature || !term || signature->in_term_binders > 0u) return false;
    if (!atom_may_mention_binder(term)) return true;
    AbtTaskStack stack;
    AbtActiveSet active;
    abt_tasks_init(&stack);
    abt_active_init(&active);
    if (!abt_task_push(&stack, (AbtTask){
            ABT_TASK_VISIT, term, initial_depth, NULL, NULL}))
        goto fail;
    while (stack.len > 0) {
        AbtTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_TASK_BUILD) {
            abt_active_leave(&active, task.term);
            if (memo && !task.depth && !*has_notation) memo->learn(memo->context, task.term);
            continue;
        }
        uint64_t variable = 0;
        int var_status = abt_idx_index(task.term, &variable);
        if (var_status < 0 || (var_status > 0 && variable >= task.depth))
            goto fail;
        /* A term in scope here is in scope under more binders as well. */
        if (var_status > 0 || task.term->kind != ATOM_EXPR ||
            abt_active_done(&active, task.term, task.depth)) continue;
        if (!abt_active_enter(&active, task.term, task.depth) ||
            !abt_task_push(&stack, (AbtTask){
                ABT_TASK_BUILD, task.term, task.depth, NULL, NULL}))
            goto fail;
        bool symbolic_head = task.term->expr.len > 0 &&
            task.term->expr.elems[0]->kind == ATOM_SYMBOL;
        const AbtSignatureEntry *entry = NULL;
        if (symbolic_head) {
            if (has_notation && atom_is_symbol(task.term->expr.elems[0], "ABTBind"))
                *has_notation = true;
            if (!cetta_expr_len_fits_u32(task.term->expr.len - 1u)) goto fail;
            entry = abt_signature_lookup(
                signature, atom_symbol_current_id(task.term->expr.elems[0]),
                (uint32_t)(task.term->expr.len - 1u));
        }
        CettaExprIndex first = symbolic_head ? 1u : 0u;
        for (CettaExprIndex i = task.term->expr.len; i > first; i--) {
            CettaExprIndex child = i - 1u;
            if (!atom_may_mention_binder(task.term->expr.elems[child]))
                continue;
            uint32_t field_depth = entry
                ? entry->depths[(uint32_t)(child - 1u)] : 0u;
            uint64_t child_depth = 0;
            if (!abt_depth_add(task.depth, field_depth, &child_depth)) goto fail;
            if (memo && !child_depth && memo->known(memo->context, task.term->expr.elems[child]))
                continue;
            if (!abt_task_push(&stack, (AbtTask){
                    ABT_TASK_VISIT, task.term->expr.elems[child], child_depth,
                    NULL, NULL}))
                goto fail;
        }
    }
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return true;

fail:
    abt_active_free(&active);
    abt_tasks_free(&stack);
    return false;
}

bool abt_scope_check(const AbtSignature *signature, uint64_t initial_depth,
                     Atom *term) {
    return abt_scope_scan(signature, initial_depth, term, NULL, NULL);
}

bool abt_scope_check_with(const AbtSignature *signature, Atom *term,
                          const AbtScopeMemo *memo) {
    bool notation = false;
    return abt_scope_scan(signature, 0, term, &notation, memo);
}

Atom *abt_parse_or_scoped(const AbtSignature *signature, Arena *arena, Atom *term,
                          const AbtScopeMemo *memo) {
    /* With no external notation a successful parse is the identity, and an
     * index that is out of scope has no parse either. Recognize both in the
     * scope traversal without allocating a second array of operands for
     * each internal node. */
    bool notation = false;
    bool closed = abt_scope_scan(signature, 0, term, &notation, memo);
    if (!notation) return closed ? term : NULL;
    Atom *read = abt_parse(signature, arena, term);
    return read ? read : closed && !abt_memory_refused() ? term : NULL;
}

typedef enum {
    ABT_PAIR_VISIT,
    ABT_PAIR_LEAVE,
} AbtPairTaskKind;

typedef struct {
    AbtPairTaskKind kind;
    Atom *left;
    Atom *right;
} AbtPairTask;

bool abt_alpha_eq(Atom *left, Atom *right) {
    if (!left || !right) return left == right;
    AbtPairTask inline_tasks[64];
    AbtPairTask *tasks = inline_tasks;
    size_t len = 1u;
    size_t cap = sizeof(inline_tasks) / sizeof(inline_tasks[0]);
    /* A left side without a cycle is a finite tree, and no cyclic right
     * side equals one. So only the left needs its active expressions. */
    AbtActiveSet active;
    AbtTransformMemo equal;
    abt_active_init(&active);
    abt_transform_memo_init(&equal);
    tasks[0] = (AbtPairTask){ABT_PAIR_VISIT, left, right};
    while (len > 0) {
        AbtPairTask task = tasks[--len];
        if (task.kind == ABT_PAIR_LEAVE) {
            abt_active_leave(&active, task.left);
            if (!abt_transform_memo_store(&equal, task.left,
                    (uint64_t)(uintptr_t)task.right, task.right))
                goto unequal;
            continue;
        }

        if (!task.left || !task.right) goto unequal;
        if (task.left->kind != task.right->kind) goto unequal;
        if (task.left->kind != ATOM_EXPR) {
            if (!atom_eq(task.left, task.right)) goto unequal;
            continue;
        }
        if (abt_is_quote_form(task.left) || abt_is_quote_form(task.right)) {
            if (!abt_is_quote_form(task.left) ||
                !abt_is_quote_form(task.right) ||
                !atom_eq(task.left, task.right))
                goto unequal;
            continue;
        }
        uint64_t left_index = 0;
        uint64_t right_index = 0;
        if (abt_idx_index(task.left, &left_index) < 0 ||
            abt_idx_index(task.right, &right_index) < 0)
            goto unequal;
        if (task.left->expr.len != task.right->expr.len) goto unequal;
        if (abt_transform_memo_lookup(&equal, task.left,
                (uint64_t)(uintptr_t)task.right))
            continue;

        /* Canonical ABTs are acyclic.  Reject recurrence so equality itself
           cannot become a cycle-driven memory blow-up, even when the two
           cyclic pointers are identical. */
        if (!abt_active_enter(&active, task.left, 0u)) goto unequal;

        size_t child_count = (size_t)task.left->expr.len;
        if (child_count > SIZE_MAX - 1u ||
            len > SIZE_MAX - (child_count + 1u))
            goto unequal;
        size_t required = child_count + 1u;
        while (len + required > cap) {
            AbtPairTask *next = abt_grow(tasks, inline_tasks, len, &cap, sizeof(*next));
            if (!next) goto unequal;
            tasks = next;
        }
        tasks[len++] = (AbtPairTask){
            ABT_PAIR_LEAVE, task.left, task.right};
        for (CettaExprIndex i = task.left->expr.len; i > 0u; i--) {
            CettaExprIndex child = i - 1u;
            tasks[len++] = (AbtPairTask){
                ABT_PAIR_VISIT,
                task.left->expr.elems[child],
                task.right->expr.elems[child]};
        }
    }
    abt_transform_memo_free(&equal);
    abt_active_free(&active);
    if (tasks != inline_tasks) free(tasks);
    return true;

unequal:
    abt_transform_memo_free(&equal);
    abt_active_free(&active);
    if (tasks != inline_tasks) free(tasks);
    return false;
}

/* ── Named operations over binders whose names occur in the term ───────── */

static bool abt_prefix_matches(Atom *const *prefix, uint32_t prefix_len,
                               Atom *term) {
    if (!term || term->kind != ATOM_EXPR ||
        term->expr.len < (CettaExprLen)prefix_len)
        return false;
    for (uint32_t i = 0; i < prefix_len; i++)
        if (!atom_eq(prefix[i], term->expr.elems[i])) return false;
    return true;
}

/* The telescope or pattern entry whose terms include term. */
const AbtSignatureEntry *abt_named_entry(const AbtSignature *signature,
                                         Atom *term) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return NULL;
    for (uint32_t i = 0; i < signature->len; i++) {
        const AbtSignatureEntry *entry = &signature->entries[i];
        if (entry->kind == ABT_ENTRY_FIXED ||
            term->expr.len !=
                (CettaExprLen)entry->prefix_len + (CettaExprLen)entry->arity)
            continue;
        if (abt_prefix_matches(entry->prefix, entry->prefix_len, term))
            return entry;
    }
    return NULL;
}

/* Atoms that can name a binder: a symbol, or an expression of symbols that
   ends in one string, such as (var "X"). */
static bool abt_name_shaped(Atom *atom) {
    if (!atom) return false;
    if (atom->kind == ATOM_VAR) return true;
    if (atom->kind == ATOM_SYMBOL) return true;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING)
        return true;
    if (atom->kind != ATOM_EXPR || atom->expr.len < 2u) return false;
    Atom *last = atom->expr.elems[atom->expr.len - 1u];
    if (last->kind != ATOM_GROUNDED || last->ground.gkind != GV_STRING)
        return false;
    for (CettaExprIndex i = 0; i + 1u < atom->expr.len; i++)
        if (atom->expr.elems[i]->kind != ATOM_SYMBOL) return false;
    return true;
}

bool abt_is_name(const AbtSignature *signature, const Atom *atom) {
    if (!signature || !atom) return false;
    Atom *candidate = (Atom *)atom;
    for (uint32_t i = 0; i < signature->names_len; i++) {
        const AbtNameClass *name_class = &signature->names[i];
        if (name_class->kind == ABT_NAME_LOGICAL_VARIABLE) {
            if (candidate->kind == ATOM_VAR) return true;
            continue;
        }
        if (name_class->kind == ABT_NAME_FORM) {
            if (candidate->kind == ATOM_EXPR &&
                candidate->expr.len ==
                    (CettaExprLen)name_class->prefix_len + 1u &&
                abt_prefix_matches(name_class->prefix, name_class->prefix_len,
                                   candidate)) {
                Atom *last = candidate->expr.elems[name_class->prefix_len];
                if (last->kind == ATOM_GROUNDED &&
                    last->ground.gkind == GV_STRING)
                    return true;
            }
            continue;
        }
        bool string_class = name_class->kind == ABT_NAME_STRING_INITIAL;
        const char *bytes = NULL;
        uint32_t len = 0u;
        if (string_class) {
            if (candidate->kind != ATOM_GROUNDED ||
                candidate->ground.gkind != GV_STRING)
                continue;
            bytes = candidate->ground.sval;
            len = (uint32_t)strlen(bytes);
        } else {
            if (candidate->kind != ATOM_SYMBOL) continue;
            bytes = atom_symbol_bytes(candidate);
            len = atom_symbol_length(candidate);
        }
        if (!bytes || len == 0u) continue;
        if (name_class->kind == ABT_NAME_SYMBOL_INITIAL || string_class) {
            unsigned char first = (unsigned char)bytes[0];
            if (first >= name_class->low && first <= name_class->high)
                return true;
        } else if (len > name_class->text_len &&
                   memcmp(bytes, name_class->text, name_class->text_len) == 0) {
            return true;
        }
    }
    return false;
}

/* The text of a name: a symbol's spelling or the final string. */
static bool abt_name_text(Atom *name, const char **text, uint32_t *len) {
    if (name->kind == ATOM_GROUNDED && name->ground.gkind == GV_STRING) {
        *text = name->ground.sval;
        *len = name->ground.slen;
        return true;
    }
    if (name->kind == ATOM_SYMBOL) {
        *text = atom_symbol_bytes(name);
        *len = atom_symbol_length(name);
        return *text != NULL;
    }
    if (!abt_name_shaped(name)) return false;
    Atom *last = name->expr.elems[name->expr.len - 1u];
    *text = last->ground.sval;
    *len = last->ground.slen;
    return true;
}

static Atom *abt_name_with_text(Arena *arena, Atom *name, const char *text) {
    if (name->kind == ATOM_SYMBOL) return atom_symbol(arena, text);
    if (name->kind == ATOM_GROUNDED) return atom_string(arena, text);
    CettaExprLen len = name->expr.len;
    Atom **elems = arena_alloc(arena, sizeof(*elems) * (size_t)len);
    if (!elems) return NULL;
    for (CettaExprLen i = 0; i + 1u < len; i++) elems[i] = name->expr.elems[i];
    elems[len - 1u] = atom_string(arena, text);
    return elems[len - 1u] ? atom_expr(arena, elems, len) : NULL;
}

/* A set of atoms under structural equality. */
typedef struct {
    Atom **slots;
    size_t cap;
    size_t used;
} AbtNameSet;

static void abt_name_set_init(AbtNameSet *set) {
    set->slots = NULL;
    set->cap = 0u;
    set->used = 0u;
}

static void abt_name_set_free(AbtNameSet *set) {
    free(set->slots);
    abt_name_set_init(set);
}

/* The member of the set that equals atom, or NULL. */
static Atom *abt_name_set_find(const AbtNameSet *set, Atom *atom) {
    if (set->cap == 0u) return NULL;
    size_t mask = set->cap - 1u;
    size_t pos = (size_t)atom_hash(atom) & mask;
    for (;;) {
        Atom *slot = set->slots[pos];
        if (!slot || atom_eq(slot, atom)) return slot;
        pos = (pos + 1u) & mask;
    }
}

static bool abt_name_set_has(const AbtNameSet *set, Atom *atom) {
    return abt_name_set_find(set, atom) != NULL;
}

static bool abt_name_set_add(AbtNameSet *set, Atom *atom) {
    if ((set->used + 1u) * 4u >= set->cap * 3u) {
        size_t next_cap = set->cap ? set->cap * 2u : 64u;
        if (next_cap < set->cap || next_cap > SIZE_MAX / sizeof(Atom *))
            return false;
        Atom **next = cetta_malloc(sizeof(*next) * next_cap);
        if (!next) return false;
        memset(next, 0, sizeof(*next) * next_cap);
        for (size_t i = 0; i < set->cap; i++) {
            Atom *old = set->slots[i];
            if (!old) continue;
            size_t pos = (size_t)atom_hash(old) & (next_cap - 1u);
            while (next[pos]) pos = (pos + 1u) & (next_cap - 1u);
            next[pos] = old;
        }
        free(set->slots);
        set->slots = next;
        set->cap = next_cap;
    }
    size_t mask = set->cap - 1u;
    size_t pos = (size_t)atom_hash(atom) & mask;
    for (;;) {
        Atom *slot = set->slots[pos];
        if (!slot) {
            set->slots[pos] = atom;
            set->used++;
            return true;
        }
        if (atom_eq(slot, atom)) return true;
        pos = (pos + 1u) & mask;
    }
}

/* One binder name in scope.  Frames are immutable and share their parents,
   so every task carries its own scope. */
typedef struct AbtFrame AbtFrame;
struct AbtFrame {
    Atom *name;
    Atom *value;
    uint32_t hash;
    uint64_t level;
    const AbtFrame *parent;
};

typedef struct AbtFrameBlock AbtFrameBlock;
struct AbtFrameBlock {
    AbtFrameBlock *next;
    size_t used;
    AbtFrame frames[256];
};

static AbtFrame *abt_frame_new(AbtFrameBlock **pool, const AbtFrame *parent,
                               Atom *name, Atom *value) {
    if (!*pool || (*pool)->used == sizeof((*pool)->frames) /
                                       sizeof((*pool)->frames[0])) {
        AbtFrameBlock *block = cetta_malloc(sizeof(*block));
        if (!block) return NULL;
        block->next = *pool;
        block->used = 0u;
        *pool = block;
    }
    AbtFrame *frame = &(*pool)->frames[(*pool)->used++];
    frame->name = name;
    frame->value = value;
    frame->hash = atom_hash(name);
    frame->level = parent ? parent->level + 1u : 1u;
    frame->parent = parent;
    return frame;
}

static void abt_frame_pool_free(AbtFrameBlock *pool) {
    while (pool) {
        AbtFrameBlock *next = pool->next;
        free(pool);
        pool = next;
    }
}

static const AbtFrame *abt_frame_lookup(const AbtFrame *env, Atom *atom,
                                        uint32_t hash) {
    for (; env; env = env->parent)
        if (env->hash == hash && atom_eq(env->name, atom)) return env;
    return NULL;
}

typedef enum {
    ABT_NAMED_FREE,
    ABT_NAMED_SUBST,
    ABT_NAMED_APART,
    ABT_NAMED_CANON,
    ABT_NAMED_INSTANCE,
} AbtNamedMode;

typedef struct {
    Atom *name;
    Atom *value;
    AbtNameSet free_names;
} AbtNamedBinding;

typedef struct {
    const AbtSignature *signature;
    Arena *arena;
    AbtNamedMode mode;
    AbtNamedBinding *bindings;
    size_t bindings_len;
    uint64_t levels;       /* largest binder level visited by CANON */
    AbtNameSet used;       /* every name of the inputs and every fresh name */
    AbtNameSet avoid;      /* APART: requested names and free names */
    AbtNameSet declared;   /* APART: names of the binders seen so far */
    AbtNameSet free_seen;  /* FREE */
    bool free_all;         /* FREE: every unbound name, not only variables */
    bool contextual_indices; /* CANON export: references use relative indices */
    Atom **free_list;
    size_t free_len;
    size_t free_cap;
    AbtFrameBlock *frames;
    CettaFrameIdentityScope identities;
    size_t fresh;          /* fresh names made so far, private ones too */
    Atom **receipts;
    size_t receipts_len;
    size_t receipts_cap;
    /* The frame of a name directly inside another frame, so that one frame
     * stands for one scope however often a shared term enters it. */
    AbtNameSet framed;
    AbtTransformMemo inner_frames;
} AbtNamed;

static void abt_named_init(AbtNamed *ctx, const AbtSignature *signature,
                           Arena *arena, AbtNamedMode mode) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->signature = signature;
    ctx->arena = arena;
    ctx->mode = mode;
    abt_name_set_init(&ctx->used);
    abt_name_set_init(&ctx->avoid);
    abt_name_set_init(&ctx->declared);
    abt_name_set_init(&ctx->free_seen);
    abt_name_set_init(&ctx->framed);
    abt_transform_memo_init(&ctx->inner_frames);
}

static void abt_named_free(AbtNamed *ctx) {
    for (size_t i = 0; i < ctx->bindings_len; i++)
        abt_name_set_free(&ctx->bindings[i].free_names);
    free(ctx->bindings);
    abt_name_set_free(&ctx->used);
    abt_name_set_free(&ctx->avoid);
    abt_name_set_free(&ctx->declared);
    abt_name_set_free(&ctx->free_seen);
    abt_name_set_free(&ctx->framed);
    abt_transform_memo_free(&ctx->inner_frames);
    free(ctx->free_list);
    free(ctx->receipts);
    cetta_frame_identity_scope_clear(&ctx->identities);
    abt_frame_pool_free(ctx->frames);
}

static bool abt_named_record_free(AbtNamed *ctx, Atom *name) {
    if (abt_name_set_has(&ctx->free_seen, name)) return true;
    if (!abt_name_set_add(&ctx->free_seen, name)) return false;
    if (ctx->free_len == ctx->free_cap) {
        size_t next = ctx->free_cap ? ctx->free_cap * 2u : 16u;
        if (next > SIZE_MAX / sizeof(Atom *)) return false;
        Atom **list = cetta_realloc(ctx->free_list, sizeof(*list) * next);
        if (!list) return false;
        ctx->free_list = list;
        ctx->free_cap = next;
    }
    ctx->free_list[ctx->free_len++] = name;
    return true;
}

/* Logical names receive private identities. A nominal name keeps its text
   without trailing digits, followed by the smallest unused positive number. */
static Atom *abt_named_fresh(AbtNamed *ctx, Atom *name) {
    if (name->kind == ATOM_VAR) {
        Atom *variable = atom_fresh_private_var(ctx->arena, &ctx->identities, name);
        if (variable) ctx->fresh++;
        return variable;
    }
    const char *text = NULL;
    uint32_t len = 0u;
    if (!abt_name_text(name, &text, &len)) return NULL;
    uint32_t base = len;
    while (base > 0u && text[base - 1u] >= '0' && text[base - 1u] <= '9')
        base--;
    if (base == 0u) base = len;
    if (len > UINT32_MAX - 24u) return NULL;
    char *buffer = cetta_malloc((size_t)base + 24u);
    if (!buffer) return NULL;
    memcpy(buffer, text, base);
    for (uint64_t k = 1u; k != 0u; k++) {
        snprintf(buffer + base, 24u, "%llu", (unsigned long long)k);
        Atom *candidate = abt_name_with_text(ctx->arena, name, buffer);
        if (!candidate) break;
        if (abt_name_set_has(&ctx->used, candidate)) continue;
        free(buffer);
        if (!abt_name_set_add(&ctx->used, candidate)) return NULL;
        ctx->fresh++;
        return candidate;
    }
    free(buffer);
    return NULL;
}

/* A substitution entry is active in env unless a binder of its name
   shadows it. */
static bool abt_named_would_capture(const AbtNamed *ctx, const AbtFrame *env,
                                    Atom *name) {
    if (abt_name_set_has(&ctx->avoid, name)) return true;
    for (size_t i = 0; i < ctx->bindings_len; i++) {
        const AbtNamedBinding *binding = &ctx->bindings[i];
        if (abt_frame_lookup(env, binding->name, atom_hash(binding->name)))
            continue;
        if (abt_name_set_has(&binding->free_names, name)) return true;
    }
    return false;
}

/* The name a binder takes in the result. */
static Atom *abt_named_decide(AbtNamed *ctx, const AbtFrame *env,
                              Atom *name) {
    switch (ctx->mode) {
    case ABT_NAMED_FREE:
    case ABT_NAMED_CANON:
        return name;
    case ABT_NAMED_SUBST:
        if (CETTA_ABT_MUTATION == 27 ||
            !abt_named_would_capture(ctx, env, name))
            return name;
        return abt_named_fresh(ctx, name);
    case ABT_NAMED_APART: {
        bool rename = abt_name_set_has(&ctx->avoid, name) ||
            (CETTA_ABT_MUTATION != 31 &&
             abt_name_set_has(&ctx->declared, name));
        Atom *result = rename ? abt_named_fresh(ctx, name) : name;
        if (!result || !abt_name_set_add(&ctx->declared, result)) return NULL;
        return result;
    }
    case ABT_NAMED_INSTANCE: {
        if (ctx->receipts_len > INT64_MAX) return NULL;
        Atom *result = abt_named_fresh(ctx, name);
        if (!result) return NULL;
        if (ctx->receipts_len == ctx->receipts_cap) {
            size_t cap = ctx->receipts_cap ? ctx->receipts_cap * 2u : 16u;
            if (cap < ctx->receipts_cap || cap > SIZE_MAX / sizeof(Atom *))
                return NULL;
            Atom **next = cetta_realloc(ctx->receipts, cap * sizeof(Atom *));
            if (!next) return NULL;
            ctx->receipts = next;
            ctx->receipts_cap = cap;
        }
        Atom *items[] = {atom_symbol(ctx->arena, "AbtBinding"),
                        atom_int(ctx->arena, (int64_t)ctx->receipts_len),
                        name, result};
        if (!items[0] || !items[1]) return NULL;
        Atom *receipt = atom_expr(ctx->arena, items, 4u);
        if (!receipt) return NULL;
        ctx->receipts[ctx->receipts_len++] = receipt;
        return result;
    }
    }
    return NULL;
}

/* A binder frame: canonical mode names each binder by its level. */
static AbtFrame *abt_named_frame(AbtNamed *ctx, const AbtFrame *parent,
                                 Atom *name, Atom *value) {
    uint64_t outer = (uint64_t)(uintptr_t)parent;
    if (!abt_name_set_add(&ctx->framed, name)) return NULL;
    name = abt_name_set_find(&ctx->framed, name);
    AbtFrame *frame = abt_transform_memo_lookup(&ctx->inner_frames, name, outer);
    if (frame && (ctx->mode == ABT_NAMED_CANON || atom_eq(frame->value, value)))
        return frame;
    frame = abt_frame_new(&ctx->frames, parent, name, value);
    if (!abt_transform_memo_store(&ctx->inner_frames, name, outer, frame))
        return NULL;
    if (ctx->mode == ABT_NAMED_CANON && CETTA_ABT_MUTATION != 29) {
        if (ctx->levels < frame->level) ctx->levels = frame->level;
        frame->value = abt_make_indexed(ctx->arena, "ABTLevel", frame->level);
        if (!frame->value) return NULL;
    }
    return frame;
}

typedef enum {
    ABT_NAMED_TASK_VISIT,
    ABT_NAMED_TASK_BUILD,
} AbtNamedTaskKind;

typedef enum {
    ABT_EACH_NONE,
    ABT_EACH_LIST,     /* the task's term is a list whose elements take it */
    ABT_EACH_ELEMENT,  /* the task's term is one of those elements */
} AbtEachRole;

typedef struct {
    AbtNamedTaskKind kind;
    Atom *term;
    const AbtFrame *env;
    Atom **destination;
    Atom **elems;
    AbtEachRole each_role;
    const AbtSignatureEntry *each_entry;
    uint32_t each_field;
    const AbtFrame *each_env;
    /* BUILD of a visited expression, which holds its cycle-guard slot. */
    bool owns_active;
    size_t names;  /* and the names that had been chosen at the visit */
} AbtNamedTask;

typedef struct {
    AbtNamedTask inline_tasks[64];
    AbtNamedTask *tasks;
    size_t len;
    size_t cap;
} AbtNamedStack;

static void abt_named_stack_init(AbtNamedStack *stack) {
    stack->tasks = stack->inline_tasks;
    stack->len = 0u;
    stack->cap = sizeof(stack->inline_tasks) / sizeof(stack->inline_tasks[0]);
}

static void abt_named_stack_free(AbtNamedStack *stack) {
    if (stack->tasks != stack->inline_tasks) free(stack->tasks);
}

static bool abt_named_push(AbtNamedStack *stack, AbtNamedTask task) {
    if (stack->len == stack->cap) {
        AbtNamedTask *next = abt_grow(stack->tasks, stack->inline_tasks, stack->len,
                                      &stack->cap, sizeof(*next));
        if (!next) return false;
        stack->tasks = next;
    }
    stack->tasks[stack->len++] = task;
    return true;
}

static bool abt_named_visit(AbtNamedStack *stack, Atom *term,
                            const AbtFrame *env, Atom **destination) {
    return abt_named_push(stack, (AbtNamedTask){
        ABT_NAMED_TASK_VISIT, term, env, destination, NULL,
        ABT_EACH_NONE, NULL, 0u, NULL, false, 0u});
}

/* Rebuild a part that the visit of its parent has read. */
static bool abt_named_build(AbtNamedStack *stack, Atom *term, Atom **elems,
                            Atom **destination) {
    return abt_named_push(stack, (AbtNamedTask){
        ABT_NAMED_TASK_BUILD, term, NULL, destination, elems,
        ABT_EACH_NONE, NULL, 0u, NULL, false, 0u});
}

/* The scope of element position `position` of an element task. */
static const AbtFrame *abt_named_position_env(const AbtNamedTask *task,
                                              uint32_t position) {
    if (task->each_role != ABT_EACH_ELEMENT || CETTA_ABT_MUTATION == 30)
        return task->env;
    const AbtSignatureEntry *entry = task->each_entry;
    for (uint32_t i = 0; i < entry->each_len; i++)
        if (entry->each[i].field == task->each_field &&
            entry->each[i].position == position)
            return task->each_env;
    return task->env;
}

static bool abt_named_is_each_field(const AbtSignatureEntry *entry,
                                    uint32_t field) {
    for (uint32_t i = 0; i < entry->each_len; i++)
        if (entry->each[i].field == field) return true;
    return false;
}

/* Visit a field of a binder node: scoped fields in scope_env, list fields
   with (Each ...) scopes element by element, other fields outside. */
static bool abt_named_visit_field(AbtNamedStack *stack,
                                  const AbtSignatureEntry *entry,
                                  uint32_t field, Atom *value,
                                  const AbtFrame *outer_env,
                                  const AbtFrame *scope_env,
                                  Atom **destination) {
    if (entry->scoped[field])
        return abt_named_visit(stack, value, scope_env, destination);
    if (abt_named_is_each_field(entry, field))
        return abt_named_push(stack, (AbtNamedTask){
            ABT_NAMED_TASK_VISIT, value, outer_env, destination, NULL,
            ABT_EACH_LIST, entry, field, scope_env, false, 0u});
    return abt_named_visit(stack, value, outer_env, destination);
}

/* A telescope declaration: its name and, if annotated, its annotation. */
static bool abt_named_declaration(const AbtSignatureEntry *entry, Atom *decl,
                                  Atom **name, Atom **annotation) {
    *annotation = NULL;
    if (entry->annotation_prefix &&
        abt_prefix_matches(entry->annotation_prefix,
                           entry->annotation_prefix_len, decl) &&
        decl->expr.len > (CettaExprLen)entry->annotation_name &&
        decl->expr.len > (CettaExprLen)entry->annotation_body) {
        *name = decl->expr.elems[entry->annotation_name];
        *annotation = decl->expr.elems[entry->annotation_body];
    } else {
        *name = decl;
    }
    return abt_name_shaped(*name);
}

static bool abt_named_expand_telescope(AbtNamed *ctx, AbtNamedStack *stack,
                                       const AbtNamedTask *task, Atom *current,
                                       const AbtSignatureEntry *entry,
                                       Atom **elems) {
    uint32_t binder_position = entry->prefix_len + entry->binder_field;
    Atom *carrier = current->expr.elems[binder_position];
    Atom *list = carrier;
    if (entry->binder_within != UINT32_MAX) {
        if (!carrier || carrier->kind != ATOM_EXPR ||
            carrier->expr.len <= (CettaExprLen)entry->binder_within)
            return false;
        list = carrier->expr.elems[entry->binder_within];
    }
    if (!list || list->kind != ATOM_EXPR || atom_is_list_rest(list))
        return false;
    /* The declarations are an expression's children or a list value's
       elements; a list keeps its tag where the declarations are rebuilt. */
    size_t base = atom_is_list(list) ? 1u : 0u;
    size_t count = (size_t)list->expr.len - base;
    const AbtFrame *binder_env = abt_named_position_env(task, binder_position);
    Atom **names = count ? cetta_malloc(sizeof(*names) * count) : NULL;
    Atom **annotations = count ? cetta_malloc(sizeof(*annotations) * count)
                               : NULL;
    const AbtFrame **chain = cetta_malloc(sizeof(*chain) * (count + 1u));
    bool ok = chain && (!count || (names && annotations));
    if (!ok) goto done;
    chain[0] = binder_env;
    for (size_t k = 0; k < count && ok; k++) {
        if (!abt_named_declaration(entry, list->expr.elems[base + k], &names[k],
                                   &annotations[k])) {
            ok = false;
            break;
        }
        Atom *out = abt_named_decide(ctx, chain[k], names[k]);
        AbtFrame *frame = out ? abt_named_frame(ctx, chain[k], names[k], out)
                              : NULL;
        if (!frame) ok = false;
        chain[k + 1u] = frame;
    }
    if (!ok) goto done;

    /* Scoped fields read the names of the frames built on their own outer
       scope, which differs from the binder field's under an (Each ...)
       scope of an enclosing binder. */
    for (uint32_t field = entry->arity; field > 0u && ok; field--) {
        uint32_t f = field - 1u;
        uint32_t position = entry->prefix_len + f;
        Atom *value = current->expr.elems[position];
        if (f == entry->binder_field) {
            Atom **decl_slots = count + base
                ? arena_alloc(ctx->arena, sizeof(*decl_slots) * (count + base))
                : NULL;
            if (count + base && !decl_slots) {
                ok = false;
                break;
            }
            if (base)
                decl_slots[0] = list->expr.elems[0];
            Atom **decl_elems = decl_slots ? decl_slots + base : NULL;
            Atom **list_slot = &elems[position];
            if (entry->binder_within != UINT32_MAX) {
                /* Rebuild the carrier around the rebuilt declarations. */
                Atom **carrier_elems = arena_alloc(
                    ctx->arena, sizeof(*carrier_elems) * (size_t)carrier->expr.len);
                if (!carrier_elems) {
                    ok = false;
                    break;
                }
                for (CettaExprIndex i = 0; i < carrier->expr.len; i++)
                    carrier_elems[i] = carrier->expr.elems[i];
                ok = abt_named_build(stack, carrier, carrier_elems, &elems[position]);
                list_slot = &carrier_elems[entry->binder_within];
            }
            ok = ok && abt_named_build(stack, list, decl_slots, list_slot);
            for (size_t k = count; k > 0u && ok; k--) {
                Atom *decl = list->expr.elems[base + k - 1u];
                Atom *out = chain[k]->value;
                if (!annotations[k - 1u]) {
                    decl_elems[k - 1u] = out;
                    continue;
                }
                Atom **inner = arena_alloc(
                    ctx->arena, sizeof(*inner) * (size_t)decl->expr.len);
                if (!inner) {
                    ok = false;
                    break;
                }
                for (CettaExprIndex i = 0; i < decl->expr.len; i++)
                    inner[i] = decl->expr.elems[i];
                inner[entry->annotation_name] = out;
                const AbtFrame *annotation_env =
                    CETTA_ABT_MUTATION == 25 ? chain[0] : chain[k - 1u];
                ok = abt_named_build(stack, decl, inner, &decl_elems[k - 1u]) &&
                     abt_named_visit(stack, annotations[k - 1u], annotation_env,
                                     &inner[entry->annotation_body]);
            }
            continue;
        }
        const AbtFrame *outer = abt_named_position_env(task, position);
        const AbtFrame *scope = chain[count];
        if (outer != binder_env) {
            /* Rebuild the declarations' frames on this field's outer scope,
               keeping the names already chosen. */
            scope = outer;
            for (size_t k = 0; k < count && ok; k++) {
                scope = abt_named_frame(ctx, scope, names[k],
                                        chain[k + 1u]->value);
                if (!scope) ok = false;
            }
            if (!ok) break;
        }
        ok = abt_named_visit_field(stack, entry, f, value, outer, scope,
                                   &elems[position]);
    }

done:
    free(names);
    free(annotations);
    free(chain);
    return ok;
}

/* Collect names once in occurrence order, rejecting cyclic expression paths.
 * A part that occurs more than once is read once.
 * For freshness, avoid every explicit spelling as well as declared names.
 * An ordinary compound spelling can contain other names. Only a declared
 * compound name is indivisible. */
static bool abt_named_collect(AbtNameSet *seen, const AbtSignature *signature,
                              Atom *root, bool freshness,
                              Atom ***ordered, size_t *count_out) {
    AbtTaskStack stack;
    AbtActiveSet active;
    Atom **names = NULL;
    size_t count = 0u, cap = 0u;
    bool ok = true;
    abt_tasks_init(&stack);
    abt_active_init(&active);
    ok = abt_task_push(&stack, (AbtTask){
        ABT_TASK_VISIT, root, 0u, NULL, NULL});
    while (stack.len > 0u && ok) {
        AbtTask task = stack.tasks[--stack.len];
        Atom *atom = task.term;
        if (task.kind == ABT_TASK_BUILD) {
            abt_active_leave(&active, atom);
            continue;
        }
        if (!atom) {
            ok = false;
            break;
        }
        bool declared = abt_is_name(signature, atom);
        if (freshness && !declared && abt_name_shaped(atom)) {
            if (!abt_name_set_add(seen, atom)) {
                ok = false;
                break;
            }
        }
        if (declared) {
            if (abt_name_set_has(seen, atom)) continue;
            if (!abt_name_set_add(seen, atom)) {
                ok = false;
                break;
            }
            if (!ordered) continue;
            if (count == cap) {
                if (cap > SIZE_MAX / 2u / sizeof(*names)) {
                    ok = false;
                    break;
                }
                cap = cap ? cap * 2u : 8u;
                Atom **next = cetta_realloc(names, sizeof(*next) * cap);
                if (!next) {
                    ok = false;
                    break;
                }
                names = next;
            }
            names[count++] = atom;
            continue;
        }
        if (atom->kind != ATOM_EXPR || abt_active_done(&active, atom, 0u))
            continue;
        ok = abt_active_enter(&active, atom, 0u) &&
             abt_task_push(&stack, (AbtTask){
                 ABT_TASK_BUILD, atom, 0u, NULL, NULL});
        for (CettaExprIndex i = atom->expr.len; i > 0u && ok; i--)
            ok = abt_task_push(&stack, (AbtTask){
                ABT_TASK_VISIT, atom->expr.elems[i - 1u], 0u, NULL, NULL});
    }
    abt_tasks_free(&stack);
    abt_active_free(&active);
    if (!ok) {
        free(names);
        return false;
    }
    if (ordered) *ordered = names;
    if (count_out) *count_out = count;
    return true;
}

/* The distinct variable names of a pattern, in first-occurrence order. */
static bool abt_named_pattern_names(const AbtSignature *signature, Atom *pattern,
                                    Atom ***names_out, size_t *count_out) {
    AbtNameSet seen;
    abt_name_set_init(&seen);
    bool ok = abt_named_collect(&seen, signature, pattern, false, names_out, count_out);
    abt_name_set_free(&seen);
    return ok;
}

static bool abt_named_expand_pattern(AbtNamed *ctx, AbtNamedStack *stack,
                                     const AbtNamedTask *task, Atom *current,
                                     const AbtSignatureEntry *entry,
                                     Atom **elems) {
    if (ctx->signature->names_len == 0u) return false;
    uint32_t pattern_position = entry->prefix_len + entry->binder_field;
    Atom **names = NULL;
    size_t count = 0u;
    if (!abt_named_pattern_names(ctx->signature,
                                 current->expr.elems[pattern_position],
                                 &names, &count))
        return false;
    Atom **outs = count ? cetta_malloc(sizeof(*outs) * count) : NULL;
    bool ok = !count || outs;
    /* Capture is decided against the scope of the pattern's scoped fields,
       which is the node's own scope. */
    for (size_t k = 0; k < count && ok; k++) {
        outs[k] = abt_named_decide(ctx, task->env, names[k]);
        if (!outs[k]) ok = false;
    }
    for (uint32_t field = entry->arity; field > 0u && ok; field--) {
        uint32_t f = field - 1u;
        uint32_t position = entry->prefix_len + f;
        const AbtFrame *outer = abt_named_position_env(task, position);
        const AbtFrame *scope = outer;
        for (size_t k = 0; k < count && ok; k++) {
            scope = abt_named_frame(ctx, scope, names[k], outs[k]);
            if (!scope) ok = false;
        }
        if (!ok) break;
        Atom *value = current->expr.elems[position];
        if (f == entry->binder_field) {
            /* The pattern's names are its binding occurrences. */
            ok = abt_named_visit(stack, value, scope, &elems[position]);
            continue;
        }
        if (CETTA_ABT_MUTATION == 26) scope = outer;
        ok = abt_named_visit_field(stack, entry, f, value, outer, scope,
                                   &elems[position]);
    }
    free(names);
    free(outs);
    return ok;
}

static const AbtNamedBinding *abt_named_binding(const AbtNamed *ctx,
                                                Atom *atom) {
    for (size_t i = 0; i < ctx->bindings_len; i++)
        if (atom_eq(ctx->bindings[i].name, atom)) return &ctx->bindings[i];
    return NULL;
}

/* Fresh names and names declared apart so far. */
static size_t abt_named_chosen(const AbtNamed *ctx) {
    return ctx->fresh + ctx->declared.used;
}

/* One traversal for every mode.  NULL means malformed or cyclic input.
   A term whose visit chose no name has the same result wherever it occurs
   in that scope. One whose visit chose a name is visited again there, and
   takes other names. */
static Atom *abt_named_run_from(AbtNamed *ctx, Atom *term,
                                const AbtFrame *environment) {
    Atom *result = NULL;
    AbtNamedStack stack;
    AbtActiveSet active;
    AbtTransformMemo memo;
    abt_named_stack_init(&stack);
    abt_active_init(&active);
    abt_transform_memo_init(&memo);
    if (!abt_named_visit(&stack, term, environment, &result)) goto fail;
    while (stack.len > 0u) {
        AbtNamedTask task = stack.tasks[--stack.len];
        if (task.kind == ABT_NAMED_TASK_BUILD) {
            bool unchanged = true;
            for (CettaExprIndex i = 0; i < task.term->expr.len; i++)
                if (task.elems[i] != task.term->expr.elems[i]) {
                    unchanged = false;
                    break;
                }
            Atom *built = unchanged
                ? task.term
                : atom_expr(ctx->arena, task.elems, task.term->expr.len);
            if (!built) goto fail;
            *task.destination = built;
            if (task.owns_active) {
                abt_active_leave(&active, task.term);
                if (task.each_role == ABT_EACH_NONE &&
                    task.names == abt_named_chosen(ctx) &&
                    !abt_transform_memo_store(&memo, task.term,
                        (uint64_t)(uintptr_t)task.env, built))
                    goto fail;
            }
            continue;
        }

        Atom *current = task.term;
        if (abt_name_shaped(current)) {
            uint32_t hash = atom_hash(current);
            const AbtNamedBinding *binding = ctx->mode == ABT_NAMED_SUBST
                ? abt_named_binding(ctx, current) : NULL;
            if (CETTA_ABT_MUTATION == 28 && binding) {
                *task.destination = binding->value;
                continue;
            }
            const AbtFrame *frame = abt_frame_lookup(task.env, current, hash);
            if (frame) {
                if (ctx->contextual_indices) {
                    *task.destination = abt_make_idx(
                        ctx->arena, task.env->level - frame->level);
                    if (!*task.destination) goto fail;
                } else {
                    *task.destination = frame->value;
                }
                continue;
            }
            if (binding) {
                *task.destination = binding->value;
                continue;
            }
            /* A compound spelling is a single name when declared as a
             * Form, bound in this scope, or explicitly substituted above.
             * Otherwise (signal "X") can be an ordinary application with
             * a name in its last field. Capture checks must still notice
             * the whole spelling as a possible explicit binder. */
            bool classify = current->kind == ATOM_EXPR ||
                (ctx->mode == ABT_NAMED_FREE && !ctx->free_all);
            bool declared = classify && abt_is_name(ctx->signature, current);
            if (ctx->mode == ABT_NAMED_FREE &&
                (ctx->free_all || declared) &&
                !abt_named_record_free(ctx, current))
                goto fail;
            if (current->kind != ATOM_EXPR || declared) {
                *task.destination = current;
                continue;
            }
        }
        if (current->kind != ATOM_EXPR || current->expr.len == 0u) {
            *task.destination = current;
            continue;
        }
        if (ctx->mode == ABT_NAMED_CANON &&
            atom_is_symbol(current->expr.elems[0], "ABTLevel"))
            goto fail;
        Atom *memoized = task.each_role == ABT_EACH_NONE
            ? abt_transform_memo_lookup(
                &memo, current, (uint64_t)(uintptr_t)task.env) : NULL;
        if (memoized) {
            *task.destination = memoized;
            continue;
        }
        if (!abt_active_enter(&active, current, 0u) ||
            !cetta_expr_len_mul_fits_size(current->expr.len, sizeof(Atom *)))
            goto fail;
        CettaExprLen len = current->expr.len;
        Atom **elems = arena_alloc(ctx->arena, sizeof(*elems) * (size_t)len);
        if (!elems || !abt_named_push(&stack, (AbtNamedTask){
                ABT_NAMED_TASK_BUILD, current, task.env, task.destination, elems,
                task.each_role, NULL, 0u, NULL, true, abt_named_chosen(ctx)}))
            goto fail;
        const AbtSignatureEntry *entry = task.each_role == ABT_EACH_LIST
            ? NULL : abt_named_entry(ctx->signature, current);
        if (!entry) {
            /* Undeclared data stays structural, but a declared binder cannot
             * evade its scope by appearing with a different arity. A list of
             * fields under Each is a carrier, not a constructor occurrence. */
            if (task.each_role != ABT_EACH_LIST) {
                for (uint32_t j = 0u; j < ctx->signature->len; j++) {
                    const AbtSignatureEntry *decl = &ctx->signature->entries[j];
                    if (decl->kind != ABT_ENTRY_FIXED &&
                        abt_prefix_matches(decl->prefix, decl->prefix_len, current))
                        goto fail;
                }
            }
            for (CettaExprIndex i = len; i > 0u; i--) {
                CettaExprIndex child = i - 1u;
                Atom *value = current->expr.elems[child];
                AbtNamedTask next = {
                    ABT_NAMED_TASK_VISIT, value, task.env, &elems[child], NULL,
                    ABT_EACH_NONE, NULL, 0u, NULL, false, 0u};
                if (task.each_role == ABT_EACH_LIST) {
                    next.each_role = ABT_EACH_ELEMENT;
                    next.each_entry = task.each_entry;
                    next.each_field = task.each_field;
                    next.each_env = task.each_env;
                } else if (task.each_role == ABT_EACH_ELEMENT) {
                    next.env = abt_named_position_env(&task, (uint32_t)child);
                }
                if (!abt_named_push(&stack, next)) goto fail;
            }
            continue;
        }
        for (uint32_t i = 0; i < entry->prefix_len; i++)
            elems[i] = current->expr.elems[i];
        bool expanded = entry->kind == ABT_ENTRY_TELESCOPE
            ? abt_named_expand_telescope(ctx, &stack, &task, current, entry,
                                         elems)
            : abt_named_expand_pattern(ctx, &stack, &task, current, entry,
                                       elems);
        if (!expanded) goto fail;
    }
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_named_stack_free(&stack);
    return result;

fail:
    abt_transform_memo_free(&memo);
    abt_active_free(&active);
    abt_named_stack_free(&stack);
    return NULL;
}

static Atom *abt_named_run(AbtNamed *ctx, Atom *term) {
    return abt_named_run_from(ctx, term, NULL);
}

/* Export the same canonical scope reading used by named alpha equality.
 * The explicit ambient frame is ordered newest first. Unbound dependencies
 * remain names; only an admitted binder or frame entry supplies a level. */
Atom *abt_contextual_canonical(const AbtSignature *signature, Arena *arena,
                               Atom *context, Atom *term) {
    Atom *const *names = NULL;
    CettaExprLen count = 0u;
    if (!signature || !arena || !term || signature->names_len == 0u ||
        !context || atom_is_list_rest(context) ||
        !atom_sequence_view(context, &names, &count)) return NULL;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_CANON);
    ctx.contextual_indices = true;
    const AbtFrame *environment = NULL;
    Atom *result = NULL;
    for (CettaExprIndex i = count; i > 0u; i--) {
        Atom *name = names[i - 1u];
        if (!abt_is_name(signature, name) ||
            abt_frame_lookup(environment, name, atom_hash(name))) goto done;
        environment = abt_named_frame(&ctx, environment, name, name);
        if (!environment) goto done;
    }
    result = abt_named_run_from(&ctx, term, environment);
done:
    abt_named_free(&ctx);
    return result;
}

static bool abt_named_collect_names(const AbtSignature *signature,
                                    AbtNameSet *set, Atom *term) {
    return abt_named_collect(set, signature, term, true, NULL, NULL);
}

/* Every unbound name of term, variable or not: any of them is captured by
   a binder of the same name. */
static bool abt_named_free_set(const AbtSignature *signature, Arena *arena,
                               Atom *term, AbtNameSet *out) {
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_FREE);
    ctx.free_all = true;
    bool ok = abt_named_run(&ctx, term) != NULL;
    for (size_t i = 0; ok && i < ctx.free_len; i++)
        ok = abt_name_set_add(out, ctx.free_list[i]);
    abt_named_free(&ctx);
    return ok;
}

/* The values about to replace logical variables belong to the caller.
 * Keep their free object names free in the receiving syntax. */
Atom *abt_avoid_capture(const AbtSignature *signature, Arena *arena, Atom *term,
                        Atom *const *values, size_t count) {
    if (!signature || !arena || !term || (count && !values)) return NULL;
    if (!count) return term;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_SUBST);
    Atom *result = NULL;
    for (size_t i = 0; i < count; ++i) {
        if (!abt_named_free_set(signature, arena, values[i], &ctx.avoid) ||
            !abt_named_collect_names(signature, &ctx.used, values[i])) goto done;
    }
    if (abt_named_collect_names(signature, &ctx.used, term)) result = abt_named_run(&ctx, term);
done:
    abt_named_free(&ctx);
    return result;
}

Atom *abt_free_names(const AbtSignature *signature, Arena *arena, Atom *term) {
    if (!signature || !arena || !term || signature->names_len == 0u)
        return NULL;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_FREE);
    Atom *result = NULL;
    if (abt_named_run(&ctx, term))
        result = atom_expr(arena, ctx.free_list, (CettaExprLen)ctx.free_len);
    abt_named_free(&ctx);
    return result;
}

Atom *abt_substitute(const AbtSignature *signature, Arena *arena,
                     Atom *bindings, Atom *term) {
    /* The pairs are an expression's children or a list value's elements. */
    Atom *const *pairs = NULL;
    CettaExprLen pair_count = 0u;
    if (!signature || !arena || !bindings || !term ||
        signature->names_len == 0u || atom_is_list_rest(bindings) ||
        !atom_sequence_view(bindings, &pairs, &pair_count))
        return NULL;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_SUBST);
    Atom *result = NULL;
    size_t count = (size_t)pair_count;
    ctx.bindings = count ? cetta_malloc(sizeof(*ctx.bindings) * count) : NULL;
    if (count && !ctx.bindings) goto done;
    for (size_t i = 0; i < count; i++) {
        Atom *pair = pairs[i];
        if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
            !abt_name_shaped(pair->expr.elems[0]) ||
            abt_named_binding(&ctx, pair->expr.elems[0]))
            goto done;
        AbtNamedBinding *binding = &ctx.bindings[ctx.bindings_len++];
        binding->name = pair->expr.elems[0];
        binding->value = pair->expr.elems[1];
        abt_name_set_init(&binding->free_names);
        if (!abt_named_free_set(signature, arena, binding->value,
                                &binding->free_names) ||
            !abt_named_collect_names(signature, &ctx.used, binding->value))
            goto done;
    }
    if (!abt_named_collect_names(signature, &ctx.used, term)) goto done;
    result = abt_named_run(&ctx, term);

done:
    abt_named_free(&ctx);
    return result;
}

Atom *abt_rename_bound(const AbtSignature *signature, Arena *arena,
                       Atom *avoid, Atom *term) {
    /* The names are an expression's children or a list value's elements. */
    Atom *const *names = NULL;
    CettaExprLen name_count = 0u;
    if (!signature || !arena || !avoid || !term ||
        signature->names_len == 0u || atom_is_list_rest(avoid) ||
        !atom_sequence_view(avoid, &names, &name_count))
        return NULL;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_APART);
    Atom *result = NULL;
    for (CettaExprIndex i = 0; i < name_count; i++) {
        Atom *name = names[i];
        if (!abt_name_shaped(name) || !abt_name_set_add(&ctx.avoid, name) ||
            !abt_name_set_add(&ctx.used, name))
            goto done;
    }
    if (!abt_named_free_set(signature, arena, term, &ctx.avoid) ||
        !abt_named_collect_names(signature, &ctx.used, term))
        goto done;
    result = abt_named_run(&ctx, term);

done:
    abt_named_free(&ctx);
    return result;
}

Atom *abt_instantiate(const AbtSignature *signature, Arena *arena,
                      Atom *avoid, Atom *term) {
    Atom *const *names = NULL;
    CettaExprLen count = 0u;
    if (!signature || !arena || !term || !avoid ||
        signature->names_len == 0u || atom_is_list_rest(avoid) ||
        !atom_sequence_view(avoid, &names, &count)) return NULL;
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_INSTANCE);
    Atom *result = NULL;
    for (CettaExprIndex i = 0u; i < count; i++)
        if (!abt_name_shaped(names[i]) || !abt_name_set_add(&ctx.used, names[i]))
            goto done;
    if (!abt_named_collect_names(signature, &ctx.used, term)) goto done;
    Atom *instance = abt_named_run(&ctx, term);
    if (!instance || ctx.receipts_len == SIZE_MAX ||
        !cetta_expr_len_mul_fits_size((CettaExprLen)ctx.receipts_len + 1u,
                                    sizeof(Atom *))) goto done;
    Atom **receipts = arena_alloc(
        arena, (ctx.receipts_len + 1u) * sizeof(Atom *));
    if (!receipts) goto done;
    receipts[0] = atom_symbol(arena, "AbtBindings");
    if (!receipts[0]) goto done;
    for (size_t i = 0u; i < ctx.receipts_len; i++)
        receipts[i + 1u] = ctx.receipts[i];
    Atom *evidence = atom_expr(arena, receipts, (CettaExprLen)ctx.receipts_len + 1u);
    Atom *head = atom_symbol(arena, "AbtInstance");
    result = evidence && head
        ? atom_expr3(arena, head, instance, evidence) : NULL;
done:
    abt_named_free(&ctx);
    return result;
}

static Atom *abt_named_canonical(const AbtSignature *signature, Arena *arena,
                                 Atom *term, uint64_t *levels) {
    AbtNamed ctx;
    abt_named_init(&ctx, signature, arena, ABT_NAMED_CANON);
    Atom *result = abt_named_run(&ctx, term);
    if (levels && *levels < ctx.levels) *levels = ctx.levels;
    abt_named_free(&ctx);
    return result;
}

bool abt_named_alpha_equal(const AbtSignature *signature, Arena *arena,
                           Atom *left, Atom *right, bool *equal) {
    if (!signature || !arena || !left || !right || !equal) return false;
    Atom *a = abt_named_canonical(signature, arena, left, NULL);
    Atom *b = a ? abt_named_canonical(signature, arena, right, NULL) : NULL;
    if (!a || !b) return false;
    *equal = atom_eq(a, b);
    return true;
}

/* Compare opened bodies at one common depth. The named traversal resolves
 * each use at its own declaration (including preceding telescope entries).
 * Binding the levels also weakens loose indices of enclosing fixed fields.
 * Only levels that occur in a term can appear in its contextual spine. */
bool abt_named_open_pair(const AbtSignature *named, const AbtSignature *fixed,
                         Arena *arena, Atom **left, Atom **right, uint64_t *depth) {
    if (!named || !fixed || !arena || !left || !*left || !right || !*right || !depth)
        return false;
    uint64_t levels = 0;
    Atom *a = abt_named_canonical(named, arena, *left, &levels);
    Atom *b = a ? abt_named_canonical(named, arena, *right, &levels) : NULL;
    if (!b || levels > UINT64_MAX - *depth) return false;
    for (uint64_t i = 1; i <= levels; ++i) {
        Atom *name = abt_make_indexed(arena, "ABTLevel", i);
        if (!name) return false;
        a = abt_bind(fixed, arena, name, a);
        b = abt_bind(fixed, arena, name, b);
        if (!a || !b) return false;
    }
    *left = a;
    *right = b;
    *depth += levels;
    return true;
}

static Atom *abt_call_expr(Arena *arena, Atom *head, Atom **args,
                           uint32_t nargs) {
    Atom **elems = arena_alloc(
        arena, sizeof(*elems) * ((size_t)nargs + 1u));
    if (!elems) return NULL;
    elems[0] = head;
    for (uint32_t i = 0; i < nargs; i++) elems[i + 1u] = args[i];
    return atom_expr(arena, elems, (CettaExprLen)nargs + 1u);
}

static Atom *abt_grounded_error(Arena *arena, Atom *head, Atom **args,
                                uint32_t nargs, const char *reason) {
    Atom *error = atom_error(arena, abt_call_expr(arena, head, args, nargs),
                             atom_symbol(arena, reason));
    return abt_memory_refused() ? NULL : error;
}

static Atom *abt_grounded_bool(Arena *arena, bool value) {
    return value ? atom_true(arena)
                 : abt_memory_refused() ? NULL : atom_false(arena);
}

static bool abt_grounded_int(Atom *atom, int64_t *value) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_INT)
        return false;
    *value = atom->ground.ival;
    return true;
}

static bool abt_signature_from_atom(AbtSignature *signature, Arena *arena,
                                    Atom *set) {
    abt_signature_init(signature);
    if (!abt_signature_add_defaults(signature, arena) ||
        !abt_signature_add_set(signature, set)) {
        abt_signature_free(signature);
        return false;
    }
    return true;
}

typedef enum {
    ABT_OP_NONE,
    ABT_OP_DEFAULT_SIGNATURES,
    ABT_OP_SIGNATURE_ADMITTED,
    ABT_OP_SHIFT,
    ABT_OP_SUBST,
    ABT_OP_CLOSE,
    ABT_OP_OPEN,
    ABT_OP_BIND,
    ABT_OP_PRINT,
    ABT_OP_PARSE,
    ABT_OP_SCOPE_CHECK,
    ABT_OP_ALPHA_EQ,
    ABT_OP_FREE_NAMES,
    ABT_OP_SUBSTITUTE,
    ABT_OP_RENAME_BOUND,
    ABT_OP_NAMED_ALPHA_EQ,
    ABT_OP_INSTANTIATE,
    ABT_OP_CONTEXTUAL_CANONICAL,
    ABT_OP_QUOTE_SYNTAX,
} AbtOpKind;

/* Hot paths compare interned SymbolIds, not bytes.  These fixed internal
 * operators are part of the builtin symbol set, so classification is both
 * side-effect free and independent of SymbolTable pointer lifetime. */
static AbtOpKind abt_op_kind(SymbolId id) {
    if (id == g_builtin_syms.abt_default_signatures)
        return ABT_OP_DEFAULT_SIGNATURES;
    if (id == g_builtin_syms.abt_signature_admitted)
        return ABT_OP_SIGNATURE_ADMITTED;
    if (id == g_builtin_syms.abt_shift)
        return ABT_OP_SHIFT;
    if (id == g_builtin_syms.abt_subst)
        return ABT_OP_SUBST;
    if (id == g_builtin_syms.abt_close)
        return ABT_OP_CLOSE;
    if (id == g_builtin_syms.abt_open)
        return ABT_OP_OPEN;
    if (id == g_builtin_syms.abt_bind)
        return ABT_OP_BIND;
    if (id == g_builtin_syms.abt_print)
        return ABT_OP_PRINT;
    if (id == g_builtin_syms.abt_parse)
        return ABT_OP_PARSE;
    if (id == g_builtin_syms.abt_scope_check)
        return ABT_OP_SCOPE_CHECK;
    if (id == g_builtin_syms.abt_alpha_eq)
        return ABT_OP_ALPHA_EQ;
    if (id == g_builtin_syms.abt_free_names)
        return ABT_OP_FREE_NAMES;
    if (id == g_builtin_syms.abt_substitute)
        return ABT_OP_SUBSTITUTE;
    if (id == g_builtin_syms.abt_rename_bound)
        return ABT_OP_RENAME_BOUND;
    if (id == g_builtin_syms.abt_named_alpha_eq)
        return ABT_OP_NAMED_ALPHA_EQ;
    if (id == g_builtin_syms.abt_instantiate)
        return ABT_OP_INSTANTIATE;
    if (id == g_builtin_syms.abt_contextual_canonical)
        return ABT_OP_CONTEXTUAL_CANONICAL;
    if (id == g_builtin_syms.abt_quote_syntax)
        return ABT_OP_QUOTE_SYNTAX;
    return ABT_OP_NONE;
}

bool abt_is_op(SymbolId id) {
    return abt_op_kind(id) != ABT_OP_NONE;
}

bool abt_op_data_arg(SymbolId id, uint32_t arg_index) {
    AbtOpKind kind = abt_op_kind(id);
    if (kind == ABT_OP_QUOTE_SYNTAX)
        return arg_index == 0u;
    if (kind == ABT_OP_DEFAULT_SIGNATURES)
        return arg_index == 0u;
    if (kind == ABT_OP_SIGNATURE_ADMITTED)
        return arg_index == 0u;
    if (kind == ABT_OP_SHIFT)
        return arg_index == 0u || arg_index == 3u;
    if (kind == ABT_OP_SUBST)
        return arg_index == 0u || arg_index == 2u || arg_index == 3u;
    if (kind == ABT_OP_CLOSE || kind == ABT_OP_OPEN ||
        kind == ABT_OP_BIND)
        return arg_index <= 2u;
    if (kind == ABT_OP_PRINT || kind == ABT_OP_PARSE)
        return arg_index <= 1u;
    if (kind == ABT_OP_SCOPE_CHECK)
        return arg_index == 0u || arg_index == 2u;
    if (kind == ABT_OP_ALPHA_EQ)
        return arg_index <= 1u;
    if (kind == ABT_OP_FREE_NAMES)
        return arg_index <= 1u;
    if (kind == ABT_OP_SUBSTITUTE || kind == ABT_OP_RENAME_BOUND ||
        kind == ABT_OP_NAMED_ALPHA_EQ || kind == ABT_OP_INSTANTIATE ||
        kind == ABT_OP_CONTEXTUAL_CANONICAL)
        return arg_index <= 2u;
    return false;
}

Atom *abt_grounded_dispatch(Arena *arena, Atom *head,
                            Atom **args, uint32_t nargs) {
    if (!head || head->kind != ATOM_SYMBOL) return NULL;
    SymbolId id = atom_symbol_current_id(head);
    AbtOpKind kind = abt_op_kind(id);
    /* Native ABT operations inspect values, not the Data-position carriers
     * used by their caller. Preserve each payload graph exactly as supplied.
     * ABT operations have at most four operands; wider calls follow the
     * existing arity-error path below. */
    Atom *values[4];
    if (nargs<=4u) {
        for (uint32_t i=0u;i<nargs;i++) values[i]=atom_prime_held_payload(args[i]);
        args=values;
    }
    if (kind == ABT_OP_QUOTE_SYNTAX) {
        if (nargs != 1u)
            return abt_grounded_error(arena, head, args, nargs,
                                      "ABTIncorrectArity");
        /* Reify raw guest syntax without forming Prime values inside it.
         * The chosen language's elaborator/interpreter remains an explicit
         * later operation. The Data argument carrier is not guest syntax;
         * its payload keeps its identities, sharing and scope records. */
        return atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.quote),
                          atom_prime_held_payload(args[0]));
    }
    if (kind == ABT_OP_DEFAULT_SIGNATURES) {
        if (nargs != 1u)
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        if (!atom_is_symbol(args[0], "AbtDefaultsV1"))
            return abt_grounded_error(
                arena, head, args, nargs,
                "ABTInvalidDefaultSignatureCapability");
        Atom *set = abt_default_signature_set(arena);
        return set ? set : abt_grounded_error(
            arena, head, args, nargs,
            "ABTDefaultSignaturesUnavailable");
    }
    if (kind == ABT_OP_ALPHA_EQ) {
        if (nargs != 2u)
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        return abt_grounded_bool(arena, abt_alpha_eq(args[0], args[1]));
    }
    if (kind == ABT_OP_FREE_NAMES || kind == ABT_OP_SUBSTITUTE ||
        kind == ABT_OP_RENAME_BOUND || kind == ABT_OP_NAMED_ALPHA_EQ ||
        kind == ABT_OP_INSTANTIATE || kind == ABT_OP_CONTEXTUAL_CANONICAL) {
        uint32_t expected = kind == ABT_OP_FREE_NAMES ? 2u : 3u;
        if (nargs != expected)
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        AbtSignature named;
        abt_signature_init(&named);
        if (!abt_signature_add_set(&named, args[0])) {
            abt_signature_free(&named);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTInvalidSignature");
        }
        if (named.names_len == 0u) {
            abt_signature_free(&named);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTNoVariableNames");
        }
        Atom *named_result = NULL;
        if (kind == ABT_OP_FREE_NAMES) {
            named_result = abt_free_names(&named, arena, args[1]);
        } else if (kind == ABT_OP_SUBSTITUTE) {
            named_result = abt_substitute(&named, arena, args[1], args[2]);
        } else if (kind == ABT_OP_RENAME_BOUND) {
            named_result = abt_rename_bound(&named, arena, args[1], args[2]);
        } else if (kind == ABT_OP_INSTANTIATE) {
            named_result = abt_instantiate(&named, arena, args[1], args[2]);
        } else if (kind == ABT_OP_CONTEXTUAL_CANONICAL) {
            named_result = abt_contextual_canonical(&named, arena, args[1], args[2]);
            /* The scope readout is code. A caller inspecting it must not
             * implicitly execute a command occurring in its payload. */
            if (named_result)
                named_result = atom_expr2(arena,
                    atom_symbol_id(arena, g_builtin_syms.quote), named_result);
        } else {
            bool equal = false;
            if (abt_named_alpha_equal(&named, arena, args[1], args[2], &equal))
                named_result = abt_grounded_bool(arena, equal);
        }
        abt_signature_free(&named);
        return named_result ? named_result : abt_grounded_error(
            arena, head, args, nargs, "ABTInvalidNamedTerm");
    }
    if (!abt_is_op(id)) return NULL;
    if (nargs < 1u)
        return abt_grounded_error(
            arena, head, args, nargs, "ABTIncorrectArity");

    AbtSignature signature;
    bool signature_ok = abt_signature_from_atom(
        &signature, arena, args[0]);
    if (kind == ABT_OP_SIGNATURE_ADMITTED) {
        if (nargs != 1u) {
            if (signature_ok) abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        if (signature_ok) abt_signature_free(&signature);
        return abt_grounded_bool(arena, signature_ok);
    }
    if (!signature_ok)
        return abt_grounded_error(
            arena, head, args, nargs, "ABTInvalidSignature");

    Atom *result = NULL;
    if (kind == ABT_OP_SHIFT) {
        int64_t delta = 0, cutoff = 0;
        if (nargs != 4u || !abt_grounded_int(args[1], &delta) ||
            !abt_grounded_int(args[2], &cutoff) || cutoff < 0) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTInvalidArguments");
        }
        result = abt_shift(
            &signature, arena, delta, (uint64_t)cutoff, args[3]);
    } else if (kind == ABT_OP_SUBST) {
        int64_t index = 0;
        if (nargs != 4u || !abt_grounded_int(args[1], &index) || index < 0) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTInvalidArguments");
        }
        result = abt_subst(
            &signature, arena, (uint64_t)index, args[2], args[3]);
    } else if (kind == ABT_OP_CLOSE) {
        if (nargs != 3u) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        result = abt_close(&signature, arena, args[1], args[2]);
    } else if (kind == ABT_OP_OPEN) {
        if (nargs != 3u) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        result = abt_open(&signature, arena, args[1], args[2]);
    } else if (kind == ABT_OP_BIND) {
        if (nargs != 3u) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        result = abt_bind(&signature, arena, args[1], args[2]);
    } else if (kind == ABT_OP_PRINT) {
        if (nargs != 2u) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        result = abt_print(&signature, arena, args[1]);
    } else if (kind == ABT_OP_PARSE) {
        if (nargs != 2u) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTIncorrectArity");
        }
        result = abt_parse(&signature, arena, args[1]);
    } else if (kind == ABT_OP_SCOPE_CHECK) {
        int64_t depth = 0;
        if (nargs != 3u || !abt_grounded_int(args[1], &depth) || depth < 0) {
            abt_signature_free(&signature);
            return abt_grounded_error(
                arena, head, args, nargs, "ABTInvalidArguments");
        }
        bool valid = abt_scope_check(
            &signature, (uint64_t)depth, args[2]);
        abt_signature_free(&signature);
        return abt_grounded_bool(arena, valid);
    }
    abt_signature_free(&signature);
    return result ? result : abt_grounded_error(
        arena, head, args, nargs, "ABTInvalidTerm");
}
