/* The checker as the receiver of an export. An entry becomes a term of the
 * kernel's store, and a declaration is checked before it becomes visible. */
#define _GNU_SOURCE
#include "lean_qdag.h"
#include "lean_mm0.h"
#include "lean_parallel.h"
#include "deep_call.h"
#include "eval.h"
#include "runtime_names.h"
#include "symbol.h"

#include <inttypes.h>
#include <string.h>
#include <time.h>

typedef struct {
    LeanHistory *history;
    LeanSource *source;
    LeanReceipts *receipts;
    LeanReadStats *stats;
    LeanWaveDriver *wave;
    size_t declared;
    uint8_t pending_quot;
    bool header_seen;
    CettaNativeSha256 digest;
    /* What is settled, once a declaration is in doubt. */
    struct { const char *reason; LeanTerm attempted; size_t line, count, checked, roots; uint8_t quot; } doubt;
} Stream;

/* One history follows one version of the logic. */
static bool check_header(void *to, const char *format, const char *release, const LeanVersion *version) {
    LeanKernel *k = &((Stream *)to)->history->kernel;
    (void)format;
    (void)release;
    if (k->count && version != k->version) return lean_fail(k, LEAN_DECLINE, "export version");
    if (k->retain_equations && version->declares_features)
        return lean_fail(k, LEAN_DECLINE, "receipt theory version");
    k->version = version;
    ((Stream *)to)->header_seen = true;
    return true;
}

LeanRef lean_entry_term(LeanKernel *k, const LeanEntry *e) {
    if (e->alias) return e->left;
    switch (e->tag) {
    case L_APP: return app(k, e->left, e->right);
    case L_LAM: return lam(k, e->left, e->right);
    case L_PI: return pi(k, e->left, e->right);
    case L_CONST:
        return constant(k, e->name, e->count ? lean_vector(k, e->levels, e->count) : k->nil);
    case L_VAR: return var(k, e->index);
    case L_SORT: return sort(k, e->left);
    case L_PROJ:
        return projection(k, e->name, e->index, e->left);
    case L_LET: {
        LeanTerm body = bind_term(k, e->right);
        return body ? LEAN_NODE(k, L_LET, e->left, e->value, body) : 0;
    }
    case L_NAME: case L_NUMBER: return lean_longer_name(k, e->left, e);
    case L_PARAM: return LEAN_NODE(k, L_PARAM, e->name);
    case L_SUCC: return succ(k, e->left);
    case L_MAX: case L_IMAX: return LEAN_NODE(k, e->tag, e->left, e->right);
    case L_NAT: return LEAN_NODE(k, L_NAT, tc_number(k->terms, e->text, e->length));
    case L_STRING: return LEAN_NODE(k, L_STRING, tc_string(k->terms, e->text, e->length));
    case L_BYTES:
        if (k->version->has_byte_arrays) return LEAN_NODE(k, L_BYTES, tc_string(k->terms, e->text, e->length));
        lean_fail(k, LEAN_DECLINE, "byte array literal");
        return 0;
    default:
        lean_malformed(k);
        return 0;
    }
}

static LeanRef check_entry(void *to, const LeanEntry *e) {
    return lean_entry_term(&((Stream *)to)->history->kernel, e);
}

/* A transitional export can use the old header with the new family
 * shape. Recognize it only before the very first declaration and
 * require the complete shape. A prefix cannot change its logic. */
static bool family_version(LeanKernel *k, bool declares) {
    if (declares == k->version->declares_features) return true;
    if (!declares) return lean_fail(k, LEAN_REFUSE, "missing inductive features");
    if (k->count) return lean_fail(k, LEAN_REFUSE, "mixed inductive features");
    if (k->retain_equations) return lean_fail(k, LEAN_DECLINE, "receipt theory version");
    k->version = lean_version("3.2.0");
    return true;
}

/* An unsafe or partial declaration is no part of the logic. Lean checks an
 * export without them, and nothing here checks them either. So the document
 * goes on without this one: a declaration that uses it is wrong, and
 * otherwise the document stays unsettled. */
static void pass_over(LeanKernel *k, LeanTerm name) {
    if (name == k->nat) k->skipped_literals |= 1u << L_NAT;
    if (name == k->string) k->skipped_literals |= 1u << L_STRING;
    if (name == k->byte_array) k->skipped_literals |= 1u << L_BYTES;
    if (!k->doubt) k->doubt = "unsafe or partial declaration";
}

static LeanTerm span_term(LeanKernel *k, const LeanBlockForm *block, LeanSpan s) {
    return s.count ? lean_vector(k, block->refs + s.at, s.count) : k->nil;
}

static bool declaration(LeanKernel *k, const LeanBlockForm *block, const LeanDeclForm *form, LeanDecl *decl) {
    if (form->kind == LD_FAMILY && !family_version(k, form->declares)) return false;
    if (form->safety != LEAN_SAFE) return true;
    if (form->on_record && (!k->facts || form->kind > LD_OPAQUE)) return lean_malformed(k);
    const LeanRef *params = block->refs + form->params.at;
    for (uint32_t i = 0; i < form->params.count; ++i)
        for (uint32_t j = 0; j < i; ++j)
            if (params[j] == params[i]) return lean_fail(k, LEAN_REFUSE, "duplicate universe parameter");
    *decl = (LeanDecl){.kind=form->kind, .name=form->name, .params=span_term(k, block, form->params),
        .type=form->type, .value=form->value, .family=form->family,
        .num_params=form->num_params, .indices=form->indices, .fields=form->fields, .ordinal=form->ordinal,
        .nested=form->nested, .motives=form->motives, .minors=form->minors, .height=form->height,
        .features=form->features, .recursive=form->recursive, .reflexive=form->reflexive,
        .singleton=form->singleton, .on_record=form->on_record};
    if (form->kind != LD_CTOR && form->kind != LD_AXIOM && form->kind != LD_QUOT)
        decl->members = span_term(k, block, form->members);
    if (form->kind == LD_FAMILY) decl->ctors = span_term(k, block, form->ctors);
    if (k->status || !form->rules.count) return !k->status;
    decl->rules = calloc(form->rules.count, sizeof *decl->rules);
    if (!decl->rules) return lean_fail(k, LEAN_RESOURCE, "recursor equations");
    decl->rule_count = form->rules.count;
    for (uint32_t i = 0; i < decl->rule_count; ++i) {
        const LeanRef *rule = block->refs + form->rules.at + 3 * (size_t)i;
        decl->rules[i] = (LeanEquation){.constructor=rule[0], .fields=rule[1], .value=rule[2]};
    }
    return true;
}

/* Only the type record installs the quotient package. An earlier
 * descriptor can be checked now, but grants no new constants. */
static bool quotient(Stream *s, LeanBlock *block) {
    LeanKernel *k = &s->history->kernel;
    if (!block->decls->ordinal) {
        if (!lean_admit(k, block)) return false;
        k->quot_seen |= s->pending_quot;
        s->pending_quot = 0;
        return true;
    }
    uint8_t bit = (uint8_t)(1u << block->decls->ordinal);
    if (s->pending_quot & bit) return lean_fail(k, LEAN_REFUSE, "duplicate quotient record");
    if (!lean_quotient_record(k, block->decls)) return false;
    if (k->quot_seen) k->quot_seen |= bit;
    else s->pending_quot |= bit;
    return true;
}

static bool admit_block(Stream *s, const LeanBlockForm *form) {
    LeanKernel *k = &s->history->kernel;
    LeanBlock block = {.families=form->families, .constructors=form->constructors, .recursors=form->recursors,
        .size=form->size, .decls=calloc(form->size, sizeof *block.decls)};
    if (!block.decls) return lean_fail(k, LEAN_RESOURCE, "block");
    bool ok = true, inside = true;
    if (form->size > 1) {
        LeanSafety first_safety = form->decls[0].safety;
        for (uint32_t i = 1; i < form->size; ++i) {
            if (form->decls[i].safety != first_safety) {
                s->source->attempted = form->decls[i].name;
                ok = lean_fail(k, LEAN_REFUSE, "inconsistent inductive safety");
                break;
            }
        }
    }
    for (uint32_t i = 0; ok && inside && i < form->size; ++i) {
        const LeanDeclForm *d = &form->decls[i];
        ok = declaration(k, form, d, &block.decls[i]);
        inside = d->safety == LEAN_SAFE;
        if (!ok) s->source->attempted = d->name;
        else if (!inside) pass_over(k, d->name);
    }
    if (ok && inside) ok = form->decls->kind == LD_QUOT ? quotient(s, &block) : lean_admit(k, &block);
    for (uint32_t i = 0; i < block.size; ++i) free(block.decls[i].rules);
    free(block.decls);
    return ok && !k->status;
}

enum { LEAN_HEADROOM = 3 << 24 };

/* Collection runs only after a complete declaration. The source holds
 * every term that later records can still refer to. Declaration records and any
 * saved arithmetic derivations can also own terms created by checking. */
static bool retain(TcRetainer *r, LeanTerm x) {
    return !x || tc_retain_term(r, x);
}

static bool retain_law(TcRetainer *r, const LeanGraph *g) {
    TcRootColumn context = {0}, left = {0}, right = {0};
    for (size_t i = 0; i < g->size; ++i) {
        const LeanStep *s = &g->nodes[i];
        if (!tc_retain_next(r, &context, s->context) || !tc_retain_next(r, &left, s->a) ||
            !tc_retain_next(r, &right, s->b)) return false;
    }
    /* Both halves of a key are terms. A blocked comparison also
     * records a term as its value, where the others name proofs. */
    const TcTermMemo *tables[] = {&g->inferred, &g->weak, &g->head};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        const TcTermMemo *t = tables[i];
        for (size_t j = 0; j < t->capacity; ++j) {
            TcTermEntry e = t->slots[j];
            if (e.value && (!retain(r, (LeanTerm)(e.key >> 32)) || !retain(r, (LeanTerm)e.key)))
                return false;
        }
    }
    const TcTripleMemo *triples[] = {&g->compared, &g->blocked};
    for (size_t i = 0; i < 2; ++i) {
        const TcTripleMemo *t = triples[i];
        for (size_t j = 0; j < t->capacity; ++j) {
            TcTripleEntry e = t->slots[j];
            if (e.value && (!retain(r, e.g) || !retain(r, e.a) || !retain(r, e.b)))
                return false;
            if (t == &g->blocked && e.value && !retain(r, e.value)) return false;
        }
    }
    return true;
}

static bool retain_stream(TcRetainer *r, const void *context) {
    const Stream *s = context;
    const LeanKernel *k = &s->history->kernel;
    if (!s->source->retain(s->source, r) || !retain(r, s->doubt.attempted)) return false;
    bool store = k->retain_history && !s->receipts && !k->trace &&
                 k->version->reveals_theorems && !k->doubt;
    if (s->declared > k->count) return false;
    for (size_t i = s->declared; i < k->count; ++i) {
        const LeanDecl *d = k->decls + i;
        LeanTerm value = store && d->kind == LD_THM ? 0 : d->value;
        const LeanTerm fields[] = {d->name, d->params, d->type, value, d->family, d->members,
            d->ctors, d->field_levels, d->field_uses, d->level, d->radix, d->lookup.constructor,
            d->lookup.sequence};
        for (size_t j = 0; j < sizeof fields / sizeof *fields; ++j)
            if (!retain(r, fields[j])) return false;
        for (uint32_t j = 0; j < d->rule_count; ++j)
            if (!retain(r, d->rules[j].constructor) || !retain(r, d->rules[j].value) ||
                !retain(r, d->rules[j].lhs) || !retain(r, d->rules[j].type)) return false;
    }
    /* The reader, definitions, recursors and all other ordinary
     * owners have retained their complete graphs. Only a theorem's
     * remaining, private expressions are eligible for storage. */
    if (store) {
        for (size_t i = s->declared; i < k->count; ++i) {
            LeanDecl *d = k->decls + i;
            if (d->kind == LD_THM && d->value && !tc_retain_stored(r, d->value, &d->stored))
                return false;
        }
    }
    if (s->receipts) {
        for (size_t i = 0; i < NAT_OPS; ++i)
            if (!retain_law(r, &s->receipts->laws[i].graph)) return false;
    }
    return true;
}

static bool collect_stream(Stream *s) {
    LeanHistory *h = s->history;
    LeanKernel *k = &h->kernel;
    size_t live = tc_terms_live(k->terms);
    if (live < h->collect_at) return true;
    if (s->stats && live > s->stats->peak_terms) s->stats->peak_terms = live;
    lean_release_scratch(k);
    tc_binder_forget_recycled(k->binder);
    if (s->receipts) {
        free(s->receipts->expanded.slots);
        s->receipts->expanded = (TcTermMemo){0};
    }
    /* Each release only visits the current declaration. After that
     * boundary the document's earlier roots cannot change. Rollback
     * happens after the last collection of the checking stream. */
    bool ok;
    if (h->prefix || (k->retain_history && !s->receipts)) {
        ok = tc_terms_collect_append(k->terms, h->pinned, retain_stream, s, &h->prefix);
        if (ok) {
            for (size_t i = s->declared; i < k->count; ++i)
                if (k->decls[i].stored) k->decls[i].value = 0;
            s->source->kept(s->source);
            s->declared = k->count;
        }
    } else ok = tc_terms_collect_from(k->terms, h->pinned, retain_stream, s);
    if (ok && s->stats) ++s->stats->collections;
    /* Allow twice the live terms again while they are few. Bounding the
     * allowance keeps the peak near the size of a large library. */
    live = tc_terms_live(k->terms);
    size_t stored = tc_stored_count(h->prefix);
    size_t total = stored < LEAN_HEADROOM ? live + stored : LEAN_HEADROOM;
    h->collect_at = live + (total < LEAN_HEADROOM / 2 ? 2 * total : LEAN_HEADROOM) + 262144;
    return ok || lean_fail(k, LEAN_RESOURCE, "collecting term store");
}

/* Admit one already-parsed safe singleton declaration on master (used by the
 * parallel wave driver for n==1 fast paths, stale rechecks, and earliest-error
 * diagnostic replay). Does not trigger store collection mid-wave. */
static bool admit_singleton_serial(void *vstream, const LeanDecl *decl, bool mentioned,
                                   size_t line, LeanTerm attempted, uint64_t remaining) {
    Stream *s = (Stream *)vstream;
    LeanHistory *h = s->history;
    LeanKernel *k = &h->kernel;
    size_t before = k->count, checked = k->checked;
    uint8_t quot = k->quot_seen;
    uint64_t work = k->work, proofs = k->proofs;
    k->line = line;
    k->remaining = remaining;
    s->source->attempted = attempted;
    LeanDecl copy = *decl;
    LeanBlock block = {.size = 1, .decls = &copy};
    if (!lean_admit(k, &block)) lean_malformed(k);
    else {
        if (k->count > before) ++k->checked;
        if (k->checked == checked) return true;
        if (lean_reserve(k, (void **)&h->roots, &h->capacity, h->size + 1, sizeof(*h->roots))) {
            h->roots[h->size++] = attempted;
            if (s->stats) {
                if (k->work - work > s->stats->max_work) {
                    s->stats->max_work = k->work - work;
                    s->stats->max_work_line = line;
                    s->stats->max_work_name = attempted;
                }
                if (k->proofs - proofs > s->stats->max_proofs) {
                    s->stats->max_proofs = k->proofs - proofs;
                    s->stats->max_proofs_line = line;
                }
            }
            if (h->per_declaration) k->remaining = h->budget;
            for (size_t j = before; h->checking && j < k->count; ++j) {
                LeanDecl *entry = k->decls + j;
                if (entry->kind == LD_OPAQUE || (entry->kind == LD_THM &&
                    (!k->version->reveals_theorems || !mentioned)))
                    entry->value = 0;
            }
            return true;
        }
    }
    lean_restore(k, before, quot);
    k->checked = checked;
    return lean_fail(k, LEAN_FAULT, "incomplete declaration");
}

/* Flush any open parallel wave, preserving an earlier wave failure ahead of
 * any error already recorded on master for a later block or parse record. */
static bool admit_block_serial(void *vstream, const LeanBlock *block_in,
                               size_t line, LeanTerm attempted, uint64_t remaining) {
    Stream *s = (Stream *)vstream;
    LeanHistory *h = s->history;
    LeanKernel *k = &h->kernel;
    size_t before = k->count, checked = k->checked;
    uint8_t quot = k->quot_seen;
    uint64_t work = k->work, proofs = k->proofs;
    k->line = line;
    k->remaining = remaining;
    s->source->attempted = attempted;
    LeanBlock copy = *block_in;
    copy.decls = calloc(block_in->size, sizeof(*copy.decls));
    if (!copy.decls) return lean_fail(k, LEAN_RESOURCE, "block");
    for (uint32_t i = 0; i < block_in->size; ++i) {
        copy.decls[i] = block_in->decls[i];
        if (copy.decls[i].rule_count) {
            size_t nb = copy.decls[i].rule_count * sizeof(*copy.decls[i].rules);
            copy.decls[i].rules = malloc(nb);
            if (!copy.decls[i].rules) {
                for (uint32_t j = 0; j < i; ++j) free(copy.decls[j].rules);
                free(copy.decls);
                return lean_fail(k, LEAN_RESOURCE, "block");
            }
            memcpy(copy.decls[i].rules, block_in->decls[i].rules, nb);
        }
    }
    bool ok = lean_admit(k, &copy);
    for (uint32_t i = 0; i < block_in->size; ++i) free(copy.decls[i].rules);
    free(copy.decls);
    if (!ok) lean_malformed(k);
    else {
        if (k->count > before) ++k->checked;
        if (k->checked == checked) return true;
        if (lean_reserve(k, (void **)&h->roots, &h->capacity, h->size + 1, sizeof(*h->roots))) {
            h->roots[h->size++] = attempted;
            if (s->stats) {
                if (k->work - work > s->stats->max_work) {
                    s->stats->max_work = k->work - work;
                    s->stats->max_work_line = line;
                    s->stats->max_work_name = attempted;
                }
                if (k->proofs - proofs > s->stats->max_proofs) {
                    s->stats->max_proofs = k->proofs - proofs;
                    s->stats->max_proofs_line = line;
                }
            }
            if (h->per_declaration) k->remaining = h->budget;
            return true;
        }
    }
    lean_restore(k, before, quot);
    return false;
}

static bool flush_wave_ahead_of_error(Stream *s, bool *wave_failed) {
    *wave_failed = false;
    LeanKernel *k = &s->history->kernel;
    if (!s->wave || !lean_wave_pending(s->wave) || k->terms->failed) return true;
    LeanVerdict saved_status = k->status;
    const char *saved_reason = k->reason;
    size_t saved_line = k->line;
    LeanLimit saved_limit = k->limit;
    LeanTerm saved_conflict = k->conflict;
    LeanTerm saved_attempted = s->source->attempted;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->limit = LEAN_NO_LIMIT;
    k->conflict = 0;
    LeanTerm wave_att = 0;
    bool ok = lean_wave_flush(s->wave, &wave_att);
    if (!ok) {
        *wave_failed = true;
        s->source->attempted = wave_att;
        return false;
    }
    k->status = saved_status;
    k->reason = saved_reason;
    k->line = saved_line;
    k->limit = saved_limit;
    k->conflict = saved_conflict;
    s->source->attempted = saved_attempted;
    return true;
}

/* A declaration becomes visible only when all of it is checked. Retain
 * the earlier prefix if processing this block fails. */
static bool check_block(void *to, const LeanBlockForm *form) {
    Stream *s = to;
    LeanHistory *h = s->history;
    LeanKernel *k = &h->kernel;
    LeanTerm attempted = s->source->attempted;
    if (s->wave) {
        bool singleton = !k->doubt && form->size == 1 && !form->decls[0].on_record &&
            form->decls[0].safety == LEAN_SAFE &&
            (form->decls[0].kind == LD_THM || form->decls[0].kind == LD_DEF ||
             form->decls[0].kind == LD_OPAQUE || form->decls[0].kind == LD_AXIOM);
        if (singleton) {
            LeanDecl d = {0};
            if (!declaration(k, form, &form->decls[0], &d)) {
                free(d.rules);
                s->source->attempted = form->decls[0].name;
                bool wave_failed = false;
                (void)flush_wave_ahead_of_error(s, &wave_failed);
                return false;
            }
            size_t cur_line = k->line;
            uint64_t item_rem = k->remaining;
            bool wave_ok = true;
            bool handled = lean_wave_try_queue(s->wave, &d, form->decls[0].mentioned,
                                               cur_line, attempted, item_rem,
                                               &s->source->attempted, &wave_ok);
            free(d.rules);
            if (handled) {
                if (!wave_ok) return false;
                if (h->per_declaration) k->remaining = h->budget;
                if (!lean_wave_pending(s->wave)) return collect_stream(s);
                return true;
            }
            /* Not wave-eligible (or failed pre-check); earlier wave already flushed cleanly. */
            k->line = cur_line;
            k->remaining = item_rem;
            s->source->attempted = attempted;
        } else if (!k->doubt && !s->receipts && !k->retain_equations &&
                   form->families >= 1 && form->recursors == form->families &&
                   form->decls[0].kind == LD_FAMILY && form->decls[0].safety == LEAN_SAFE) {
            bool all_safe = true;
            for (uint32_t i = 0; i < form->size; ++i)
                if (form->decls[i].safety != LEAN_SAFE) { all_safe = false; break; }
            if (all_safe) {
                LeanBlock blk = {.families=form->families, .constructors=form->constructors,
                                 .recursors=form->recursors, .size=form->size,
                                 .decls=calloc(form->size, sizeof *blk.decls)};
                if (blk.decls) {
                    bool ok_parse = true;
                    for (uint32_t i = 0; ok_parse && i < form->size; ++i) {
                        ok_parse = declaration(k, form, &form->decls[i], &blk.decls[i]);
                        if (!ok_parse) s->source->attempted = form->decls[i].name;
                    }
                    if (ok_parse) {
                        size_t cur_line = k->line;
                        uint64_t item_rem = k->remaining;
                        bool wave_ok = true;
                        bool handled = lean_wave_try_queue_inductive(s->wave, &blk, cur_line, attempted,
                                                                     item_rem, &s->source->attempted, &wave_ok);
                        for (uint32_t i = 0; i < blk.size; ++i) free(blk.decls[i].rules);
                        free(blk.decls);
                        if (handled) {
                            if (!wave_ok) return false;
                            if (h->per_declaration) k->remaining = h->budget;
                            if (!lean_wave_pending(s->wave)) return collect_stream(s);
                            return true;
                        }
                        k->line = cur_line;
                        k->remaining = item_rem;
                        s->source->attempted = attempted;
                    } else {
                        for (uint32_t i = 0; i < blk.size; ++i) free(blk.decls[i].rules);
                        free(blk.decls);
                        bool wf = false;
                        (void)flush_wave_ahead_of_error(s, &wf);
                        return false;
                    }
                } else if (lean_wave_pending(s->wave) > 0) {
                    size_t cur_line = k->line;
                    LeanTerm cur_att = s->source->attempted;
                    if (!lean_wave_flush(s->wave, &s->source->attempted)) return false;
                    k->line = cur_line;
                    s->source->attempted = cur_att;
                }
            } else if (lean_wave_pending(s->wave) > 0) {
                size_t cur_line = k->line;
                LeanTerm cur_att = s->source->attempted;
                if (!lean_wave_flush(s->wave, &s->source->attempted)) return false;
                k->line = cur_line;
                s->source->attempted = cur_att;
            }
        } else if (lean_wave_pending(s->wave) > 0) {
            size_t cur_line = k->line;
            LeanTerm cur_att = s->source->attempted;
            if (!lean_wave_flush(s->wave, &s->source->attempted)) return false;
            k->line = cur_line;
            s->source->attempted = cur_att;
        }
    }
    size_t before = k->count, checked = k->checked, line = k->line;
    uint8_t quot = k->quot_seen;
    uint64_t work = k->work, proofs = k->proofs;
    if (!admit_block(s, form)) lean_malformed(k);
    else {
        if (k->count > before) ++k->checked;
        if (k->doubt && !s->doubt.reason) {
            s->doubt.reason = k->doubt;
            s->doubt.attempted = attempted;
            s->doubt.line = line;
            s->doubt.count = before;
            s->doubt.checked = checked;
            s->doubt.roots = h->size;
            s->doubt.quot = quot;
        }
        if (k->checked == checked) return true;
        if (lean_reserve(k, (void **)&h->roots, &h->capacity, h->size+1, sizeof(*h->roots)) &&
            (!s->receipts || lean_receipts_block(s->receipts, k, before))) {
            h->roots[h->size++] = attempted;
            if (s->stats) {
                if (k->work - work > s->stats->max_work) {
                    s->stats->max_work = k->work - work;
                    s->stats->max_work_line = line;
                    s->stats->max_work_name = attempted;
                }
                if (k->proofs - proofs > s->stats->max_proofs) {
                    s->stats->max_proofs = k->proofs - proofs;
                    s->stats->max_proofs_line = line;
                }
            }
            if (h->per_declaration) k->remaining = h->budget;
            /* A fixed checking stream can forget a proof only if
             * its body is invisible or it is never referenced. */
            for (size_t j = before; h->checking && j < k->count; ++j) {
                LeanDecl *entry = k->decls + j;
                if (entry->kind == LD_OPAQUE || (entry->kind == LD_THM &&
                    (!k->version->reveals_theorems || !form->decls->mentioned)))
                    entry->value = 0;
            }
            return collect_stream(s);
        }
    }
    lean_restore(k, before, quot);
    k->checked = checked;
    return lean_fail(k, LEAN_FAULT, "incomplete declaration");
}

/* Nothing from the first doubt on stays. A refutation found after it
 * stands, and otherwise the doubt is the verdict. */
static void resolve(Stream *s) {
    LeanHistory *h = s->history;
    if (!s->doubt.reason) return;
    LeanKernel *k = &h->kernel;
    lean_restore(k, s->doubt.count, s->doubt.quot);
    k->checked = s->doubt.checked;
    h->size = s->doubt.roots;
    if (k->status) return;
    h->attempted = s->doubt.attempted;
    k->line = s->doubt.line;
    lean_fail(k, LEAN_DECLINE, s->doubt.reason);
}

bool lean_history_open(LeanHistory *h, const CettaLeanCliOpts *opts) {
    *h = (LeanHistory){.budget=opts->max_steps, .per_declaration=opts->per_declaration};
    if (!lean_init(&h->kernel, opts)) return false;
    h->pinned = tc_terms_extent(h->kernel.terms);
    h->collect_at = 262144;
    return true;
}

void lean_history_close(LeanHistory *h) {
    tc_root_prefix_free(h->prefix);
    lean_destroy(&h->kernel);
    free(h->roots);
    *h = (LeanHistory){0};
}

/* Recursion is measured on the stack of the thread that runs it. */
static void measure_stack(LeanKernel *k) {
    lean_set_stack_limits(k, (uintptr_t)__builtin_frame_address(0), cetta_deep_call_stack());
}

LeanSource *lean_source_open(LeanKernel *k, FILE *input, const LeanReceiver *receiver, bool forget) {
    int first = getc(input);
    if (first != EOF) ungetc(first, input);
    return first == 'Q' ? lean_qdag_open(k, input, receiver) : lean_ndjson_open(k, input, receiver, forget);
}

void lean_source_close(LeanSource *s) {
    if (!s) return;
    s->close(s);
    free(s->decls);
    free(s->refs);
    free(s);
}

static LeanSource *open_file(LeanKernel *k, void *input, const LeanReceiver *receiver) {
    return lean_source_open(k, input, receiver, true);
}

static void read_export(LeanHistory *h, LeanOpenSource *open, void *input, const CettaLeanCliOpts *opts) {
    struct timespec begin = {0}, end = {0};
    clock_gettime(CLOCK_MONOTONIC, &begin);
    h->stats = (LeanReadStats){0};
    Stream s = {.history=h, .stats=opts->statistics ? &h->stats : NULL};
    LeanKernel *k = &h->kernel;
    h->start = h->size;
    h->digest[0] = 0;
    h->attempted = 0;
    measure_stack(k);
    k->remaining = h->budget;
    k->retain_equations = opts->emit_mmb || opts->check_mmb;
    /* An explicit work allowance observes the original step boundaries. */
    k->group_products = h->per_declaration;
    k->retain_history = k->group_products && h->checking && !opts->explain && !k->retain_equations;
    k->work = k->proofs = 0;
    k->line = k->checked = 0;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->conflict = 0;
    k->limit = LEAN_NO_LIMIT;
    k->document = true;
    k->doubt = NULL;
    k->skipped_literals = 0;
    LeanReceiver receiver = {.to=&s, .anonymous=k->anonymous, .zero=k->zero,
        .header=check_header, .entry=check_entry, .block=check_block};
    s.source = open(k, input, &receiver);
    if (!s.source) lean_fail(k, LEAN_RESOURCE, "export reader");
    LeanReceipts receipts = {0};
    if (!k->status && (opts->emit_mmb || opts->check_mmb)) {
        if (h->size) lean_fail(k, LEAN_DECLINE, "receipt needs the full export");
        else {
            s.receipts = &receipts;
            lean_receipts_open(&receipts, k, opts->check_mmb != NULL);
        }
    }
    if (!k->status) {
        uint32_t threads = lean_wave_resolve_threads(opts->num_threads);
        size_t region_batch = threads == 1u ? lean_wave_resolve_region_batch() : 0u;
        if ((threads >= 2u || region_batch >= 1u) && h->per_declaration &&
            !opts->emit_mmb && !opts->check_mmb && !k->trace && !opts->emit_leanb) {
            s.wave = lean_wave_open(h, s.stats, threads, region_batch, opts->explain,
                                    admit_singleton_serial, admit_block_serial, &s);
        }
        if (opts->explain) {
            cetta_native_sha256_init(&s.digest);
            s.source->digest = &s.digest;
        }
        bool read_ok = s.source->read(s.source);
        bool wave_failed = false;
        (void)flush_wave_ahead_of_error(&s, &wave_failed);
        if (wave_failed) read_ok = false;
        if (!read_ok) h->attempted = s.source->attempted;
        else if (opts->explain) cetta_native_sha256_finish_hex(&s.digest, h->digest);
    }
    if (!k->status && s.pending_quot) {
        h->attempted = k->quot[0];
        lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    }
    resolve(&s);
    if (!s.header_seen) lean_fail(k, LEAN_DECLINE, "empty export");
    if (!k->status && opts->root_name && *opts->root_name && !lean_history_root(h, opts->root_name))
        lean_fail(k, LEAN_FAULT, "requested root absent");
    if (s.receipts) {
        if (!k->status) lean_receipts_finish(&receipts, k, opts);
        lean_receipts_close(&receipts);
    }
    lean_wave_close(s.wave);
    lean_source_close(s.source);
    /* The live term count grows monotonically between collections. */
    if (s.stats && tc_terms_live(k->terms) > s.stats->peak_terms)
        s.stats->peak_terms = tc_terms_live(k->terms);
    clock_gettime(CLOCK_MONOTONIC, &end);
    h->elapsed_ms = 1000.0*(end.tv_sec-begin.tv_sec) + 1e-6*(end.tv_nsec-begin.tv_nsec);
    h->total_work += k->work;
}

typedef struct {
    LeanHistory *history;
    LeanOpenSource *open;
    void *input;
    const CettaLeanCliOpts *opts;
    CettaNameContext names;
} Reading;

static void read_on_worker(CettaDeepCall *call) {
    Reading *r = call->context;
    LeanKernel *k = &r->history->kernel;
    cetta_name_context_install(&r->names);
    k->call = call;
    read_export(r->history, r->open, r->input, r->opts);
    k->call = NULL;
    cetta_name_context_install(&(CettaNameContext){0});
}

/* Comparison and evaluation recurse as deeply as the terms nest. So an
 * export is read on a stack that leaves room for that, whoever asks. */
LeanVerdict lean_history_take_with_poll(LeanHistory *h, LeanOpenSource *open, void *input,
                                        const CettaLeanCliOpts *opts, bool (*poll)(void)) {
    Reading r = {h, open, input, opts, cetta_name_context_current()};
    CettaDeepCall call = {.run=read_on_worker, .context=&r};
    if (!cetta_deep_call(&call, poll)) read_export(h, open, input, opts);
    measure_stack(&h->kernel); /* what the caller does with the kernel next runs on its own stack */
    return h->kernel.status;
}

LeanVerdict lean_history_take(LeanHistory *h, LeanOpenSource *open, void *input, const CettaLeanCliOpts *opts) {
    return lean_history_take_with_poll(h, open, input, opts, eval_native_interrupted);
}

LeanVerdict lean_history_read(LeanHistory *h, FILE *input, const CettaLeanCliOpts *opts) {
    return lean_history_take(h, open_file, input, opts);
}

/* Nothing is checked beyond the form of the records. */
static void convert(LeanKernel *k, FILE *input, const char *path) {
    measure_stack(k);
    k->remaining = UINT64_MAX;
    lean_qdag_convert(k, input, path);
}

int cetta_lean_check_export(const char *path, const CettaLeanCliOpts *opts) {
    SymbolTable symbols;
    SymbolTable *prior_symbols = g_symbols;
    if (!prior_symbols) {
        symbol_table_init(&symbols);
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
    }
    LeanHistory h;
    LeanKernel *k = &h.kernel;
    if (lean_history_open(&h, opts)) {
        k->receipt_log = stderr;
        h.checking = !opts->explain && !opts->emit_mmb && !opts->check_mmb;
        /* Only the direct untraced checker consumes conclusions without
         * exporting their proofs. Library histories retain replay data. */
        k->support_only = h.checking && h.per_declaration && !opts->emit_leanb && !k->trace;
        k->verdict_only = k->support_only;
        FILE *input = !strcmp(path, "-") ? stdin : fopen(path, "rb");
        if (!input) lean_fail(k, LEAN_FAULT, "cannot open export");
        else if (input == stdin && opts->check_mmb && !strcmp(opts->check_mmb, "-"))
            lean_fail(k, LEAN_FAULT, "export and proof require separate inputs");
        else {
            if (opts->emit_leanb) convert(k, input, opts->emit_leanb);
            else lean_history_read(&h, input, opts);
            if (input != stdin) fclose(input);
        }
    }
    const char *verdict[] = {"accepted", "refused", "declined", "error", "resource"};
    LeanVerdict status = k->status;
    if (opts->explain && !opts->emit_leanb) {
        char *json = lean_history_explain(&h, opts->root_name, true, &status);
        if (json) { puts(json); free(json); }
        else fprintf(stderr, "(lean:%s \"line %zu: explanation\")\n", verdict[status], k->line);
    } else if (k->status)
        fprintf(stderr, "(lean:%s \"line %zu: %s\")\n", verdict[k->status], k->line, k->reason);
    else if (!opts->no_results) {
        if (opts->emit_leanb) printf("(lean:written %zu)\n", k->line);
        else if (opts->count_only) printf("%zu\n", k->checked);
        else printf("(lean:accepted %zu %" PRIu64 ")\n", k->checked, k->proofs);
    }
    if (opts->statistics) lean_history_print_stats(stderr, &h);
    lean_history_close(&h);
    if (!prior_symbols) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
    return fflush(stdout) || ferror(stdout) ? LEAN_FAULT : status;
}
