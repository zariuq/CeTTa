/* Sharing matters in MMB. Unification tests pointer identity, and even a
 * small term can have exponentially many occurrences in a proof tree.
 * Count direct incoming edges to determine exactly what needs a slot. */
#include "mm0_writer.h"
#include "../tcalc/tcalc_term_memo.h"
#include "../../src/eval.h"

#include <stdlib.h>
#include <stdio.h>

bool mmb_error(MmbWriter *w, Mm0Status code, const char *reason) {
    if (!w->error.status) mm0_error_set(&w->error, code, reason);
    return false;
}

static bool limit(MmbWriter *w, const char *reason) {
    return mmb_error(w, MM0_LIMIT, reason);
}

static bool space(MmbWriter *w) {
    return mmb_error(w, MM0_NOMEM, "MMB allocation");
}

static bool check_depth(MmbGraph *g) {
    if (g->writer->error.status) return false;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    size_t size = here < g->anchor ? g->anchor - here : here - g->anchor;
    return size <= g->stack || limit(g->writer, "MMB traversal stack");
}

static bool append(MmbWriter *w, CettaByteBuffer *b, const void *data, size_t size) {
    if (w->error.status) return false;
    if (size > UINT32_MAX - b->len) return limit(w, "MMB offset");
    return !size || cetta_byte_buffer_append(b, data, size) || space(w);
}

static bool write_bytes(MmbWriter *w, FILE *out, const void *data, size_t n) {
    return !n || fwrite(data, 1, n, out) == n || mmb_error(w, MM0_FAULT, "cannot write proof document");
}

static bool copy_packets(MmbWriter *w, FILE *in, FILE *out) {
    if (fseek(in, 0, SEEK_SET)) return mmb_error(w, MM0_FAULT, "cannot rewind proof packets");
    uint8_t buf[BUFSIZ];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, in)))
        if (!write_bytes(w, out, buf, n)) return false;
    return !ferror(in) || mmb_error(w, MM0_FAULT, "cannot read proof packets");
}

static bool flush_text(MmbWriter *w) {
    if (!write_bytes(w, w->statements, w->text.bytes, w->text.len)) return false;
    w->text.len = 0;
    return true;
}

static bool text(MmbWriter *w, const char *s) {
    return append(w, &w->text, s, strlen(s)) && (w->text.len < BUFSIZ || flush_text(w));
}

static bool lookup(const Mm0NameMap *map, const char *name, uint32_t *id) {
    return mm0_names_get(map, name, strlen(name), id);
}

static bool mmb_reserved(const MmbWriter *w, const char *name) {
    uint32_t id;
    return lookup(&w->base->term_names, name, &id) || lookup(&w->base->thm_names, name, &id) ||
           lookup(&w->base->sort_names, name, &id);
}

bool mmb_writer_open(MmbWriter *w, const uint8_t *binary, size_t size,
                     const uint8_t *spec, size_t spec_size, const char *preface) {
    *w = (MmbWriter){.binary = binary, .binary_size = size, .base = mm0_theory_new()};
    mm0_arena_init(&w->names);
    if (!w->base) return space(w);
    Mm0Source input = {.bytes=binary, .size=size}, source = {.bytes=spec, .size=spec_size};
    if (mm0_load_mmb_with((Mm0Verification){0}, w->base, input, source, NULL, &w->error) != MM0_OK)
        return false;
    /* The library has no index or padding after the five-byte terminator. */
    if (size < 45 || mm0_le64(binary + 32) || memcmp(binary + size - 5, "\0\0\0\0", 5))
        return mmb_error(w, MM0_MALFORMED, "indexed base library");
    if (!(w->statements = tmpfile()))
        return mmb_error(w, MM0_FAULT, "cannot open specification stream");
    return write_bytes(w, w->statements, preface, strlen(preface)) &&
           write_bytes(w, w->statements, spec, spec_size) && text(w, "\n") && flush_text(w);
}

void mmb_writer_close(MmbWriter *w) {
    mm0_theory_free(w->base);
    mm0_arena_free(&w->names);
    mm0_names_free(&w->labels);
    cetta_byte_buffer_free(&w->text);
    if (w->statements) fclose(w->statements);
    cetta_byte_buffer_free(&w->table);
    cetta_byte_buffer_free(&w->descriptors);
    if (w->proofs) fclose(w->proofs);
    *w = (MmbWriter){0};
}

bool mmb_graph_open(MmbGraph *g, MmbWriter *w, const char *sort) {
    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    *g = (MmbGraph){.writer = w, .anchor = stack.anchor, .stack = stack.budget_bytes};
    if (w->error.status) return false;
    if (!lookup(&w->base->sort_names, sort, &g->dummy_sort))
        return mmb_error(w, MM0_MALFORMED, "unknown dummy sort");
    g->terms = tc_terms_new();
    if (g->terms) (void)tc_terms_enable_inline_small(g->terms);
    return g->terms || space(w);
}

void mmb_graph_close(MmbGraph *g) {
    if (g->terms) tc_terms_free(g->terms);
    *g = (MmbGraph){0};
}

/* The interned syntax is disjoint by head. Variables are integer atoms,
 * terms have integer heads and proofs have local or hypothesis heads. */
static TcTerm list(MmbGraph *g, const TcTerm *items, uint32_t n) {
    if (g->writer->error.status) return 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (!items[i]) {
            mmb_error(g->writer, MM0_MALFORMED, "missing proof operand");
            return 0;
        }
    }
    TcTerm x = tc_expression(g->terms, items, n);
    if (!x) space(g->writer);
    return x;
}

MmbTerm mmb_variable(MmbGraph *g, uint32_t id) {
    TcTerm x = tc_integer(g->terms, id);
    if (!x) space(g->writer);
    return x;
}

static MmbTerm form(MmbGraph *g, uint32_t op, const MmbTerm *args, uint32_t n) {
    MmbTerm local[16];
    MmbTerm *p = n < 16 ? local : malloc(((size_t)n+1) * sizeof(*p));
    if (!p) { space(g->writer); return 0; }
    p[0] = mmb_variable(g, op);
    if (n) memcpy(p + 1, args, n * sizeof(*p));
    MmbTerm out = list(g, p, n + 1);
    if (p != local) free(p);
    return out;
}

MmbTerm mmb_operator(MmbGraph *g, const char *name, const MmbTerm *args, uint32_t n) {
    MmbWriter *w = g->writer;
    if (w->error.status) return 0;
    uint32_t id;
    if (!lookup(&w->base->term_names, name, &id) || w->base->terms[id].nargs != n) {
        mmb_error(w, MM0_MALFORMED, "MMB operator signature");
        return 0;
    }
    return form(g, id, args, n);
}

MmbProof mmb_hypothesis(MmbGraph *g, uint32_t id) {
    if (id >= g->statement.nhyps) {
        mmb_error(g->writer, MM0_MALFORMED, "MMB hypothesis index");
        return 0;
    }
    return list(g, (TcTerm[]){tc_unknown(g->terms, id), g->statement.hyps[id]}, 2);
}

static bool match(MmbGraph *g, const Mm0Expr *pattern, MmbTerm expr, MmbTerm *args) {
    if (!expr || !check_depth(g)) return false;
    if (pattern->var) {
        MmbTerm *v = args + pattern->head;
        if (!*v) *v = expr;
        return *v == expr;
    }
    if (pattern->head != mmb_head(g, expr)) return false;
    for (uint32_t i = 0; i < pattern->nargs; ++i)
        if (!match(g, pattern->args[i], mmb_arg(g, expr, i), args)) return false;
    return true;
}

static MmbTerm fill(MmbGraph *g, const Mm0Expr *pattern, const MmbTerm *args, TcTermMemo *memo) {
    if (!check_depth(g)) return 0;
    if (pattern->var) return args[pattern->head];
    uint32_t n = pattern->nargs;
    if (!n) return form(g, pattern->head, NULL, 0);
    MmbTerm found = memo ? tc_memo_get(memo, (uintptr_t)pattern) : 0;
    if (found) return found;
    MmbTerm local[16];
    MmbTerm *xs = n <= 16 ? local : malloc(n * sizeof(*xs));
    if (!xs) { space(g->writer); return 0; }
    for (uint32_t i = 0; i < n; ++i)
        xs[i] = fill(g, pattern->args[i], args, memo);
    MmbTerm out = form(g, pattern->head, xs, n);
    if (xs != local) free(xs);
    if (memo) tc_memo_put(memo, (uintptr_t)pattern, out);
    return out;
}

MmbProof mmb_apply(MmbGraph *g, const char *name, MmbTerm goal, const MmbProof *ps, uint32_t n) {
    MmbWriter *w = g->writer;
    if (w->error.status) return 0;
    uint32_t i;
    if (!lookup(&w->base->thm_names, name, &i) || w->base->thms[i].nhyps != n) {
        mmb_error(w, MM0_MALFORMED, "MMB theorem signature");
        return 0;
    }
    const Mm0ThmDecl *d = &w->base->thms[i];
    MmbTerm local[32] = {0};
    MmbTerm *args = d->nargs <= 32 ? local : calloc(d->nargs, sizeof(*args));
    if (!args) { space(w); return 0; }
    bool ok = !goal || match(g, d->concl, goal, args);
    for (uint32_t j = 0; ok && j < n; ++j)
        ok = match(g, d->hyps[j], mmb_claim(g, ps[j]), args);
    for (uint32_t j = 0; ok && j < d->nargs; ++j) ok = args[j] != 0;
    MmbProof p = 0;
    if (ok) {
        if (!goal) goal = fill(g, d->concl, args, NULL);
        TcTerm a = list(g, args, d->nargs), b = list(g, ps, n);
        p = list(g, (TcTerm[]){tc_local(g->terms, i), goal, a, b}, 4);
    } else if (!w->error.status) {
        mmb_error(w, MM0_REFUSED, "MMB template mismatch");
        snprintf(w->error.decl, sizeof w->error.decl, "%s", name);
    }
    if (args != local) free(args);
    return p;
}

/* A local theorem belongs to exactly one document. Retain the interface
 * in the same representation as a library theorem. The proof and all its
 * intermediate expressions can be released with the originating graph. */
struct MmbLemma {
    MmbWriter *owner;
    uint32_t id;
    Mm0ThmDecl statement;
};

static MmbProof instantiate(MmbGraph *g, uint32_t id, const Mm0ThmDecl *d,
                            const MmbTerm *values, uint32_t count,
                            MmbDischarge discharge, void *context) {
    MmbWriter *w = g->writer;
    if (!check_depth(g)) return 0;
    if (d->nargs != count || (!values && count) || (!discharge && d->nhyps)) {
        mmb_error(w, MM0_MALFORMED, "MMB theorem arguments");
        return 0;
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (!values[i]) {
            mmb_error(w, MM0_MALFORMED, "missing proof operand");
            return 0;
        }
    }
    TcTermMemo memo = {0};
    MmbProof local[16], *ps = d->nhyps <= 16 ? local : malloc(d->nhyps * sizeof(*ps));
    if (!ps) { space(w); return 0; }
    uint32_t j = 0;
    while (j < d->nhyps) {
        MmbTerm h = fill(g, d->hyps[j], values, &memo);
        if (!h || !(ps[j] = discharge(context, h))) break;
        if (mmb_claim(g, ps[j]) != h) {
            mmb_error(w, MM0_REFUSED, "MMB hypothesis mismatch");
            break;
        }
        ++j;
    }
    MmbProof p = 0;
    if (j == d->nhyps) {
        MmbTerm goal = fill(g, d->concl, values, &memo);
        TcTerm a = list(g, values, count), b = list(g, ps, j);
        p = list(g, (TcTerm[]){tc_local(g->terms, id), goal, a, b}, 4);
    }
    free(memo.slots);
    if (ps != local) free(ps);
    return p;
}

MmbProof mmb_derive(MmbGraph *g, const char *name, const MmbTerm *values, uint32_t count,
                    MmbDischarge discharge, void *context) {
    MmbWriter *w = g->writer;
    uint32_t i;
    if (!lookup(&w->base->thm_names, name, &i)) {
        mmb_error(w, MM0_MALFORMED, "MMB theorem name");
        return 0;
    }
    return instantiate(g, i, &w->base->thms[i], values, count, discharge, context);
}

MmbProof mmb_invoke(MmbGraph *g, const MmbLemma *lemma, const MmbTerm *values, uint32_t count,
                    MmbDischarge discharge, void *context) {
    MmbWriter *w = g->writer;
    if (!lemma || lemma->owner != w || lemma->id >= w->base->nthms + w->table.len / 8) {
        mmb_error(w, MM0_REFUSED, "MMB local theorem out of scope");
        return 0;
    }
    return instantiate(g, lemma->id, &lemma->statement, values, count, discharge, context);
}

/* The public text is produced before looking at a proof. Dependencies are
 * indexed by bound variables, even when other arguments precede them. */
static bool binders(MmbGraph *g) {
    MmbWriter *w = g->writer;
    const MmbArgument *vars = g->statement.vars;
    const char *names[MMB_MAX_BOUND];
    uint32_t nb = 0;
    for (uint32_t i = 0; i < g->statement.nargs;) {
        uint64_t type = vars[i].type;
        bool bound = (type & MMB_TYPE_BOUND_BIT) != 0;
        uint32_t sort = MMB_TYPE_SORT(type);
        uint64_t deps = type & MMB_TYPE_DEPS_MASK;
        if (sort >= w->base->nsorts || (type & MMB_TYPE_RESERVED_BIT) || (!bound && (deps >> nb)))
            return mmb_error(w, MM0_MALFORMED, "MMB argument type");
        if (!text(w, bound ? " {" : " (")) return false;
        while (true) {
            if (bound) {
                if (nb == MMB_MAX_BOUND) return limit(w, "MMB bound variables");
                if ((vars[i].type & MMB_TYPE_DEPS_MASK) != (UINT64_C(1) << nb))
                    return mmb_error(w, MM0_MALFORMED, "MMB binder order");
                names[nb++] = vars[i].name;
            }
            if (!text(w, vars[i].name)) return false;
            if (++i == g->statement.nargs) break;
            uint64_t diff = vars[i].type ^ type;
            if (bound ? (diff & ~MMB_TYPE_DEPS_MASK) : diff) break;
            if (!text(w, " ")) return false;
        }
        if (!text(w, ": ") || !text(w, w->base->sorts[sort].name)) return false;
        if (!bound)
            for (uint32_t k = 0; k < nb; ++k)
                if ((deps >> k & 1) && !(text(w, " ") && text(w, names[k]))) return false;
        if (!text(w, bound ? "}" : ")")) return false;
    }
    return true;
}

static bool render(MmbGraph *g, MmbTerm e) {
    MmbWriter *w = g->writer;
    if (!check_depth(g)) return false;
    if (mmb_is_variable(g, e)) {
        uint32_t i = (uint32_t)tc_value(g->terms, e);
        if (i >= g->statement.nargs) return mmb_error(w, MM0_MALFORMED, "private name in statement");
        return text(w, g->statement.vars[i].name);
    }
    uint32_t id = mmb_head(g, e);
    if (id >= w->base->nterms) return mmb_error(w, MM0_MALFORMED, "missing statement term");
    const Mm0TermDecl *d = &w->base->terms[id];
    if (d->nargs && !text(w, "(")) return false;
    if (!d->name || !text(w, d->name)) return false;
    for (uint32_t i = 0; i < d->nargs; ++i)
        if (!text(w, " ") || !render(g, mmb_arg(g, e, i))) return false;
    return !d->nargs || text(w, ")");
}

bool mmb_statement(MmbGraph *g, MmbStatement s) {
    MmbWriter *w = g->writer;
    uint32_t id;
    if (w->error.status) return false;
    if (g->statement.conclusion || (s.name && !*s.name) || !s.conclusion || s.nargs > UINT16_MAX ||
        (s.nargs && !s.vars) || (s.nhyps && !s.hyps))
        return mmb_error(w, MM0_MALFORMED, "invalid MMB statement");
    if (s.nhyps > MMB_MAX_HYPOTHESES) return limit(w, "MMB hypothesis stack");
    if (!s.name) {
        g->statement = s;
        return true;
    }
    if (mmb_reserved(w, s.name) || lookup(&w->labels, s.name, &id))
        return mmb_error(w, MM0_UNSUPPORTED, "MMB label collision");
    s.name = mm0_arena_strndup(&w->names, s.name, strlen(s.name));
    if (!s.name || !mm0_names_put(&w->labels, s.name, strlen(s.name), (uint32_t)w->labels.count))
        return space(w);
    g->statement = s;
    if (!text(w, "\ntheorem ") || !text(w, s.name) || !binders(g) || !text(w, ":\n")) return false;
    for (uint32_t i = 0; i < s.nhyps; ++i)
        if (!text(w, "  $ ") || !render(g, s.hyps[i]) || !text(w, " $ >\n")) return false;
    return text(w, "  $ ") && render(g, s.conclusion) && text(w, " $;\n") && flush_text(w);
}

static void set32(uint8_t *p, uint32_t x) {
    for (unsigned i = 0; i < 4; ++i) p[i] = (uint8_t)(x >> (8*i));
}

static size_t encode_command(uint8_t buf[5], uint8_t op, uint32_t x) {
    unsigned code = x == 0 ? 0 : x <= UINT8_MAX ? 1 : x <= UINT16_MAX ? 2 : 3;
    buf[0] = (uint8_t)(op | (code << 6));
    set32(buf + 1, x);
    return code == 3 ? 5 : 1 + code;
}

static bool command(MmbWriter *w, CettaByteBuffer *out, uint8_t op, uint32_t x) {
    uint8_t buf[5];
    return append(w, out, buf, encode_command(buf, op, x));
}

typedef struct {
    uint8_t refs, matches, reverse_depth;
    uint32_t heap, unify;
} Use;

typedef struct {
    MmbGraph *g;
    MmbWriter *w;
    TcTerms *terms;
    Use *uses;
    CettaByteBuffer body;
    uint32_t hp, uhp, nb;
    const TcTermMemo *lemmas;
    MmbProof root, candidate;
    size_t slots, saved;
    uint32_t interface;
    bool local;
} Encoder;

enum { STOCK_HEAP = 65536, CUT_TARGET = STOCK_HEAP / 2 };

/* Count edges out of each distinct parent just once. A proof node has
 * exactly three classes of inputs, in stack order. */
static bool count_edges(Encoder *e, TcTerm x, bool proof, bool unify) {
    if (!check_depth(e->g)) return false;
    if (proof) {
        MmbProof lemma = tc_memo_get(e->lemmas, x);
        if (lemma) x = lemma;
    }
    uint8_t *count = unify ? &e->uses[x].matches : &e->uses[x].refs;
    if (*count) {
        if (*count == 1 && !unify && tc_length(e->terms, x)) ++e->slots;
        *count = 2;
        return true;
    }
    *count = 1;
    if (mmb_is_variable(e->g, x)) {
        e->uses[x].reverse_depth = 1;
        uint32_t i = (uint32_t)tc_value(e->terms, x);
        if (unify && i >= e->interface) e->interface = i+1;
        if (!unify && i >= e->g->statement.nargs) ++e->slots;
        return true;
    }
    if (proof) {
        if (tc_length(e->terms, x) == 2) return true;
        size_t before = e->slots;
        for (int i = 3; i >= 2; --i) {
            TcTerm vec = tc_item(e->terms, x, i);
            for (uint32_t j = 0; j < tc_length(e->terms, vec); ++j)
                if (!count_edges(e, tc_item(e->terms, vec, j), i == 3, false)) return false;
        }
        if (!count_edges(e, mmb_claim(e->g, x), false, false)) return false;
        /* Look for a proper subproof that accounts for about half a
         * heap. Recount it on its own before publishing the lemma. */
        size_t cost = e->slots - before;
        if (x != e->root && e->saved < CUT_TARGET && cost > e->saved &&
            tc_index(e->terms, tc_item(e->terms, x, 0)) < e->w->base->nthms) {
            e->candidate = x;
            e->saved = cost;
        }
        return true;
    }
    unsigned depth = 1;
    for (uint32_t i = 1; i < tc_length(e->terms, x); ++i) {
        TcTerm child = tc_item(e->terms, x, i);
        if (!count_edges(e, child, false, unify)) return false;
        if (unify && depth < i - 1 + e->uses[child].reverse_depth)
            depth = i - 1 + e->uses[child].reverse_depth;
    }
    if (unify) e->uses[x].reverse_depth = depth > 128 ? 129 : (uint8_t)depth;
    return true;
}

static bool unify(Encoder *e, MmbTerm x, uint32_t pending) {
    if (!check_depth(e->g)) return false;
    Use *u = &e->uses[x];
    if (mmb_is_variable(e->g, x))
        return command(e->w, &e->w->descriptors, MMB_UNIFY_REF, (uint32_t)tc_value(e->terms, x));
    /* For a public statement the stock specification parser compares
     * a saved subtree with a freshly parsed copy. Its deep_eq traverses
     * children in reverse order, keeping two entries per pending pair.
     * A direct expansion avoids overflowing that independent stack. */
    bool fits = e->local || pending + 2u*u->reverse_depth <= 256;
    if (u->unify && fits) return command(e->w, &e->w->descriptors, MMB_UNIFY_REF, u->unify - 1);
    bool save = fits && u->matches == 2;
    if (save && ++e->uhp > STOCK_HEAP) return limit(e->w, "MMB unify heap");
    if (save) u->unify = e->uhp;
    if (!command(e->w, &e->w->descriptors, save ? MMB_UNIFY_TERM_SAVE : MMB_UNIFY_TERM,
                 mmb_head(e->g, x))) return false;
    uint32_t n = tc_length(e->terms, x) - 1;
    if (pending + n > 256) return limit(e->w, "MMB unification stack");
    for (uint32_t i = 1; i <= n; ++i)
        if (!unify(e, tc_item(e->terms, x, i), pending + n - i)) return false;
    return true;
}

static bool reference(Encoder *e, uint32_t slot) {
    ++e->w->references;
    return command(e->w, &e->body, MMB_PROOF_REF, slot);
}

static bool remember(Encoder *e, TcTerm x) {
    if (e->hp == STOCK_HEAP) return limit(e->w, "MMB heap");
    e->uses[x].heap = ++e->hp;
    return true;
}

static bool emit(Encoder *e, TcTerm x, bool proof) {
    if (!check_depth(e->g)) return false;
    if (proof) {
        MmbProof lemma = tc_memo_get(e->lemmas, x);
        if (lemma) x = lemma;
    }
    Use *u = &e->uses[x];
    if (u->heap) return reference(e, u->heap - 1);
    if (mmb_is_variable(e->g, x)) {
        uint32_t i = (uint32_t)tc_value(e->terms, x);
        if (i < e->g->statement.nargs) return reference(e, i);
        if (e->nb++ >= MMB_MAX_BOUND) return limit(e->w, "MMB dummy variables");
        return command(e->w, &e->body, MMB_PROOF_DUMMY, e->g->dummy_sort) && remember(e, x);
    }
    bool save = u->refs == 2;
    if (proof) {
        if (tc_length(e->terms, x) != 4)
            return mmb_error(e->w, MM0_REFUSED, "unlicensed hypothesis");
        for (int i = 3; i >= 2; --i) {
            TcTerm vec = tc_item(e->terms, x, i);
            for (uint32_t j = 0; j < tc_length(e->terms, vec); ++j)
                if (!emit(e, tc_item(e->terms, vec, j), i == 3)) return false;
        }
        ++e->w->applications;
        uint32_t thm = tc_index(e->terms, tc_item(e->terms, x, 0));
        if (!emit(e, mmb_claim(e->g, x), false) ||
            !command(e->w, &e->body, save ? MMB_PROOF_THM_SAVE : MMB_PROOF_THM, thm)) return false;
    } else {
        for (uint32_t i = 1; i < tc_length(e->terms, x); ++i)
            if (!emit(e, tc_item(e->terms, x, i), false)) return false;
        if (!command(e->w, &e->body, save ? MMB_PROOF_TERM_SAVE : MMB_PROOF_TERM,
                     mmb_head(e->g, x))) return false;
    }
    return !save || remember(e, x);
}

static bool measure(Encoder *e) {
    const MmbStatement *s = &e->g->statement;
    e->slots = (size_t)s->nargs + s->nhyps;
    e->interface = s->nargs;
    if (!count_edges(e, e->root, true, false) ||
        !count_edges(e, mmb_claim(e->g, e->root), false, true)) return false;
    for (uint32_t i = 0; i < s->nhyps; ++i)
        if (!count_edges(e, s->hyps[i], false, false) || !count_edges(e, s->hyps[i], false, true))
            return false;
    return true;
}

static bool encode(Encoder *e, const MmbProof *hyps, bool local) {
    MmbWriter *w = e->w;
    const MmbStatement *s = &e->g->statement;
    e->hp = e->uhp = s->nargs;
    uint8_t entry[8] = {0};
    set32(entry, s->nargs);
    set32(entry + 4, (uint32_t)w->descriptors.len);
    if (!append(w, &w->table, entry, 8)) return false;
    for (uint32_t i = 0; i < s->nargs; ++i) {
        uint64_t x = s->vars[i].type;
        if (x & MMB_TYPE_BOUND_BIT) ++e->nb;
        set32(entry, (uint32_t)x);
        set32(entry + 4, (uint32_t)(x >> 32));
        if (!append(w, &w->descriptors, entry, 8)) return false;
    }
    if (!unify(e, s->conclusion, 0)) return false;
    for (uint32_t i = s->nhyps; i--;)
        if (!command(w, &w->descriptors, MMB_UNIFY_HYP, 0) || !unify(e, s->hyps[i], 0)) return false;
    if (!command(w, &w->descriptors, MMB_CMD_END, 0) ||
        !append(w, &w->descriptors, (uint8_t[8]){0}, (8 - w->descriptors.len % 8) % 8)) return false;
    for (uint32_t i = 0; i < s->nhyps; ++i)
        if (!emit(e, s->hyps[i], false) || !command(w, &e->body, MMB_PROOF_HYP, 0) ||
            !remember(e, hyps[i])) return false;
    if (!emit(e, e->root, true) || !command(w, &e->body, MMB_CMD_END, 0)) return false;
    if (e->hp > w->peak_heap) w->peak_heap = e->hp;
    if (e->body.len > UINT32_MAX-5) return limit(w, "MMB proof size");
    uint32_t n = (uint32_t)e->body.len;
    n += n <= UINT8_MAX-2 ? 2 : n <= UINT16_MAX-3 ? 3 : 5;
    uint8_t op = local ? MMB_STMT_LOCAL_THM : MMB_STMT_THM;
    /* A proof packet is position independent. Its table entry will
     * receive an absolute offset when the table size is known. */
    if (!w->proofs && !(w->proofs = tmpfile()))
        return mmb_error(w, MM0_FAULT, "cannot open MMB packet stream");
    uint8_t buf[5];
    return write_bytes(w, w->proofs, buf, encode_command(buf, op, n)) &&
           write_bytes(w, w->proofs, e->body.bytes, e->body.len);
}

/* A cut abstracts precisely the original hypotheses and the variables
 * needed to state the subgoal. Only the current graph can refer to this
 * private theorem. Every later use is an ordinary theorem application. */
static bool lemma(Encoder *e, const MmbProof *hyps, TcTermMemo *cuts) {
    MmbGraph *g = e->g;
    MmbWriter *w = e->w;
    MmbStatement saved = g->statement;
    uint32_t n = e->interface, bound = 0;
    for (uint32_t i = 0; i < saved.nargs; ++i) bound += !!(saved.vars[i].type & MMB_TYPE_BOUND_BIT);
    if (n > UINT16_MAX || n - saved.nargs > MMB_MAX_BOUND - bound) return limit(w, "MMB cut variables");
    MmbArgument *vars = calloc(n ? n : 1, sizeof(*vars));
    MmbTerm *values = malloc((n ? n : 1)*sizeof(*values));
    if (!vars || !values) { free(vars); free(values); return space(w); }
    for (uint32_t i = 0; i < n; ++i) {
        values[i] = mmb_variable(g, i);
        if (i < saved.nargs) vars[i] = saved.vars[i];
        else vars[i].type = MMB_TYPE_BOUND_BIT | ((uint64_t)g->dummy_sort << 56) | (UINT64_C(1) << bound++);
    }
    uint32_t id = (uint32_t)(w->base->nthms + w->table.len / 8);
    g->statement.vars = vars;
    g->statement.nargs = n;
    g->statement.conclusion = mmb_claim(g, e->root);
    bool ok = encode(e, hyps, true);
    if (ok) {
        TcTerm args = list(g, values, n), premises = list(g, hyps, saved.nhyps);
        MmbProof ref = list(g, (TcTerm[]){tc_local(g->terms, id), g->statement.conclusion,
                                          args, premises}, 4);
        if (ref) tc_memo_put(cuts, e->root, ref);
        ok = (ref && tc_memo_get(cuts, e->root) == ref) || space(w);
        ++w->locals;
    }
    g->statement = saved;
    free(vars);
    free(values);
    return ok;
}

static bool packet(MmbGraph *g, MmbProof root, const MmbProof *hyps, TcTermMemo *cuts, bool local) {
    MmbWriter *w = g->writer;
    while (check_depth(g)) {
        Encoder e = {.g=g, .w=w, .terms=g->terms, .root=root, .lemmas=cuts, .local=local};
        e.uses = calloc(tc_terms_extent(g->terms), sizeof(Use));
        if (!e.uses) return space(w);
        bool ok = measure(&e);
        if (!ok || e.slots <= STOCK_HEAP) {
            if (ok) ok = local ? lemma(&e, hyps, cuts) : encode(&e, hyps, false);
            free(e.uses);
            cetta_byte_buffer_free(&e.body);
            return ok;
        }
        free(e.uses);
        if (!e.candidate) return limit(w, "MMB irreducible heap");
        if (!packet(g, e.candidate, hyps, cuts, true)) return false;
    }
    return false;
}

static bool prove(MmbGraph *g, MmbProof root, bool local) {
    MmbWriter *w = g->writer;
    if (w->error.status) return false;
    if (!root || !g->statement.conclusion || (g->statement.name == NULL) != local ||
        mmb_claim(g, root) != g->statement.conclusion ||
        (!local && w->table.len / 8 + 1 != w->labels.count + w->locals))
        return mmb_error(w, MM0_REFUSED, "MMB proof of different statement");
    MmbProof hyps[MMB_MAX_HYPOTHESES];
    for (uint32_t i = 0; i < g->statement.nhyps; ++i)
        if (!(hyps[i] = mmb_hypothesis(g, i))) return false;
    TcTermMemo cuts = {0};
    bool ok = packet(g, root, hyps, &cuts, local);
    free(cuts.slots);
    return ok;
}

bool mmb_prove(MmbGraph *g, MmbProof root) {
    return prove(g, root, false);
}

static Mm0Expr *pattern(MmbGraph *g, MmbTerm x, Mm0Expr **seen) {
    if (!x || !check_depth(g)) return NULL;
    if (seen[x]) return seen[x];
    MmbWriter *w = g->writer;
    Mm0Expr *p;
    if (mmb_is_variable(g, x)) {
        uint32_t i = (uint32_t)tc_value(g->terms, x);
        if (i >= g->statement.nargs) {
            mmb_error(w, MM0_REFUSED, "MMB local statement mentions a dummy");
            return NULL;
        }
        p = mm0_expr_var(&w->names, i);
    } else {
        uint32_t op = mmb_head(g, x);
        if (op >= w->base->nterms || tc_length(g->terms, x) != 1u+w->base->terms[op].nargs) {
            mmb_error(w, MM0_MALFORMED, "MMB local statement expression");
            return NULL;
        }
        p = mm0_expr_app(&w->names, op, w->base->terms[op].nargs);
        for (uint32_t j = 0; p && j < p->nargs; ++j)
            if (!(p->args[j] = pattern(g, mmb_arg(g, x, j), seen))) return NULL;
    }
    if (!p) space(w);
    return seen[x] = p;
}

const MmbLemma *mmb_prove_local(MmbGraph *g, MmbProof root) {
    MmbWriter *w = g->writer;
    const MmbStatement *s = &g->statement;
    if (!s->conclusion || w->error.status) return NULL;
    MmbLemma *lemma = mm0_arena_alloc(&w->names, sizeof(*lemma));
    Mm0Expr **hyps = mm0_arena_alloc(&w->names, (s->nhyps + 1u)*sizeof(*hyps));
    Mm0Expr **seen = calloc(tc_terms_extent(g->terms), sizeof(*seen));
    if (!lemma || !hyps || !seen) { free(seen); space(w); return NULL; }
    Mm0Expr *concl = pattern(g, s->conclusion, seen);
    bool ok = concl != NULL;
    for (uint32_t i = 0; ok && i < s->nhyps; ++i)
        ok = (hyps[i] = pattern(g, s->hyps[i], seen)) != NULL;
    free(seen);
    if (!ok || !prove(g, root, true)) return NULL;
    /* Packet splitting may have emitted earlier lemmas of its own. */
    *lemma = (MmbLemma){.owner=w, .id=(uint32_t)(w->base->nthms + w->table.len / 8 - 1),
        .statement={.nargs=s->nargs, .nhyps=s->nhyps, .hyps=hyps, .concl=concl}};
    return lemma;
}

/* Check the supplied statements and each citation during the same
 * traversal. A later public proof cannot use another public result. */
bool mmb_verify(MmbWriter *w, FILE *file) {
    if (w->error.status) return false;
    if (fseek(w->statements, 0, SEEK_SET))
        return mmb_error(w, MM0_FAULT, "cannot rewind specification");
    Mm0Theory *check = mm0_theory_new();
    if (!check) return space(w);
    Mm0Options options;
    mm0_options_init(&options);
    options.check_only = true;
    Mm0Verification plan = {.library=w->base, .claims=w->labels.count,
                            .bytes_read=&w->verified_bytes};
    Mm0Status status = mm0_load_mmb_with(plan, check, (Mm0Source){.stream=file},
                                         (Mm0Source){.stream=w->statements}, &options, &w->error);
    mm0_theory_free(check);
    return status == MM0_OK;
}

bool mmb_write_spec(MmbWriter *w, FILE *out) {
    return !w->error.status && w->finished && copy_packets(w, w->statements, out);
}

/* The theorem count becomes known only at EOF. Insert the table entries
 * between the old theorem table and its data, relocating offsets exactly
 * once. The proof section itself is position independent. */
bool mmb_finish(MmbWriter *w, FILE *out) {
    if (w->error.status) return false;
    if (w->labels.count + w->locals != w->table.len / 8 || w->finished)
        return mmb_error(w, MM0_MALFORMED, "incomplete MMB document");
    w->finished = true;
    const uint8_t *b = w->binary;
    size_t nt = w->base->nterms, nh = w->base->nthms;
    size_t terms = mm0_le32(b+16), thms = mm0_le32(b+20), proof = mm0_le32(b+24);
    size_t insert = thms + 8*nh, extra = w->table.len;
    if (terms + 8*nt > thms || insert > proof || proof > w->binary_size - 5)
        return mmb_error(w, MM0_MALFORMED, "unsupported base table layout");
    uint64_t desc = ((uint64_t)proof + extra + 7) & ~UINT64_C(7);
    uint64_t start = desc + w->descriptors.len;
    if (start > UINT32_MAX) return limit(w, "MMB descriptors");
    uint8_t *p = malloc(insert);
    if (!p) return space(w);
    memcpy(p, b, insert);
    set32(p+12, (uint32_t)(nh + extra / 8));
    set32(p+24, (uint32_t)start);
    for (size_t i = 0; i < nt + nh; ++i) {
        size_t at = i < nt ? terms + 8*i : thms + 8*(i-nt);
        uint32_t x = mm0_le32(b + at + 4);
        if (x >= proof) {
            free(p);
            return mmb_error(w, MM0_MALFORMED, "base table offset");
        }
        if (x >= insert) set32(p + at + 4, x + (uint32_t)extra);
    }
    bool ok = write_bytes(w, out, p, insert);
    free(p);
    uint8_t *table = (uint8_t *)w->table.bytes;
    for (size_t i = 0; i < extra; i += 8)
        set32(table + i + 4, (uint32_t)desc + mm0_le32(table + i + 4));
    if (!ok || !write_bytes(w, out, table, extra) ||
        !write_bytes(w, out, b + insert, proof - insert) ||
        !write_bytes(w, out, (uint8_t[8]){0}, (size_t)desc - proof - extra) ||
        !write_bytes(w, out, w->descriptors.bytes, w->descriptors.len) ||
        !write_bytes(w, out, b + proof, w->binary_size - 5 - proof)) return false;
    if (w->proofs && !copy_packets(w, w->proofs, out)) return false;
    if (!write_bytes(w, out, (uint8_t[5]){0}, 5)) return false;
    if (fseek(out, 0, SEEK_SET)) return mmb_error(w, MM0_FAULT, "cannot rewind MMB");
    return mmb_verify(w, out);
}
