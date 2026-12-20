/* One optional destination for the declaration stream. Claims are
 * constructed from the input and the preceding admitted history. The
 * checker can reconstruct them without decoding any supplied MMB file. */
#define _POSIX_C_SOURCE 200809L
#include "lean_mm0.h"
#include "runtime/generated/lean_mm0.inc"

#include "native_sha256.h"
#include <inttypes.h>
#include <pthread.h>
#include <unistd.h>

static LeanReceiptBasis basis;

static void identify_basis(void) {
    cetta_native_sha256_hex(lean_mm0, lean_mm0_len, basis.specification);
    cetta_native_sha256_hex(lean_mmb, lean_mmb_len, basis.binary);
}

const LeanReceiptBasis *lean_receipt_basis(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, identify_basis);
    return &basis;
}

static bool status(LeanReceipts *r, LeanKernel *k, bool supplied) {
    Mm0Error *e = &r->book.error;
    LeanVerdict why = e->status == MM0_LIMIT || e->status == MM0_CAPACITY ||
        e->status == MM0_NOMEM || e->status == MM0_INTERRUPTED ? LEAN_RESOURCE :
        e->status == MM0_UNSUPPORTED ? LEAN_DECLINE :
        supplied && e->status != MM0_FAULT ? LEAN_REFUSE : LEAN_FAULT;
    if (k->receipt_log && e->decl[0])
        fprintf(k->receipt_log, "MMB %s at byte %" PRId64 "\n", e->decl, e->offset);
    return lean_fail(k, why, e->reason ? e->reason : "incomplete MMB derivation");
}

bool lean_receipts_open(LeanReceipts *r, LeanKernel *k, bool check) {
    *r = (LeanReceipts){.check=check};
    return mmb_writer_open(&r->book, lean_mmb, lean_mmb_len, lean_mm0, lean_mm0_len,
            "-- Public statements generated independently from NDJSON export (natops.mm0).\n")
        || status(r, k, false);
}

void lean_receipts_close(LeanReceipts *r) {
    for (unsigned j = 0; j < NAT_OPS; ++j) lean_graph_free(&r->laws[j].graph);
    free(r->ends);
    free(r->expanded.slots);
    mmb_writer_close(&r->book);
}

/* Match the theory's mm0Label on the name itself. A displayed dot
 * can be data and a string of digits can be a string component.
 * The double underscore stays available for auxiliary statements. */
bool lean_receipt_label(LeanKernel *k, LeanTerm x, CettaByteBuffer *buf) {
    if (x == k->anonymous) return cetta_byte_buffer_append(buf, "_a", 2);
    if (!x || !lean_tick(k)) return false;
    LeanTerm parent = first(k, x);
    if (parent != k->anonymous && !lean_receipt_label(k, parent, buf)) return false;
    LeanTerm value = second(k, x);
    if (tag(k, x) == L_NUMBER) {
        char digits[24];
        int n = snprintf(digits, sizeof digits, "_n%" PRIu64, (uint64_t)tc_value(k->terms, value));
        return cetta_byte_buffer_append(buf, digits, (size_t)n);
    }
    if (tag(k, x) != L_NAME || !cetta_byte_buffer_append(buf, "_d", 2)) return false;
    size_t n;
    const unsigned char *s = (const unsigned char *)tc_bytes(k->terms, value, &n);
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < n; ++i) {
        unsigned b = s[i];
        if ((b >= '0' && b <= '9') || (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z')) {
            if (!cetta_byte_buffer_append_byte(buf, (uint8_t)b)) return false;
        } else if (b == '_') {
            if (!cetta_byte_buffer_append(buf, "_u", 2)) return false;
        } else {
            char escaped[] = {'_', 'x', hex[b >> 4], hex[b & 15]};
            if (!cetta_byte_buffer_append(buf, escaped, sizeof escaped)) return false;
        }
    }
    return true;
}

static void release(LeanClaim *c) {
    free(c->facts);
    free(c->occurs);
    free(c->encoding.slots);
    free(c->original.slots);
    free(c->names.slots);
    free(c->levels.slots);
    free(c->alpha.slots);
    free(c->subst.slots);
    free(c->instances.slots);
    free(c->conversions.slots);
    free(c->typings.slots);
    free(c->witnesses.slots);
    free(c->declarations.slots);
    free(c->repeated.slots);
    free(c->shared);
    mmb_graph_close(&c->graph);
}

static Form scope(LeanClaim *c, LeanTerm ctx, uint32_t *next, uint64_t avoid) {
    LeanKernel *k = c->k;
    if (ctx == k->nil) return c->empty;
    if (!receipt_tick(c)) return 0;
    LeanTerm parent = first(k, ctx);
    Form g = scope(c, parent, next, avoid);
    if (third(k, ctx)) return g;
    LeanTerm a = receipt_zeta(c, parent, second(k, ctx));
    Form type = receipt_expr(c, a, k->parameters, g, avoid);
    return FORM(c, "push", g, variable(c, ++*next), type);
}

static unsigned highest(uint64_t bits) {
    return bits ? 64 - (unsigned)__builtin_clzll(bits) : 0;
}

static void initialize(LeanClaim *c) {
    c->world = variable(c, 0);
    c->zero = CONST(c, "zero");
    c->base = CONST(c, "base");
    c->empty = CONST(c, "empty");
    c->nil = CONST(c, "nil");
    c->n = receipt_num(c, width(c->k, c->k->parameters));
}

static uint64_t dependencies(LeanClaim *c) {
    uint64_t world_names = 0;
    for (size_t i = 0; i < c->nfacts; ++i) world_names |= receipt_names(c, c->facts[i]);
    return world_names;
}

static bool arguments(LeanClaim *c, MmbArgument *vars, char names[][12], uint32_t bound) {
    uint32_t world;
    if (!mm0_names_get(&c->history->book.base->sort_names, "world", 5, &world))
        return outside(c, "MMB world sort");
    vars[0] = (MmbArgument){"E", (uint64_t)world << 56};
    for (uint32_t j = 0; j < bound; ++j) {
        snprintf(names[j], sizeof names[j], "x%u", j);
        vars[j+1] = (MmbArgument){names[j], MMB_TYPE_BOUND_BIT | ((uint64_t)c->graph.dummy_sort << 56)
                                                             | (UINT64_C(1) << j)};
    }
    return true;
}

/* Quantify a closed computation equation over its surrounding scope.
 * The scope may mention the names used in the world, but the binders
 * in the equation must be fresh for it. The universe count stays
 * concrete because level comparison can split on its parameters. */
static bool abstract_equation(LeanClaim *c, const LeanClaim *caller, LeanLemma *out,
                              LeanTerm lhs, LeanTerm rhs, LeanTerm type, LeanProof source) {
    LeanKernel *k = c->k;
    initialize(c);
    /* A private lemma used only inside this statement can take its
     * whole public conjunction as one premise. Once the first proof
     * has used a full stack of facts, keep the caller's exact tree.
     * A reusable library law must still ask for its own individual facts. */
    bool bundled = source && caller->nfacts > MMB_MAX_HYPOTHESES &&
                   caller->witnesses.used >= MMB_MAX_HYPOTHESES;
    if (bundled) {
        if (!receipt_dependencies(c, caller->subject.context, caller->subject.value,
                                  caller->subject.type, 0)) return false;
    } else if (!receipt_dependencies(c, k->nil, lhs, type, rhs)) return false;
    uint32_t start = highest(dependencies(c));
    c->ambient_names = (UINT64_C(1) << start) - 1;
    Form a = receipt_expr(c, receipt_zeta(c, k->nil, lhs), k->parameters, c->empty, c->ambient_names);
    Form b = receipt_expr(c, receipt_zeta(c, k->nil, rhs), k->parameters, c->empty, c->ambient_names);
    Form t = receipt_expr(c, receipt_zeta(c, k->nil, type), k->parameters, c->empty, c->ambient_names);
    uint32_t bound = highest(c->ambient_names | receipt_names(c, a) | receipt_names(c, b) |
                             receipt_names(c, t));
    MmbArgument vars[2 + MMB_MAX_BOUND];
    char names[MMB_MAX_BOUND][12];
    uint32_t scope_sort;
    Mm0NameMap *sorts = &c->history->book.base->sort_names;
    if (!mm0_names_get(sorts, "scope", 5, &scope_sort))
        return outside(c, "MMB scope sort");
    if (!arguments(c, vars, names, bound)) return false;
    vars[bound+1] = (MmbArgument){"G", ((uint64_t)scope_sort << 56) | c->ambient_names};
    c->n = receipt_num(c, out->levels);
    c->ambient = variable(c, bound+1);
    c->reserved = UINT64_C(1) << bound;
    Form goal = equality(c, c->ambient, a, b, t);
    Form required[MMB_MAX_HYPOTHESES];
    if (bundled) required[0] = receipt_bundle(c, 0, c->nfacts);
    else c->required = required;
    MmbStatement stmt = {NULL, vars, bound+2, required, bundled ? 1u : 0u, goal};
    if (!receipt_tick(c) || !mmb_statement(&c->graph, stmt)) return false;
    Proof p = source ? receipt_fit(c, receipt_transport(c, c->ambient, source), goal)
                     : receipt_judgment(c, goal);
    const MmbLemma *lemma = p ? mmb_prove_local(&c->graph, p) : NULL;
    if (!lemma) return false;
    out->proof = lemma;
    out->world_names = start;
    out->bound = bound;
    return true;
}

bool receipt_abstract(LeanClaim *caller, LeanLemma *out, LeanTerm lhs, LeanTerm rhs, LeanTerm type,
                      LeanProof source) {
    LeanClaim c = {.k=caller->k, .history=caller->history};
    bool ok = mmb_graph_open(&c.graph, &c.history->book, "expr") &&
              abstract_equation(&c, caller, out, lhs, rhs, type, source);
    release(&c);
    return ok;
}

static Proof world_fact(void *data, Form fact) {
    LeanClaim *c = data;
    if (c->graph.statement.nhyps == 1 && c->graph.statement.hyps[0] == fact)
        return mmb_hypothesis(&c->graph, 0);
    return receipt_world(c, fact);
}

/* Prove the open equations once per operation and history. Only the
 * world facts actually used become hypotheses of the private theorem.
 * The caller must supply them from its own public statement. */
static bool certify(LeanClaim *c, LeanLaw *law, unsigned op) {
    LeanKernel *k = c->k;
    initialize(c);
    LeanTerm subject = op ? mono(k, k->decls[law->end-1].name) :
                            LEAN_NODE(k, L_STRING, tc_string(k->terms, "", 0));
    if (!receipt_dependencies(c, k->nil, subject, mono(k, k->nat), 0)) return false;
    law->bound = highest(dependencies(c));
    MmbArgument vars[1 + MMB_MAX_BOUND];
    char names[MMB_MAX_BOUND][12];
    if (!arguments(c, vars, names, law->bound)) return false;
    Form required[MMB_MAX_HYPOTHESES];
    c->required = required;
    Form conclusion = receipt_law_goal(c, op);
    MmbStatement stmt = {NULL, vars, law->bound+1, required, 0, conclusion};
    if (!conclusion || !mmb_statement(&c->graph, stmt)) return false;
    Proof p = receipt_law_proof(c, op);
    if (p) law->proof = mmb_prove_local(&c->graph, p);
    return law->proof != NULL;
}

Proof receipt_law(LeanClaim *c, unsigned op) {
    LeanLaw *law = c->history->laws + op;
    if (!law->proof) {
        LeanClaim child = {.k=c->k, .history=c->history, .in_law=true};
        bool ok = mmb_graph_open(&child.graph, &child.history->book, "expr") &&
                  certify(&child, law, op);
        release(&child);
        if (!ok) return 0;
    }
    Form args[1 + MMB_MAX_BOUND];
    for (uint32_t j = 0; j <= law->bound; ++j) args[j] = variable(c, j);
    return mmb_invoke(&c->graph, law->proof, args, law->bound+1, world_fact, c);
}

Proof receipt_specialize(LeanClaim *c, Form g, const LeanLemma *lemma) {
    Form args[2 + MMB_MAX_BOUND];
    args[0] = c->world;
    uint64_t used = receipt_names(c, g) | ((UINT64_C(1) << lemma->world_names) - 1);
    for (uint32_t j = 1; j <= lemma->world_names; ++j) args[j] = variable(c, j);
    for (uint32_t j = lemma->world_names+1; j <= lemma->bound; ++j) {
        args[j] = receipt_fresh(c, used);
        used |= receipt_names(c, args[j]);
    }
    args[lemma->bound+1] = g;
    return mmb_invoke(&c->graph, lemma->proof, args, lemma->bound+2, world_fact, c);
}

static bool statement(LeanClaim *c, const char *label, LeanTerm ctx, LeanTerm value,
                      LeanTerm type, LeanProof proof) {
    LeanKernel *k = c->k;
    initialize(c);
    c->subject.context = ctx;
    c->subject.value = value;
    c->subject.type = type;
    if (!receipt_dependencies(c, ctx, value, type, 0)) return false;
    uint64_t world_names = dependencies(c);
    uint32_t start = highest(world_names), depth = 0;
    for (LeanTerm it = ctx; it != k->nil; it = first(k, it))
        if (!third(k, it)) ++depth;
    if (depth > MMB_MAX_BOUND - start) return resource(c, "MMB context");
    uint64_t avoid = depth ? (UINT64_C(1) << (depth + start)) - 1 : 0;
    Form g = scope(c, ctx, &start, avoid);
    Form v = receipt_expr(c, receipt_zeta(c, ctx, value), k->parameters, g, avoid);
    Form t = receipt_expr(c, receipt_zeta(c, ctx, type), k->parameters, g, avoid);
    Form conclusion = equality(c, g, v, v, t);
    uint32_t bound = highest(world_names | receipt_names(c, conclusion));
    MmbArgument vars[1 + MMB_MAX_BOUND];
    char names[MMB_MAX_BOUND][12];
    if (!arguments(c, vars, names, bound)) return false;
    Form bundled = c->nfacts > 200 ? receipt_bundle(c, 0, c->nfacts) : 0;
    MmbStatement s = {label, vars, bound+1, bundled ? &bundled : c->facts,
                      bundled ? 1u : (uint32_t)c->nfacts, conclusion};
    if (!receipt_tick(c) || !mmb_statement(&c->graph, s)) return false;
    if (c->history->check) return true;
    Proof p = receipt_typing(c, g, proof);
    if (!p) return false;
    p = receipt_fit(c, p, conclusion);
    return p && mmb_prove(&c->graph, p);
}

static bool obligation(LeanReceipts *r, LeanKernel *k, const char *label, LeanTerm ctx,
                       LeanTerm value, LeanTerm type, LeanProof proof) {
    LeanClaim c = {.k=k, .history=r};
    bool ok = mmb_graph_open(&c.graph, &r->book, "expr") &&
              statement(&c, label, ctx, value, type, proof);
    release(&c);
    return (ok && !r->book.error.status && !k->status) || status(r, k, false);
}

/* Zeta reduction may erase an unused definition. Issue a separate
 * obligation for each written let, including its type annotation. */
static bool lets(LeanReceipts *r, LeanKernel *k, char *label, size_t at, size_t *number,
                 LeanTerm ctx, LeanTerm e, TcTermMemo *without) {
    if (!e || tc_memo_get(without, e)) return true;
    if (!lean_tick(k)) return false;
    size_t before = *number;
    switch (tag(k, e)) {
    case L_LAM: case L_PI:
        if (!lets(r, k, label, at, number, ctx, domain(k, e), without) ||
            !lets(r, k, label, at, number, extend(k, ctx, domain(k, e)), body_of(k, e), without))
            return false;
        break;
    case L_APP:
        if (!lets(r, k, label, at, number, ctx, first(k, e), without) ||
            !lets(r, k, label, at, number, ctx, second(k, e), without)) return false;
        break;
    case L_PROJ:
        if (!lets(r, k, label, at, number, ctx, third(k, e), without)) return false;
        break;
    case L_LET: {
        LeanTerm type = first(k, e), value = second(k, e);
        if (!lets(r, k, label, at, number, ctx, type, without) ||
            !lets(r, k, label, at, number, ctx, value, without)) return false;
        snprintf(label+at, 32, "__let%zu", (*number)++);
        LeanProof p = r->check ? 0 : lean_check(k, ctx, value, type);
        if (!obligation(r, k, label, ctx, value, type, p)) return false;
        if (!lets(r, k, label, at, number, define_local(k, ctx, type, value), body_of(k, e), without))
            return false;
        break;
    }
    default: break;
    }
    return *number != before || lean_put(k, without, e, 1);
}

static bool declaration(LeanReceipts *r, LeanKernel *k, const LeanDecl *d) {
    CettaByteBuffer buf = {0};
    if (d->name == k->anonymous) return lean_fail(k, LEAN_REFUSE, "anonymous declaration");
    if (!lean_receipt_label(k, d->name, &buf) || buf.len > SIZE_MAX - 32) {
        cetta_byte_buffer_free(&buf);
        return lean_fail(k, LEAN_RESOURCE, "MMB declaration name");
    }
    size_t at = buf.len;
    char *label = realloc(buf.bytes, at + 32);
    if (!label) {
        cetta_byte_buffer_free(&buf);
        return lean_fail(k, LEAN_RESOURCE, "MMB declaration label");
    }
    size_t number = 0;
    TcTermMemo without = {0};
    bool ok = lets(r, k, label, at, &number, k->nil, d->type, &without) &&
              lets(r, k, label, at, &number, k->nil, d->value, &without);
    free(without.slots);
    if (ok && d->kind == LD_THM) {
        strcpy(label+at, "__prop");
        ok = obligation(r, k, label, k->nil, d->type, k->prop, k->graph.formation);
    }
    label[at] = 0;
    if (ok && d->kind == LD_AXIOM)
        ok = obligation(r, k, label, k->nil, d->type, result(k, k->graph.formation), k->graph.formation);
    else if (ok)
        ok = obligation(r, k, label, k->nil, d->value, d->type, k->graph.witness);
    free(label);
    return ok;
}

bool lean_receipts_block(LeanReceipts *r, LeanKernel *k, size_t start) {
    size_t end = k->count;
    if (start == end) return true;
    const LeanDecl *d = k->decls + start;
    if (d->kind <= LD_AXIOM) {
        lean_end_evaluation(k);
        k->count = start;
        bool ok = declaration(r, k, d);
        lean_end_evaluation(k);
        k->count = end;
        if (!ok) return false;
        if (d->arithmetic && !r->check) {
            LeanLaw *law = &r->laws[d->arithmetic];
            if (law->end) return lean_fail(k, LEAN_FAULT, "repeated arithmetic operation");
            law->end = end;
            law->graph = k->graph;
            k->graph = (LeanGraph){0};
        }
    }
    if (!lean_reserve(k, (void **)&r->ends, &r->capacity, r->blocks+1, sizeof(size_t))) return false;
    r->ends[r->blocks++] = end;
    return true;
}

static bool stage(char *path, MmbWriter *w, bool binary) {
    int fd = mkstemp(path);
    if (fd < 0) return false;
    FILE *f = fdopen(fd, "w+b");
    bool ok = f && (binary ? mmb_finish(w, f) : mmb_write_spec(w, f));
    if (f ? fclose(f) : close(fd)) ok = false;
    if (!ok) unlink(path);
    return ok;
}

/* Publish complete files only. A receipt never overwrites an input, an
 * existing certificate, or another producer's result. */
static bool publish(LeanKernel *k, const char *path, LeanReceipts *r) {
    MmbWriter *w = &r->book;
    size_t n = strlen(path);
    if (n < 5 || strcmp(path + n - 4, ".mmb")) return lean_fail(k, LEAN_FAULT, "expected FILE.mmb");
    if (n > SIZE_MAX / 3 - 12) return lean_fail(k, LEAN_RESOURCE, "MMB output names");
    char *buf = malloc(3*(n+12));
    if (!buf) return lean_fail(k, LEAN_RESOURCE, "MMB output names");
    char *spec = buf, *a = buf+n+12, *b = a+n+12;
    memcpy(spec, path, n+1);
    spec[n-1] = '0';
    memcpy(a, path, n);
    memcpy(b, spec, n);
    memcpy(a+n, ".XXXXXX", 8);
    memcpy(b+n, ".XXXXXX", 8);
    bool ok = stage(a, w, true);
    if (ok) {
        ok = stage(b, w, false);
        if (ok) {
            ok = !link(b, spec);
            if (ok && link(a, path)) { unlink(spec); ok = false; }
            unlink(b);
        }
        unlink(a);
    }
    free(buf);
    if (w->error.status) return status(r, k, false);
    return ok || lean_fail(k, LEAN_FAULT, "cannot publish new .mm0 and .mmb files");
}

bool lean_receipts_finish(LeanReceipts *r, LeanKernel *k, const CettaLeanCliOpts *opts) {
    MmbWriter *w = &r->book;
    if (r->check) {
        FILE *file = !strcmp(opts->check_mmb, "-") ? stdin : fopen(opts->check_mmb, "rb");
        if (!file) return lean_fail(k, LEAN_FAULT, "read MMB");
        bool ok = mmb_verify(w, file);
        if (file != stdin && fclose(file)) return lean_fail(k, LEAN_FAULT, "close MMB");
        if (!ok) return status(r, k, true);
    } else if (!publish(k, opts->emit_mmb, r)) return false;
    if (opts->statistics)
        fprintf(stderr, "(MMB public=%zu bytes=%" PRIu64 " applications=%" PRIu64 " refs=%" PRIu64
                " peak_heap=%u local=%u)\n", w->labels.count, w->verified_bytes, w->applications,
                w->references, w->peak_heap, w->locals);
    return true;
}
