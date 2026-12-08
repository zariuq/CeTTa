#include "tcalc_calls.h"
#include "tcalc_engine.h"
#include "tcalc_premises.h"
#include "kernel2.h"

#include <assert.h>
#include <inttypes.h>
#include <string.h>

extern tc_call_rule *shared_premises_reference(tr_ctx *, size_t *);
extern int shared_premises_reference_judgment(const char *);
extern void shared_premises_reference_free(tc_call_rule *, size_t);

/* The qualification host uses the stock premise functions on both routes.
 * The transport here only translates the two native term representations. */
typedef struct {
    shared_premises_Ctx compiled;
    tr_ctx *reference;
    TbTerm end;
    uint16_t cell, set, subst;
} Host;

static bool collection(const char *name) {
    return !strcmp(name, "set") || !strcmp(name, "subst");
}

static uint16_t tag(const char *name, uint32_t arity) {
    size_t count;
    const TbConstructor *tags = shared_premises_constructors(&count);
    for (size_t i = 0; i < count; ++i)
        if (tags[i].arity == arity && !strcmp(tags[i].name, name)) return tags[i].tag;
    abort();
}

static TbTerm to_native(Host *host, tr_term term) {
    tr_ctx *ref = host->reference;
    TbStore *store = &host->compiled.S;
    if (term == TR_NONE) return TB_NONE;
    switch (tr_term_kind(ref, term)) {
    case TR_CODE: {
        int64_t n = tr_term_code(ref, term);
        assert(n >= 0 && n <= TB_IMM_PAY);
        return TB_INT(n);
    }
    case TR_BVAR:
        return TB_BVAR(tr_bvar_index(ref, term));
    case TR_LAM:
        return tb_mk_lam(store, to_native(host, tr_term_arg(ref, term, 0)));
    case TR_APP: {
        const char *name = tr_symbol_name(ref, tr_term_symbol(ref, term));
        uint32_t len = tr_term_arity(ref, term);
        if (collection(name)) {
            TbTerm spine = host->end;
            for (uint32_t i = len; i; --i) {
                TbTerm child = to_native(host, tr_term_arg(ref, term, i - 1));
                spine = tb_mk2(store, host->cell, child, spine);
            }
            return tb_mk1(store, !strcmp(name, "set") ? host->set : host->subst, spine);
        }
        if (!len) return tb_sym_intern(store, name);
        assert(len <= UINT8_MAX);
        TbTerm args[UINT8_MAX];
        for (uint32_t i = 0; i < len; ++i) args[i] = to_native(host, tr_term_arg(ref, term, i));
        return tb_intern(store, tag(name, len), (uint8_t)len, 0, 0, args);
    }
    default:
        abort();
    }
}

static tr_term to_reference(Host *host, TbTerm term);

static tr_term collection_to_reference(Host *host, const char *name, TbTerm spine) {
    TbStore *store = &host->compiled.S;
    uint32_t len = 0;
    for (TbTerm at = spine; at != host->end; at = tb_kid(store, at, 1)) {
        assert(tb_has_tag_arity(store, at, host->cell, 2));
        ++len;
    }
    tr_term *args = len ? malloc((size_t)len * sizeof *args) : NULL;
    assert(!len || args);
    for (uint32_t i = 0; i < len; ++i, spine = tb_kid(store, spine, 1))
        args[i] = to_reference(host, tb_kid(store, spine, 0));
    tr_term out = tr_app(host->reference, tr_symbol(host->reference, name, len), args);
    free(args);
    return out;
}

static tr_term to_reference(Host *host, TbTerm term) {
    tr_ctx *ref = host->reference;
    TbStore *store = &host->compiled.S;
    if (TB_IS_INT(term)) return tr_code(ref, TB_INT_VAL(term));
    if (TB_IS_BVAR(term)) return tr_bvar(ref, TB_BVAR_VAL(term));
    if (TB_IS_SYM(term)) return tr_const(ref, store->syms.names[TB_SYM_VAL(term)]);
    assert(TB_IS_NODE(term));
    uint16_t kind = store->nodes[term].tag;
    uint8_t arity = store->nodes[term].arity;
    if (kind == TB_TAG_LAM) return tr_lam(ref, to_reference(host, tb_kid(store, term, 0)));
    if (kind == host->set || kind == host->subst)
        return collection_to_reference(host, kind == host->set ? "set" : "subst", tb_kid(store, term, 0));
    size_t count;
    const TbConstructor *tags = shared_premises_constructors(&count);
    for (size_t i = 0; i < count; ++i) {
        if (tags[i].tag != kind || tags[i].arity != arity) continue;
        tr_term args[UINT8_MAX];
        for (uint32_t j = 0; j < arity; ++j) args[j] = to_reference(host, tb_kid(store, term, j));
        return tr_app(ref, tr_symbol(ref, tags[i].name, arity), args);
    }
    abort();
}

#define COMPUTE_ONE(name, operation) \
    static TbTerm name(void *data, TbTerm a) { \
        Host *host = data; \
        return to_native(host, operation(host->reference, to_reference(host, a))); \
    }
#define COMPUTE_TWO(name, operation) \
    static TbTerm name(void *data, TbTerm a, TbTerm b) { \
        Host *host = data; \
        tr_term left = to_reference(host, a), right = to_reference(host, b); \
        return to_native(host, operation(host->reference, left, right)); \
    }

COMPUTE_ONE(set_of, tc_set_of)
COMPUTE_TWO(union_of, tc_union_of)
COMPUTE_TWO(remove_of, tc_remove_of)
COMPUTE_ONE(singleton_of, tc_singleton_of)
COMPUTE_TWO(is_subst, tc_subst_of)
COMPUTE_TWO(image_of, tc_image_of)
COMPUTE_TWO(is_abstract, tc_abstract_of)
COMPUTE_TWO(is_open, tc_open_of)

static bool member_of(void *data, TbTerm a, TbTerm b) {
    Host *host = data;
    tr_term left = to_reference(host, a), right = to_reference(host, b);
    return tc_member_of(host->reference, left, right) == 1;
}

static bool absent(void *data, TbTerm a, TbTerm b) {
    Host *host = data;
    tr_term left = to_reference(host, a), right = to_reference(host, b);
    return tc_absent(host->reference, left, right);
}

static bool atom_kind(void *data, TbTerm a, TbTerm b) {
    Host *host = data;
    tr_term left = to_reference(host, a), right = to_reference(host, b);
    return tr_atom_kind(host->reference, left, right);
}

static bool held(Host *host, const char *name, tr_state *state, const tc_call_rule *rules,
                 size_t count, tr_term input, bool binding, bool expected) {
    int judgment = shared_premises_reference_judgment(name);
    assert(judgment >= 0);
    uint64_t revision = tr_state_revision(state);
    tc_call_report result = tc_run_admission_with(state, rules, count, (uint32_t)judgment,
        input, 20000, NULL, tc_set_providers, tc_set_nproviders);
    assert(result.verdict == (expected ? TR_ADMITTED : TR_REFUSED));
    TbTerm args[5];
    for (uint32_t i = 0; i < 5; i++)
        args[i] = to_native(host, tr_term_arg(host->reference, input, i));
    bool native = binding
        ? shared_premises_act_binding(&host->compiled, args[0], args[1], args[2], args[3], args[4])
        : shared_premises_act_hypotheses(&host->compiled, args[0], args[1], args[2], args[3], args[4]);
    assert(native == expected);
    TbTerm value = tb_map_get(&host->compiled.map_proved, args[0]);
    if (expected) {
        assert(result.nanswers == 1 && value != TB_NONE);
        const tc_call_evidence *proof = &result.evidence[result.answers[0] - 1];
        assert(proof->input == input && proof->nreads == 0 && proof->nparents == 0);
        assert(proof->ncomputations == (binding ? 7u : 5u));
        if (binding) {
            tr_term premises = tc_parse_sexpr(host->reference, "(arguments a (lam (pair ^0 c)))");
            assert(proof->computations[6] == premises);
        }
        tr_term claim = tr_term_arg(host->reference, proof->output, 0);
        assert(to_reference(host, value) == tr_term_arg(host->reference, claim, 1));
    } else assert(value == TB_NONE && tr_state_revision(state) == revision);
    tc_call_report_free(&result);
    return native;
}

static void write_receipts(FILE *out, const tr_ctx *ctx, uint32_t judgment, tr_term input,
                           const tc_call_report *report) {
    fprintf(out, " (report %u ", judgment);
    tc_print_sexpr(out, ctx, input);
    fputs(" (answers", out);
    for (size_t i = 0; i < report->nanswers; i++) fprintf(out, " %zu", report->answers[i]);
    fputs(")\n", out);
    for (size_t i = 0; i < report->nevidence; i++) {
        const tc_call_evidence *r = &report->evidence[i];
        if (r->assumed) {
            assert(r->rule == TC_CALL_ASSUMED);
            fprintf(out, "  (receipt (assumed %u) %u ", r->family, r->judgment);
        } else {
            assert(r->rule != TC_CALL_ASSUMED);
            fprintf(out, "  (receipt (rule %zu) %u ", r->rule, r->judgment);
        }
        tc_print_sexpr(out, ctx, r->input);
        fputc(' ', out);
        tc_print_sexpr(out, ctx, r->output);
        fputs(" (context", out);
        for (size_t j = 0; j < r->ncontext; j++) {
            const tc_assumption *a = &r->context[j];
            fprintf(out, " (%u %u ", a->family, a->judgment);
            tc_print_sexpr(out, ctx, a->input);
            fputc(' ', out);
            tc_print_sexpr(out, ctx, a->output);
            fputc(')', out);
        }
        fputs(") (parents", out);
        for (size_t j = 0; j < r->nparents; j++) fprintf(out, " %zu", r->parents[j]);
        fputs(") (reads", out);
        for (size_t j = 0; j < r->nreads; j++) fprintf(out, " %" PRIu64, (uint64_t)r->reads[j]);
        fputs(") (computations", out);
        for (size_t j = 0; j < r->ncomputations; j++) {
            fputc(' ', out);
            tc_print_sexpr(out, ctx, r->computations[j]);
        }
        fputs(") (openings", out);
        for (uint32_t j = 0; j < r->nfresh; j++) fprintf(out, " %u", r->first_name + j);
        fputs("))\n", out);
    }
    fputs(" )\n", out);
}

static void check_each(Host *host, tr_state *state, const tc_call_rule *rules, size_t count,
                       FILE *receipts,
                       const char *name, const char *source, const char *members, bool assumed) {
    tr_ctx *ctx = host->reference;
    tr_term input = tc_parse_sexpr(ctx, source);
    int judgment = shared_premises_reference_judgment(name);
    assert(judgment >= 0);
    tc_call_report result = tc_run_calls_with(state, rules, count, (uint32_t)judgment, input,
                                              NULL, 0, 20000, tc_set_providers, tc_set_nproviders);
    assert(result.verdict == (members ? TR_ADMITTED : TR_REFUSED));
    TbTerm carrier = to_native(host, tr_term_arg(ctx, input, 0));
    bool native;
    if (assumed) native = shared_premises_fn_ask_scan_scoped(&host->compiled, carrier);
    else {
        TbTerm value = to_native(host, tr_term_arg(ctx, input, 1));
        if (!strcmp(name, "scan-spine")) native = shared_premises_fn_ask_scan_spine(&host->compiled, carrier, value);
        else if (!strcmp(name, "scan-args")) native = shared_premises_fn_ask_scan_args(&host->compiled, carrier, value);
        else if (!strcmp(name, "scan-stored")) native = shared_premises_fn_ask_scan_stored(&host->compiled, carrier, value);
        else native = shared_premises_fn_ask_scan_set(&host->compiled, carrier, value);
    }
    assert(native == (members != NULL));
    if (members) {
        assert(result.nanswers == 1);
        const tc_call_evidence *proof = &result.evidence[result.answers[0] - 1];
        tr_term expected = tc_parse_sexpr(ctx, members);
        assert(proof->nparents == tr_term_arity(ctx, expected));
        for (size_t i = 0; i < proof->nparents; i++) {
            const tc_call_evidence *parent = &result.evidence[proof->parents[i] - 1];
            assert(parent->assumed == assumed && parent->ncontext == (assumed ? 1u : 0u));
            assert(parent->nreads == (!strcmp(name, "scan-stored") ? 1u : 0u));
            assert(tr_term_arg(ctx, parent->input, 0) == tr_term_arg(ctx, expected, (uint32_t)i));
            for (size_t j = 0; j < i; j++)
                if (tr_term_arg(ctx, expected, (uint32_t)i) == tr_term_arg(ctx, expected, (uint32_t)j))
                    assert(proof->parents[i] == proof->parents[j]);
        }
        assert(proof->ncomputations == (!strcmp(name, "scan-set") ? 1u : 0u));
        if (receipts) write_receipts(receipts, ctx, (uint32_t)judgment, input, &result);
    }
    tc_call_report_free(&result);
}

static void check_fresh_receipt(FILE *out, tr_ctx *ctx, const tr_state *state) {
    tr_term unit = tr_const(ctx, "unit");
    tr_term opened = tr_fresh(ctx, 0);
    tc_scope with = {.kind = TC_SCOPE_WITH, .with = {7, 1, opened, opened}};
    tc_call_goal uses_name = {.kind = TC_CALL_PREMISE, .as.call = {1, opened, opened, &with, 1}};
    tc_call_goal closed = {.kind = TC_CALL_PREMISE, .as.call = {3, unit, unit, NULL, 0}};
    tc_call_rule rules[] = {
        {.judgment = 2, .fresh = 1, .input = unit, .output = unit, .goals = &uses_name, .ngoals = 1},
        {.judgment = 4, .fresh = 1, .input = unit, .output = unit, .goals = &closed, .ngoals = 1},
        {.judgment = 3, .input = unit, .output = unit},
    };
    for (uint32_t j = 2; j <= 4; j += 2) {
        tc_call_report proof = tc_run_calls(state, rules, 3, j, unit, 1000);
        assert(proof.verdict == TR_ADMITTED && proof.nanswers == 1);
        const tc_call_evidence *root = &proof.evidence[proof.answers[0] - 1];
        assert(root->nfresh == 1 && root->nparents == 1);
        const tc_call_evidence *child = &proof.evidence[root->parents[0] - 1];
        if (j == 2) assert(child->input == tr_name(ctx, root->first_name) && child->assumed);
        else assert(child->input == unit && !child->assumed);
        if (out) write_receipts(out, ctx, j, unit, &proof);
        tc_call_report_free(&proof);
    }
}

int main(int argc, char **argv) {
    assert(argc <= 2);
    FILE *receipts = argc == 2 ? fopen(argv[1], "w") : NULL;
    assert(argc == 1 || receipts);
    if (receipts) fputs("(reports\n", receipts);
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    size_t count;
    tc_call_rule *rules = shared_premises_reference(ctx, &count);
    Host host = {.reference = ctx, .cell = tag("@collection-cell", 2),
                 .set = tag("set", 1), .subst = tag("subst", 1)};
    shared_premises_init(&host.compiled, 64);
    host.end = tb_sym_intern(&host.compiled.S, "@collection-end");
    host.compiled.host_ud = &host;
    host.compiled.rel_set_of = set_of;
    host.compiled.rel_union_of = union_of;
    host.compiled.rel_remove_of = remove_of;
    host.compiled.rel_singleton_of = singleton_of;
    host.compiled.rel_member_of = member_of;
    host.compiled.rel_is_subst = is_subst;
    host.compiled.rel_image_of = image_of;
    host.compiled.rel_is_abstract = is_abstract;
    host.compiled.rel_is_open = is_open;
    host.compiled.rel_absent = absent;
    host.compiled.rel_atom_kind = atom_kind;

    held(&host, "hypotheses", state, rules, count,
        tc_parse_sexpr(ctx, "(arguments sets (set c b b) (set d a) b (set d c a a))"), false, true);
    held(&host, "hypotheses", state, rules, count,
        tc_parse_sexpr(ctx, "(arguments missing (set c) (set a) b (set c a))"), false, false);
    held(&host, "binding", state, rules, count,
        tc_parse_sexpr(ctx, "(arguments capture a (lam (pair ^0 a)) (subst (pair b c) (pair b d)) (lam (pair ^0 c)))"),
        true, true);
    held(&host, "binding", state, rules, count,
        tc_parse_sexpr(ctx, "(arguments wrong a (lam (pair ^0 a)) (subst (pair b c)) (lam (pair ^0 a)))"),
        true, false);

    tr_term members[320];
    for (uint32_t i = 0; i < sizeof members / sizeof *members; ++i) members[i] = tr_code(ctx, i);
    tr_term args[] = {tr_const(ctx, "wide"), tr_app(ctx, tr_symbol(ctx, "set", 320), members),
                      tr_const(ctx, "set"), members[0], tr_app(ctx, tr_symbol(ctx, "set", 319), members + 1)};
    held(&host, "hypotheses", state, rules, count, tr_app(ctx, tr_symbol(ctx, "arguments", 5), args), false, true);

    check_each(&host, state, rules, count, receipts, "scan-spine",
               "(arguments (cons b (cons a (cons b nil))) yes)", "(arguments b a b)", false);
    check_each(&host, state, rules, count, receipts, "scan-spine", "(arguments nil no)", "(arguments)", false);
    check_each(&host, state, rules, count, receipts, "scan-spine", "(arguments (cons a b) yes)", NULL, false);
    check_each(&host, state, rules, count, receipts, "scan-spine", "(arguments (cons a (cons b nil)) no)", NULL, false);
    check_each(&host, state, rules, count, receipts, "scan-args",
               "(arguments (subst b a b) yes)", "(arguments b a b)", false);
    check_each(&host, state, rules, count, receipts, "scan-set",
               "(arguments (set b a b) yes)", "(arguments a b)", false);
    check_each(&host, state, rules, count, receipts, "scan-scoped",
               "(arguments (cons c (cons d (cons c nil))))", "(arguments c d c)", true);
    check_each(&host, state, rules, count, receipts, "scan-stored",
               "(arguments (cons sets (cons sets nil)) (set a c d))", "(arguments sets sets)", false);
    tr_term set = tc_parse_sexpr(ctx, "(arguments (set a) yes)");
    int scan = shared_premises_reference_judgment("scan-set");
    tc_call_report missing = tc_run_calls(state, rules, count, (uint32_t)scan, set, 20000);
    assert(missing.verdict == TR_NO_VERDICT && missing.nanswers == 0);
    tc_call_report_free(&missing);
    check_fresh_receipt(receipts, ctx, state);

    shared_premises_free(&host.compiled);
    shared_premises_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
    if (receipts) {
        fputs(")\n", receipts);
        if (fclose(receipts)) abort();
    }
    puts("Shared premises agree on binders, 320-member collections and ordered each receipts.");
}
