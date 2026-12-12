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
    uint64_t set_epoch, set_reads;
    bool meter_sets, malformed_set_reply;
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

COMPUTE_TWO(union_of, tc_union_of)
COMPUTE_TWO(remove_of, tc_remove_of)
COMPUTE_ONE(singleton_of, tc_singleton_of)
COMPUTE_TWO(is_subst, tc_subst_of)
COMPUTE_TWO(image_of, tc_image_of)
COMPUTE_TWO(is_abstract, tc_abstract_of)
COMPUTE_TWO(is_open, tc_open_of)

static TbTerm set_of(void *data, TbTerm set) {
    Host *host = data;
    ++host->set_reads;
    if (host->meter_sets && !tb_work_tick(&host->compiled.S)) return TB_NONE;
    if (host->malformed_set_reply) return tb_sym_intern(&host->compiled.S, "malformed-set-reply");
    return to_native(host, tc_set_of(host->reference, to_reference(host, set)));
}

static bool set_stamp(void *data, uint64_t *version) {
    *version = ((const Host *)data)->set_epoch;
    return true;
}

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

typedef struct { uint64_t version; bool available; } ReviewSource;

static bool review_version(void *data, uint64_t *version) {
    const ReviewSource *source = data;
    *version = source->version;
    return source->available;
}

static tr_verdict review_hypotheses(tr_ctx *ctx, const tc_call_rule *rule, const tc_call_evidence *proof,
                                    tr_term request, tr_term atom) {
    static const char *names[] = {"union-of", "member-of", "singleton-of", "remove-of", "set-of"};
    static const char *inputs[] = {
        "(arguments (set c b b) (set d a))", "(arguments b (set a b c d))", "(arguments b)",
        "(arguments b (set a b c d))", "(arguments (set d c a a))"
    };
    static const char *outputs[] = {
        "(arguments (set a b c d))", "(arguments)", "(arguments (set b))",
        "(arguments (set a c d))", "(arguments (set a c d))"
    };
    if (proof->input != request || tr_term_arg(ctx, proof->output, 0) != atom ||
        proof->ncomputations != sizeof names / sizeof *names || !proof->computation_uses)
        return TR_REFUSED;
    for (size_t i = 0; i < proof->ncomputations; ++i) {
        const tc_call_computation *use = &proof->computation_uses[i];
        if (use->provider >= tc_set_nproviders || use->goal >= rule->ngoals ||
            rule->goals[use->goal].kind != TC_CALL_COMPUTE ||
            strcmp(rule->goals[use->goal].as.compute.name, names[i]) ||
            strcmp(tc_set_providers[use->provider].name, names[i]) ||
            use->input != tc_parse_sexpr(ctx, inputs[i]) || use->output != tc_parse_sexpr(ctx, outputs[i]) ||
            proof->computations[i] != use->input) return TR_REFUSED;
    }
    return TR_ADMITTED;
}

static void check_reviewed_admissions(tr_ctx *ctx, const tc_call_rule *rules, size_t count, FILE *record) {
    tr_state *state = tr_state_new(ctx);
    tr_term first = tc_parse_sexpr(ctx, "(arguments planned (set c b b) (set d a) b (set d c a a))");
    tr_term second = tc_parse_sexpr(ctx, "(arguments planned (set c b) (set e a) b (set e c a))");
    tr_term expected = tc_parse_sexpr(ctx, "(proved planned (set a c d))");
    uint32_t judgment = (uint32_t)shared_premises_reference_judgment("hypotheses");
    ReviewSource source = {.version = 1, .available = true};
    uint32_t destination = 7;
    tr_firing_ext authority = {.make_spaces = &destination};
    tc_admission_options options = {.authority = &authority, .providers = tc_set_providers,
        .nproviders = tc_set_nproviders, .version = review_version, .version_data = &source};
    tc_prepared_admission *proposal, *concurrent;
    tc_call_report report, another;
    assert(tc_prepare_admission(state, rules, count, judgment, first, 20000, &options, &proposal, &report) ==
        TC_ADMISSION_PREPARED);
    assert(tc_prepare_admission(state, rules, count, judgment, first, 20000, &options, &concurrent, &another) ==
        TC_ADMISSION_PREPARED);
    assert(tr_present_count(state) == 0 && report.nanswers == 1 && report.commit.nmade == 0);
    tc_admission_view view;
    assert(tc_admission_inspect(proposal, &view) && view.firing.nmakes == 1 && !view.firing.ntakes &&
           view.firing.makes[0].label == expected && view.make_spaces[0] == 7);
    const tc_call_evidence *proof = &report.evidence[report.answers[0] - 1];
    assert(proof->rule < count);
    tr_verdict reviewed = review_hypotheses(ctx, &rules[proof->rule], proof, first, expected);
    assert(reviewed == TR_ADMITTED);
    tc_call_computation changed[5];
    memcpy(changed, proof->computation_uses, sizeof changed);
    changed[0].output = changed[2].output;
    tc_call_evidence altered = *proof;
    altered.computation_uses = changed;
    assert(review_hypotheses(ctx, &rules[proof->rule], &altered, first, expected) == TR_REFUSED);
    tr_state *other = tr_state_clone(state);
    assert(tc_publish_admission(other, proposal, reviewed, NULL) == TC_ADMISSION_UNAVAILABLE);
    assert(tr_present_count(other) == 0);
    tr_state_free(other);
    destination = 8; /* the proposal owns the destination chosen in preparation */
    assert(tc_publish_admission(state, proposal, reviewed, &report.commit) == TC_ADMISSION_PUBLISHED);
    assert(report.commit.nmade == 1 && report.commit.before + 1 == report.commit.after);
    tr_occ original = report.commit.made[0];
    uint32_t space;
    assert(tr_occ_space(state, original, &space) && space == 7);
    if (record) {
        tr_term actual;
        assert(tr_present(state, original, &actual));
        fputs("(reference-admission (command ", record);
        tc_print_sexpr(record, ctx, proof->input);
        fputs(") (published ", record);
        tc_print_sexpr(record, ctx, actual);
        fputs(") (computations", record);
        for (size_t i = 0; i < proof->ncomputations; ++i) {
            const tc_call_computation *use = &proof->computation_uses[i];
            fprintf(record, "\n  (%s ", tc_set_providers[use->provider].name);
            tc_print_sexpr(record, ctx, use->input);
            fputc(' ', record);
            tc_print_sexpr(record, ctx, use->output);
            fputc(' ', record);
            tc_print_sexpr(record, ctx, proof->computations[i]);
            fputc(')', record);
        }
        fputs("))\n", record);
    }
    assert(tc_publish_admission(state, concurrent, TR_ADMITTED, NULL) == TC_ADMISSION_STALE);
    assert(tc_publish_admission(state, proposal, TR_ADMITTED, NULL) == TC_ADMISSION_UNAVAILABLE);
    tc_prepared_admission_free(concurrent);
    tc_prepared_admission_free(proposal);
    tc_call_report_free(&another);
    tc_call_report_free(&report);
    destination = 7;

    uint64_t before = tr_state_revision(state);
    const tc_admission_status outcomes[] = {TC_ADMISSION_REFUSED, TC_ADMISSION_STALE, TC_ADMISSION_UNAVAILABLE,
        TC_ADMISSION_STALE, TC_ADMISSION_EXHAUSTED, TC_ADMISSION_PUBLISHED};
    for (size_t i = 0; i < sizeof outcomes / sizeof *outcomes; ++i) {
        assert(tc_prepare_admission(state, rules, count, judgment, second, 20000, &options, &proposal, &report) ==
            TC_ADMISSION_PREPARED);
        assert(tc_admission_inspect(proposal, &view) && view.nreplaced == 1 && view.replaced[0] == original &&
               !view.explicit_takes && view.firing.ntakes == 1);
        tr_verdict decision = TR_ADMITTED;
        if (i == 0) decision = TR_REFUSED;
        if (i == 1) ++source.version;
        if (i == 2) source.available = false;
        if (i == 3) tr_state_set_born_ledger(state, false);
        if (i == 4) decision = TR_BUDGET_EXHAUSTED;
        assert(tc_publish_admission(state, proposal, decision, &report.commit) == outcomes[i]);
        if (outcomes[i] == TC_ADMISSION_PUBLISHED) {
            assert(report.commit.nmade == 1 && report.commit.nreplaced == 1 &&
                   report.commit.replaced[0] == original && !tr_present(state, original, NULL));
        } else {
            assert(tr_state_revision(state) == before && tr_present(state, original, NULL) && !report.commit.nmade);
        }
        source.available = true;
        tc_prepared_admission_free(proposal);
        tc_call_report_free(&report);
    }
    assert(tr_present_count(state) == 1);
    assert(tc_prepare_admission(state, rules, count, judgment, first, 0, &options, &proposal, &report) ==
        TC_ADMISSION_EXHAUSTED && !proposal && report.verdict == TR_BUDGET_EXHAUSTED);
    tc_call_report_free(&report);
    tr_state_free(state);
}

static void check_relative_scopes(tr_ctx *ctx, const tr_state *state) {
    enum { ROOT = 760, CHILD = 761 };
    tr_term input = tc_parse_sexpr(ctx, "(arguments child)");
    tr_term output = tc_parse_sexpr(ctx, "(arguments yes)");
    tr_term parent = tc_parse_sexpr(ctx, "(arguments parent)");
    tc_assumption term = {.family = 2, .judgment = CHILD, .input = input, .output = output};
    tc_assumption hypothesis = {.family = 3, .judgment = 762, .input = input, .output = output};
    tc_scope with_term = {.kind = TC_SCOPE_WITH, .with = term};
    tc_scope with_hyp = {.kind = TC_SCOPE_WITH, .with = hypothesis};
    uint32_t removed[] = {term.family, hypothesis.family};
    tc_scope order_a[] = {with_term, with_hyp};
    tc_scope order_b[] = {with_hyp, with_term};
    tc_scope reset[] = {with_term, with_hyp, {.kind = TC_SCOPE_RESET, .families = removed, .nfamilies = 2}};
    tc_call_goal goals[] = {
        {.kind = TC_CALL_PREMISE, .as.call = {CHILD, input, output, order_a, 2}},
        {.kind = TC_CALL_PREMISE, .as.call = {CHILD, input, output, order_b, 2}},
        {.kind = TC_CALL_PREMISE, .as.call = {CHILD, input, output, reset, 3}},
    };
    tc_call_rule rules[] = {
        {.judgment = ROOT, .input = parent, .output = output, .goals = goals, .ngoals = 3},
        {.judgment = CHILD, .input = input, .output = output},
    };
    tc_assumption outer[] = {{9, 763, input, output}, {8, 764, input, output}};
    tc_call_report report = tc_run_calls_in(state, rules, 2, ROOT, parent, outer, 2, 200);
    assert(report.verdict == TR_ADMITTED && report.nanswers == 1 && report.nroot_scope == 2);
    assert(report.root_scope[0].family == 9 && report.root_scope[1].family == 8);
    const tc_call_evidence *proof = &report.evidence[report.answers[0] - 1];
    assert(proof->nparents == 3 && proof->nscope_uses == 3);
    assert(proof->parents[0] == proof->parents[1] && proof->parents[1] != proof->parents[2]);
    const tc_call_evidence *citation = &report.evidence[proof->parents[0] - 1];
    assert(citation->assumed && citation->assumption && citation->assumption <= citation->ncontext &&
           citation->context[citation->assumption - 1].family == term.family);
    assert(report.evidence[proof->parents[2] - 1].ncontext == 2);
    for (size_t i = 0; i < proof->nscope_uses; ++i) {
        const tc_call_scope_use *use = &proof->scope_uses[i];
        const tc_scope *order = i == 1 ? order_b : order_a;
        assert(use->parent == i && use->ndecls == 2);
        for (size_t j = 0; j < use->ndecls; ++j) {
            assert(use->declarations[j].family == order[j].with.family &&
                   use->declarations[j].input == order[j].with.input &&
                   use->declarations[j].output == order[j].with.output);
        }
    }
    tc_call_report_free(&report);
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

static void offer(TbStore *store, uint64_t work) {
    store->work_limit = work;
    store->work_used = 0u;
    store->exhausted = false;
}

/* Finish one root at this quantum, including every compatible reply.
 * The logged overrun is an attempted tick, so it is outside paid work. */
static void consume_each(shared_premises_Ctx *ctx, TbCallRun *run, TbList expected,
                        uint64_t work, uint64_t quantum, bool *cut_in_inner) {
    TbTerm nil = cut_in_inner ? tb_sym_intern(&ctx->S, "nil") : TB_NONE;
    uint64_t spent = 0u;
    for (uint64_t slices = 0;; ++slices) {
        assert(slices <= work);
        offer(&ctx->S, quantum);
        TbCallRunStatus status = shared_premises_advance(ctx, run);
        spent += ctx->S.work_used > quantum ? quantum : ctx->S.work_used;
        assert(ctx->context == TB_NONE && !ctx->calls);
        if (status == TB_CALL_RUN_DONE) break;
        assert(status == TB_CALL_RUN_PENDING && spent <= work);
        if (cut_in_inner && run->frame.stage && run->frame.iterator_count > 1u &&
            run->frame.remaining_members != TB_NONE &&
            run->frame.remaining_members != nil) {
            const TbCallIterator *inner = &run->frame.iterators[1];
            *cut_in_inner |= inner->next < inner->ceiling;
        }
    }
    TbList actual;
    assert(tb_call_run_readback(run, &actual) == TB_CALL_RUN_DONE);
    assert(spent == work && actual.len == expected.len);
    if (actual.len)
        assert(!memcmp(actual.items, expected.items, actual.len * sizeof *actual.items));
    tb_list_free(&actual);
    tb_call_run_free(run);
}

static void check_each_terms(Host *host, tr_state *state, const tc_call_rule *rules, size_t count,
                             FILE *receipts, const char *name, tr_term input,
                             tr_term members, bool assumed) {
    tr_ctx *ctx = host->reference;
    int judgment = shared_premises_reference_judgment(name);
    assert(judgment >= 0);
    tc_call_report result = tc_run_calls_with(state, rules, count, (uint32_t)judgment, input,
                                              NULL, 0, 20000, tc_set_providers, tc_set_nproviders);
    bool positive = members != TR_NONE;
    assert(result.verdict == (positive ? TR_ADMITTED : TR_REFUSED));
    TbTerm carrier = to_native(host, tr_term_arg(ctx, input, 0));
    TbTerm value = assumed ? TB_NONE : to_native(host, tr_term_arg(ctx, input, 1));
    shared_premises_Ctx *compiled = &host->compiled;
    offer(&compiled->S, UINT64_MAX);
    if (!strcmp(name, "scan-stored")) {
        assert(shared_premises_fn_ask_scan_stored(compiled, carrier, value) == positive);
    } else {
        bool spine = !strcmp(name, "scan-spine"), args = !strcmp(name, "scan-args");
        TbList expected = assumed ? shared_premises_fn_ask_scan_scoped(compiled, carrier) :
            spine ? shared_premises_fn_ask_scan_spine(compiled, carrier, value) :
            args ? shared_premises_fn_ask_scan_args(compiled, carrier, value) :
            shared_premises_fn_ask_scan_set(compiled, carrier, value);
        assert(expected.len == (positive ? 1u : 0u) && !compiled->S.exhausted);
        if (positive) assert(expected.items[0] == TB_MEMO_OK);
        uint64_t work = compiled->S.work_used;
        const uint64_t quanta[] = {1, 2, 7};
        for (size_t i = 0; i < sizeof quanta / sizeof *quanta; ++i) {
            TbCallRun run = {0};
            assert(assumed ? shared_premises_start_ask_scan_scoped(compiled, &run, carrier) :
                spine ? shared_premises_start_ask_scan_spine(compiled, &run, carrier, value) :
                args ? shared_premises_start_ask_scan_args(compiled, &run, carrier, value) :
                shared_premises_start_ask_scan_set(compiled, &run, carrier, value));
            consume_each(compiled, &run, expected, work, quanta[i], NULL);
        }
        tb_list_free(&expected);
    }
    if (positive) {
        assert(result.nanswers == 1);
        const tc_call_evidence *proof = &result.evidence[result.answers[0] - 1];
        assert(proof->nparents == tr_term_arity(ctx, members));
        for (size_t i = 0; i < proof->nparents; i++) {
            const tc_call_evidence *parent = &result.evidence[proof->parents[i] - 1];
            assert(parent->assumed == assumed && parent->ncontext == (assumed ? 1u : 0u));
            assert(parent->nreads == (!strcmp(name, "scan-stored") ? 1u : 0u));
            assert(tr_term_arg(ctx, parent->input, 0) == tr_term_arg(ctx, members, (uint32_t)i));
            for (size_t j = 0; j < i; j++)
                if (tr_term_arg(ctx, members, (uint32_t)i) == tr_term_arg(ctx, members, (uint32_t)j))
                    assert(proof->parents[i] == proof->parents[j]);
        }
        assert(proof->ncomputations == (!strcmp(name, "scan-set") ? 1u : 0u));
        if (receipts) write_receipts(receipts, ctx, (uint32_t)judgment, input, &result);
    }
    tc_call_report_free(&result);
}

static void check_each(Host *host, tr_state *state, const tc_call_rule *rules, size_t count,
                       FILE *receipts, const char *name, const char *source, const char *members,
                       bool assumed) {
    tr_ctx *ctx = host->reference;
    check_each_terms(host, state, rules, count, receipts, name, tc_parse_sexpr(ctx, source),
                     members ? tc_parse_sexpr(ctx, members) : TR_NONE, assumed);
}

static void check_enclosing_choices(Host *host, tr_state *state, const tc_call_rule *rules,
                                    size_t count, FILE *receipts) {
    tr_ctx *ref = host->reference;
    tr_term input = tc_parse_sexpr(ref, "(arguments (cons b (cons a (cons b nil))))");
    int judgment = shared_premises_reference_judgment("combined-each");
    assert(judgment >= 0);
    tc_call_report report = tc_run_calls_with(state, rules, count, (uint32_t)judgment, input,
                                              NULL, 0, 20000, tc_set_providers, tc_set_nproviders);
    assert(report.verdict == TR_ADMITTED && report.nanswers == 2);
    TbTerm carrier = to_native(host, tr_term_arg(ref, input, 0));
    shared_premises_Ctx *ctx = &host->compiled;
    offer(&ctx->S, UINT64_MAX);
    TbList expected = shared_premises_fn_ask_combined_each(ctx, carrier);
    assert(expected.len == 2 && !ctx->S.exhausted);
    uint64_t work = ctx->S.work_used;
    for (size_t i = 0; i < report.nanswers; ++i) {
        const tc_call_evidence *proof = &report.evidence[report.answers[i] - 1];
        assert(proof->nparents == 8);
        assert(proof->parents[1] == proof->parents[3] && proof->parents[4] == proof->parents[6]);
        TbTerm answer = to_native(host, tr_term_arg(ref, proof->output, 0));
        assert(answer == expected.items[0] || answer == expected.items[1]);
    }
    if (receipts) write_receipts(receipts, ref, (uint32_t)judgment, input, &report);
    tc_call_report_free(&report);
    bool cut_in_inner = false;
    const uint64_t quanta[] = {1, 2, 7};
    for (size_t i = 0; i < sizeof quanta / sizeof *quanta; ++i) {
        TbCallRun run = {0};
        assert(shared_premises_start_ask_combined_each(ctx, &run, carrier));
        consume_each(ctx, &run, expected, work, quanta[i], &cut_in_inner);
    }
    assert(cut_in_inner);
    tb_list_free(&expected);
}

static void check_set_binding(Host *host) {
    shared_premises_Ctx *ctx = &host->compiled;
    TbTerm set = to_native(host, tc_parse_sexpr(host->reference, "(set b a b)"));
    TbTerm yes = tb_sym_intern(&ctx->S, "yes");
    TbCallRun run = {0};
    assert(shared_premises_start_ask_scan_set(ctx, &run, set, yes));
    offer(&ctx->S, 1u);
    uint64_t before = host->set_reads;
    assert(shared_premises_advance(ctx, &run) == TB_CALL_RUN_PENDING);
    assert(run.frame.stage && run.frame.remaining_members == set && host->set_reads == before + 1u);
    ++host->set_epoch;
    offer(&ctx->S, 20u);
    assert(shared_premises_advance(ctx, &run) == TB_CALL_RUN_STALE);
    TbList replies;
    assert(tb_call_run_readback(&run, &replies) == TB_CALL_RUN_STALE && !replies.len);
    tb_call_run_free(&run);

    offer(&ctx->S, UINT64_MAX);
    before = host->set_reads;
    assert(shared_premises_fn_ask_cached_scan_set(ctx, set, yes));
    assert(shared_premises_fn_ask_cached_scan_set(ctx, set, yes));
    assert(host->set_reads == before + 1u);
    ++host->set_epoch;
    assert(shared_premises_fn_ask_cached_scan_set(ctx, set, yes));
    assert(host->set_reads == before + 2u);

    ++host->set_epoch;
    host->malformed_set_reply = true;
    assert(shared_premises_start_ask_scan_set(ctx, &run, set, yes));
    offer(&ctx->S, 20u);
    assert(shared_premises_advance(ctx, &run) == TB_CALL_RUN_UNAVAILABLE);
    assert(tb_call_run_readback(&run, &replies) == TB_CALL_RUN_UNAVAILABLE && !replies.len);
    tb_call_run_free(&run);
    host->malformed_set_reply = false;
}

static void check_direct_members(Host *host, tr_state *state, const tc_call_rule *rules,
                                 size_t count, FILE *receipts) {
    tr_ctx *ref = host->reference;
    int judgment = shared_premises_reference_judgment("scan-direct");
    assert(judgment >= 0);
    const char *tests[] = {"(arguments (cons a (cons c (cons a nil))))",
                           "(arguments (cons a (cons b nil)))"};
    shared_premises_Ctx *ctx = &host->compiled;
    for (size_t i = 0; i < sizeof tests / sizeof *tests; ++i) {
        tr_term input = tc_parse_sexpr(ref, tests[i]);
        tc_call_report report = tc_run_calls(state, rules, count, (uint32_t)judgment, input, 20000);
        assert(report.verdict == (i == 0 ? TR_ADMITTED : TR_REFUSED));
        if (i == 0 && receipts) write_receipts(receipts, ref, (uint32_t)judgment, input, &report);
        tc_call_report_free(&report);
        TbTerm carrier = to_native(host, tr_term_arg(ref, input, 0));
        offer(&ctx->S, UINT64_MAX);
        TbList expected = shared_premises_fn_ask_scan_direct(ctx, carrier);
        assert(expected.len == (i == 0 ? 1u : 0u));
        uint64_t work = ctx->S.work_used;
        assert(work == (i == 0 ? 7u : 5u));
        TbCallRun run = {0};
        assert(shared_premises_start_ask_scan_direct(ctx, &run, carrier));
        consume_each(ctx, &run, expected, work, 1u, NULL);
        tb_list_free(&expected);
    }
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
    assert(argc <= 3);
    FILE *receipts = argc >= 2 ? fopen(argv[1], "w") : NULL;
    FILE *reviewed = argc >= 3 ? fopen(argv[2], "w") : NULL;
    assert(argc == 1 || receipts);
    assert(argc < 3 || reviewed);
    if (receipts) fputs("(reports\n", receipts);
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    size_t count;
    tc_call_rule *rules = shared_premises_reference(ctx, &count);
    Host host = {.reference = ctx, .cell = tag("@collection-cell", 2),
                 .set = tag("set", 1), .subst = tag("subst", 1), .set_epoch = 1u};
    shared_premises_init(&host.compiled, 64);
    host.end = tb_sym_intern(&host.compiled.S, "@collection-end");
    host.compiled.host_ud = &host;
    host.compiled.rel_set_of = set_of;
    shared_premises_bind_read_set_of(&host.compiled, set_stamp);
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
    check_reviewed_admissions(ctx, rules, count, reviewed);
    check_relative_scopes(ctx, state);

    tr_term members[320];
    for (uint32_t i = 0; i < sizeof members / sizeof *members; ++i) members[i] = tr_code(ctx, i);
    tr_term args[] = {tr_const(ctx, "wide"), tr_app(ctx, tr_symbol(ctx, "set", 320), members),
                      tr_const(ctx, "set"), members[0], tr_app(ctx, tr_symbol(ctx, "set", 319), members + 1)};
    held(&host, "hypotheses", state, rules, count, tr_app(ctx, tr_symbol(ctx, "arguments", 5), args), false, true);

    host.meter_sets = true;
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
    check_each(&host, state, rules, count, NULL, "scan-spine",
               "(arguments (cons c (cons b (cons c nil))) yes)", "(arguments c b c)", false);
    check_each(&host, state, rules, count, NULL, "scan-set",
               "(arguments (set) no)", "(arguments)", false);
    for (size_t i = 0; i < sizeof members / sizeof *members; ++i) members[i] = tr_const(ctx, "b");
    tr_term large_subst = tr_app(ctx, tr_symbol(ctx, "subst", 320), members);
    tr_term large_members = tr_app(ctx, tr_symbol(ctx, "arguments", 320), members);
    tr_term large_input[] = {large_subst, tr_const(ctx, "yes")};
    check_each_terms(&host, state, rules, count, NULL, "scan-args",
                     tr_app(ctx, tr_symbol(ctx, "arguments", 2), large_input), large_members, false);
    tr_term set = tc_parse_sexpr(ctx, "(arguments (set a) yes)");
    int scan = shared_premises_reference_judgment("scan-set");
    tc_call_report missing = tc_run_calls(state, rules, count, (uint32_t)scan, set, 20000);
    assert(missing.verdict == TR_NO_VERDICT && missing.nanswers == 0);
    tc_call_report_free(&missing);
    check_enclosing_choices(&host, state, rules, count, receipts);
    check_set_binding(&host);
    check_direct_members(&host, state, rules, count, receipts);
    check_fresh_receipt(receipts, ctx, state);

    shared_premises_free(&host.compiled);
    shared_premises_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
    if (receipts) {
        fputs(")\n", receipts);
        if (fclose(receipts)) abort();
    }
    if (reviewed && fclose(reviewed)) abort();
    puts("Shared premises agree on scope, 320-member collections, ordered receipts and retained each.");
}
