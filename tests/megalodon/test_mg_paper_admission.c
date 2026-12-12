#include "generated/mg_paper_gen.h"
#include "native/rule_components/rc_tcalc_strategy_projection.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

enum {
    P = 1, Q, AXIOM, HOLE, THEOREM, COMBINED, WRONG, ALIAS_D, ALIAS_E, VIA_D, VIA_E,
    AX_TERM_SCOPE, VIA_TERM_SCOPE, AX_TYPE_SCOPE, VIA_TYPE_SCOPE,
    CONSTANT_BINARY, AX_SPINE_RETRY, VIA_SPINE_RETRY,
    ETA_FUNCTION, ETA_PREDICATE, AX_ETA, VIA_ETA,
    HEAD_FUNCTION, AX_HEAD_CLOSED, VIA_HEAD_CLOSED, AX_HEAD_OPEN, VIA_HEAD_OPEN, REFUSED_HEAD,
    VIA_SHARED_SCOPE_A, VIA_SHARED_SCOPE_B,
};

static TbTerm named(mgp_Ctx *ctx, unsigned key) {
    return tb_mk1(&ctx->S, mgp_TAG_Named_1, TB_INT(key));
}

static TbTerm known(mgp_Ctx *ctx, unsigned key) {
    return tb_mk1(&ctx->S, mgp_TAG_Known_1, TB_INT(key));
}

static void accepted(TbReadCut *receipt, TbAdmissionStatus status) {
    assert(status == TB_ADMISSION_ADMITTED && receipt->sealed && receipt->committed);
    assert(receipt->nused != 0 && !strcmp(mgp_admission_source(receipt->used[0]), "adm-state/0"));
    for (uint32_t i = 0; i < receipt->nused; ++i) {
        const TbReadCutSource *read = &receipt->reads[receipt->used[i]];
        assert(read->available && read->entry.captured);
        assert(read->entry.versions[0] == read->checked[0]);
        assert(read->entry.versions[1] == read->checked[1]);
    }
    tb_read_cut_free(receipt);
}

static bool cites(const TbReadCut *receipt, const char *name) {
    for (uint32_t i = 0; i < receipt->nused; ++i)
        if (!strcmp(mgp_admission_source(receipt->used[i]), name)) return true;
    return false;
}

static void seed(mgp_Ctx *ctx) {
    mgp_init(ctx, 32u);
    assert(mgp_admission_set_state(ctx, 0, TB_INT(0)));
    TbReadCut receipt = {0};
    for (unsigned key = P; key <= Q; ++key) {
        tb_map_put(&ctx->map_sel_param, TB_INT(key), mgp_SYM_Prop_5);
        accepted(&receipt, mgp_act_checked_adm_param(ctx, &receipt,
            TB_INT(key - 1), TB_INT(key), TB_INT(key), mgp_SYM_Prop_5));
    }
    tb_map_put(&ctx->map_sel_known, TB_INT(AXIOM), named(ctx, P));
    accepted(&receipt, mgp_act_checked_adm_axiom(ctx, &receipt, TB_INT(2), TB_INT(3),
        TB_INT(AXIOM), named(ctx, P)));
    accepted(&receipt, mgp_act_checked_adm_hole(ctx, &receipt, TB_INT(3), TB_INT(4),
        TB_INT(HOLE), named(ctx, Q)));

    TbTerm identity = tb_mk2(&ctx->S, mgp_TAG_Lam_2, mgp_SYM_Prop_5, tb_mk_lam(&ctx->S, TB_BVAR(0)));
    TbTerm redex = tb_mk2(&ctx->S, mgp_TAG_App_2, identity, named(ctx, P));
    uint64_t definition_version = ctx->map_entry.revision;
    accepted(&receipt, mgp_act_checked_adm_thm(ctx, &receipt, TB_INT(4), TB_INT(5),
        TB_INT(THEOREM), redex, known(ctx, AXIOM)));
    assert(ctx->map_entry.revision == definition_version);
}

static TbTerm combined(mgp_Ctx *ctx) {
    TbStore *terms = &ctx->S;
    TbTerm hyp = tb_mk1(terms, mgp_TAG_Hyp_1, TB_BVAR(1));
    TbTerm inner = tb_mk2(terms, mgp_TAG_ProofLam_2, named(ctx, Q), tb_mk_lam(terms, hyp));
    TbTerm outer = tb_mk2(terms, mgp_TAG_ProofLam_2, named(ctx, P), tb_mk_lam(terms, inner));
    TbTerm left = tb_mk2(terms, mgp_TAG_ProofApp_2, outer, known(ctx, THEOREM));
    return tb_mk2(terms, mgp_TAG_ProofApp_2, left, known(ctx, HOLE));
}

static void only_support(TbRelMap *support, unsigned source) {
    const TbList *found = tb_relmap_get(support, TB_INT(COMBINED));
    assert(found && found->len == 1 && found->items[0] == TB_INT(source));
}

static TbAdmissionStatus prepare_theorem(mgp_Ctx *ctx, TbReadCut *proposal) {
    *proposal = (TbReadCut){.retain_firing = true, .defer_publication = true};
    return mgp_act_checked_adm_thm(ctx, proposal, TB_INT(5), TB_INT(6),
                                  TB_INT(COMBINED), named(ctx, P), combined(ctx));
}

static void check_deferred_publication(void) {
    mgp_Ctx ctx, other;
    seed(&ctx);
    seed(&other);
    TbReadCut proposal;
    assert(prepare_theorem(&ctx, &proposal) == TB_ADMISSION_PREPARED);
    assert(proposal.sealed && !proposal.committed && proposal.strategy_receipts && proposal.nwrites);
    assert(ctx.state_slot_0 == TB_INT(5) && !tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)));
    assert(mgp_publish_cut(&other, &proposal) == TB_ADMISSION_UNAVAILABLE);
    tb_read_cut_commit(&proposal);
    assert(!proposal.committed);
    assert(!cites(&proposal, "sel-param"));
    tb_map_replace(&ctx.map_sel_param, TB_INT(P), mgp_SYM_Prop_5);
    assert(mgp_publish_cut(&ctx, &proposal) == TB_ADMISSION_ADMITTED);
    assert(ctx.state_slot_0 == TB_INT(6) && tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)) == named(&ctx, P));
    assert(mgp_publish_cut(&ctx, &proposal) == TB_ADMISSION_UNAVAILABLE);
    tb_read_cut_free(&proposal);
    mgp_free(&other);
    mgp_free(&ctx);

    seed(&ctx);
    assert(prepare_theorem(&ctx, &proposal) == TB_ADMISSION_PREPARED);
    assert(cites(&proposal, "known-prop"));
    tb_map_replace(&ctx.map_known_prop, TB_INT(AXIOM), named(&ctx, Q));
    assert(mgp_publish_cut(&ctx, &proposal) == TB_ADMISSION_STALE);
    assert(ctx.state_slot_0 == TB_INT(5) && !tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)));
    tb_read_cut_free(&proposal);
    mgp_free(&ctx);

    seed(&ctx);
    assert(prepare_theorem(&ctx, &proposal) == TB_ADMISSION_PREPARED);
    mgp_free(&ctx);
    assert(mgp_publish_cut(&ctx, &proposal) == TB_ADMISSION_STALE);
    seed(&ctx);
    assert(mgp_publish_cut(&ctx, &proposal) == TB_ADMISSION_STALE);
    assert(ctx.state_slot_0 == TB_INT(5) && !tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)));
    tb_read_cut_free(&proposal);
    mgp_free(&ctx);
}

static void check_firing(mgp_Ctx *ctx, const TbReadCut *receipt, TbTerm proof) {
    assert(!strcmp(receipt->rule, "adm/thm") && !strcmp(receipt->command, "adm-thm"));
    const TbTerm request[] = {TB_INT(5), TB_INT(6), TB_INT(COMBINED), named(ctx, P), proof};
    assert(tb_has_results(&ctx->S, receipt->arguments, 5));
    for (uint8_t i = 0; i < 5; ++i)
        assert(tb_result_field(&ctx->S, receipt->arguments, 5, i) == request[i]);

    unsigned projected = 0;
    for (size_t i = 0; i < receipt->nwrites; ++i) {
        const TbWrite *write = &receipt->writes[i];
        if (write->kind == TB_WRITE_PROJECTED) {
            assert(write->source == UINT32_MAX && !strcmp(write->dst.predicate, "admitted"));
            assert(tb_has_results(&ctx->S, write->value, 2));
            assert(tb_result_field(&ctx->S, write->value, 2, 0) == request[0]);
            assert(tb_result_field(&ctx->S, write->value, 2, 1) == request[2]);
            projected++;
        } else {
            assert(write->source < receipt->sources.count && receipt->reads[write->source].entry.used);
        }
    }
    assert(projected == 1);
}

static bool support_stamp(const void *source, uint32_t index, uint64_t versions[2]) {
    (void)index;
    const TbRelMap *support = source;
    versions[0] = support->revision;
    versions[1] = 0;
    return true;
}

static void check_staged_support(mgp_Ctx *ctx) {
    TbRelMap support = {0};
    TbReadCut receipt = {0};
    const TbTerm earlier = TB_INT(1), middle = TB_INT(2), later = TB_INT(3);
    tb_relmap_add(&support, earlier, TB_INT(0));
    assert(tb_read_cut_start(&receipt, (TbCallSources){&support, support_stamp, TB_CUT_INLINE_SOURCES + 1}));
    receipt.preparing = true;
    for (unsigned i = 1; i < TB_CUT_INLINE_WRITES; ++i)
        tb_read_cut_stage(&receipt, &ctx->S, 0, (TbWrite){.kind = TB_WRITE_REL_ADD,
            .dst.rel = &support, .key = earlier, .value = TB_INT(i)});
    tb_read_cut_rel_union(&receipt, &ctx->S, 0, &support, middle, earlier);
    tb_read_cut_rel_union(&receipt, &ctx->S, 0, &support, later, middle);
    assert(!tb_relmap_get(&support, middle) && !tb_relmap_get(&support, later));
    receipt.preparing = false;
    assert(tb_read_cut_seal(&receipt));
    tb_read_cut_commit(&receipt);
    const TbList *published = tb_relmap_get(&support, later);
    assert(published && published->len == TB_CUT_INLINE_WRITES);
    for (unsigned i = 0; i < published->len; ++i) assert(published->items[i] == TB_INT(i));
    tb_read_cut_free(&receipt);
    tb_relmap_free(&support);
}

static bool map_stamp(const void *source, uint32_t index, uint64_t versions[2]) {
    (void)index;
    const TbMap *map = source;
    versions[0] = map->revision;
    versions[1] = 0;
    return true;
}

static void check_staged_map_read(mgp_Ctx *ctx) {
    TbMap map = {0};
#ifdef RC_INDEXED_MAPS
    assert(tb_map_index_small_keys(&map, 16));
#endif
    TbReadCut receipt = {.retain_firing = true};
    TbTerm key = TB_INT(1), value = TB_INT(2);
    assert(tb_read_cut_start(&receipt, (TbCallSources){&map, map_stamp, 1}));
    assert(tb_read_cut_use(&receipt, 0));
    assert(tb_read_cut_map_observe(&receipt, &receipt.map_reads, 0, TB_READ_ABSENT, &map, key) == TB_NONE);
    receipt.preparing = true;
    tb_read_cut_stage(&receipt, &ctx->S, 0, (TbWrite){.kind = TB_WRITE_PUT,
        .dst.map = &map, .key = key, .value = value});
    tb_read_cut_project(&receipt, &ctx->S, "publication-evidence", 1, &key);
    assert(tb_read_cut_map_observe(&receipt, &receipt.map_reads, 0, TB_READ_GET, &map, key) == value);
    assert(tb_map_get(&map, key) == TB_NONE && receipt.nwrites == 2);
    assert(receipt.map_reads && receipt.map_reads->len == 2);
    assert(receipt.map_reads->events[0].read.write_prefix == 0);
    assert(receipt.map_reads->events[0].read.kind == TB_READ_ABSENT);
    assert(receipt.map_reads->events[1].read.write_prefix == 1);
    assert(receipt.map_reads->events[1].read.result.present);
    receipt.preparing = false;
    assert(tb_read_cut_seal(&receipt));
    tb_read_cut_commit(&receipt);
    assert(tb_map_get(&map, key) == value);
    tb_read_cut_free(&receipt);
    TbTerm sentinel_key = TB_INT(3);
    tb_map_put(&map, sentinel_key, TB_NONE);
    TbMapLookup sentinel = tb_map_lookup(&map, sentinel_key);
    assert(sentinel.present && sentinel.value == TB_NONE);
    assert(!tb_map_lookup(&map, TB_INT(4)).present);
    tb_map_free(&map);
}

static bool uses_read(const TbMapReads *reads, const char *map, TbTerm key, TbTerm value) {
    for (size_t i = 0; reads && i < reads->len; ++i) {
        const TbMapReadEvent *event = &reads->events[i];
        if (event->shared) {
            if (uses_read(event->child, map, key, value)) return true;
        } else if (event->read.key == key && event->read.result.value == value &&
                   (value != TB_NONE || !event->read.result.present) &&
                   !strcmp(mgp_admission_source(event->read.source), map)) return true;
    }
    return false;
}

static bool shares_reads(const TbMapReads *reads, const TbMapReads *saved) {
    if (reads == saved) return true;
    for (size_t i = 0; reads && i < reads->len; ++i)
        if (reads->events[i].shared && shares_reads(reads->events[i].child, saved)) return true;
    return false;
}

static void check_shared_read_lifetime(void) {
    TbMapReads *root = NULL;
    tb_map_reads_push(&root, (TbMapReadEvent){.read = {.key = TB_INT(1)}});
    for (unsigned depth = 0; depth < 16384; ++depth) {
        TbMapReads *parent = NULL;
        tb_map_reads_share(&parent, root);
        tb_map_reads_share(&parent, root);
        assert(parent->len == 2 && parent->events[0].child == parent->events[1].child);
        tb_map_reads_drop(root);
        root = parent;
    }
    tb_map_reads_drop(root);
}

static uint32_t name_code(const TbStore *terms, TbTerm word) {
    assert(TB_IS_NODE(word) && terms->nodes[word].tag == mgp_TAG_Named_1);
    TbTerm code = tb_kid(terms, word, 0);
    assert(TB_IS_INT(code));
    return TB_INT_VAL(code);
}

static void print_proposition(const TbStore *terms, TbTerm word);

static void print_entry_reads(const TbStore *terms, const TbMapReads *reads) {
    fputs(" (reads", stdout);
    for (size_t i = 0; reads && i < reads->len; ++i) {
        const TbMapReadEvent *event = &reads->events[i];
        if (event->shared) {
            print_entry_reads(terms, event->child);
            continue;
        }
        TbMapRead read = event->read;
        if (strcmp(mgp_admission_source(read.source), "entry")) continue;
        assert(read.kind == TB_READ_GET);
        printf(" (get %zu %" PRIu32 " ", read.write_prefix, name_code(terms, read.key));
        TbTerm value = read.result.value;
        if (!read.result.present) fputs("absent", stdout);
        else if (value == TB_NONE) fputs("sentinel", stdout);
        else if (value == mgp_SYM_none_1) fputs("opaque", stdout);
        else {
            assert(TB_IS_NODE(value) && terms->nodes[value].tag == mgp_TAG_body_2);
            TbTerm order = tb_kid(terms, value, 0);
            assert(TB_IS_INT(order));
            printf("(defined %" PRIu32 " ", TB_INT_VAL(order));
            print_proposition(terms, tb_kid(terms, value, 1));
            fputc(')', stdout);
        }
        fputc(')', stdout);
    }
    fputc(')', stdout);
}

static void print_type(const TbStore *terms, TbTerm word) {
    if (word == mgp_SYM_Prop_5) fputs("prop", stdout);
    else if (TB_IS_BVAR(word)) printf("(type-index %" PRIu32 ")", TB_BVAR_VAL(word));
    else {
        assert(TB_IS_NODE(word) && terms->nodes[word].tag == mgp_TAG_Arr_2);
        fputs("(arr ", stdout);
        print_type(terms, tb_kid(terms, word, 0));
        fputc(' ', stdout);
        print_type(terms, tb_kid(terms, word, 1));
        fputc(')', stdout);
    }
}

static TbTerm binder_body(const TbStore *terms, TbTerm lam) {
    assert(TB_IS_NODE(lam) && terms->nodes[lam].tag == TB_TAG_LAM);
    return tb_kid(terms, lam, 0);
}

static void print_proposition(const TbStore *terms, TbTerm word) {
    if (TB_IS_BVAR(word)) {
        printf("(db %" PRIu32 ")", TB_BVAR_VAL(word));
        return;
    }
    assert(TB_IS_NODE(word));
    switch (terms->nodes[word].tag) {
    case mgp_TAG_Named_1:
        printf("(named %" PRIu32 ")", name_code(terms, word));
        return;
    case mgp_TAG_App_2: case mgp_TAG_Imp_2:
        fputs(terms->nodes[word].tag == mgp_TAG_App_2 ? "(app " : "(imp ", stdout);
        print_proposition(terms, tb_kid(terms, word, 0));
        fputc(' ', stdout);
        print_proposition(terms, tb_kid(terms, word, 1));
        break;
    case mgp_TAG_TypeApp_2:
        fputs("(type-app ", stdout);
        print_proposition(terms, tb_kid(terms, word, 0));
        fputc(' ', stdout);
        print_type(terms, tb_kid(terms, word, 1));
        break;
    case mgp_TAG_Lam_2: case mgp_TAG_All_2:
        fputs(terms->nodes[word].tag == mgp_TAG_Lam_2 ? "(lam " : "(all ", stdout);
        print_type(terms, tb_kid(terms, word, 0));
        fputc(' ', stdout);
        print_proposition(terms, binder_body(terms, tb_kid(terms, word, 1)));
        break;
    case mgp_TAG_TypeLam_1: case mgp_TAG_TypeAll_1:
        fputs(terms->nodes[word].tag == mgp_TAG_TypeLam_1 ? "(type-lam " : "(type-all ", stdout);
        print_proposition(terms, binder_body(terms, tb_kid(terms, word, 0)));
        break;
    default: abort();
    }
    fputc(')', stdout);
}

static bool trace_definition(void *opaque, const TbStore *terms, TbTerm word, TbTerm rank, TbTerm body,
                             uint64_t *code, uint64_t *order) {
    (void)opaque;
    (void)body;
    *code = name_code(terms, word);
    *order = TB_INT_VAL(rank);
    return true;
}

static const char *binder_name(CettaRankedBinderV1 binder) {
    switch (binder) {
    case CETTA_RANKED_NO_BINDER_V1: return "plain";
    case CETTA_RANKED_TERM_BINDER_V1: return "term";
    case CETTA_RANKED_TYPE_BINDER_V1: return "type";
    }
    abort();
}

static bool print_instruction(void *outgoing, CettaRankedConversionStepV1 instruction) {
    FILE *out = outgoing;
    switch (instruction.op) {
    case CETTA_RANKED_CONVERSION_HEAD_V1: {
        CettaRankedHeadStepV1 step = instruction.action.head.step;
        const char *side = instruction.action.head.right ? "right" : "left";
        if (step.rule == CETTA_RANKED_HEAD_UNFOLD_V1)
            return fprintf(out, " (head %s (unfold %zu %" PRIu64 " %" PRIu64 "))",
                           side, step.spine_depth, step.name, step.rank) >= 0;
        return fprintf(out, " (head %s (%s %zu))", side,
                       step.rule == CETTA_RANKED_HEAD_BETA_V1 ? "beta" : "type-beta", step.spine_depth) >= 0;
    }
    case CETTA_RANKED_CONVERSION_FIELD_V1:
        return fprintf(out, " (field %zu %s)", instruction.action.field.slot,
                       binder_name(instruction.action.field.binder)) >= 0;
    case CETTA_RANKED_CONVERSION_FUNCTION_V1: return fputs(" function", out) >= 0;
    case CETTA_RANKED_CONVERSION_ETA_V1:
        return fprintf(out, " (eta %s %s)", instruction.action.eta.right ? "right" : "left",
                       binder_name(instruction.action.eta.binder)) >= 0;
    case CETTA_RANKED_CONVERSION_RETURN_V1:
        return fprintf(out, " (leave %zu)", instruction.action.return_count) >= 0;
    }
    return false;
}

static bool count_instruction(void *output, CettaRankedConversionStepV1 instruction) {
    (void)instruction;
    ++*(size_t *)output;
    return true;
}

static void check_projection_budget(void) {
    TbStrategyStore proofs = {0};
    TbStore terms = {0};
    size_t delivered = 0, used;
    assert(tb_strategy_project(&proofs, &terms, TB_NONE, 0, NULL, count_instruction, &delivered, &used) ==
           CETTA_RANKED_READY_V1 && !used && !delivered);
    TbTerm proof = tb_strategy_node(&proofs, TB_STRATEGY_BETA, 1, (TbTerm[]){TB_INT(0)});
    for (unsigned level = 0; level < 63; ++level)
        proof = tb_strategy_node(&proofs, TB_STRATEGY_SEQUENCE, 2, (TbTerm[]){proof, proof});
    assert(proof != TB_STRATEGY_UNAVAILABLE && proofs.count == 64);
    assert(tb_strategy_project(&proofs, &terms, proof, 4096, NULL, count_instruction, &delivered, &used) ==
           CETTA_RANKED_EXHAUSTED_V1 && used == 4096 && delivered && delivered < used);
    tb_strategy_free(&proofs);
}

static TbTerm matching_strategy(const TbStrategyStore *proofs, TbTerm trace, uint8_t op,
                               TbTerm from, TbTerm to) {
    if (!trace) return TB_NONE;
    const TbStrategyNode *node = tb_strategy_get(proofs, trace);
    assert(node);
    if (node->op == TB_STRATEGY_SEQUENCE) {
        TbTerm left = matching_strategy(proofs, node->args[0], op, from, to);
        return left ? left : matching_strategy(proofs, node->args[1], op, from, to);
    }
    if (node->op != op) return TB_NONE;
    if (!from && !to) return node->args[3] ? trace : TB_NONE;
    return node->args[0] == from && node->args[1] == to ? trace : TB_NONE;
}

static TbTerm scope_assumption(const TbStrategyStore *proofs, TbTerm *scope) {
    const TbStrategyNode *entry = tb_strategy_get(proofs, *scope);
    assert(entry && entry->op == TB_STRATEGY_SCOPE && entry->count == 2);
    *scope = entry->args[0];
    return entry->args[1];
}

static void print_moves(const mgp_Ctx *ctx, TbTerm proof_steps) {
    assert(proof_steps);
    const TbStrategyStore *proofs = &ctx->strategy_proofs;
    size_t used;
    assert(tb_strategy_project(proofs, &ctx->S, proof_steps, 0, trace_definition, print_instruction, stdout, &used) ==
           CETTA_RANKED_EXHAUSTED_V1 && used == 0);
    fputs(" (moves", stdout);
    assert(tb_strategy_project(proofs, &ctx->S, proof_steps, 1024, trace_definition, print_instruction, stdout, &used) ==
           CETTA_RANKED_READY_V1);
    size_t complete = used, counted = 0;
    assert(tb_strategy_project(proofs, &ctx->S, proof_steps, complete, trace_definition, count_instruction,
                               &counted, &used) == CETTA_RANKED_READY_V1 && counted && used == complete);
    counted = 0;
    assert(tb_strategy_project(proofs, &ctx->S, proof_steps, complete - 1, trace_definition, count_instruction,
                               &counted, &used) == CETTA_RANKED_EXHAUSTED_V1 && used == complete - 1);
    fputc(')', stdout);
}

static void print_entry_version(const TbReadCut *receipt) {
    for (uint32_t i = 0; i < receipt->nused; ++i) {
        uint32_t source = receipt->used[i];
        if (strcmp(mgp_admission_source(source), "entry")) continue;
        const TbReadCutSource *read = &receipt->reads[source];
        assert(read->available && read->entry.captured);
        printf(" (version %" PRIu64 " %" PRIu64 ")", read->entry.versions[1], read->checked[1]);
        return;
    }
    fputs(" (version unused)", stdout);
}

static void print_theorem_reads(const mgp_Ctx *ctx, const TbReadCut *receipt) {
    assert(receipt->committed && tb_has_results(&ctx->S, receipt->arguments, 5));
    TbTerm key = tb_result_field(&ctx->S, receipt->arguments, 5, 2);
    TbTerm proof = tb_result_field(&ctx->S, receipt->arguments, 5, 4);
    assert(TB_IS_INT(key));
    assert(TB_IS_NODE(proof) && ctx->S.nodes[proof].tag == mgp_TAG_Known_1);
    TbTerm parent = tb_kid(&ctx->S, proof, 0);
    assert(TB_IS_INT(parent));
    TbTerm before = tb_map_get(&ctx->map_known_prop, parent);
    TbTerm after = tb_map_get(&ctx->map_known_prop, key);
    printf("\n (theorem %" PRIu32 " %" PRIu32 " ", TB_INT_VAL(key), TB_INT_VAL(parent));
    print_proposition(&ctx->S, before);
    fputc(' ', stdout);
    print_proposition(&ctx->S, after);
    print_entry_version(receipt);
    print_entry_reads(&ctx->S, receipt->map_reads);
    const TbStrategyStore *proofs = &ctx->strategy_proofs;
    TbTerm selected = matching_strategy(proofs, receipt->strategy_receipts, TB_STRATEGY_COMPARISON, before, after);
    const TbStrategyNode *node = tb_strategy_get(proofs, selected);
    assert(node && node->args[2] == TB_NONE);
    print_moves(ctx, node->args[3]);
    fputc(')', stdout);
}

static void check_cached_reads(bool print) {
    mgp_Ctx ctx;
    seed(&ctx);
    TbTerm p = named(&ctx, P), d = named(&ctx, ALIAS_D), e = named(&ctx, ALIAS_E);
    TbReadCut defs = {0};
    accepted(&defs, mgp_act_checked_adm_def(&ctx, &defs, TB_INT(5), TB_INT(6),
        TB_INT(ALIAS_D), mgp_SYM_Prop_5, p));
    accepted(&defs, mgp_act_checked_adm_def(&ctx, &defs, TB_INT(6), TB_INT(7),
        TB_INT(ALIAS_E), mgp_SYM_Prop_5, p));

    TbTerm d_body = tb_map_get(&ctx.map_entry, d), e_body = tb_map_get(&ctx.map_entry, e);
    uint64_t definition_version = ctx.map_entry.revision;
    ctx.S.work_limit = 1;
    assert(mgp_fn_compare(&ctx, p, d) == TB_NONE && ctx.S.exhausted && !ctx.strategy_answer.exposed);
    ctx.S.work_limit = 0;
    ctx.S.work_used = 0;
    ctx.S.exhausted = false;
    assert(mgp_fn_compare(&ctx, p, d) == mgp_SYM_yes_2);
    uint32_t slot = tb_memo2_slot(&ctx.memo_compare, p, d);
    const TbMapReads *origin = ctx.memo_reads_compare[slot];
    uint64_t hits = ctx.memo_compare.hits;
    assert(origin && uses_read(origin, "entry", d, d_body));

    TbReadCut first = {.retain_firing = true};
    assert(mgp_act_checked_adm_thm(&ctx, &first, TB_INT(7), TB_INT(8),
        TB_INT(VIA_D), d, known(&ctx, AXIOM)) == TB_ADMISSION_ADMITTED);
    assert(ctx.memo_compare.hits > hits && shares_reads(first.map_reads, origin));
    assert(uses_read(first.map_reads, "entry", d, d_body));
    assert(!uses_read(first.map_reads, "entry", e, e_body));
    assert(uses_read(first.map_reads, "known-prop", TB_INT(VIA_D), TB_NONE));

    TbTerm identity = tb_mk2(&ctx.S, mgp_TAG_Lam_2, mgp_SYM_Prop_5, tb_mk_lam(&ctx.S, TB_BVAR(0)));
    TbTerm reduced_alias = tb_mk2(&ctx.S, mgp_TAG_App_2, identity, e);
    TbReadCut second = {.retain_firing = true};
    assert(mgp_act_checked_adm_thm(&ctx, &second, TB_INT(8), TB_INT(9),
        TB_INT(VIA_E), reduced_alias, known(&ctx, AXIOM)) == TB_ADMISSION_ADMITTED);
    assert(ctx.map_entry.revision == definition_version);
    assert(uses_read(second.map_reads, "entry", e, e_body));
    assert(!uses_read(second.map_reads, "entry", d, d_body));
    if (print) {
        print_theorem_reads(&ctx, &first);
        print_theorem_reads(&ctx, &second);
    }

    TbTerm replacement = tb_mk2(&ctx.S, mgp_TAG_body_2, TB_INT(9), named(&ctx, Q));
    tb_map_replace(&ctx.map_entry, d, replacement);
    assert(mgp_fn_compare(&ctx, p, d) == mgp_SYM_no_3);
    assert(!ctx.strategy_answer.exposed);
    assert(uses_read(ctx.memo_reads_compare[slot], "entry", d, replacement));
    assert(shares_reads(first.map_reads, origin) && uses_read(first.map_reads, "entry", d, d_body));
    tb_read_cut_free(&first);
    tb_read_cut_free(&second);
    mgp_free(&ctx);
}

static TbTerm app(mgp_Ctx *ctx, TbTerm fn, TbTerm arg) {
    return tb_mk2(&ctx->S, mgp_TAG_App_2, fn, arg);
}

static TbTerm prop_binder(mgp_Ctx *ctx, uint16_t tag, TbTerm body) {
    return tb_mk2(&ctx->S, tag, mgp_SYM_Prop_5, tb_mk_lam(&ctx->S, body));
}

static void check_positioned_theorem(mgp_Ctx *ctx, unsigned *ticket, unsigned parent, unsigned key,
                                     TbTerm premise, TbTerm claim, bool print) {
    TbReadCut receipt = {0};
    tb_map_put(&ctx->map_sel_known, TB_INT(parent), premise);
    accepted(&receipt, mgp_act_checked_adm_axiom(ctx, &receipt, TB_INT(*ticket), TB_INT(*ticket + 1),
        TB_INT(parent), premise));
    ++*ticket;
    receipt.retain_firing = true;
    TbAdmissionStatus status = mgp_act_checked_adm_thm(ctx, &receipt, TB_INT(*ticket), TB_INT(*ticket + 1),
        TB_INT(key), claim, known(ctx, parent));
    assert(status == TB_ADMISSION_ADMITTED && receipt.committed);
    assert(matching_strategy(&ctx->strategy_proofs, receipt.strategy_receipts, TB_STRATEGY_COMPARISON, premise, claim));
    if (print) print_theorem_reads(ctx, &receipt);
    accepted(&receipt, status);
    ++*ticket;
}

static void check_scoped_steps(bool print) {
    mgp_Ctx ctx;
    seed(&ctx);
    unsigned ticket = 5;
    TbTerm p = named(&ctx, P), q = named(&ctx, Q);
    TbTerm f = named(&ctx, CONSTANT_BINARY);
    TbTerm unary = tb_mk2(&ctx.S, mgp_TAG_Arr_2, mgp_SYM_Prop_5, mgp_SYM_Prop_5);
    TbTerm binary = tb_mk2(&ctx.S, mgp_TAG_Arr_2, mgp_SYM_Prop_5, unary);
    TbTerm predicate = tb_mk2(&ctx.S, mgp_TAG_Arr_2, unary, mgp_SYM_Prop_5);
    TbTerm constant = prop_binder(&ctx, mgp_TAG_Lam_2, prop_binder(&ctx, mgp_TAG_Lam_2, p));
    TbReadCut receipt = {0};
    accepted(&receipt, mgp_act_checked_adm_def(&ctx, &receipt, TB_INT(ticket), TB_INT(ticket + 1),
        TB_INT(CONSTANT_BINARY), binary, constant));
    ++ticket;
    tb_map_put(&ctx.map_sel_param, TB_INT(ETA_FUNCTION), unary);
    accepted(&receipt, mgp_act_checked_adm_param(&ctx, &receipt, TB_INT(ticket), TB_INT(ticket + 1),
        TB_INT(ETA_FUNCTION), unary));
    ++ticket;
    tb_map_put(&ctx.map_sel_param, TB_INT(ETA_PREDICATE), predicate);
    accepted(&receipt, mgp_act_checked_adm_param(&ctx, &receipt, TB_INT(ticket), TB_INT(ticket + 1),
        TB_INT(ETA_PREDICATE), predicate));
    ++ticket;

    TbTerm identity = prop_binder(&ctx, mgp_TAG_Lam_2, TB_BVAR(0));
    TbTerm term_left = prop_binder(&ctx, mgp_TAG_All_2, TB_BVAR(0));
    TbTerm term_right = prop_binder(&ctx, mgp_TAG_All_2, app(&ctx, identity, TB_BVAR(0)));
    check_positioned_theorem(&ctx, &ticket, AX_TERM_SCOPE, VIA_TERM_SCOPE, term_left, term_right, print);

    TbTerm type_left = tb_mk1(&ctx.S, mgp_TAG_TypeAll_1, tb_mk_lam(&ctx.S, p));
    TbTerm abstract_type = tb_mk1(&ctx.S, mgp_TAG_TypeLam_1, tb_mk_lam(&ctx.S, p));
    TbTerm type_redex = tb_mk2(&ctx.S, mgp_TAG_TypeApp_2, abstract_type, TB_BVAR(0));
    TbTerm type_right = tb_mk1(&ctx.S, mgp_TAG_TypeAll_1, tb_mk_lam(&ctx.S, type_redex));
    uint32_t memos = ctx.S.memo_mask;
    ctx.S.memo_mask = 0;
    check_positioned_theorem(&ctx, &ticket, AX_TYPE_SCOPE, VIA_TYPE_SCOPE, type_left, type_right, print);
    ctx.S.memo_mask = memos;

    TbTerm spine_left = app(&ctx, app(&ctx, f, app(&ctx, identity, p)), p);
    TbTerm spine_right = app(&ctx, app(&ctx, f, p), q);
    check_positioned_theorem(&ctx, &ticket, AX_SPINE_RETRY, VIA_SPINE_RETRY, spine_left, spine_right, print);

    TbTerm g = named(&ctx, ETA_FUNCTION), h = named(&ctx, ETA_PREDICATE);
    TbTerm eta_left = app(&ctx, h, prop_binder(&ctx, mgp_TAG_Lam_2, app(&ctx, g, TB_BVAR(0))));
    TbTerm eta_right = app(&ctx, h, g);
    check_positioned_theorem(&ctx, &ticket, AX_ETA, VIA_ETA, eta_left, eta_right, print);
    mgp_free(&ctx);
}

static void check_head_premises(bool print) {
    mgp_Ctx ctx;
    seed(&ctx);
    TbStore *s = &ctx.S;
    TbReadCut trial = {0};
    TbTerm prop = mgp_SYM_Prop_5, p = named(&ctx, P), db = TB_BVAR(0);
    TbTerm type = tb_mk2(s, mgp_TAG_Arr_2, prop, prop);
    TbTerm definition = prop_binder(&ctx, mgp_TAG_Lam_2, tb_mk2(s, mgp_TAG_Imp_2, db, db));
    accepted(&trial, mgp_act_checked_adm_def(&ctx, &trial, TB_INT(5), TB_INT(6),
        TB_INT(HEAD_FUNCTION), type, definition));
    TbTerm head = named(&ctx, HEAD_FUNCTION), applied = app(&ctx, head, p);
    TbTerm implication = tb_mk2(s, mgp_TAG_Imp_2, p, p);
    tb_map_put(&ctx.map_sel_known, TB_INT(AX_HEAD_CLOSED), applied);
    accepted(&trial, mgp_act_checked_adm_axiom(&ctx, &trial, TB_INT(6), TB_INT(7),
        TB_INT(AX_HEAD_CLOSED), applied));
    assert(mgp_fn_ask_whnf(&ctx, applied) == implication && ctx.strategy_answer.exposed);
    TbTerm warmed = ctx.strategy_answer.proof;
    assert(warmed);
    uint64_t hits = ctx.memo_ask_whnf.hits;

    TbTerm wrong = tb_mk2(s, mgp_TAG_ProofApp_2, known(&ctx, AX_HEAD_CLOSED), known(&ctx, HOLE));
    trial.retain_firing = true;
    assert(mgp_act_checked_adm_thm(&ctx, &trial, TB_INT(7), TB_INT(8),
        TB_INT(REFUSED_HEAD), p, wrong) == TB_ADMISSION_REFUSED);
    assert(!trial.committed && !trial.strategy_receipts && ctx.state_slot_0 == TB_INT(7));
    assert(ctx.memo_ask_whnf.hits > hits);
    tb_read_cut_free(&trial);

    TbTerm proof = tb_mk2(s, mgp_TAG_ProofApp_2, known(&ctx, AX_HEAD_CLOSED), known(&ctx, AXIOM));
    trial.retain_firing = true;
    assert(mgp_act_checked_adm_thm(&ctx, &trial, TB_INT(7), TB_INT(8),
        TB_INT(VIA_HEAD_CLOSED), p, proof) == TB_ADMISSION_ADMITTED);
    const TbStrategyStore *proofs = &ctx.strategy_proofs;
    TbTerm id = matching_strategy(proofs, trial.strategy_receipts, TB_STRATEGY_HEAD_REDUCTION, applied, implication);
    const TbStrategyNode *closed = tb_strategy_get(proofs, id);
    assert(closed && closed->args[2] == TB_NONE && closed->args[3] == warmed);
    if (print) {
        printf("\n (exposure %u (types) ", VIA_HEAD_CLOSED);
        print_proposition(s, applied);
        fputc(' ', stdout);
        print_proposition(s, implication);
        print_entry_version(&trial);
        print_entry_reads(s, trial.map_reads);
        print_moves(&ctx, closed->args[3]);
        fputc(')', stdout);
    }
    tb_read_cut_free(&trial);

    TbTerm universal = prop_binder(&ctx, mgp_TAG_All_2, app(&ctx, head, db));
    tb_map_put(&ctx.map_sel_known, TB_INT(AX_HEAD_OPEN), universal);
    accepted(&trial, mgp_act_checked_adm_axiom(&ctx, &trial, TB_INT(8), TB_INT(9),
        TB_INT(AX_HEAD_OPEN), universal));
    TbTerm local_identity = prop_binder(&ctx, mgp_TAG_Lam_2, db);
    TbTerm reducible_hypothesis = app(&ctx, local_identity, db);
    TbTerm inst = tb_mk2(s, mgp_TAG_TermApp_2, known(&ctx, AX_HEAD_OPEN), TB_BVAR(1));
    TbTerm use = tb_mk2(s, mgp_TAG_ProofApp_2, inst, tb_mk1(s, mgp_TAG_Hyp_1, db));
    TbTerm intro = tb_mk2(s, mgp_TAG_ProofLam_2, reducible_hypothesis, tb_mk_lam(s, use));
    TbTerm open_proof = prop_binder(&ctx, mgp_TAG_TermLam_2, intro);
    TbTerm claim = prop_binder(&ctx, mgp_TAG_All_2, tb_mk2(s, mgp_TAG_Imp_2, reducible_hypothesis, db));
    trial.retain_firing = true;
    assert(mgp_act_checked_adm_thm(&ctx, &trial, TB_INT(9), TB_INT(10),
        TB_INT(VIA_HEAD_OPEN), claim, open_proof) == TB_ADMISSION_ADMITTED);
    id = matching_strategy(proofs, trial.strategy_receipts, TB_STRATEGY_HEAD_REDUCTION, TB_NONE, TB_NONE);
    const TbStrategyNode *open = tb_strategy_get(proofs, id);
    assert(open && open->args[2] && open->args[3]);
    TbTerm variable = tb_kid(s, open->args[0], 1);
    assert(open->args[0] == app(&ctx, head, variable) && open->args[1] == tb_mk2(s, mgp_TAG_Imp_2, variable, variable));
    TbTerm stated = app(&ctx, local_identity, variable);
    TbTerm at = open->args[2];
    TbTerm hypothesis = scope_assumption(proofs, &at);
    assert(tb_kid(s, hypothesis, 3) == stated);
    TbTerm typed = scope_assumption(proofs, &at);
    assert(tb_context_inputs(s, tb_kid(s, typed, 2), 1, &variable) && tb_kid(s, typed, 3) == prop && !at);
    id = matching_strategy(proofs, trial.strategy_receipts, TB_STRATEGY_COMPARISON, stated, variable);
    const TbStrategyNode *eq = tb_strategy_get(proofs, id);
    assert(eq && eq->args[2] == open->args[2] && eq->args[3]);
    if (print) {
        printf("\n (exposure %u (types prop) ", VIA_HEAD_OPEN);
        print_proposition(s, tb_close1(s, variable, open->args[0]));
        fputc(' ', stdout);
        print_proposition(s, tb_close1(s, variable, open->args[1]));
        print_entry_version(&trial);
        print_entry_reads(s, trial.map_reads);
        print_moves(&ctx, open->args[3]);
        fputc(')', stdout);
        printf("\n (premise-conversion %u (types prop) ", VIA_HEAD_OPEN);
        print_proposition(s, tb_close1(s, variable, eq->args[0]));
        fputc(' ', stdout);
        print_proposition(s, tb_close1(s, variable, eq->args[1]));
        print_entry_version(&trial);
        print_entry_reads(s, trial.map_reads);
        print_moves(&ctx, eq->args[3]);
        fputc(')', stdout);
    }
    tb_read_cut_free(&trial);

    TbTerm redex = tb_map_get(&ctx.map_known_prop, TB_INT(THEOREM));
    assert(mgp_fn_compare(&ctx, redex, p) == mgp_SYM_yes_2);
    TbTerm relative = ctx.strategy_answer.proof;
    TbTerm use_known = tb_mk2(s, mgp_TAG_ProofApp_2, tb_mk1(s, mgp_TAG_Hyp_1, db), known(&ctx, THEOREM));
    TbTerm common = tb_mk2(s, mgp_TAG_ProofLam_2, implication, tb_mk_lam(s, use_known));
    TbTerm common_result = tb_mk2(s, mgp_TAG_Imp_2, implication, p);
    const TbTerm domains[] = {prop, type};
    TbTerm contexts[2];
    for (unsigned i = 0; i < 2; ++i) {
        TbTerm nested = tb_mk2(s, mgp_TAG_TermLam_2, domains[i], tb_mk_lam(s, common));
        TbTerm nested_claim = tb_mk2(s, mgp_TAG_All_2, domains[i], tb_mk_lam(s, common_result));
        uint64_t before = ctx.memo_compare.hits;
        trial.retain_firing = true;
        assert(mgp_act_checked_adm_thm(&ctx, &trial, TB_INT(10 + i), TB_INT(11 + i),
            TB_INT(VIA_SHARED_SCOPE_A + i), nested_claim, nested) == TB_ADMISSION_ADMITTED);
        id = matching_strategy(proofs, trial.strategy_receipts, TB_STRATEGY_COMPARISON, redex, p);
        const TbStrategyNode *captured = tb_strategy_get(proofs, id);
        assert(ctx.memo_compare.hits > before && captured && captured->args[3] == relative);
        contexts[i] = captured->args[2];
        bool contains_domain = false;
        for (TbTerm cursor = contexts[i]; cursor;)
            contains_domain |= tb_kid(s, scope_assumption(proofs, &cursor), 3) == domains[i];
        assert(contains_domain);
        tb_read_cut_free(&trial);
    }
    assert(contexts[0] != contexts[1]);
    mgp_free(&ctx);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--print-definition-reads")) {
        fputs("(paper-definition-reads", stdout);
        check_cached_reads(true);
        check_scoped_steps(true);
        check_head_premises(true);
        puts(")");
        return 0;
    }
    assert(argc == 1);
    mgp_Ctx ctx;
    TbReadCut receipt = {0};
    seed(&ctx);

    assert(mgp_act_checked_adm_thm(&ctx, &receipt, TB_INT(5), TB_INT(6),
        TB_INT(WRONG), named(&ctx, P), known(&ctx, HOLE)) == TB_ADMISSION_REFUSED);
    assert(!receipt.committed && ctx.state_slot_0 == TB_INT(5));
    assert(tb_map_get(&ctx.map_known_prop, TB_INT(WRONG)) == TB_NONE);
    tb_read_cut_free(&receipt);
    mgp_free(&ctx);

    seed(&ctx);
    ctx.S.work_limit = UINT64_MAX;
    TbTerm proof = combined(&ctx);
    TbAdmissionStatus result = mgp_act_checked_adm_thm(&ctx, &receipt, TB_INT(5), TB_INT(6),
        TB_INT(COMBINED), named(&ctx, P), proof);
    assert(cites(&receipt, "known-dep-ax") && cites(&receipt, "known-dep-hole"));
    accepted(&receipt, result);
    assert(ctx.state_slot_0 == TB_INT(6));
    assert(tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)) == named(&ctx, P));
    only_support(&ctx.rel_known_dep_ax, AXIOM);
    only_support(&ctx.rel_known_dep_hole, HOLE);
    uint64_t complete_cost = ctx.S.work_used;
    assert(complete_cost > 1);
    mgp_free(&ctx);

    seed(&ctx);
    ctx.S.work_limit = complete_cost;
    proof = combined(&ctx);
    receipt.retain_firing = true;
    result = mgp_act_checked_adm_thm(&ctx, &receipt, TB_INT(5), TB_INT(6),
        TB_INT(COMBINED), named(&ctx, P), proof);
    check_firing(&ctx, &receipt, proof);
    accepted(&receipt, result);
    assert(ctx.S.work_used == complete_cost);
    mgp_free(&ctx);

    seed(&ctx);
    ctx.S.work_limit = complete_cost - 1;
    proof = combined(&ctx);
    result = mgp_act_checked_adm_thm(&ctx, &receipt, TB_INT(5), TB_INT(6),
        TB_INT(COMBINED), named(&ctx, P), proof);
    assert(result == TB_ADMISSION_EXHAUSTED && receipt.nwrites > 0);
    assert(!receipt.committed && ctx.state_slot_0 == TB_INT(5));
    assert(tb_map_get(&ctx.map_known_prop, TB_INT(COMBINED)) == TB_NONE);
    assert(!tb_relmap_get(&ctx.rel_known_dep_ax, TB_INT(COMBINED)));
    assert(!tb_relmap_get(&ctx.rel_known_dep_hole, TB_INT(COMBINED)));
    tb_read_cut_free(&receipt);

    ctx.S.exhausted = false;
    ctx.S.work_limit = UINT64_MAX;
    accepted(&receipt, mgp_act_checked_adm_thm(&ctx, &receipt, TB_INT(5), TB_INT(6),
        TB_INT(COMBINED), named(&ctx, P), proof));
    only_support(&ctx.rel_known_dep_ax, AXIOM);
    only_support(&ctx.rel_known_dep_hole, HOLE);
    check_staged_support(&ctx);
    check_staged_map_read(&ctx);
    mgp_free(&ctx);
    check_cached_reads(false);
    check_scoped_steps(false);
    check_head_premises(false);
    check_deferred_publication();
    check_projection_budget();
    check_shared_read_lifetime();
    puts("(MegalodonPaperAdmission conversion support refusal late-exhaustion retry staged-spill projection memo-reads)");
    return 0;
}
