#include "mg_reference_conversion.h"

#include <string.h>

typedef struct {
    size_t visit;
    bool right;
    CettaRankedConversionStepV1 instruction;
} Task;

typedef struct {
    const MgReferenceConversion *source;
    const tr_ctx *ctx;
    Task *pending;
    size_t length, capacity;
    MgReceivePositioned receive;
    void *receiver;
    MgStatus status;
} Projection;

static bool pay(Projection *p) {
    if (mg_budget_charge(p->source->budget, 1)) return true;
    p->status = p->source->budget->stop;
    return false;
}

static bool push(Projection *p, Task task) {
    if (p->length == p->capacity) {
        if (p->capacity > SIZE_MAX / 2 / sizeof *p->pending) {
            p->status = MG_NOMEM;
            return false;
        }
        size_t capacity = p->capacity ? 2 * p->capacity : 16;
        Task *pending = mg_sys_realloc(p->pending, capacity * sizeof *pending);
        if (!pending) {
            p->status = MG_NOMEM;
            return false;
        }
        p->pending = pending;
        p->capacity = capacity;
    }
    p->pending[p->length++] = task;
    return true;
}

static bool emit(Projection *p, CettaRankedConversionStepV1 instruction) {
    if (!pay(p)) return false;
    if (p->receive(p->receiver, instruction)) return true;
    p->status = MG_REFUSED;
    return false;
}

static const tc_call_evidence *at(const Projection *p, size_t id) {
    const tc_call_report *report = p->source->report;
    return report->evidence && id && id <= report->nevidence ? &report->evidence[id - 1] : NULL;
}

static const tc_call_evidence *parent(const Projection *p, size_t id, size_t port) {
    const tc_call_evidence *call = at(p, id);
    if (!call || port >= call->nparents || call->parents[port] >= id) return NULL;
    return at(p, call->parents[port]);
}

static bool schedule_parent(Projection *p, size_t id, size_t port, bool right) {
    const tc_call_evidence *call = at(p, id);
    return parent(p, id, port) && push(p, (Task){.visit = call->parents[port], .right = right});
}

static const char *label(const Projection *p, const tc_call_evidence *call) {
    const tc_call_report *report = p->source->report;
    if (!call || call->assumed || call->rule >= report->nrules || !report->rules ||
        report->rules[call->rule].origin != p->source->layout) return NULL;
    return p->source->layout->rule_label(call->rule);
}

static bool named(const Projection *p, const tc_call_evidence *call, const char *name) {
    const char *found = label(p, call);
    return found && !strcmp(found, name);
}

static bool tagged(const Projection *p, tr_term term, const char *head, uint32_t arity) {
    return term && tr_term_kind(p->ctx, term) == TR_APP &&
           tr_term_arity(p->ctx, term) == arity &&
           !strcmp(tr_symbol_name(p->ctx, tr_term_symbol(p->ctx, term)), head);
}

static tr_term field(const Projection *p, tr_term term, uint32_t slot) {
    return term && tr_term_kind(p->ctx, term) == TR_APP && slot < tr_term_arity(p->ctx, term) ?
        tr_term_arg(p->ctx, term, slot) : TR_NONE;
}

static bool is(const Projection *p, tr_term term, const char *symbol) {
    return tagged(p, term, symbol, 0);
}

static const char *token(const Projection *p, tr_term term) {
    return term && tr_term_kind(p->ctx, term) == TR_APP && !tr_term_arity(p->ctx, term) ?
        tr_symbol_name(p->ctx, tr_term_symbol(p->ctx, term)) : NULL;
}

static const char *sort_name(const Projection *p, tr_term term) {
    static const char prefix[] = "PcSort";
    const char *code = token(p, term);
    if (!code) return NULL;
    const CettaGsltReferenceLayout *layout = p->source->layout;
    size_t length = strlen(code), start = sizeof prefix - 1, ordinal;
    if (length <= start || memcmp(code, prefix, start) ||
        !cetta_gslt_ordinal(code + start, length - start, &ordinal) || ordinal >= layout->sort_count ||
        strcmp(code, layout->sorts[ordinal].code)) return NULL;
    return layout->sorts[ordinal].name;
}

static CettaRankedBinderV1 binder_name(const char *sort) {
    if (sort && !strcmp(sort, "Tm")) return CETTA_RANKED_TERM_BINDER_V1;
    if (sort && !strcmp(sort, "Tp")) return CETTA_RANKED_TYPE_BINDER_V1;
    return CETTA_RANKED_NO_BINDER_V1;
}

static bool function_frame(Projection *p, tr_term frame) {
    const CettaGsltReferenceLayout *layout = p->source->layout;
    if (!tagged(p, frame, "PcCallFrame", 2)) return false;
    const char *stage = token(p, field(p, frame, 0));
    if (!stage) return false;
    for (size_t i = 0; i < layout->visit_count; ++i) {
        if (!pay(p)) return false;
        const CettaGsltReferenceVisit *visit = &layout->visits[i];
        if (strcmp(stage, visit->stage)) continue;
        if (visit->constructor >= layout->constructor_count) return false;
        const CettaGsltReferenceConstructor *ctor = &layout->constructors[visit->constructor];
        return visit->port < ctor->arity &&
               (!strcmp(ctor->name, "App") || !strcmp(ctor->name, "TypeApp")) &&
               !strcmp(ctor->ports[visit->port].name, "function") &&
               tagged(p, field(p, frame, 1), ctor->code, (uint32_t)ctor->arity);
    }
    return false;
}

/* Head continuations of the Megalodon strategy visit the function of
 * a term or type application. Their order is inner to outer. */
static bool spine_depth(Projection *p, tr_term frames, size_t *depth) {
    *depth = 0;
    while (!is(p, frames, "PcHeadHalt")) {
        if (!pay(p) || !tagged(p, frames, "PcHeadFrame", 2)) return false;
        if (!function_frame(p, field(p, frames, 0))) return false;
        ++*depth;
        frames = field(p, frames, 1);
    }
    return true;
}

static CettaRankedConversionStepV1 leave(size_t count) {
    return (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_RETURN_V1,
                                        .action.return_count = count};
}

static bool enter(Projection *p, size_t id, size_t port, CettaRankedConversionStepV1 instruction) {
    return push(p, (Task){.instruction = leave(1)}) && schedule_parent(p, id, port, false) &&
           emit(p, instruction);
}

static bool read_definition(Projection *p, const tc_call_evidence *lookup, tr_term sort, tr_term head,
                            tr_term rank, tr_term body) {
    const char *rule = label(p, lookup);
    if (!rule || lookup->ncomputations != 1 || !lookup->computations ||
        !lookup->computation_uses || lookup->computation_uses[0].goal)
        return false;
    const CettaGsltReferenceLayout *layout = p->source->layout;
    bool origin = false;
    for (size_t i = 0; i < layout->waiting_count; ++i) {
        if (!pay(p)) return false;
        const CettaGsltReferenceWaiting *waiting = &layout->waiting[i];
        if (strcmp(rule, waiting->rule)) continue;
        if (waiting->constructor >= layout->constructor_count) return false;
        const CettaGsltReferenceConstructor *ctor = &layout->constructors[waiting->constructor];
        origin = is(p, sort, waiting->sort) && tagged(p, head, ctor->code, (uint32_t)ctor->arity);
        break;
    }
    if (!origin) return false;
    tr_term key = field(p, lookup->input, 0), value = field(p, lookup->output, 0);
    tr_term receipt = lookup->computations[0];
    return tagged(p, key, "PcWaiting", 2) && field(p, key, 0) == sort && field(p, key, 1) == head &&
           tagged(p, value, "PcFound", 2) && field(p, value, 0) == rank && field(p, value, 1) == body &&
           tagged(p, receipt, "waiting-entries", 2) && field(p, receipt, 0) == key && field(p, receipt, 1) == value &&
           lookup->computation_uses[0].input == lookup->input && lookup->computation_uses[0].output == lookup->output;
}

static bool unfold(Projection *p, tr_term head, tr_term frames, tr_term rank, tr_term body,
                   bool right, CettaRankedConversionStepV1 *out) {
    uint32_t names;
    if (!tr_term_closed_scope(p->ctx, body, &names) || names) return false;
    *out = (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_HEAD_V1,
        .action.head = {.step.rule = CETTA_RANKED_HEAD_UNFOLD_V1, .right = right}};
    CettaRankedHeadStepV1 *step = &out->action.head.step;
    if (!spine_depth(p, frames, &step->spine_depth)) return false;
    if (!p->source->definition) {
        p->status = MG_UNFINISHED;
        return false;
    }
    p->status = p->source->definition(p->source->definition_context, head, body, rank, &step->name, &step->rank);
    return p->status == MG_OK;
}

static bool canonical_rank(Projection *p, tr_term rank, const char **digits, size_t *length) {
    if (!rank || tr_term_kind(p->ctx, rank) != TR_STRING) return false;
    *digits = tr_term_string(p->ctx, rank, length);
    if (!*length || (*length > 1 && (*digits)[0] == '0')) return false;
    for (size_t i = 0; i < *length; ++i)
        if (!pay(p) || (*digits)[i] < '0' || (*digits)[i] > '9') return false;
    return true;
}

/* A ranked choice has two lookup premises. The strict comparison uses the
 * two captured ranks in its written order. A tie selects the left head. */
static bool ranked_choice(Projection *p, size_t id, bool right) {
    const tc_call_evidence *select = at(p, id);
    if (named(p, select, right ? "lazy-only-right" : "lazy-only-left") ||
        named(p, select, right ? "lazy-plain-left" : "lazy-plain-right")) return true;
    bool tie = named(p, select, "lazy-tie");
    if ((tie && right) || (!tie && !named(p, select, right ? "lazy-right" : "lazy-left"))) return false;
    tr_term ranks[2];
    for (size_t side = 0; side < 2; ++side) {
        const tc_call_evidence *lookup = parent(p, id, side);
        if (!lookup) return false;
        tr_term entry = field(p, lookup->output, 0), stopped = field(p, select->input, (uint32_t)side);
        ranks[side] = field(p, entry, 0);
        if (!read_definition(p, lookup, field(p, stopped, 0), field(p, stopped, 1),
                             ranks[side], field(p, entry, 1))) return false;
    }
    if (tie) {
        const char *digits;
        size_t length;
        return ranks[0] == ranks[1] && canonical_rank(p, ranks[0], &digits, &length);
    }
    if (select->ncomputations != 1 || !select->computation_uses || !select->computations ||
        !is(p, select->computations[0], "natural-before")) return false;
    const tc_call_computation *order = &select->computation_uses[0];
    tr_term lo = field(p, order->input, 0), hi = field(p, order->input, 1);
    CettaGsltUnfoldOrder priority = p->source->layout->unfold_order;
    if (priority == CETTA_GSLT_UNFOLD_ORDER_UNKNOWN) return false;
    bool lower = priority == CETTA_GSLT_UNFOLD_LATER_FIRST ? !right : right;
    if (!tagged(p, order->input, "arguments", 2) || !is(p, order->output, "arguments") ||
        lo != ranks[lower] || hi != ranks[!lower]) return false;
    const char *earlier, *later;
    size_t before, after;
    return canonical_rank(p, lo, &earlier, &before) && canonical_rank(p, hi, &later, &after) &&
           (before < after || (before == after && memcmp(earlier, later, before) < 0));
}

/* The continuation receives the definition selected on its sibling edge.
 * Its own one premise runs the selected body under the saved frames. */
static bool schedule_choice(Projection *p, size_t id, size_t port) {
    const tc_call_evidence *select = parent(p, id, port);
    const tc_call_evidence *run = parent(p, id, port + 1);
    if (!select || !run) return false;
    tr_term choice = field(p, run->input, 2);
    if (field(p, select->output, 0) != choice) return false;
    if (named(p, run, "lazy-structural")) return is(p, choice, "PcLazyStructural");
    bool right = named(p, run, "lazy-resume-right");
    if (!right && !named(p, run, "lazy-resume-left")) return false;
    tr_term stopped = field(p, run->input, right);
    if (!tagged(p, choice, right ? "PcDefineRight" : "PcDefineLeft", 2) ||
        !tagged(p, stopped, "PcHeadStopped", 3)) return false;
    tr_term head = field(p, stopped, 1), rank = field(p, choice, 0), body = field(p, choice, 1);
    size_t select_id = at(p, id)->parents[port];
    if (!ranked_choice(p, select_id, right)) return false;
    bool licensed = false;
    for (size_t i = 0; !licensed && i < select->nparents; ++i) {
        if (!pay(p)) return false;
        licensed = read_definition(p, parent(p, select_id, i), field(p, stopped, 0), head, rank, body);
    }
    CettaRankedConversionStepV1 step;
    return licensed && unfold(p, head, field(p, stopped, 2), rank, body, right, &step) &&
           schedule_parent(p, at(p, id)->parents[port + 1], 0, right) && push(p, (Task){.instruction = step});
}

static bool schedule_retry(Projection *p, size_t id) {
    const tc_call_evidence *call = at(p, id), *lookup = parent(p, id, 0);
    if (!lookup) return false;
    tr_term entry = field(p, lookup->output, 0), head = field(p, call->input, 2);
    tr_term rank = field(p, entry, 0), body = field(p, entry, 1);
    if (!read_definition(p, lookup, field(p, call->input, 1), head, rank, body) ||
        !schedule_parent(p, id, 3, false)) return false;
    /* Put the right retry first on the stack, so it follows the left one. */
    for (size_t side = 2; side-- > 0;) {
        CettaRankedConversionStepV1 step;
        if (!unfold(p, head, field(p, call->input, (uint32_t)(3 + side)), rank, body, side != 0, &step) ||
            !schedule_parent(p, id, 1 + side, side != 0) || !push(p, (Task){.instruction = step})) return false;
    }
    return true;
}

static bool schedule_spine(Projection *p, size_t id) {
    const size_t base = p->length;
    size_t frames = 0;
    if (!push(p, (Task){.instruction = leave(0)})) return false;
    while (named(p, at(p, id), "cmp-frame-next")) {
        if (!pay(p) || !parent(p, id, 3) || !schedule_parent(p, id, 2, false) ||
            !push(p, (Task){.instruction.op = CETTA_RANKED_CONVERSION_FUNCTION_V1})) return false;
        id = at(p, id)->parents[3];
        ++frames;
    }
    if (!frames || !named(p, at(p, id), "cmp-frame-done")) return false;
    --p->length; /* The outermost arguments are already at the current focus. */
    p->pending[base].instruction = leave(frames - 1);
    return true;
}

static bool head(Projection *p, size_t id, bool right) {
    const tc_call_evidence *call = at(p, id), *offer = parent(p, id, 0);
    if (!offer) return false;
    size_t offer_id = call->parents[0];
    const CettaGsltReferenceLayout *layout = p->source->layout;
    const CettaGsltReferenceRewrite *origin = NULL;
    while (pay(p)) {
        const tc_call_evidence *producer = parent(p, offer_id, 0);
        const char *rule = label(p, producer);
        if (!rule) return false;
        for (size_t i = 0; i < layout->rewrite_count; ++i) {
            if (!pay(p)) return false;
            if (!strcmp(rule, layout->rewrites[i].rule)) { origin = &layout->rewrites[i]; break; }
        }
        if (origin) break;
        const char *offer_rule = label(p, offer);
        const char *ending = offer_rule ? strrchr(offer_rule, '-') : NULL;
        if (!ending || strcmp(ending, "-miss") || offer->ncomputations != 1 ||
            !is(p, offer->computations[0], "closed-miss")) return false;
        offer_id = offer->parents[0];
        offer = producer;
    }
    if (!origin) return false;
    CettaRankedConversionStepV1 step = {.op = CETTA_RANKED_CONVERSION_HEAD_V1, .action.head.right = right};
    if (!strcmp(origin->name, "Beta")) step.action.head.step.rule = CETTA_RANKED_HEAD_BETA_V1;
    else if (!strcmp(origin->name, "TypeBeta")) step.action.head.step.rule = CETTA_RANKED_HEAD_TYPE_BETA_V1;
    else return false;
    return spine_depth(p, field(p, call->input, 1), &step.action.head.step.spine_depth) &&
           schedule_parent(p, id, 1, right) && emit(p, step);
}

static bool head_tail(Projection *p, size_t id, bool folded) {
    const tc_call_evidence *call = at(p, id), *lookup = parent(p, id, 0);
    if (!lookup) return false;
    tr_term stopped = field(p, call->input, 0), key = field(p, lookup->input, 0);
    tr_term sort = field(p, stopped, 0), head = field(p, stopped, 1), entry = field(p, lookup->output, 0);
    if (!tagged(p, stopped, "PcHeadStopped", 3) || !tagged(p, key, "PcWaiting", 2) ||
        field(p, key, 0) != sort || field(p, key, 1) != head) return false;
    if (folded) return is(p, entry, "PcFolded");
    tr_term rank = field(p, entry, 0), body = field(p, entry, 1);
    CettaRankedConversionStepV1 step;
    return read_definition(p, lookup, sort, head, rank, body) &&
           unfold(p, head, field(p, stopped, 2), rank, body, false, &step) &&
           schedule_parent(p, id, 2, false) && schedule_parent(p, id, 1, false) && emit(p, step);
}

static bool reference_slot(const Projection *p, tr_term term, size_t *slot) {
    const char *code = token(p, term);
    size_t constructor, port;
    const CettaGsltReferenceLayout *layout = p->source->layout;
    if (!code || !cetta_gslt_port_ordinal(code, strlen(code), &constructor, &port) ||
        constructor >= layout->constructor_count) return false;
    const CettaGsltReferenceConstructor *ctor = &layout->constructors[constructor];
    return port < ctor->arity && !strcmp(code, ctor->ports[port].code) &&
        mg_comparison_slot(ctor->name, ctor->ports[port].name, slot);
}

static bool compare_field(Projection *p, size_t id, bool under) {
    const tc_call_evidence *call = at(p, id);
    tr_term part = field(p, call->input, 1), slot = field(p, part, 0);
    CettaRankedConversionStepV1 step = {.op = CETTA_RANKED_CONVERSION_FIELD_V1};
    if (!reference_slot(p, slot, &step.action.field.slot)) return false;
    if (under) {
        tr_term domain = field(p, part, 1);
        if (call->nfresh != 1 || !tagged(p, part, "PcCmpBody", 4)) return false;
        step.action.field.binder = binder_name(sort_name(p, domain));
        if (!step.action.field.binder) return false;
    } else if (!tagged(p, part, "PcCmpPart", 3)) return false;
    return enter(p, id, 0, step);
}

static bool equation_view(Projection *p, size_t id, const char *rule) {
    if (at(p, id)->nfresh != 1) return false;
    const CettaGsltReferenceLayout *layout = p->source->layout;
    for (size_t i = 0; i < layout->view_count; ++i) {
        if (!pay(p)) return false;
        const CettaGsltReferenceView *view = &layout->views[i];
        if (strcmp(view->rule, rule)) continue;
        if (view->constructor >= layout->constructor_count || view->application >= layout->constructor_count)
            return false;
        const char *binder_constructor = layout->constructors[view->constructor].name;
        const char *application = layout->constructors[view->application].name;
        for (size_t j = 0; j < layout->sort_count; ++j) {
            if (!pay(p)) return false;
            if (strcmp(view->domain, layout->sorts[j].code)) continue;
            CettaRankedBinderV1 binder = binder_name(layout->sorts[j].name);
            if ((binder == CETTA_RANKED_TERM_BINDER_V1 && !strcmp(binder_constructor, "Lam") &&
                 !strcmp(application, "App")) || (binder == CETTA_RANKED_TYPE_BINDER_V1 &&
                 !strcmp(binder_constructor, "TypeLam") && !strcmp(application, "TypeApp")))
                return enter(p, id, 1, (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_ETA_V1,
                                                                    .action.eta = {binder, view->right}});
            return false;
        }
        return false;
    }
    return false;
}

static bool visit(Projection *p, size_t id, bool right) {
    const tc_call_evidence *call = at(p, id);
    const char *rule = label(p, call);
    if (!rule) return false;
    if (!strcmp(rule, "head-contract")) return head(p, id, right);
    if (!strcmp(rule, "head-start")) return schedule_parent(p, id, 0, right);
    if (!strcmp(rule, "head-evidence-start"))
        return schedule_parent(p, id, 1, false) && schedule_parent(p, id, 0, false);
    if (!strcmp(rule, "head-evidence-value")) return tagged(p, field(p, call->input, 0), "PcHeadValue", 2);
    if (!strcmp(rule, "head-evidence-folded") || !strcmp(rule, "head-evidence-unfold"))
        return head_tail(p, id, !strcmp(rule, "head-evidence-folded"));
    if (!strcmp(rule, "head-return") || !strcmp(rule, "head-resume") || !strcmp(rule, "head-descend"))
        return schedule_parent(p, id, 1, right);
    if (!strcmp(rule, "head-blocked") || !strncmp(rule, "head-back-", 10)) return true;
    if (!strcmp(rule, "cmp-start") || !strcmp(rule, "cmp-after-unfold") ||
        !strcmp(rule, "cmp-meet") || !strcmp(rule, "cmp-shared")) return schedule_parent(p, id, 0, false);
    if (!strcmp(rule, "cmp-terms") || !strcmp(rule, "cmp-parts-next"))
        return schedule_parent(p, id, 1, false) && schedule_parent(p, id, 0, false);
    if (!strcmp(rule, "lazy-start"))
        return schedule_choice(p, id, 2) && schedule_parent(p, id, 1, true) && schedule_parent(p, id, 0, false);
    if (!strcmp(rule, "cmp-ends")) return schedule_parent(p, id, 2, false) && schedule_choice(p, id, 0);
    if (!strcmp(rule, "cmp-values")) return schedule_parent(p, id, 2, false);
    if (!strcmp(rule, "cmp-retry")) {
        const tc_call_evidence *failed = parent(p, id, 0);
        const char *failed_rule = label(p, failed);
        return failed_rule && !strncmp(failed_rule, "cmp-frame-", 10) &&
               is(p, field(p, failed->output, 0), "No") && schedule_parent(p, id, 1, false);
    }
    if (!strcmp(rule, "cmp-again")) return schedule_retry(p, id);
    if (!strcmp(rule, "cmp-part") || !strcmp(rule, "cmp-body")) return compare_field(p, id, !strcmp(rule, "cmp-body"));
    if (!strcmp(rule, "cmp-frame-next")) return schedule_spine(p, id);
    if (!strncmp(rule, "cmp-view-", 9)) return equation_view(p, id, rule);
    return !strcmp(rule, "lazy-equal") || !strcmp(rule, "cmp-identical") ||
           !strcmp(rule, "cmp-parts-done") || !strcmp(rule, "cmp-frame-done");
}

static MgStatus check_cut(const MgReferenceConversion *source) {
    tr_state_cut now = tr_state_capture(source->snapshot), old = source->cut;
    if (!old.lifetime || now.lifetime != old.lifetime || now.revision != old.revision || now.settings != old.settings)
        return MG_CONFLICT;
    uint64_t version;
    if (source->version && (!source->version(source->version_context, &version) || version == UINT64_MAX))
        return MG_UNFINISHED;
    if (source->version && version != source->source_version) return MG_CONFLICT;
    return MG_OK;
}

MgStatus mg_project_reference_conversion(void *raw, MgReceivePositioned receive, void *receiver) {
    const MgReferenceConversion *source = raw;
    if (!source || !source->report || !source->layout || !source->layout->rule_label || !source->snapshot || !receive)
        return MG_MALFORMED;
    MgStatus current = check_cut(source);
    if (current != MG_OK) return current;
    const tc_call_report *report = source->report;
    if (report->verdict == TR_BUDGET_EXHAUSTED) return MG_EXHAUSTED;
    if (report->verdict == TR_NO_VERDICT) return MG_UNFINISHED;
    if (report->verdict != TR_ADMITTED) return MG_REFUSED;
    Projection p = {.source = source, .ctx = tr_state_ctx(source->snapshot), .receive = receive, .receiver = receiver};
    const tc_call_evidence *root = at(&p, source->selected);
    if (!root || !report->answers || !source->request || root->input != source->request ||
        root->ncontext || report->nroot_scope) return MG_MALFORMED;
    bool offered = false;
    for (size_t i = 0; !offered && i < report->nanswers; ++i) {
        if (!pay(&p)) return p.status;
        offered = report->answers[i] == source->selected;
    }
    if (!offered) return MG_MALFORMED;
    bool comparison = named(&p, root, "cmp-start");
    const char *sort = sort_name(&p, field(&p, root->input, 0));
    if ((!comparison && !named(&p, root, "head-evidence-start")) ||
        !tagged(&p, root->input, "arguments", comparison ? 3 : 2) ||
        !sort || strcmp(sort, "Tm")) return MG_MALFORMED;
    if (comparison && !is(&p, field(&p, root->output, 0), "Yes")) return MG_REFUSED;
    (void)push(&p, (Task){.visit = source->selected});
    while (p.length && p.status == MG_OK) {
        Task task = p.pending[--p.length];
        if (!pay(&p)) break;
        if (task.visit) {
            if (!visit(&p, task.visit, task.right) && p.status == MG_OK) p.status = MG_MALFORMED;
        } else if (task.instruction.op != CETTA_RANKED_CONVERSION_RETURN_V1 || task.instruction.action.return_count) {
            (void)emit(&p, task.instruction);
        }
    }
    mg_sys_free(p.pending);
    return p.status == MG_OK ? check_cut(source) : p.status;
}
