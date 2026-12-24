/* Display follows the edges of an already checked derivation. A visual
 * occurrence is a proof node together with its incoming spelling. The
 * same proof may be cited with different binder names at two sites.
 * No displayed text participates in the table key or in proof replay. */
#include "tcalc_term_memo.h"

typedef struct {
    tc_proof_view proof;
    TcSpelling incoming, context;
    TcDisplayBindings bindings;
    size_t goal, child, scope, read, member;
    TcTerm receive;
    bool started;
} DisplayCall;

typedef struct {
    TcTerms *terms;
    const TcJudgments *program;
    const TcDerivationScopes *scopes; /* of the derivation, NULL if all steps are cited as they stand */
} DisplaySyntax;

static TcTerm display_term(DisplaySyntax *view, tr_term term) {
    return tr_term_written(view->program->context, term);
}

/* A term of the step cited last, under the names of the step that cites it. */
static tr_term returned_term(DisplaySyntax *view, const DisplayCall *at, tr_term term) {
    TcNumberSet names = term ? tc_cited_names(view->scopes, at->proof.position - 1, at->child - 1) : 0;
    return names ? tc_term_placed(view->scopes->table, names, term) : term;
}

/* Display metadata follows the occurrence selected by the proof.
 * The same member value may occur at several positions in a spine. */
static TcSpelling displayed_member(DisplaySyntax *view, const tc_call_member_read *read,
                                    const TcDisplayBindings *locals, const tc_call_goal *g,
                                    TcSpelling layout) {
    TcTerms *terms = view->terms;
    bool each = g->kind == TC_CALL_EACH;
    tc_carrier_kind kind = each ? g->as.each.carrier.kind : g->as.member.carrier.kind;
    TcTerm pattern = display_term(view, each ? g->as.each.collection : g->as.member.collection);
    TcTerm collection = display_term(view, read->collection);
    TcSpelling names = tc_display_instance(terms, locals, pattern, layout, collection);
    if (kind == TC_CARRIER_SPINE) {
        for (uint32_t i = 0; names && i < read->position; ++i) names = tc_spell_child(terms, names, 2);
        return tc_spell_child(terms, names, 1);
    }
    if (kind == TC_CARRIER_SET) {
        /* The provider may have sorted the set and identified duplicates. */
        TcTerm value = display_term(view, read->member);
        for (uint32_t i = 1; i < tc_length(terms, collection); ++i)
            if (tc_item(terms, collection, i) == value) return tc_spell_child(terms, names, i);
    }
    return tc_spell_child(terms, names, read->position+1);
}

static void displayed_read(DisplaySyntax *view, TcDisplayBindings *locals, tr_term pattern, tr_occ id) {
    const JudgmentDisplay *display = view->program->display;
    if (!display || !display->reads) return;
    TcTerms *terms = view->terms;
    TcTerm atom = display_term(view, tc_memo_get(display->reads, id));
    if (!atom || !tc_has_binding(terms, atom)) return;
    size_t count;
    const TcTerm *atoms = tc_program_atoms(display->initial, &count);
    uint32_t copy = 0;
    if (id && id <= count && atoms[id-1] == atom)
        for (size_t i = (size_t)id; i < count; ++i) copy += atoms[i] == atom;
    TcSpelling names = tc_spell_get(terms, tc_program_spellings(display->initial), atom, copy,
                                    tc_spelling(terms, atom));
    TcTerm value;
    uint64_t remaining = UINT64_MAX;
    if (tc_normalize_presented(terms, atom, true, &view->program->value_laws, &value, &names, &remaining) ==
        TC_DECIDED_ADMITTED)
        tc_display_bind(terms, locals, display_term(view, pattern), value, names);
}

static bool same_fact(tc_assumption a, tc_assumption b) {
    return a.family == b.family && a.judgment == b.judgment && a.input == b.input && a.output == b.output;
}

/* The callee uses the canonical context. Locate each cited hypothesis
 * first among the declarations introduced at this port, then among
 * those inherited from the caller. A reset is already reflected in
 * the callee's context. */
static TcSpelling displayed_context(DisplaySyntax *view, const DisplayCall *caller,
                                     const tc_call_evidence *child, const tc_call_scope_use *use,
                                     const tc_call_goal *g, TcSpelling layout) {
    const tc_call_evidence *parent = caller->proof.node;
    bool each = g->kind == TC_CALL_EACH;
    const tc_scope *changes = each ? g->as.each.scope : g->as.call.scope;
    size_t count = each ? g->as.each.nscope : g->as.call.nscope;
    TcTerms *terms = view->terms;
    TcSpelling context = 0;
    for (size_t i = 0; i < child->ncontext; ++i) {
        tc_assumption fact = child->context[i];
        if (fact.family == JUDGMENT_BINDING) continue;
        fact.input = returned_term(view, caller, fact.input);
        fact.output = returned_term(view, caller, fact.output);
        TcSpelling labels = 0;
        size_t used = use ? use->ndecls : 0;
        bool found = false;
        for (size_t j = count; used && j; --j) {
            if (changes[j-1].kind != TC_SCOPE_WITH) continue;
            if (!same_fact(use->declarations[--used], fact)) continue;
            labels = tc_display_instance(terms, &caller->bindings, display_term(view, changes[j-1].with.output),
                tc_spell_get(terms, layout, (uint32_t)j-1, 0, 0), display_term(view, fact.output));
            found = true;
            break;
        }
        if (!found && caller->context)
            for (size_t j = 0; j < parent->ncontext; ++j)
                if (same_fact(parent->context[j], fact)) {
                    labels = tc_spell_get(terms, caller->context, (uint32_t)j+1, 0, 0);
                    break;
                }
        if (labels) context = tc_spell_cons(terms, context, (uint32_t)i+1, labels);
    }
    return context;
}

static TcSpelling displayed_computation(DisplaySyntax *view, const tc_call_evidence *node, TcSpelling input) {
    const TcJudgments *program = view->program;
    if (!program->display || tr_term_kind(program->context, node->produced) != TR_CODE) return 0;
    TcTerms *terms = view->terms;
    TcTerm claim = (TcTerm)tr_term_code(program->context, node->produced);
    TcSpelling call = tc_spell_get(terms, program->display->computations, claim, 0, 0);
    if (!call) return 0;
    TcSpelling value = tc_spelling_instance(terms, tc_spell_child(terms, call, 0),
        tc_spell_child(terms, input, 1), tc_spell_child(terms, call, 1));
    return tc_spell(terms, 0, NULL, 0, (TcSpelling[]){0,value}, 2);
}

/* Follow one stack of pending requests. Repeated citations may point
 * to a shared subproof. Its result can be reused at the same spelling. */
static TcSpelling display_return(DisplaySyntax *view, tc_proof_view proof, TcSpelling input) {
    const TcJudgments *js = view->program;
    TcTerms *terms = view->terms;
    TcTermMemo done = {0};
    size_t depth = 1, capacity = 8;
    DisplayCall *stack = tc_memory_zero(capacity, sizeof *stack);
    if (!stack) { terms->failed = true; return 0; }
    stack[0] = (DisplayCall){.proof = proof, .incoming = input};
    TcSpelling returned = 0;
    while (depth) {
        DisplayCall *at = &stack[depth-1];
        const tc_call_evidence *node = at->proof.node;
        const tc_call_rule *rule = !node->assumed && !node->produced && node->rule < js->nrules ?
                                   &js->rules[node->rule] : NULL;
        TcTerm value = display_term(view, node->output);
        uint64_t key = (uint64_t)at->proof.position << 32 | at->incoming;
        bool memo = !at->context && at->proof.position <= UINT32_MAX;
        TcSpelling known = memo ? tc_memo_get(&done, key) : 0;
        if (node->assumed) {
            returned = tc_spell_get(terms, at->context, (uint32_t)node->assumption, 0, 0);
        } else if (node->produced) {
            returned = displayed_computation(view, node, at->incoming);
        } else if (known || !rule || !value || !tc_has_binding(terms, value)) {
            returned = known ? known-1 : 0;
        } else {
            const JudgmentRuleInfo *info = &js->rule_info[node->rule];
            if (!at->started) {
                at->started = true;
                if (!tc_display_bindings(&at->bindings, rule->locals, node->first_name, node->nfresh)) {
                    terms->failed = true;
                    break;
                }
                tc_display_bind(terms, &at->bindings, display_term(view, rule->input),
                                display_term(view, node->input), at->incoming);
            }
            if (at->receive) {
                tc_proof_view child = tc_proof_child(at->proof, at->child - 1);
                tc_display_bind(terms, &at->bindings, at->receive,
                                display_term(view, returned_term(view, at, child.node->output)), returned);
                at->receive = 0;
            }
            while (at->goal < rule->ngoals) {
                size_t port = at->goal;
                const tc_call_goal *g = &rule->goals[port];
                bool each = g->kind == TC_CALL_EACH;
                TcSpelling collection = tc_spell_get(terms, info->collection_names, (uint32_t)port, 0, 0);
                if (!each) ++at->goal;
                if (g->kind == TC_CALL_READ && at->read < node->nreads) {
                    displayed_read(view, &at->bindings, g->as.read.pattern, node->reads[at->read++]);
                    continue;
                }
                if (g->kind == TC_CALL_READ_MEMBER && at->member < node->nmember_reads) {
                    const tc_call_member_read *read = &node->member_reads[at->member++];
                    TcSpelling names = displayed_member(view, read, &at->bindings, g, collection);
                    tc_display_bind(terms, &at->bindings, display_term(view, g->as.member.pattern),
                                    display_term(view, read->member), names);
                    continue;
                }
                if (!each && g->kind != TC_CALL_PREMISE) continue;
                const tc_call_scope_use *use = at->scope < node->nscope_uses &&
                    node->scope_uses[at->scope].parent == at->child ? &node->scope_uses[at->scope] : NULL;
                if (each) {
                    if (!use || !use->iteration.member || use->iteration.goal != port) { ++at->goal; continue; }
                    TcSpelling names = displayed_member(view, &use->iteration, &at->bindings, g, collection);
                    tc_display_local(&at->bindings, g->as.each.member, display_term(view, use->iteration.member), names);
                }
                if (use) ++at->scope;
                if (at->child >= node->nparents) break;
                tc_proof_view child = tc_proof_child(at->proof, at->child++);
                if (!child.node || child.node->judgment != (each ? g->as.each.judgment : g->as.call.judgment)) break;
                TcTerm output = display_term(view, returned_term(view, at, child.node->output));
                if (!output || !tc_has_binding(terms, output)) continue;
                at->receive = display_term(view, each ? g->as.each.output : g->as.call.output);
                if (!at->receive) continue;
                TcSpelling layout = tc_spell_get(terms, info->request_names, (uint32_t)port, 0, 0);
                TcTerm pattern = display_term(view, each ? g->as.each.input : g->as.call.input);
                TcSpelling names = tc_display_instance(terms, &at->bindings, pattern, layout,
                    display_term(view, returned_term(view, at, child.node->input)));
                TcSpelling context = displayed_context(view, at, child.node, use, g,
                    tc_spell_get(terms, info->scope_names, (uint32_t)port, 0, 0));
                DisplayCall *more = judgment_grow(stack, depth, &capacity, sizeof *stack);
                if (!more) { terms->failed = true; break; }
                stack = more;
                stack[depth] = (DisplayCall){.proof = child, .incoming = names, .context = context};
                break;
            }
            if (terms->failed) break;
            if (stack[depth-1].receive) { ++depth; continue; }
            returned = tc_display_instance(terms, &at->bindings, display_term(view, rule->output),
                                           info->result_names, value);
            if (memo) tc_memo_put(&done, key, returned+1);
        }
        free(stack[--depth].bindings.entry);
    }
    while (depth) free(stack[--depth].bindings.entry);
    free(stack);
    free(done.slots);
    return returned;
}

static TcSpelling judgment_result_names(TcTerms *terms, const TcJudgments *program, const TcDerivationScopes *scopes,
                                         tc_proof_view root, TcSpelling input) {
    if (!terms->spelling || !root.node || !root.node->output) return 0;
    return display_return(&(DisplaySyntax){terms, program, scopes}, root, input);
}

static TcSpelling judgment_answer_names(TcTerms *terms, const TcJudgments *program, const tc_call_report *report,
                                         const TcDerivationScopes *scopes, size_t i, TcSpelling input) {
    if (!report || i >= report->nanswers) return 0;
    size_t root = report->answers[i];
    if (!root || root > report->nevidence) return 0;
    return judgment_result_names(terms, program, scopes, (tc_proof_view){&report->evidence[root-1],root}, input);
}

static void judgment_print_value(TcTerms *terms, const TcJudgments *program, tr_term value,
                                 TcSpelling names, FILE *out) {
    TcTerm actual = names ? tr_value_written(program->context, value) : 0;
    if (actual) tc_print_spelling(terms, actual, names, out);
    else judgment_print_term(out, program->context, value);
}
