static bool relay_contextual(const Atom *term, void *unused) {
    (void)unused;
    return term->kind == ATOM_EXPR && term->expr.len >= 2 && tm_named(term->expr.elems[0], "ctx");
}

/* A contextual application stands for other terms: only the ordinary
 * solver can match a value that holds one. */
static bool relay_plain(TmMachine *m, const Atom *term) {
    if (!atom_may_be_contextual(term)) return true;
    TmSyntaxFacts *facts = syntax_facts(m, term);
    if (facts && facts->plain) return true;
    bool complete = false;
    if (atom_graph_any_checked(term, relay_contextual, NULL, NULL, SIZE_MAX, &complete) || !complete)
        return false;
    if (facts) facts->plain = true;
    return true;
}

/* Match a pattern against a value and write each of its names into its slot.
 * Nothing is bound: a variable of the value stays open in what a name
 * receives, and the solver takes over (2) where the match depends on what
 * such a variable stands for. Terms that clash (0) clash for any values.
 * The value is well scoped, so only a part of it under one of its binders
 * can hold an outer index. */
static int relay_match_slots(TmMachine *m, TmScope *scope, Atom *pattern, Atom *datum) {
    TmPairs pairs = {0};
    bool open = false;
    int result = push_pair(&pairs, (TmPair){.left = pattern, .right = datum}) ? 1 : -1;
    while (result == 1 && pairs.len) {
        TmPair pair = pairs.items[--pairs.len];
        Atom *left = pair.left, *right = pair.right;
        if (!pair.opened && left->kind == ATOM_VAR) {
            Atom **slot = scope_slot(scope, left->var_id);
            if (slot && !*slot) {
                *slot = right;
                if (pair.depth && !match_closed(m, right)) result = tm_capacity_failed() ? -1 : 0;
                continue;
            }
            if (slot) left = *slot;
            pair.opened = true;
        }
        bool closed = !atom_has_vars(left);
        if ((pair.opened || closed) && atom_eq(left, right)) continue;
        if (closed && !atom_has_vars(right)) {
            result = 0;
            break;
        }
        if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
            open = true;
            continue;
        }
        if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR || left->expr.len != right->expr.len) {
            result = 0;
            break;
        }
        const AbtSignatureEntry *entry = atom_may_mention_binder(right) && right->expr.len &&
            right->expr.elems[0]->kind == ATOM_SYMBOL ?
            abt_signature_lookup(&m->program->binders, atom_symbol_current_id(right->expr.elems[0]),
                                 (uint32_t)(right->expr.len - 1)) : NULL;
        for (CettaExprIndex i = 0; result == 1 && i < left->expr.len; ++i)
            if (!push_pair(&pairs, (TmPair){.left = left->expr.elems[i], .right = right->expr.elems[i],
                    .depth = pair.depth + (entry && i ? entry->depths[i - 1] : 0),
                    .opened = pair.opened})) result = -1;
    }
    if (pairs.items != pairs.local) free(pairs.items);
    return result == 1 && open ? 2 : result;
}

/* A lexical match needs no more than a local substitution, unless it has to
 * decide a variable of the value. Do not copy the growing caller environment
 * into the next branch, or expose local bindings as pending logical
 * constraints. A contextual, unresolved or shared pattern stays with the
 * ordinary solver.
 *
 * The value is read once, however many patterns it is matched with. Return 1
 * with its current form in *DATUM, 2 where only the ordinary solver applies,
 * 0 where it has no reading and -1 for a resource failure. */
static int relay_local_value(TmMachine *m, TmBranch *b, Atom **datum) {
    if (!m->query.relay || m->answer_use == TM_WITH_BINDINGS || m->exports || m->transaction ||
        b->retry_constraints || b->bindings.prime_ext ||
        b->bindings.eq_len || m->program->mixed.in_term_binders || !*datum) return 2;
    /* A collector publishes substitutions visible to its caller. A
     * lexical pattern against a closed exact value can assign only its
     * own slots, so there is no such substitution. Keep every other
     * kind of nested match with the solver, including syntax awaiting
     * binder resolution and handles whose printed id is an integer. */
    if (b->collector != &m->root) {
        uint32_t facts = (*datum)->structural_facts;
        if (!(facts & ATOM_STRUCTURAL_FACTS_VALID) || !(facts & ATOM_STRUCTURAL_EXACT) ||
            (facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID | ATOM_STRUCTURAL_HAS_RATIONAL)) ||
            atom_may_mention_binder(*datum) || atom_may_be_contextual(*datum)) return 2;
    }
    Atom *read = match_syntax(m, *datum);
    if (!read) return tm_capacity_failed() ? -1 : 0;
    int status = 1;
    read = contextual_normalize(m, &b->bindings, read, &status);
    if (!read) return status;
    if (!relay_plain(m, read)) return 2;
    *datum = read;
    return 1;
}

/* The pattern of a let or a case arm, or NULL where the solver must read it.
 * An equation's pattern was read when its program was compiled. */
static Atom *relay_local_pattern(TmMachine *m, const TmCode *binder) {
    return binder->local ? match_syntax(m, binder->pattern) : NULL;
}

/* Match PATTERN with a value that relay_local_value has read with result
 * VALUE. Return 2 for the general route, 1 for a projected scope, 0 for a
 * definite mismatch and -1 for a resource failure. */
static int relay_local_scope(TmMachine *m, int value, TmScope *parent,
        BindingsFrameSchema *schema, const VarId *keys, Atom *pattern, Atom *datum,
        TmScope **out) {
    if (value < 0) return value;
    if (!pattern || value == 2) return 2;
    if (!value) return 0;
    uint32_t count = bindings_frame_schema_len(schema);
    TmScope *scope = parent ? parent : &m->empty_scope;
    if (!count) {
        int result = relay_match_slots(m, scope, pattern, datum);
        if (result == 1) *out = scope;
        return result;
    }

    /* A failed candidate owns no lexical scope. In particular a tuple
     * used as a call can meet many equations before one matches. Retain
     * the schema and slots only for the branch that will read them. */
    Atom *local[16] = {0};
    Atom **slots = count <= sizeof local / sizeof *local ? local : calloc(count, sizeof *slots);
    if (!slots) return -1;
    TmScope trial = {.schema = schema, .parent = parent, .keys = keys, .slots = slots};
    int result = relay_match_slots(m, &trial, pattern, datum);
    for (uint32_t i = 0; result == 1 && i < count; ++i)
        if (!slots[i] || registry_lookup_ref(m->registry, slots[i]) || tm_named(slots[i], "&self"))
            result = 2;
    if (result == 1) {
        Atom **kept = work(m, (size_t)count * sizeof *kept);
        if (kept) memcpy(kept, slots, (size_t)count * sizeof *kept);
        scope = kept ? scope_view(m, parent, schema, keys, kept) : NULL;
        if (scope) *out = scope;
        else result = -1;
    }
    if (slots != local) free(slots);
    return result;
}

/* Read matching occurrences in declaration order. The program and
 * its compiled equations stay pinned for the lifetime of the owner.
 * The ordinary lexical matcher never executes a body. */
static CettaNikOutcomeV1 open_posting(TmContractView *view, const TmProgram *program,
                                      Atom *term, SpaceRulePosting *posting) {
    TmMachine *m = view->machine;
    SymbolId head = tm_equation_head(term);
    if (cetta_relay_word_has_meaning(&program->binders, head))
        return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    if (view->reads) space_theory_reads_note(view->reads, head);
    tm_equation_range(program, SYMBOL_ID_NONE, &posting->i, &posting->end);
    if (posting->i != posting->end) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    Atom *read = term;
    int status = relay_local_value(m, view->branch, &read);
    if (status < 0) return CETTA_NIK_OUTCOME_INCOMPLETE;
    if (status != 1 || read != term) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    posting->table = program;
    posting->input = term;
    tm_equation_range(program, head, &posting->i, &posting->end);
    return CETTA_NIK_OUTCOME_ESTABLISHED;
}

static CettaNikOutcomeV1 posting_next(TmMachine *m, SpaceRulePosting *posting, const void **row) {
    const TmProgram *program = posting->table;
    while (posting->i < posting->end) {
        if (!cetta_eval_episode_step(&m->episode, 1)) return CETTA_NIK_OUTCOME_INCOMPLETE;
        const TmEquation *rule = program->equations[program->by_head[posting->i].ordinal];
        TmScope *slots = NULL;
        int match = relay_local_scope(m, 1, NULL, rule->schema, NULL,
                                      rule->local ? rule->left : NULL, posting->input, &slots);
        if (match < 0) return CETTA_NIK_OUTCOME_INCOMPLETE;
        if (match == 2) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
        ++posting->i;
        if (match == 1) {
            *row = rule;
            return CETTA_NIK_OUTCOME_ESTABLISHED;
        }
    }
    *row = NULL;
    return CETTA_NIK_OUTCOME_ESTABLISHED;
}

/* The surrounding check can ask for both spellings of a neutral call.
 * Retain a stopped miss only for the current instruction and program.
 * Reopening the call still checks its scope and records the dependency. */
typedef struct TmMissScan {
    SpaceRulePosting posting;
    struct TmMissScan *next;
} TmMissScan;

static CettaNikOutcomeV1 unmatched_application(void *context, Atom *term) {
    TmContractView *view = context;
    TmMachine *m = view->machine;
    SpaceRulePosting posting;
    const void *row;
    CettaNikOutcomeV1 status = open_posting(view, m->program, term, &posting);
    if (status != CETTA_NIK_OUTCOME_ESTABLISHED) return status;
    TmMissScan **slot = m->live && !atom_has_vars(term) ? &view->branch->seen->misses : NULL;
    if (slot) {
        while (*slot && ((*slot)->posting.table != m->program ||
                         !atom_eq((*slot)->posting.input, term))) slot = &(*slot)->next;
        if (*slot) posting.i = (*slot)->posting.i;
    }
    status = posting_next(m, &posting, &row);
    if (slot && m->episode.completion == CETTA_EVAL_INCOMPLETE_FUEL) {
        if (!*slot) *slot = work(m, sizeof **slot);
        if (*slot) (*slot)->posting = posting;
    } else if (slot && *slot && status == CETTA_NIK_OUTCOME_ESTABLISHED && !row) {
        (*slot)->posting = posting;
    }
    return status == CETTA_NIK_OUTCOME_ESTABLISHED && row ?
        CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT : status;
}

static bool matching_rule(void *context, SpaceRulePosting *posting, const void **row) {
    return posting_next(context, posting, row) == CETTA_NIK_OUTCOME_ESTABLISHED;
}

static bool same_publication(const void *before, const void *after) {
    const TmEquation *old = before, *now = after;
    return old->publication && old->publication == now->publication && old->home == now->home;
}

/* A wait may have been rearmed after an earlier successful comparison.
 * The application still belongs to the table that originally ran it.
 * Crossing another equation edit requires the same declaration epoch
 * and interpretation between that origin and the rearmed wait. */
static bool same_declaration_epoch(const TmProgram *source, const TmProgram *armed) {
    SpaceTheoryToken old = source->token, at = armed->token;
    return space_theory_token_cacheable(old) && old.space == at.space &&
        old.instance_id == at.instance_id && old.base_dependency_epoch == at.base_dependency_epoch &&
        old.declaration_revision == at.declaration_revision;
}

static bool same_origin(const TmProgram *source, const TmProgram *armed) {
    return source == armed || (same_declaration_epoch(source, armed) &&
                                tm_same_typing_context(source, armed));
}

/* Frontier of one branch's historical obligations. The programs stay
 * pinned by the machine and the uses by the suspended continuation. */
typedef struct TmReview {
    const TmProgram *target;
    SpaceHeadSetStamp postings;
    const SpaceRuleUse *use;
    enum { REVIEW_INPUTS, REVIEW_WRITTEN, REVIEW_EFFECTIVE, REVIEW_DELIVERY } phase;
    RelayInputCursor inputs;
    SpaceRuleComparison rows;
    bool matched;
} TmReview;

/* During ordinary pattern matching the saved selection remains current
 * across edits to other heads. A conversion judgment can consult further
 * definitions, so after entering one require the exact program again. */
static bool review_current(const TmMachine *m, const TmAwaitType *wait) {
    TmReview *r = wait->review;
    return r && (r->target == m->program ||
        (r->postings.active &&
         space_theory_token_declarations_current(r->target->token, m->space) &&
         wait->rules->modules == space_module_dependency_epoch(m->space) &&
         space_theory_head_set_clock_current(m->space, wait->rules->heads,
             r->postings.head_count, &r->postings)));
}

static bool same_posting(TmContractView *view, const TmAwaitType *wait, Atom *term) {
    TmReview *review = wait->review;
    SpaceRuleComparison *rows = &review->rows;
    if (!rows->after.table) {
        if (open_posting(view, review->use->table, term, &rows->before) != CETTA_NIK_OUTCOME_ESTABLISHED ||
            open_posting(view, review->target, term, &rows->after) != CETTA_NIK_OUTCOME_ESTABLISHED)
            return false;
        bool reviewed = view->branch->seen->rules.reviewed_at == wait->source;
        if (reviewed || same_origin(rows->before.table, wait->source)) {
            rows->same_occurrence = same_publication;
            space_rule_restrict_insertion(rows, tm_equation_insertion, reviewed ? wait->source : NULL);
        }
    }
    TmMachine *m = view->machine;
    if (space_rule_compare(rows, matching_rule, m, &m->episode) != SPACE_RULE_SAME) return false;
    review->matched |= rows->matched;
    *rows = (SpaceRuleComparison){0};
    return true;
}

/* A new arrow on a successful call also requires the result that
 * reached this particular branch. Inferring a type for the body
 * does not establish the type of the value that came back. */
static bool delivered_as(TmMachine *m, TmBranch *b, const SpaceRuleUse *use, Atom *type,
                         RelayCheckCursor **check) {
    if (tm_named(type, "Atom") || tm_named(type, "%Undefined%")) return true;
    for (const TmDelivery *r = b->seen->delivered; r; r = r->previous) {
        if (r->use != use) continue;
        RelayJudgment j = relay_judge_contract(m->program, &m->arena, &m->episode,
                                               r->answer, type, NULL, check);
        return !j.declaration && j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED &&
            j.normal && atom_eq(j.normal, r->answer);
    }
    return false;
}

static bool posting_current(const TmAwaitType *wait, Space *space, SymbolId head) {
    if (!wait->postings) return false;
    for (uint32_t i = 0; i < wait->rules->stamp.head_count; ++i)
        if (head == wait->rules->heads[i])
            return space_theory_head_set_clock_current(space, &head, 1, &wait->postings[i]);
    return false;
}

static bool observations_current(TmMachine *m, TmBranch *b, TmAwaitType *wait,
                                 bool unchanged) {
    TmContractView view = {.machine = m, .branch = b};
    Atom *pending = wait->question->expr.elems[1];
    SymbolId producer = tm_equation_head(pending);
    TmReview *review = wait->review;
    bool current = review_current(m, wait);
    if (current) review->target = m->program;
    const SpaceRuleUse *first = current ? review->use : b->seen->rules.uses;
    for (const SpaceRuleUse *use = first; use; use = use->previous) {
        const TmProgram *source = use->table;
        Atom *call = use->written, *head = call->expr.elems[0];
        const TmDeclaration *now = tm_declaration(m->program, head);
        bool arrival = atom_symbol_current_id(head) == producer && now && !tm_declaration(source, head);
        /* The interrupted instruction still owes the check of this
         * operand. Only earlier occurrences need a retrospective test. */
        if (unchanged && wait->direct_miss && use == b->seen->rules.uses &&
            call == pending && use->effective == pending) continue;
        if (!arrival && (unchanged || posting_current(wait, m->space, atom_symbol_current_id(head)))) continue;
        if (!current) {
            if (!review) review = wait->review = work(m, sizeof *review);
            if (!review) return false;
            *review = (TmReview){.target = m->program};
            const SpaceRuleGuard *rules = wait->rules;
            CETTA_SCOPED_SPACE_OBSERVE(observe, m->space);
            if (!now && rules->stamp.active &&
                space_theory_token_matches_live_space(m->program->token, m->space))
                space_theory_head_set_clock_capture(m->space, rules->heads,
                    rules->stamp.head_count, rules->stamp.roles, &review->postings);
            current = true;
        }
        review->use = use;
        if (now) review->postings.active = false;
        if (review->phase == REVIEW_INPUTS) {
            /* An ordinary undeclared call dispatched the exact written
             * operands. Only the awaited name may gain an arrow and
             * expose a constructor on a later visit. */
            bool direct = atom_symbol_current_id(head) != producer && call == use->effective &&
                          !now && !tm_declaration(source, head);
            if (!direct && !relay_contract_inputs(m->program, m->space, &m->arena,
                                                   &m->episode, use, &review->inputs))
                return false;
            review->inputs = (RelayInputCursor){0};
            review->phase = REVIEW_WRITTEN;
        }
        if (review->phase == REVIEW_WRITTEN) {
            if (!same_posting(&view, wait, call)) return false;
            review->phase = REVIEW_EFFECTIVE;
        }
        if (review->phase == REVIEW_EFFECTIVE) {
            if (call != use->effective && !same_posting(&view, wait, use->effective)) return false;
            review->phase = REVIEW_DELIVERY;
        }
        if (arrival && review->matched &&
            !delivered_as(m, b, use, now->type->expr.elems[now->count+1], &review->inputs.check))
            return false;
        review->phase = REVIEW_INPUTS;
        review->matched = false;
    }
    if (current) {
        review->use = NULL;
        /* On a changed posting contract_current has already compared
         * typing contexts. A change of declaration epoch ends the chain. */
        if (!unchanged && same_declaration_epoch(wait->source, m->program))
            space_rule_history_advance(&b->seen->rules, wait->source, m->program);
    }
    return true;
}
