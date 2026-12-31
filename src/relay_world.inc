/* A world is a private native bag. A grant authorizes one rule on this
 * bag only, not a way of naming it to an ordinary mutable Space operation.
 * Proposals have separate holders; inspecting one cannot mint a grant. */

static const char relay_owner_kind[] = "relay-world";
static const char relay_grant_kind[] = "relay-grant";
static const char relay_proposal_kind[] = "relay-proposal";

typedef struct {
    Arena arena;
    Atom *owner;
    Atom *rule;
    SpaceRuleGuard *basis; /* only for a checked premise, in the grant arena */
    int64_t issued;
    int64_t withdrawn;
    bool revoked;
} RelayGrant;

static void relay_free_space(void *p) {
    space_free(p);
    free(p);
}

static void relay_free_grant(void *p) {
    RelayGrant *grant = p;
    arena_free(&grant->arena);
    free(grant);
}

static void relay_free_proposal(void *p) {
    RelayProposal *proposal = p;
    if (proposal->after) relay_free_space(proposal->after);
    arena_free(&proposal->arena);
    free(proposal);
}

static Atom *relay_publish(TmMachine *m, const char *kind, void *p, CettaNativeHandleFreeFn drop) {
    uint64_t id;
    if (!cetta_native_handle_alloc(m->context, kind, p, drop, &id)) { drop(p); return NULL; }
    Atom *token = cetta_native_handle_owned_atom(m->context, &m->arena, kind, id);
    if (!token) (void)cetta_native_handle_close(m->context, kind, id);
    return token;
}

/* The portable data domain includes exact numbers even when the small
 * first-order matcher's scalar fast path cannot handle them. */
static bool relay_scalar(const Atom *x) {
    return tm_scalar_leaf(x) || (x->kind == ATOM_GROUNDED &&
        (x->ground.gkind == GV_BIGINT || x->ground.gkind == GV_RATIONAL));
}

/* Sealed bags contain data, not live closures over the ambient session.
 * In particular, even a retained identifier taken out of its printed
 * NativeHandle wrapper is an authority, not a number. */
static bool relay_foreign(const Atom *x, void *unused) {
    (void)unused;
    return (x->kind == ATOM_GROUNDED && (!relay_scalar(x) ||
            (x->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))) ||
        (x->kind == ATOM_EXPR && x->expr.len && tm_named(x->expr.elems[0], "capture"));
}

static bool relay_data(const Atom *term) {
    bool complete = false;
    return term && !atom_graph_any_checked(term, relay_foreign, NULL, NULL, SIZE_MAX, &complete)
        && complete;
}

static Space *relay_bag(TmMachine *m, Atom *facts, CettaExprIndex first) {
    Space *space = calloc(1, sizeof *space);
    if (!space || !space_try_init_with_universe(space, m->space->native.universe)) {
        free(space);
        return NULL;
    }
    for (CettaExprIndex i = first; i < facts->expr.len; ++i) {
        if (!tm_admit_stored(space, &m->arena, facts->expr.elems[i], false)) {
            relay_free_space(space);
            return NULL;
        }
    }
    return space;
}

static bool relay_tagged(Atom *, const char *);
#include "relay_history.inc"
#include "relay_origins.inc"

static Atom *relay_snapshot(Arena *a, Space *space) {
    CettaCount n = space_length64(space);
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = n ? arena_alloc(a, n * sizeof *xs) : NULL;
    if (n && !xs) return NULL;
    for (CettaIndex i = 0; i < n; ++i) {
        Atom *fact = space_get_at64(space, i);
        xs[i] = fact ? atom_deep_copy_single(a, fact) : NULL;
        if (!xs[i]) return NULL;
    }
    return atom_expr(a, xs, n);
}

static Atom *relay_facts(TmMachine *m, Space *space) {
    return relay_snapshot(&m->arena, space);
}

/* Elaboration can read ordinary clauses in either endpoint or in the
 * proof. Pin those reads at issue. Checking a later visit or commitment
 * must never execute user code in the issuer's environment. */
static Atom *relay_issue(TmMachine *m, Atom *owner, Atom *rule, RelayHistory *h,
                         Atom *premise) {
    Arena *a = &m->arena;
    SpaceTheoryReads reads;
    if (premise) {
        if (!relay_tagged(premise, "Has") || premise->expr.len != 3 ||
            atom_has_vars(premise) || !relay_data(premise))
            return atom_symbol(a, "invalid-premise");
        CETTA_SCOPED_SPACE_OBSERVE(observe, m->space);
        reads = (SpaceTheoryReads){0};
        RelayJudgment j = relay_judge_record(m->program, a, &m->episode,
            premise->expr.elems[1], premise->expr.elems[2], NULL, RELAY_SOURCE, NULL, &reads);
        if (m->episode.completion != CETTA_EVAL_COMPLETE) return NULL;
        if (j.declaration || j.outcome != CETTA_NIK_OUTCOME_ESTABLISHED)
            return relay_failed_judgment(a, j, premise);
        if (reads.count || reads.broad) {
            if (!space_theory_token_matches_live_space(m->program->token, m->space))
                return atom_symbol(a, "changed-theory");
        } else if (!space_theory_token_declarations_current(m->program->token, m->space))
            return atom_symbol(a, "changed-theory");
    }
    RelayGrant *g = calloc(1, sizeof *g);
    if (!g || !arena_try_init_detached(&g->arena)) { free(g); return NULL; }
    if (premise) {
        g->basis = space_rule_guard_capture(&g->arena, m->space, m->program->token, &reads);
        if (!g->basis) { relay_free_grant(g); return NULL; }
    }
    g->owner = atom_deep_copy(&g->arena, owner);
    g->rule = atom_deep_copy(&g->arena, rule);
    if (!g->owner || !g->rule) { relay_free_grant(g); return NULL; }
    RelayEvent *event = NULL;
    if (h) {
        Atom *kind = rule->expr.elems[0];
        if (premise) {
            kind = atom_expr2(a, atom_symbol(a, "Requires"), kind);
            if (!kind) { relay_free_grant(g); return NULL; }
        }
        event = relay_prepare_event(h, &h->arena, "Granted", kind, &h->version, 1);
        if (!event) { relay_free_grant(g); return NULL; }
    }
    Atom *answer = relay_publish(m, relay_grant_kind, g, relay_free_grant);
    if (answer && h) g->issued = relay_link_event(h, event);
    return answer;
}

static bool relay_grant_current(Space *space, const RelayGrant *g) {
    const SpaceRuleGuard *basis = g->basis;
    return !basis || (space_theory_token_declarations_current(basis->token, space) &&
                      space_rule_guard_current(basis, space));
}

/* Selection has already checked the whole substitution and the negatives.
 * Steal the private successor, not the source. Keep no borrowed terms. */
static bool relay_stage(RelayProposal *p, TmTransaction *t, const AnswerBank *made) {
    if (t->len > 1 || (t->len && t->spaces[0].source != p->before.space)) return false;
    if (made->len > SIZE_MAX / sizeof(Atom *)) return false;
    Atom **values = made->len ? arena_alloc(&p->arena, made->len * sizeof *values) : NULL;
    if (made->len && !values) return false;
    for (CettaIndex i = 0; i < made->len; ++i) {
        const AnswerRecord *entry = answer_bank_get(made, i);
        Atom *x = bindings_apply_graph((Bindings *)&entry->bindings, &p->arena, entry->result);
        if (!x) return false;
        if (atom_has_vars(x) || !relay_data(x)) {
            raise_error(t->machine, t->call, "OpenDelegatedResult");
            return false;
        }
        values[i] = atom_deep_copy_single(&p->arena, x);
        if (!values[i]) return false;
    }
    p->made = atom_expr(&p->arena, values, made->len);
    if (t->len && t->spaces[0].changed) {
        p->after = t->spaces[0].prepared;
        t->spaces[0].prepared = NULL;
        CettaCount before = space_length64(t->only), after = space_length64(p->after);
        p->stable = !t->opaque && before >= t->removed_len && after >= made->len &&
            before - t->removed_len == after - made->len;
        if (p->stable && t->removed_len) {
            size_t bytes = t->removed_len * sizeof *t->removed;
            p->removed = arena_alloc(&p->arena, bytes);
            if (!p->removed) return false;
            memcpy(p->removed, t->removed, bytes);
            p->removed_len = t->removed_len;
        }
    }
    return p->made != NULL;
}

/* Transform descriptions are executable only under a grant. A Transform
 * offer describes an entire successor bag, not a derivation occurrence.
 * This boundary admits closed values in the reader's common alphabet.
 * It excludes live unknowns and non-serializable resources. */
static bool relay_unportable(const Atom *x, void *unused) {
    (void)unused;
    if (x->kind == ATOM_SYMBOL) {
        const char *s = atom_name_cstr((Atom *)x);
        if (!s || !*s || *s == '?' || *s == '$') return true;
        for (; *s; ++s) {
            unsigned char ch = (unsigned char)*s;
            if (ch <= ' ' || ch == '(' || ch == ')' || ch == ';' ||
                ch == '"' || ch == '\\' || ch == 127) return true;
        }
    }
    if (x->kind != ATOM_GROUNDED) return false;
    return x->ground.gkind != GV_INT && x->ground.gkind != GV_BOOL &&
        !(x->ground.gkind == GV_STRING && !memchr(x->ground.sval, 0, x->ground.slen));
}

static bool relay_portable(Atom *x) {
    bool done = false;
    return relay_data(x) &&
        !atom_graph_any_checked(x, relay_unportable, NULL, NULL, SIZE_MAX, &done) && done;
}

static bool relay_tagged(Atom *x, const char *tag) {
    return x && x->kind == ATOM_EXPR && x->expr.len && tm_named(x->expr.elems[0], tag);
}

static bool relay_guest_allowed(TmMachine *m) {
    if (!m->episode.budget_limited) return true;
    /* The guest's internal budget is not a debit in this episode. */
    m->episode.completion = CETTA_EVAL_INCOMPLETE_FUEL;
    return false;
}

static Atom *relay_transition(TmMachine *m, SpaceReadToken version, uint64_t id, Atom *next,
                              Atom *joint, Atom *receipt) {
    RelayProposal *p = calloc(1, sizeof *p);
    if (!p || !arena_try_init_detached(&p->arena)) { free(p); return NULL; }
    p->before = version;
    p->grant = id;
    p->members = joint ? atom_deep_copy(&p->arena, joint) : NULL;
    if (joint && !p->members) { relay_free_proposal(p); return NULL; }
    p->made = atom_deep_copy(&p->arena, receipt);
    p->after = p->made ? relay_bag(m, next, 1) : NULL;
    if (!p->after) { relay_free_proposal(p); return NULL; }
    return relay_publish(m, relay_proposal_kind, p, relay_free_proposal);
}
/* Each visit enters through machine_advance, which pays for one
 * instruction. Keep the resolved call so an operand with effects is
 * never evaluated a second time. No partial result leaves the reader. */
static bool relay_step_visit(TmMachine *m, TmBranch *b, Atom *call, SpaceReadToken version,
                             Arena *input, Atom **args, Atom **rows) {
    *rows = NULL;
    if (!b->step) {
        TcalcStep *scan = NULL;
        Atom *why = NULL;
        if (!cetta_tcalc_step_open(input, args, &scan, &why)) return false;
        if (why) {
            *rows = version.space ? atom_symbol(&m->arena, "invalid-transform") : why;
            return *rows != NULL;
        }
        if (!scan) return !relay_guest_allowed(m);
        b->step = malloc(sizeof *b->step);
        if (!b->step) { tcalc_step_close(scan); return false; }
        *b->step = (RelayStep){scan, call, version};
        return true;
    }
    if (tcalc_step_visit(b->step->scan)) return true;
    *rows = cetta_tcalc_step_result(&m->arena, b->step->scan);
    relay_step_drop(&b->step);
    return *rows != NULL;
}

static bool relay_direct_step(TmMachine *m, TmBranch *b, Atom *call) {
    Atom *rows;
    if (!relay_step_visit(m, b, call, (SpaceReadToken){0}, &m->arena, call->expr.elems + 1, &rows))
        return false;
    if (rows) {
        b->code = NULL;
        b->value = rows;
    }
    return true;
}

static Atom *relay_step_rows(TmMachine *m, Arena *a, Atom *rows, CettaExprLen *successors) {
    *successors = 0;
    if (rows->kind != ATOM_EXPR || rows->expr.len < 2 ||
        !relay_tagged(rows->expr.elems[0], "interpretation"))
        return atom_symbol(a, "invalid-transform");
    CettaExprLen count = rows->expr.len - 2;
    Atom *end = rows->expr.elems[count + 1];
    if (!relay_tagged(end, "stepped") || end->expr.len != 3 ||
        !relay_tagged(end->expr.elems[2], "finished") ||
        end->expr.elems[2]->expr.len != 2 ||
        !tm_named(end->expr.elems[2]->expr.elems[1], "true"))
        return atom_expr2(a, atom_symbol(a, "Incomplete"), end);
    Atom *number = end->expr.elems[1];
    if (!relay_tagged(number, "successors") || number->expr.len != 2 ||
        number->expr.elems[1]->kind != ATOM_GROUNDED ||
        number->expr.elems[1]->ground.gkind != GV_INT ||
        number->expr.elems[1]->ground.ival < 0 ||
        (uint64_t)number->expr.elems[1]->ground.ival != count)
        return atom_expr2(a, atom_symbol(a, "Unresolved"), end);

    if (!count) return atom_symbol(a, "no-match");
    if (count >= SIZE_MAX / sizeof(Atom *)) return NULL;
    for (CettaExprIndex i = 1; i <= count; ++i) {
        Atom *next = rows->expr.elems[i];
        if (!relay_tagged(next, "successor") || atom_has_vars(next) || !relay_portable(next) ||
            !abt_scope_check(&m->program->binders, 0, next))
            return atom_symbol(a, "outside-fragment");
    }
    *successors = count;
    return rows;
}

static Atom *relay_step(TmMachine *m, Arena *a, RelayGrant *g, Atom *facts,
                        CettaExprLen *successors) {
    *successors = 0;
    if (!facts) return NULL;
    if (!relay_portable(facts) || atom_has_vars(facts))
        return atom_symbol(a, "outside-fragment");
    CettaCallOutcome result;
    Atom *op = atom_symbol(a, "__cetta_lib_tcalc_step");
    Atom *args[] = {g->rule->expr.elems[1], atom_string(a, ""), facts};
    if (!op || !args[1] ||
        !cetta_tcalc_module_call(m->context, m->space, a, op, args, 3, &result) ||
        result.kind != CETTA_CALL_VALUE || !result.term) return NULL;
    return relay_step_rows(m, a, result.term, successors);
}

/* Transform computes a complete successor. A right to run that
 * calculation does not confer a right to inspect the whole world.
 * Observation is by top-level fact head, including all its fields.
 * A joint state is visible only under every member's projection. */
static bool relay_projection(Atom *spec) {
    if (!relay_tagged(spec, "observe")) return false;
    for (CettaExprIndex i = 1; i < spec->expr.len; ++i)
        if (spec->expr.elems[i]->kind != ATOM_SYMBOL) return false;
    return true;
}

static bool relay_visible(const RelayGrant *g, Atom *head) {
    if (g->rule->expr.len != 3 || head->kind != ATOM_SYMBOL) return false;
    Atom *view = g->rule->expr.elems[2];
    for (CettaExprIndex i = 1; i < view->expr.len; ++i)
        if (atom_eq(head, view->expr.elems[i])) return true;
    return false;
}

static Atom *relay_project(TmMachine *m, Atom *next, RelayGrant **grants, CettaExprLen n) {
    if (!next || !n || !relay_tagged(next, "successor") ||
        next->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **facts = work(m, next->expr.len * sizeof *facts);
    if (!facts || !(facts[0] = atom_symbol(&m->arena, "Observed"))) return NULL;
    CettaExprLen len = 1;
    for (CettaExprIndex i = 1; i < next->expr.len; ++i) {
        Atom *fact = next->expr.elems[i];
        Atom *head = fact->kind == ATOM_EXPR && fact->expr.len ? fact->expr.elems[0] : fact;
        CettaExprIndex j = 0;
        while (j < n && relay_visible(grants[j], head)) ++j;
        if (j == n) facts[len++] = fact;
    }
    return atom_expr(&m->arena, facts, len);
}

/* A new world revision invalidates even a negative probe. Reopen
 * from the current bag, leaving no proposals from the abandoned scan.
 * The caller checks the owner, grant and premises before every visit. */
static bool relay_world_step(TmMachine *m, TmBranch *b, Atom *call, Space *s, RelayGrant *g,
                             SpaceReadToken version, Atom **rows) {
    if (b->step && !space_read_token_matches_live_space(b->step->version, s))
        relay_step_drop(&b->step);
    if (b->step) return relay_step_visit(m, b, call, version, NULL, NULL, rows);
    Arena scratch;
    if (!arena_try_init_detached(&scratch)) return false;
    Atom *facts = relay_snapshot(&scratch, s);
    Atom *args[] = {g->rule->expr.elems[1], atom_string(&scratch, ""), facts};
    bool ok = facts && args[1];
    if (ok && (!relay_portable(facts) || atom_has_vars(facts))) {
        *rows = atom_symbol(&m->arena, "outside-fragment");
        ok = *rows != NULL;
    } else if (ok) ok = relay_step_visit(m, b, call, version, &scratch, args, rows);
    arena_free(&scratch);
    return ok;
}

static Atom *relay_successors(TmMachine *m, TmBranch *b, Atom *call, Space *s, RelayGrant *g, uint64_t id) {
    Arena *a = &m->arena;
    SpaceReadToken version = space_read_token(s);
    CettaExprLen count;
    Atom *rows;
    if (b->step || m->episode.budget_limited) {
        if (!relay_world_step(m, b, call, s, g, version, &rows) || !rows) return NULL;
        if (rows->kind == ATOM_SYMBOL) return rows;
        rows = relay_step_rows(m, a, rows, &count);
    } else rows = relay_step(m, a, g, relay_facts(m, s), &count);
    if (!count) return rows;
    Atom **offers = work(m, (count + 1) * sizeof *offers);
    if (!offers) return NULL;
    offers[0] = atom_symbol(a, "Offers");
    if (!offers[0]) return NULL;
    for (CettaExprIndex i = 1; i <= count; ++i) {
        Atom *next = rows->expr.elems[i];
        Atom *receipt = relay_project(m, next, &g, 1);
        if (!receipt) return NULL;
        offers[i] = relay_transition(m, version, id, next, NULL, receipt);
        if (!offers[i]) return NULL;
    }
    return atom_expr(a, offers, count + 1);
}

static RelayProposal *relay_prepare_rule(TmMachine *m, TmBranch *b, Space *s, uint64_t id,
                                         Atom *sources, Atom *outputs, Atom *members,
                                         CettaTransformRoute route) {
    RelayProposal *p = calloc(1, sizeof *p);
    if (!p || !arena_try_init_detached(&p->arena)) { free(p); return NULL; }
    p->before = space_read_token(s);
    p->grant = id;
    p->route = route;
    p->interpretation = m->program->token;
    if (members && !(p->members = atom_deep_copy(&p->arena, members))) {
        relay_free_proposal(p);
        return NULL;
    }
    Atom *fields[] = {atom_symbol(&m->arena, "transform"), atom_symbol(&m->arena, "world:here"),
                      sources, outputs};
    Atom *call = fields[0] && fields[1] ? atom_expr(&m->arena, fields, 4) : NULL;
    if (!call || !transform(m, b, call, p, NULL, NULL) || m->active != b ||
        m->episode.completion != CETTA_EVAL_COMPLETE || m->error) {
        relay_free_proposal(p);
        return NULL;
    }
    return p;
}

static Atom *relay_offer(TmMachine *m, TmBranch *b, Space *s, RelayGrant *g, uint64_t id) {
    /* Reopen the schema on every attempt. Its variables are not a channel
     * for exporting bindings to the caller. */
    Atom *rule = fresh_variant(m, &b->bindings, g->rule, false);
    if (!rule) return NULL;
    RelayProposal *p = relay_prepare_rule(m, b, s, id, rule->expr.elems[1], rule->expr.elems[2],
                                          NULL, (CettaTransformRoute){0});
    if (!p) return NULL;
    if (!p->made) { relay_free_proposal(p); return atom_symbol(&m->arena, "no-match"); }
    return relay_publish(m, relay_proposal_kind, p, relay_free_proposal);
}

/* Connect a refusal only to events of the same world. In particular
 * a rejected ticket from another world is not a local parent. */
static Atom *relay_refuse(TmMachine *m, RelayWorld *world, RelayProposal *local,
                           int64_t withdrawal, const char *why) {
    Atom *answer = atom_symbol(&m->arena, why);
    RelayHistory *h = world->history;
    if (!answer || !h) return answer;
    int64_t parents[3] = {h->version};
    size_t n = 1;
    if (local) {
        int64_t id = local->consumed ? local->published : local->proposed;
        if (id != h->version) parents[n++] = id;
    }
    if (withdrawal) parents[n++] = withdrawal;
    RelayEvent *event = relay_prepare_event(h, &h->arena, "Refused", answer, parents, n);
    if (!event) return NULL;
    relay_link_event(h, event);
    return answer;
}

#include "relay_together.inc"

/* Also used by a guarded continuation. Checking is not a history
 * event, a new selection, or a consumption of the proposal. */
static const char *relay_denial(TmMachine *m, RelayWorld *world, RelayProposal *p,
                                RelayGrant **grants, CettaExprLen count, bool recheck,
                                int64_t *withdrawn) {
    for (CettaExprIndex i = 0; i < count; ++i)
        if (grants[i]->revoked) {
            if (withdrawn) *withdrawn = grants[i]->withdrawn;
            return "revoked";
        }
    if (!p) return "unauthorized";
    if (p->consumed) return "spent";
    for (CettaExprIndex i = 0; i < count; ++i)
        if (!relay_grant_current(m->space, grants[i])) return "changed-theory";
    if (!recheck && !space_read_token_matches_live_space(p->before, world->space)) return "stale";
    return NULL;
}

static Atom *relay_commit(TmMachine *m, RelayWorld *world, RelayProposal *p, uint64_t grant,
                          Atom *members, RelayGrant **grants, CettaExprLen count, TmBranch *recheck) {
    Arena *a = &m->arena;
    Space *s = world->space;
    if (p && (p->grant != grant || (members ?
        !p->members || !atom_eq(members, p->members) : p->members != NULL))) p = NULL;
    int64_t withdrawn = 0;
    const char *why = relay_denial(m, world, p, grants, count, recheck != NULL, &withdrawn);
    if (why) return relay_refuse(m, world, p, withdrawn, why);
    if (recheck) {
        if (!space_theory_token_matches_live_space(p->interpretation, m->space))
            return relay_refuse(m, world, p, 0, "changed-theory");
        if (space_read_token_matches_live_space(p->before, s))
            return atom_symbol(a, "current");
        return relay_together(m, recheck, world, grants, members, p);
    }
    Atom *out = atom_deep_copy(a, p->made);
    Atom *receipt = out ? atom_expr2(a, atom_symbol(a, "Committed"), out) : NULL;
    if (!receipt) return NULL;
    RelayHistory *h = world->history;
    RelayEvent *event = NULL;
    if (h) {
        int64_t parents[2] = {h->version, p->proposed};
        event = relay_prepare_event(h, &h->arena, "Committed", out, parents, 2);
        if (!event) return NULL;
    }
    RelayOrigins *next = NULL;
    if (p->after && world->origins && !(next = relay_advance_origins(world->origins, p)))
        return NULL;
    if (p->after && !space_publish_native_replacements(&s, &p->after, &p->before, 1)) {
        free(next);
        return relay_refuse(m, world, p, 0, "not-published");
    }
    /* Publish and link without allocating or calling user code. */
    if (next) { free(world->origins); world->origins = next; }
    if (h) p->published = h->version = relay_link_event(h, event);
    p->consumed = true;
    if (p->after) { relay_free_space(p->after); p->after = NULL; }
    return receipt;
}

#include "relay_round.inc"

/* Mailboxes bind a right to one receiving capability. A public
 * address is a different resource, not a printed private key. The
 * registry never recycles an identifier in the same context. */
static const char relay_key_kind[] = "relay-mail-key";
static const char relay_address_kind[] = "relay-mail-address";
static const char relay_letter_kind[] = "relay-mail-letter";

typedef struct {
    Arena arena;
    uint64_t recipient;
    Atom *grant;
    Atom *purpose;
} RelayLetter;

static void relay_letter_drop(void *p) {
    RelayLetter *letter = p;
    arena_free(&letter->arena);
    free(letter);
}

static Atom *relay_mailbox(TmMachine *m) {
    void *slot = malloc(1);
    Atom *address = slot ? relay_publish(m, relay_address_kind, slot, free) : NULL;
    if (!address) return NULL;
    uint64_t *recipient = malloc(sizeof *recipient);
    if (!recipient || !cetta_native_handle_arg(address, relay_address_kind, recipient)) {
        free(recipient);
        return NULL;
    }
    Atom *key = relay_publish(m, relay_key_kind, recipient, free);
    return key ? atom_expr3(&m->arena, atom_symbol(&m->arena, "Mailbox"), key, address) : NULL;
}

static Atom *relay_letter(TmMachine *m, Atom *address, Atom *purpose, Atom *grant) {
    uint64_t id;
    if (!cetta_native_handle_get_owned(m->context, relay_address_kind, address) ||
        !cetta_native_handle_arg(address, relay_address_kind, &id))
        return atom_symbol(&m->arena, "invalid-address");
    RelayLetter *letter = calloc(1, sizeof *letter);
    if (!letter || !arena_try_init_detached(&letter->arena)) { free(letter); return NULL; }
    letter->recipient = id;
    letter->grant = atom_deep_copy(&letter->arena, grant);
    letter->purpose = atom_deep_copy(&letter->arena, purpose);
    if (!letter->grant || !letter->purpose) { relay_letter_drop(letter); return NULL; }
    return relay_publish(m, relay_letter_kind, letter, relay_letter_drop);
}

static Atom *relay_unlock(TmMachine *m, Atom *key, Atom *envelope, Atom *purpose) {
    uint64_t *recipient = cetta_native_handle_get_owned(m->context, relay_key_kind, key);
    RelayLetter *letter = cetta_native_handle_get_owned(m->context, relay_letter_kind, envelope);
    return recipient && letter && *recipient == letter->recipient &&
        atom_eq(letter->purpose, purpose) ?
        atom_deep_copy(&m->arena, letter->grant) : atom_symbol(&m->arena, "unauthorized");
}


static bool relay_world_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    CettaExprLen n = call->expr.len;
    if (!n || xs[0]->kind != ATOM_SYMBOL) return true;
    bool mailbox = n == 1 && tm_named(xs[0], "mail:new");
    bool address = n == 2 && tm_named(xs[0], "mail:address?");
    bool unlock = n == 4 && tm_named(xs[0], "mail:open");
    bool seal = n == 2 && tm_named(xs[0], "world:seal");
    bool record = n == 2 && tm_named(xs[0], "world:recorded");
    bool create = n == 2 && (record || tm_named(xs[0], "world:new"));
    bool history = (n == 2 || n == 3) && tm_named(xs[0], "world:history") &&
        (n == 2 || tm_named(xs[2], "usage"));
    bool inspect = n == 2 && tm_named(xs[0], "world:facts");
    bool fork = n == 2 && tm_named(xs[0], "world:fork");
    bool issue = (n == 3 || n == 4) && tm_named(xs[0], "world:grant");
    bool revoke = n == 3 && tm_named(xs[0], "world:revoke");
    bool scoped = n == 3 && tm_named(xs[0], "world:propose");
    bool offer = scoped || (n == 2 && tm_named(xs[0], "propose"));
    bool view = n == 2 && tm_named(xs[0], "preview");
    bool commit = n == 3 && tm_named(xs[0], "commit");
    bool recheck = n == 3 && tm_named(xs[0], "world:revalidate");
    if (!create && !inspect && !history && !fork && !issue && !revoke && !offer && !view &&
        !commit && !recheck && !mailbox && !address && !unlock && !seal)
        return true;
    *handled = true;
    Arena *a = &m->arena;
    Atom *answer = NULL;
    if (m->transaction || (!view && (m->read_only || b->collector->caller))) {
        raise_error(m, call, "ReadOnlyCollection");
        return true;
    }
    if (mailbox) answer = relay_mailbox(m);
    else if (address) answer = atom_bool(a,
        cetta_native_handle_get_owned(m->context, relay_address_kind, xs[1]) != NULL);
    else if (unlock) answer = relay_unlock(m, xs[1], xs[2], xs[3]);
    else if (create) {
        if (xs[1]->kind != ATOM_EXPR || atom_has_vars(xs[1]) || !relay_data(xs[1])) {
            raise_error(m, call, "ExpectedClosedData");
            return true;
        }
        answer = relay_world_adopt(m, relay_bag(m, xs[1], 0), record ? xs[1] : NULL);
    } else if (view) {
        RelayProposal *p = cetta_native_handle_get_owned(m->context, relay_proposal_kind, xs[1]);
        answer = p ? atom_deep_copy(a, p->made) : atom_symbol(a, "not-proposed");
    } else if (recheck && !relay_tagged(xs[1], "Together")) {
        answer = atom_symbol(a, "requires-team");
    } else if (!scoped && (offer || commit || recheck) &&
               (relay_tagged(xs[1], "Joint") || relay_tagged(xs[1], "Together"))) {
        answer = relay_joint(m, b, xs[1], offer ? NULL : xs[2], recheck);
        if (m->error || m->active != b || m->episode.completion != CETTA_EVAL_COMPLETE) return true;
    } else if (offer || commit) {
        uint64_t id;
        /* A waiter must test the same world whose changes wake it.
         * Check before evaluating the grant or recording an offer. */
        Atom *right = xs[scoped ? 2 : 1];
        RelayGrant *g = cetta_native_handle_get_owned(m->context, relay_grant_kind, right);
        RelayWorld *world = g ? relay_world(m, g->owner) : NULL;
        if (!world || (scoped && world != relay_world(m, xs[1])) ||
            !cetta_native_handle_arg(right, relay_grant_kind, &id))
            answer = atom_symbol(a, "unauthorized");
        else if (offer && g->revoked) answer = relay_refuse(m, world, NULL, g->withdrawn, "revoked");
        else if (offer && !relay_grant_current(m->space, g))
            answer = relay_refuse(m, world, NULL, 0, "changed-theory");
        else if (relay_tagged(g->rule, "Participant"))
            answer = relay_refuse(m, world, NULL, 0, "requires-team");
        else if (offer) {
            Space *s = world->space;
            answer = relay_tagged(g->rule, "Transform") ?
                relay_successors(m, b, call, s, g, id) : relay_offer(m, b, s, g, id);
            if (m->error || m->active != b || m->episode.completion != CETTA_EVAL_COMPLETE)
                return true;
            if (b->step) return true;
            if (!answer) return false;
            answer = relay_record_offers(m, world->history, &g, 1, answer);
        } else {
            RelayProposal *p = cetta_native_handle_get_owned(m->context, relay_proposal_kind, xs[2]);
            answer = relay_commit(m, world, p, id, NULL, &g, 1, NULL);
        }
    } else {
        RelayWorld *world = relay_world(m, xs[1]);
        Space *s = world ? world->space : NULL;
        if (!s) answer = atom_symbol(a, "unauthorized");
        else if (history) answer = n == 3 ? relay_history_usage(m, world->history) :
                                            relay_event_list(m, world->history);
        else if (inspect) answer = relay_facts(m, s);
        else if (world->sealed || seal) {
            answer = atom_symbol(a, "sealed");
            if (answer) world->sealed = true;
        }
        else if (fork) {
            Atom *seed = world->history ? relay_facts(m, s) : NULL;
            if (world->history && !seed) return false;
            Space *copy = space_heap_clone_shallow(s);
            if (!copy) return false;
            answer = relay_world_adopt(m, copy, seed);
        } else if (issue) {
            Atom *r = xs[2];
            Atom *premise = NULL;
            if (relay_tagged(r, "Requires") && r->expr.len == 3) {
                premise = r->expr.elems[1];
                r = r->expr.elems[2];
            }
            bool local = relay_tagged(r, "Rule") && r->expr.len == 3 && relay_data(r);
            bool scoped = relay_tagged(r, "Transform") &&
                (r->expr.len == 2 || (r->expr.len == 3 && relay_projection(r->expr.elems[2]))) &&
                r->expr.elems[1]->kind == ATOM_EXPR && relay_portable(r);
            if (!local && !scoped && !relay_participant(r)) {
                raise_error(m, call, "ExpectedRule");
                return true;
            }
            if (n == 4 && (!relay_tagged(xs[3], "For") || xs[3]->expr.len != 3 ||
                !cetta_native_handle_get_owned(m->context, relay_address_kind, xs[3]->expr.elems[1]) ||
                !relay_data(xs[3]->expr.elems[2]) || atom_has_vars(xs[3]->expr.elems[2]))) {
                answer = atom_symbol(a, "invalid-address");
            } else {
                answer = relay_issue(m, xs[1], r, world->history, premise);
                if (m->episode.completion != CETTA_EVAL_COMPLETE) return true;
                if (answer && n == 4 &&
                    cetta_native_handle_get_owned(m->context, relay_grant_kind, answer))
                    answer = relay_letter(m, xs[3]->expr.elems[1], xs[3]->expr.elems[2], answer);
            }
        } else {
            RelayGrant *g = cetta_native_handle_get_owned(m->context, relay_grant_kind, xs[2]);
            if (!g || relay_world(m, g->owner) != world)
                answer = atom_symbol(a, "unauthorized");
            else {
                answer = atom_symbol(a, "revoked");
                if (!answer) return false;
                RelayHistory *h = world->history;
                if (h && !g->revoked) {
                    RelayEvent *event = relay_prepare_event(h, &h->arena, "Revoked", NULL,
                                                            &g->issued, 1);
                    if (!event) return false;
                    g->withdrawn = relay_link_event(h, event);
                }
                g->revoked = true;
            }
        }
    }
    if (!answer) return false;
    relay_step_drop(&b->step);
    b->code = NULL;
    b->value = answer;
    return true;
}
