/* A run's growing presentation. The user's program and other readers keep
 * their original arrays. Only the rule pools and plans grow here. */
#include "tcalc_records.h"
#include "tcalc_actions.h"
#include "tcalc_binder.h"
#include "tcalc_formation.h"
#include "tcalc_context.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

/* A term table may serve unrelated presentations. A closed first-order
 * run can use only symbols in its inputs and its templates. Scan each
 * shared subterm once, even in a deeply nested input. */
bool tc_dynamic_program(const TcProgram *program, const TcTerm *atoms, size_t count) {
    const TcTerms *terms = program->terms;
    if (!tc_dynamic_terms(terms)) return false;
    if (tc_flexible_patterns(terms) || program->contextual || program->ports ||
        program->relations || program->norm_carriers) return true;
    TcTermMemo seen = {0};
    TcTerm *stack = NULL;
    size_t room = 0, depth = 0;
    bool possible = true;
    for (size_t i = 0; i < count + program->terms_len; ++i) {
        TcTerm node = i < count ? atoms[i] : program->term[i - count];
        for (;;) {
            if (node == terms->await_head || node == terms->whenever_head ||
                node == terms->scope_head || node == terms->rewrite_head) goto done;
            uint32_t n = tc_length(terms, node);
            if (n && !tc_is_number(terms, node) && !tc_memo_get(&seen, node)) {
                if (!tc_memo_put(&seen, node, node)) goto done;
                if (room - depth < n) {
                    size_t size = (depth + n) * 2;
                    if (size < n || size > SIZE_MAX / sizeof *stack) goto done;
                    TcTerm *grown = realloc(stack, size * sizeof *stack);
                    if (!grown) goto done;
                    stack = grown;
                    room = size;
                }
                for (uint32_t j = n; j > 0; --j) stack[depth++] = tc_item(terms, node, j-1);
            }
            if (!depth) break;
            node = stack[--depth];
        }
    }
    possible = false;
done:
    free(stack);
    free(seen.slots);
    return possible;
}

void tc_reflection_free(TcReflection *run) {
    if (!run) return;
    free(run->rule); free(run->term); free(run->name); free(run->check); free(run->plan);
    if (run->index.left && run->index.free_left) run->index.free_left(run->index.left);
    free(run->index.open);
    free(run->pending);
    free(run->plan_rules);
    tc_planner_free(&run->planner);
    free(run->seen.slots);
}

/* Never extend a program during a match. Even a discarded candidate can
 * safely be remembered, because admission requires the exact occurrence. */
bool tc_reflection_note(TcReflection *run, TcTerm atom) {
    if (tc_memo_get(&run->seen, atom)) return true;
    if (!tc_memo_put(&run->seen, atom, UINT32_MAX)) return false;
    if (run->count == run->capacity) {
        size_t n = run->capacity ? 2 * run->capacity : 8;
        if (n <= run->capacity || n > SIZE_MAX / sizeof(TcTerm)) return false;
        TcTerm *more = realloc(run->pending, n * sizeof *more);
        if (!more) return false;
        run->pending = more;
        run->capacity = n;
    }
    run->pending[run->count++] = atom;
    return true;
}

/* Zero means unseen, UINT32_MAX means pending or ordinary data. */
uint32_t tc_reflection_rule(const TcReflection *run, TcTerm atom) {
    uint32_t id = tc_memo_get(&run->seen, atom);
    return id && id != UINT32_MAX ? id - 1 : UINT32_MAX;
}

static bool copy_prefix(TcProgram *p, const ProgramView *v) {
    if (!v->rules) return true;
    p->rules = p->rule_cap = v->rules;
    p->terms_len = p->term_cap = v->terms;
    p->checks_len = p->check_cap = v->checks;
    size_t last = v->rule[v->rules - 1].name;
    p->name_len = p->name_cap = last + strlen(v->name + last) + 1;
    p->rule = malloc(v->rules * sizeof *p->rule);
    p->term = v->terms ? malloc(v->terms * sizeof *p->term) : NULL;
    p->check = v->checks ? malloc(v->checks * sizeof *p->check) : NULL;
    p->name = malloc(p->name_len);
    if (!p->rule || (v->terms && !p->term) || (v->checks && !p->check) || !p->name) return false;
    memcpy(p->rule, v->rule, v->rules * sizeof *p->rule);
    if (v->terms) memcpy(p->term, v->term, v->terms * sizeof *p->term);
    if (v->checks) memcpy(p->check, v->check, v->checks * sizeof *p->check);
    memcpy(p->name, v->name, p->name_len);
    return true;
}

static bool word(const TcTerms *t, TcTerm id, const char *name) {
    if (tc_kind(t, id) != TC_SYMBOL) return false;
    size_t n;
    const char *s = tc_bytes(t, id, &n);
    return n == strlen(name) && !memcmp(s, name, n);
}

const char *tc_region_clause(TcTerms *t, TcTerm clause, TcCheck *check) {
    uint32_t n = tc_length(t, clause);
    TcTerm op = n ? tc_item(t, clause, 0) : 0;
    if (!op) return "an occurrence query needs a pattern";
    if (word(t, op, "fresh")) {
        if (n != 2 || tc_kind(t, tc_item(t, clause, 1)) != TC_LOCAL)
            return "a name reservation is written (fresh $name)";
        *check = (TcCheck){TC_CHECK_ISSUE, tc_item(t, clause, 1), 0, 0};
    } else if (word(t, op, "count")) {
        if (n == 3 && tc_kind(t, tc_item(t, clause, 1)) == TC_BIG_INTEGER)
            return "an occurrence count must fit a signed 64-bit integer";
        if (n != 3 || tc_kind(t, tc_item(t, clause, 1)) != TC_INTEGER || tc_value(t, tc_item(t, clause, 1)) < 0)
            return "a count is written (count N P), N a natural number";
        *check = (TcCheck){TC_CHECK_COUNT, tc_item(t, clause, 2), 0, (uint64_t)tc_value(t, tc_item(t, clause, 1))};
    } else if (word(t, op, "collect") && n == 3) {
        TcTerm pattern = tc_item(t, clause, 1), result = tc_item(t, clause, 2);
        if (tc_binder_tag(t, pattern) != TC_BINDER_LAMBDA || tc_kind(t, result) != TC_LOCAL)
            return "a collection with a result is written (collect (x. P) $values)";
        *check = (TcCheck){TC_CHECK_PROJECT, pattern, result, 0};
    } else {
        TcCheckKind kind;
        if (word(t, op, "absent")) kind = TC_CHECK_ABSENT;
        else if (word(t, op, "any")) kind = TC_CHECK_ANY;
        else if (word(t, op, "query") || word(t, op, "collect")) kind = TC_CHECK_QUERY;
        else return "unknown occurrence query";
        if (n != 2) return kind == TC_CHECK_ABSENT ? "absence is written (absent P)" :
                           kind == TC_CHECK_ANY ? "existence is written (any P)" :
                           "a predicate query is written (query P)";
        *check = (TcCheck){kind, tc_item(t, clause, 1), 0, 0};
    }
    if ((check->kind == TC_CHECK_PROJECT || check->kind == TC_CHECK_ANY || check->kind == TC_CHECK_COUNT) &&
        tc_binder_tag(t, check->left) == TC_BINDER_LAMBDA) {
        TcTerm body = tc_item(t, check->left, 1);
        if (tc_binder_tag(t, body) == TC_BINDER_LAMBDA)
            return "a projected pattern needs one outer binder";
        if (tc_indices_within(t, body, 0)) return "the projected variable must occur in the pattern";
    }
    return NULL;
}

/* Open the native abstractions around the clauses simultaneously. An
 * enclosing variable still has its original depth under a nested receiver. */
static TcTerm open_body(TcTerms *t, TcTerm body, uint32_t *locals) {
    while (tc_binder_tag(t, body) == TC_BINDER_LAMBDA && tc_length(t, body) == 2) {
        ++*locals;
        body = tc_item(t, body, 1);
    }
    if (!*locals) return body;
    TcTerm *args = malloc(*locals * sizeof *args);
    if (!args) return 0;
    for (uint32_t i = 0; i < *locals; ++i) args[i] = tc_local(t, i);
    TcBinder *binder = tc_binder_new(t);
    TcTerm result = binder && !t->failed ? tc_binder_instantiate(binder, body, args, *locals) : 0;
    tc_binder_free(binder);
    free(args);
    return result;
}

static bool relation(const TcTerms *t, TcTerm pair, bool tell, TcCheck *c) {
    if (tc_length(t, pair) != 3) return false;
    TcTerm op = tc_item(t, pair, 0);
    if (word(t, op, "=")) c->kind = TC_CHECK_EQUAL;
    else if (tell) return false;
    else if (word(t, op, "/=")) c->kind = TC_CHECK_DIFFERENT;
    else if (word(t, op, "<")) c->kind = TC_CHECK_LESS;
    else if (word(t, op, "<=")) c->kind = TC_CHECK_LESS_EQUAL;
    else return false;
    c->left = tc_item(t, pair, 1);
    c->right = tc_item(t, pair, 2);
    return true;
}

/* A defining equation has a rigid constructor at one end and a binary
 * rewrite at the other. Follow just these root instances, in both
 * directions. Thus the chosen representative cannot hide two different
 * readings. Conflicting readings give data, just like malformed code. */
static TcDecision read_definitions(TcTerms *t, const ProgramView *v, TcTerm atom, TcOpenScope scope,
                                   TcTerm *code, uint64_t *remaining) {
    const TcInterpretation how = {.step = TC_STEP_ONE, .budget = *remaining};
    TcReflection forms = {0};
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!tc_reflection_note(&forms, atom)) goto done;
    for (size_t j = 0; j < forms.count; ++j) {
        TcTerm term = forms.pending[j], h = tc_item(t, term, 0);
        if (!tc_constructor(v, h)) continue;
        if (h == t->rewrite_label && tc_length(t, term) == 3) {
            if (*code && *code != term) { status = TC_DECIDED_DECLINED; goto done; }
            *code = term;
        }
        for (uint32_t i = 0; i < v->rules; ++i) {
            TcStoredRule eq = v->rule[i];
            if (!eq.contextual || eq.direction == TC_REWRITE || eq.reads || eq.tells || eq.check_count ||
                eq.takes != 1 || eq.makes != 1) continue;
            TcTerm a = v->term[eq.terms], b = v->term[eq.terms + 1];
            if (!tc_length(t, a) || tc_item(t, a, 0) != h || !tc_length(t, b) ||
                !tc_constructor(v, tc_item(t, b, 0))) continue;
            if (h != t->rewrite_label && (tc_length(t, b) != 3 || tc_item(t, b, 0) != t->rewrite_label))
                continue;
            TcTerm result = 0;
            status = tc_contract_definition(t, v, i, &how, term, scope, &result, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (!tc_reflection_note(&forms, result)) { status = TC_DECIDED_NO_MEMORY; goto done; }
        }
    }
    status = *code ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
done:
    tc_reflection_free(&forms);
    return status;
}

/* Open the whole telescope with distinct rigid names. Infer their
 * sorts at the written constructor and close the result over the same
 * names before it becomes a transform with local parameters. */
static TcDecision read_rewrite(TcTerms *t, const ProgramView *v, TcTerm atom, TcTerm *code,
                               uint64_t *remaining) {
    *code = 0;
    uint32_t count = 0;
    TcTerm body = atom;
    while (tc_binder_tag(t, body) == TC_BINDER_LAMBDA && tc_length(t, body) == 2) {
        body = tc_item(t, body, 1);
        ++count;
    }
    if (!tc_length(t, body)) return TC_DECIDED_DECLINED;
    TcTerm h = tc_item(t, body, 0);
    if (h == t->rewrite_head || (h == t->rewrite_label && !count && !v->equations)) {
        *code = atom;
        return TC_DECIDED_ADMITTED;
    }
    if (!t->rewrite_label || (!v->equations && h != t->rewrite_label)) return TC_DECIDED_DECLINED;
    const TcConstructor *op = tc_constructor(v, h);
    if (!op) return TC_DECIDED_DECLINED;
    if (!count) return read_definitions(t, v, atom, (TcOpenScope){0}, code, remaining);
    TcTerm *names = calloc(count, sizeof *names);
    TcBinder *binder = tc_binder_new(t);
    TcInferredScope scope = {0};
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!binder || !names) goto done;
    /* Inference records the sort of a rigid name at first use. A
     * number already present in either the value or the theory must
     * never be chosen as a parameter. */
    int64_t next = (int64_t)t->nodes;
    for (uint32_t i = 0; i < count; ++i) {
        size_t before;
        do {
            TcTerm n = tc_integer(t, next++);
            if (!n) goto done;
            before = t->live;
            if (!(names[i] = tc_binder_term(t, TC_BINDER_NAME, &n, 1))) goto done;
        } while (t->live == before);
    }
    body = tc_binder_instantiate(binder, body, names, count);
    if (!body) goto done;
    status = tc_infer_formation(t, v, body, op->type, &scope, remaining);
    if (status != TC_DECIDED_ADMITTED) goto done;
    status = read_definitions(t, v, body, (TcOpenScope){scope.entry,scope.count}, code, remaining);
    if (status == TC_DECIDED_ADMITTED) {
        *code = tc_binder_capture(t, names, count, *code);
        if (!*code) status = TC_DECIDED_NO_MEMORY;
    }
done:
    free(scope.entry);
    tc_binder_free(binder);
    free(names);
    return status;
}

/* The receiver index stores the one-based rule number. UINT32_MAX
 * is reserved for pending terms and ordinary data. */
static bool append_actor(TcProgram *p, const TcRule *rule) {
    return p->rules < UINT32_MAX - 1u && tc_program_add_ordered_rule(p, rule);
}

/* A rewrite as a value is a persistent transform, with a single
 * abstraction binding the parameters on both sides. */
static TcDecision install_rewrite(TcProgram *p, TcTerm atom, const ProgramView *v, uint64_t *remaining,
                                  bool question) {
    TcTerms *t = p->terms;
    TcTerm code;
    TcDecision read = read_rewrite(t, v, atom, &code, remaining);
    if (read != TC_DECIDED_ADMITTED) return read;
    TcTerm node = code;
    while (tc_binder_tag(t, node) == TC_BINDER_LAMBDA && tc_length(t, node) == 2)
        node = tc_item(t, node, 1);
    if (tc_length(t, node) != 3) return TC_DECIDED_DECLINED;
    TcTerm head = tc_item(t, node, 0);
    TcRule r = {.name = "~>", .contextual = question || v->ports || v->equations || v->collections,
                .takes = 1, .read = &atom, .reads = question ? 0 : 1, .makes = 1};
    /* The object-language spelling is a string. Only the declared binary
     * operation carries this interpretation. An arbitrary string is data. */
    if (head == t->rewrite_label) {
        const TcConstructor *op = tc_constructor(v, head);
        const TcContextPort *from = tc_port(v, head, 0, true), *to = tc_port(v, head, 1, true);
        if (!op || !from || !to || from->body || to->body) return TC_DECIDED_DECLINED;
        r.sort = from->sort;
        r.target_sort = to->sort;
        if (node == code) {
            TcDecision formed = tc_formed_at(t, v, code, op->type, remaining);
            if (formed != TC_DECIDED_ADMITTED) return formed;
        }
    } else if (head != t->rewrite_head) return TC_DECIDED_DECLINED;
    TcTerm pair = open_body(t, code, &r.locals);
    if (!pair) return TC_DECIDED_NO_MEMORY;
    TcTerm left = tc_item(t, pair, 1), right = tc_item(t, pair, 2);
    r.take = &left;
    r.make = &right;
    if (!append_actor(p, &r)) return TC_DECIDED_NO_MEMORY;
    if (!question) p->rule[p->rules - 1].self = 2;
    return TC_DECIDED_ADMITTED;
}

/* DECLINED means ordinary data. A failure to allocate must stay distinct. */
static TcDecision install(TcProgram *p, TcTerm code, const ProgramView *v, uint64_t *remaining, bool question) {
    TcTerms *t = p->terms;
    TcDecision status = tc_locally_closed(t, code);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTerm operator_name = tc_item(t, code, 0);
    if (operator_name != t->await_head && operator_name != t->whenever_head)
        return install_rewrite(p, code, v, remaining, question);
    if (question) return TC_DECIDED_DECLINED;
    bool once = operator_name == t->await_head;
    TcRule r = {.name = once ? "await" : "whenever"};
    TcTerm clauses = code;
    TcSpelling labels = tc_spelling(t, code), products = 0;
    if (tc_length(t, code) == 2 &&
        (tc_binder_tag(t, tc_item(t, code, 1)) == TC_BINDER_LAMBDA ||
         (tc_length(t, tc_item(t, code, 1)) && word(t, tc_item(t, tc_item(t, code, 1), 0), "clauses")))) {
        labels = tc_spell_child(t, labels, 1);
        clauses = open_body(t, tc_item(t, code, 1), &r.locals);
        for (uint32_t j = 0; labels && j < r.locals; ++j) labels = tc_spell_child(t, labels, 1);
        if (!clauses) return TC_DECIDED_NO_MEMORY;
        if (!tc_length(t, clauses) || !word(t, tc_item(t, clauses, 0), "clauses")) return TC_DECIDED_DECLINED;
    }
    uint32_t length = tc_length(t, clauses);
    size_t room = 1;
    for (uint32_t i = 1; i < length; ++i) {
        uint32_t n = tc_length(t, tc_item(t, clauses, i));
        if (!n) return TC_DECIDED_DECLINED;
        room += n - 1;
        if (room > UINT32_MAX / 2 || room > SIZE_MAX / (5 * sizeof(TcTerm))) return TC_DECIDED_NO_MEMORY;
    }
    TcTerm *take = malloc(room * 5 * sizeof *take);
    TcCheck *check = calloc(room, sizeof *check);
    if (!take || !check) { free(take); free(check); return TC_DECIDED_NO_MEMORY; }
    TcTerm *read = take + room, *make = read + room, *tell = make + room;
    r.take = take; r.read = read; r.make = make; r.tell = tell; r.check = check;
    if (once) take[r.takes++] = code;
    else read[r.reads++] = code;
    status = TC_DECIDED_DECLINED;
    for (uint32_t i = 1; i < length; ++i) {
        TcTerm clause = tc_item(t, clauses, i), head = tc_item(t, clause, 0);
        uint32_t n = tc_length(t, clause);
        if (word(t, head, "check") || word(t, head, "tell")) {
            bool equation = word(t, head, "tell");
            for (uint32_t j = 1; j < n; ++j) {
                TcCheck c = {0};
                if (!relation(t, tc_item(t, clause, j), equation, &c)) goto done;
                if (equation) {
                    tell[2*r.tells] = c.left;
                    tell[2*r.tells+1] = c.right;
                    ++r.tells;
                } else check[r.checks++] = c;
            }
        } else {
            TcTerm *items;
            uint32_t *count;
            if (word(t, head, "take")) { items = take; count = &r.takes; }
            else if (word(t, head, "read")) { items = read; count = &r.reads; }
            else if (word(t, head, "make")) { items = make; count = &r.makes; }
            else {
                if (tc_region_clause(t, clause, &check[r.checks])) goto done;
                ++r.checks;
                continue;
            }
            for (uint32_t j = 1; j < n; ++j) {
                TcTerm value = tc_item(t, clause, j);
                if (labels && items == make && tc_has_binding(t, value)) {
                    TcSpelling name = tc_spell_child(t, tc_spell_child(t, labels, i), j);
                    products = tc_spell_cons(t, products, *count, name);
                    if (t->failed) { status = TC_DECIDED_NO_MEMORY; goto done; }
                }
                items[(*count)++] = value;
            }
        }
    }
    uint32_t guard, local;
    if (tc_rule_refusal(t, &r, &guard, &local)) {
        if (guard == UINT32_MAX) status = TC_DECIDED_NO_MEMORY;
        goto done;
    }
    if (!append_actor(p, &r)) {
        status = TC_DECIDED_NO_MEMORY;
        goto done;
    }
    p->rule[p->rules - 1].self = once ? 1 : r.takes + 1;
    if (products) tc_rule_spellings(p, products);
    status = TC_DECIDED_ADMITTED;
done:
    free(take);
    free(check);
    return status;
}

/* The plans, names, terms and checks are a single borrow from the new
 * generation. Formation declarations continue to belong to the author. */
static TcDecision prepare(TcReflection *run, TcTerms *terms, ProgramView *v, uint64_t *remaining,
                          bool question) {
    if (!run->count) return TC_DECIDED_ADMITTED;
    /* The ordinary constructor borrows just the growing pools. Return them
     * even if an allocation failed after one of the arrays moved. */
    TcProgram work = {.terms = terms,
        .rule = run->rule, .rules = run->rules, .rule_cap = run->rule_cap,
        .term = run->term, .terms_len = run->terms_len, .term_cap = run->term_cap,
        .name = run->name, .name_len = run->name_len, .name_cap = run->name_cap,
        .check = run->check, .checks_len = run->checks_len, .check_cap = run->check_cap,
        .plan = run->plan, .plan_len = run->plan_len, .plan_cap = run->plan_cap};
    TcProgram *p = &work;
    if (!run->copied) run->fixed = v->rules;
    bool ok = run->copied || copy_prefix(p, v);
    run->copied = true;
    size_t before = p->rules;
    TcDecision status = TC_DECIDED_ADMITTED;
    /* Read equations in the original prefix. Even when the prefix is
     * immutable its arrays can move as new entries are made. */
    ProgramView signature = *v;
    signature.index = NULL;
    for (size_t i = 0; ok && i < run->count; ++i) {
        signature.rule = p->rule; signature.term = p->term;
        signature.check = p->check; signature.name = p->name;
        TcTerm atom = run->pending[i];
        if (!question && terms->scope_head && tc_item(terms, atom, 0) == terms->scope_head) {
            /* The fixed input rules can be lifted under any supplied
             * telescope. A lifted rule can act on more than one term
             * with that shape, so the exact receiver index cannot filter it. */
            signature.rules = run->fixed;
            ok = tc_append_scope_rules(p, &signature, atom);
            if (before != p->rules) run->needs_scan = true;
            continue;
        }
        status = install(p, atom, &signature, remaining, question);
        if (status == TC_DECIDED_ADMITTED && !question)
            tc_memo_replace(&run->seen, run->pending[i], (uint32_t)p->rules);
        ok = status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED;
    }
    run->count = 0;
    if (ok && before != p->rules) {
        if (question || run->full_plans) {
            v->plan = tc_program_plans(p, &v->plan_len);
            ok = v->plan != NULL && v->plan_len != 0;
        } else {
            ok = tc_extend_plans(run, p);
            v->plan = run->planner.word;
            v->plan_len = run->planner.words;
            v->plan_rules = run->plan_rules;
        }
    }
    run->rule = p->rule; run->rules = p->rules; run->rule_cap = p->rule_cap;
    run->term = p->term; run->terms_len = p->terms_len; run->term_cap = p->term_cap;
    run->name = p->name; run->name_len = p->name_len; run->name_cap = p->name_cap;
    run->check = p->check; run->checks_len = p->checks_len; run->check_cap = p->check_cap;
    run->plan = p->plan; run->plan_len = p->plan_len; run->plan_cap = p->plan_cap;
    if (!ok) return status == TC_DECIDED_INTERRUPTED ? status : TC_DECIDED_NO_MEMORY;
    if (before == p->rules) return TC_DECIDED_ADMITTED;
    v->rule = p->rule; v->rules = p->rules;
    v->term = p->term; v->terms = p->terms_len;
    v->check = p->check; v->checks = p->checks_len;
    v->name = p->name;
    v->prepared = NULL; v->prepared_count = 0;
    v->binding_free = false;
    v->contextual |= p->contextual;
    v->stored_contexts |= p->contextual && !question;
    if (v->index) run->index.law = v->index->law;
    v->index = &run->index;
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_reflection_prepare(TcReflection *run, TcTerms *t, ProgramView *v, uint64_t *remaining) {
    return prepare(run, t, v, remaining, false);
}

/* A proof question has an immutable assumption space. The read of each
 * declaration is discharged here, before search, and again on replay. */
TcDecision tc_reflection_question(TcReflection *run, TcTerms *t, ProgramView *v,
                                  const TcTerm *atoms, size_t count, const TcInterpretation *how,
                                  uint64_t *remaining) {
    if (!t->rewrite_head && !t->rewrite_label) return TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < count; ++i) {
        TcTerm a = atoms[i];
        if (!tc_ground(t, a) || !tc_length(t, a)) continue;
        /* The same entry computation as an initial space. In a typed
         * application its operand must be formed even when erased. */
        if (t->node[a].binder_flags & TC_INFO_HAS_APPLICATION) {
            TcDecision status = tc_check_applications(t, v, how, a, remaining);
            if (status != TC_DECIDED_ADMITTED) return status;
            status = tc_closed_value(t, a, &a, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) return status;
        }
        TcTerm h = tc_item(t, a, 0);
        if ((h == t->rewrite_head || h == t->rewrite_label || (t->rewrite_label && v->equations) ||
             tc_binder_tag(t, a) == TC_BINDER_LAMBDA) &&
            !tc_reflection_note(run, a)) return TC_DECIDED_NO_MEMORY;
    }
    return prepare(run, t, v, remaining, true);
}

/* A receiver is code. Its suffix preserves clause order and multiplicity.
 * Keep the prefix at the same scope as the remainder, so matching and
 * substituting the latter use the ordinary scoped solver. A captured
 * suffix is a (clauses ...) value, inert until placed in a receiver. */
TcTerm tc_splice_clauses(TcTerms *t, const TcTerm *items, uint32_t n) {
    TcTerm list = tc_item(t, items[n - 1], 1);
    uint32_t width = tc_length(t, list);
    if (!width || tc_item(t, list, 0) != t->clauses_head) return 0;
    size_t size = (size_t)n - 1 + width - 1;
    TcTerm *joined = size <= UINT32_MAX ? calloc(size, sizeof *joined) : NULL;
    if (!joined) { t->failed = true; return 0; }
    memcpy(joined, items, (n - 1) * sizeof *joined);
    for (uint32_t j = 1; j < width; ++j) joined[n - 2 + j] = tc_item(t, list, j);
    TcTerm result = tc_expression(t, joined, (uint32_t)size);
    free(joined);
    return result;
}

static bool open_sequence(const TcTerms *t, TcTerm value) {
    uint32_t n = tc_length(t, value);
    return n >= 2 && tc_clause_sequence(t, tc_item(t, value, 0)) &&
           tc_clause_rest(t, tc_item(t, value, n - 1));
}

/* Compare equal-length prefixes followed by the two suffix values.
 * Neither side may see a parameter local to the other side. */
static bool align_sequence(TcTerms *t, TcTerm *pattern, TcTerm *subject) {
    uint32_t n = tc_length(t, *pattern), m = tc_length(t, *subject);
    if (m < n - 1 || tc_item(t, *pattern, 0) != tc_item(t, *subject, 0)) return true;
    TcTerm *fields = calloc((size_t)n + m + 1, sizeof *fields);
    if (!fields) { t->failed = true; return false; }
    TcTerm *left = fields, *right = fields + n;
    for (uint32_t i = 0; i < n - 1; ++i) left[i] = tc_item(t, *pattern, i);
    left[n - 1] = tc_item(t, tc_item(t, *pattern, n - 1), 1);
    for (uint32_t i = 0; i < m; ++i) right[i + (i >= n - 1)] = tc_item(t, *subject, i);
    right[n - 1] = tc_symbol(t, "clauses", 7);
    if (right[n - 1]) right[n - 1] = tc_expression(t, right + n - 1, m - n + 2);
    *pattern = tc_expression(t, left, n);
    *subject = right[n - 1] ? tc_expression(t, right, n) : 0;
    free(fields);
    return *pattern && *subject;
}

/* A unary chain ending in a variable or a scoped application can match
 * even a subject with a different head. Pull the chain across the equation.
 * Keep both terms at the same depth, so the existing scoped matcher decides
 * which parameters a solution is allowed to mention. */
static bool flex_chain(const TcTerms *t, TcTerm term) {
    if (tc_ground(t, term)) return false;
    TcTerm first = term;
    while (tc_length(t, term) == 2) {
        TcTerm head = tc_item(t, term, 0);
        if (head != t->quote_head && head != t->drop_head) break;
        term = tc_item(t, term, 1);
    }
    if (first == term) return false;
    TcKind kind = tc_kind(t, term);
    TcBinderTag op = tc_binder_tag(t, term);
    return kind == TC_LOCAL || kind == TC_UNKNOWN || op == TC_BINDER_APPLY || op == TC_BINDER_TEXT;
}

static bool invert(TcTerms *t, TcTerm *pattern, TcTerm *subject) {
    while (tc_length(t, *pattern) == 2) {
        TcTerm h = tc_item(t, *pattern, 0);
        if (h != t->quote_head && h != t->drop_head) break;
        TcTerm inverse = h == t->quote_head ? t->drop_head : t->quote_head;
        if (!inverse) inverse = tc_binding(t, h == t->quote_head ? TC_BINDER_DROP : TC_BINDER_QUOTE);
        if (!inverse) return false;
        *pattern = tc_item(t, *pattern, 1);
        *subject = tc_expression(t, (TcTerm[]){inverse, *subject}, 2);
        if (!*subject) return false;
    }
    return true;
}

bool tc_align_patterns(TcTerms *t, TcTerm *a, TcTerm *b) {
    if (*a == *b || (tc_ground(t, *a) && tc_ground(t, *b))) return true;
    if (flex_chain(t, *a)) return invert(t, a, b);
    if (flex_chain(t, *b)) return invert(t, b, a);
    if (t->clause_patterns) {
        bool left = open_sequence(t, *a), right = open_sequence(t, *b);
        if (left && (!right || tc_length(t, *a) <= tc_length(t, *b))) {
            if (!align_sequence(t, a, b)) return false;
        } else if (right && !align_sequence(t, b, a)) return false;
    }
    uint32_t n = tc_length(t, *a);
    if (!n || n != tc_length(t, *b) || tc_binder_tag(t, *a) != tc_binder_tag(t, *b)) return true;
    TcTerm h = tc_item(t, *a, 0), k = tc_item(t, *b, 0);
    if (h != k && tc_ground(t, h) && tc_ground(t, k)) return true;
    TcTerm *parts = NULL;
    for (uint32_t i = 0; i < n; ++i) {
        TcTerm x = tc_item(t, *a, i), y = tc_item(t, *b, i);
        TcTerm left = x, right = y;
        if (!tc_align_patterns(t, &left, &right)) { free(parts); return false; }
        if (x == left && y == right) continue;
        if (!parts) {
            parts = malloc(2 * (size_t)n * sizeof *parts);
            if (!parts) { t->failed = true; return false; }
            for (uint32_t j = 0; j < n; ++j) {
                parts[j] = tc_item(t, *a, j);
                parts[(size_t)n+j] = tc_item(t, *b, j);
            }
        }
        parts[i] = left;
        parts[(size_t)n+i] = right;
    }
    if (parts) {
        *a = tc_expression(t, parts, n);
        *b = tc_expression(t, parts+n, n);
        free(parts);
    }
    return *a && *b;
}
