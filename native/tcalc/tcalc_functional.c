/* Propose closed, mode-determined root calls in the original presentation.
 * A cache entry is a complete step, including its ordered children. All
 * claims submitted to a caller pass ordinary Transform replay. */
#include "tcalc_functional.h"
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm sort, input, value, witness;
} Answer;

typedef struct {
    uint64_t generation;
    TcTerm *relations;
    size_t count;
    Answer *memo;
    size_t size, capacity;
} Proposals;

struct TcFunctional {
    TcTerms *terms;
    ProgramView program;
    uint32_t *first, *next;
    size_t heads;
    bool indexed;
    Proposals *shared;
};

typedef struct {
    TcTerm sort, input;
    uint32_t rule, position, candidate;
    TcTerm *locals, *children;
    Answer result;
} Call;

typedef struct {
    TcTerms *t;
    const TcFunctional *plan;
    ProgramView view;
    uint64_t fuel;
    Answer *memo;
    size_t size, capacity, hits;
    Call *frames;
    size_t depth, reserved;
    bool failed;
} Attempt;

static TcTerm sym(TcTerms *t, const char *name) {
    return tc_symbol(t, name, strlen(name));
}

static bool rigid(TcTerms *t, TcTerm term) {
    TcKind k = tc_kind(t, term);
    return k == TC_STRING || k == TC_SYMBOL;
}

TcFunctional *tc_functional_prepare(TcTerms *terms, const TcProgram *program) {
    if (!terms || !program) return NULL;
    TcFunctional *f = calloc(1, sizeof *f);
    if (!f) return NULL;
    f->terms = terms;
    ProgramView p = f->program = tc_program_view(program);
    /* At a root with no contextual reductions the head index is exhaustive.
     * Other presentations retain their ordinary search semantics. */
    if (p.equations || p.collections || p.rules >= UINT32_MAX) return f;
    for (size_t i = 0; i < p.ports; i++)
        if (!p.port[i].equational) return f;
    for (size_t i = 0; i < p.rules; i++) {
        const TcStoredRule *r = &p.rule[i];
        if (!r->contextual || r->direction != TC_REWRITE || r->takes != 1 ||
            r->tells || r->makes != 1 || r->check_count || !r->sort ||
            r->target_sort != r->sort) return f;
        TcTerm lhs = p.term[r->terms];
        if (!tc_length(terms, lhs)) return f;
        TcTerm head = tc_item(terms, lhs, 0);
        if (!rigid(terms, head)) return f;
        if (head >= f->heads) f->heads = (size_t)head + 1;
    }
    if (!p.rules) return f;
    f->first = calloc(f->heads, sizeof *f->first);
    f->next = calloc(p.rules, sizeof *f->next);
    if (!f->first || !f->next) { tc_functional_free(f); return NULL; }
    for (size_t i = p.rules; i--;) {
        TcTerm h = tc_item(terms, p.term[p.rule[i].terms], 0);
        f->next[i] = f->first[h];
        f->first[h] = (uint32_t)i + 1;
    }
    f->indexed = true;
    return f;
}

void tc_functional_share(TcFunctional *plan) {
    if (plan && plan->indexed && !plan->shared) plan->shared = calloc(1,sizeof *plan->shared);
}

void tc_functional_free(TcFunctional *plan) {
    if (!plan) return;
    if (plan->shared) {
        free(plan->shared->memo);
        free(plan->shared->relations);
        free(plan->shared);
    }
    free(plan->first);
    free(plan->next);
    free(plan);
}

/* A recycled handle can denote an unrelated term. Relation handles are
 * comparable only in one generation of the same term arena. */
static Proposals *snapshot(const TcFunctional *plan, const TcTerm *tables, size_t count) {
    Proposals *p = plan->shared;
    if (!p || count > SIZE_MAX / sizeof(TcTerm)) return NULL;
    uint64_t generation = plan->terms->collections;
    if (p->generation != generation || p->count != count ||
        (count && memcmp(p->relations,tables,count*sizeof(TcTerm)))) {
        free(p->memo);
        free(p->relations);
        *p = (Proposals){.generation=generation};
        if (count) {
            p->relations = malloc(count*sizeof(TcTerm));
            if (!p->relations) return NULL;
            memcpy(p->relations,tables,count*sizeof(TcTerm));
            p->count = count;
        }
    }
    return p;
}

static size_t hash_call(TcTerm sort, TcTerm input) {
    uint64_t key = ((uint64_t)sort << 32) | input;
    key = (key ^ (key >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    key = (key ^ (key >> 27)) * UINT64_C(0x94d049bb133111eb);
    return (size_t)(key ^ (key >> 31));
}

static Answer *slot(Attempt *a, TcTerm sort, TcTerm input) {
    size_t i = hash_call(sort, input) & (a->capacity - 1);
    while (a->memo[i].input && (a->memo[i].input != input || a->memo[i].sort != sort))
        i = (i + 1) & (a->capacity - 1);
    return &a->memo[i];
}

static bool reserve(Attempt *a) {
    if (a->size + a->depth + 1 < a->capacity / 2) return true;
    size_t cap = a->capacity ? 2 * a->capacity : 64;
    if (cap <= a->capacity || cap > SIZE_MAX / sizeof(Answer)) return false;
    Answer *old = a->memo;
    Answer *table = calloc(cap, sizeof *table);
    if (!table) return false;
    size_t n = a->capacity;
    a->memo = table;
    a->capacity = cap;
    for (size_t i = 0; i < n; i++)
        if (old[i].input) *slot(a, old[i].sort, old[i].input) = old[i];
    free(old);
    return true;
}

/* Match only rigid portions of a rule. A local may stand for a whole
 * abstraction. A match which requires opening it goes to the scoped cursor. */
typedef enum { DIFFERENT, INSTANCE, GENERAL } Match;
static Match match(Attempt *a, TcTerm pattern, TcTerm actual, TcTerm *local) {
    if (!a->fuel) return GENERAL;
    --a->fuel;
    TcTerms *t = a->t;
    if (tc_kind(t, pattern) == TC_LOCAL) {
        uint32_t i = tc_index(t, pattern);
        if (!local[i]) local[i] = actual;
        return local[i] == actual ? INSTANCE : DIFFERENT;
    }
    if (tc_has_binding(t, pattern)) return GENERAL;
    if (tc_ground(t, pattern)) return pattern == actual ? INSTANCE : DIFFERENT;
    uint32_t n = tc_length(t, pattern);
    if (!n || n != tc_length(t, actual)) return DIFFERENT;
    for (uint32_t i = 0; i < n; i++) {
        Match m = match(a, tc_item(t, pattern, i), tc_item(t, actual, i), local);
        if (m != INSTANCE) return m;
    }
    return INSTANCE;
}

static TcTerm instance(Attempt *a, TcTerm term, const TcTerm *local) {
    TcTerms *t = a->t;
    if (!a->fuel) return 0;
    --a->fuel;
    if (tc_kind(t, term) == TC_LOCAL) return local[tc_index(t, term)];
    if (tc_has_binding(t, term)) return 0;
    if (tc_ground(t, term)) return term;
    uint32_t n = tc_length(t, term);
    if (!n) return 0;
    TcTerm small[12], *xs = n <= 12 ? small : calloc(n, sizeof *xs);
    if (!xs) { a->failed = true; return 0; }
    TcTerm v = 0;
    for (uint32_t i = 0; i < n; i++)
        if (!(xs[i] = instance(a, tc_item(t, term, i), local))) goto done;
    v = tc_expression(t, xs, n);
done:
    if (xs != small) free(xs);
    return v;
}

static TcTerm category(Attempt *a, TcTerm term, const TcTerm *local) {
    TcTerm value = instance(a, term, local);
    return value ? tc_sort_value(a->t, value) : 0;
}

/* Alternatives may have identical heads but disjoint premise outputs.
 * Every potentially applicable branch must be accounted for. */
static bool push(Attempt *a, TcTerm sort, TcTerm input) {
    if (!tc_length(a->t, input)) return false;
    TcTerm h = tc_item(a->t, input, 0);
    if (h >= a->plan->heads) return false;
    if (a->depth == a->reserved) {
        size_t n = a->depth ? 2 * a->depth : 32;
        if (n <= a->depth || n > SIZE_MAX / sizeof(Call)) return false;
        Call *frames = realloc(a->frames, n * sizeof *frames);
        if (!frames) { a->failed = true; return false; }
        a->reserved = n;
        a->frames = frames;
    }
    /* A pending entry prevents a cyclic premise from growing the
     * stack until the work limit. Only the general cursor can decide it. */
    if (!reserve(a)) { a->failed = true; return false; }
    *slot(a, sort, input) = (Answer){.sort = sort, .input = input};
    Call *c = &a->frames[a->depth++];
    *c = (Call){.sort = sort, .input = input, .candidate = a->plan->first[h]};
    return true;
}

static bool advance(Attempt *a, Call *c) {
    free(c->locals);
    c->locals = NULL;
    c->position = 0;
    while (c->candidate) {
        uint32_t k = c->candidate;
        c->candidate = a->plan->next[k-1];
        const TcStoredRule *r = &a->view.rule[k-1];
        TcTerm lhs = a->view.term[r->terms];
        if (!tc_has_binding(a->t,lhs) && tc_length(a->t,lhs) > 1) {
            TcTerm pattern = tc_item(a->t,lhs,1);
            if (tc_length(a->t,pattern)) {
                TcTerm key = tc_item(a->t,pattern,0);
                if (rigid(a->t,key)) {
                    if (!a->fuel) return false;
                    --a->fuel;
                    if (tc_length(a->t,c->input) < 2) continue;
                    TcTerm input = tc_item(a->t,c->input,1);
                    if (!tc_length(a->t,input) || tc_item(a->t,input,0) != key) continue;
                }
            }
        }
        TcTerm *bindings = calloc((size_t)r->locals + r->reads + 1, sizeof *bindings);
        if (!bindings) { a->failed = true; return false; }
        Match m = match(a, a->view.term[r->terms], c->input, bindings);
        if (m == DIFFERENT) { free(bindings); continue; }
        if (m == GENERAL) { free(bindings); return false; }
        TcTerm s = category(a, r->sort, bindings);
        if (!s) { free(bindings); return false; }
        if (s != c->sort) { free(bindings); continue; }
        c->locals = bindings;
        c->children = bindings + r->locals;
        c->rule = k-1;
        break;
    }
    return true;
}

/* Finite host facts preserve argument occurrence order. Missing and
 * ambiguous lookups give no shortcut, including under repeated locals. */
static TcTerm fact(Attempt *a, Call *c, TcTerm request) {
    TcTerms *t = a->t;
    TcTerm name = tc_item(t, request, 1), sorts = tc_item(t, request, 2);
    TcTerm table = tc_relation_table(t, &a->view, name, sorts);
    if (!table || !tc_form_head(t, table, "relation-table")) return 0;
    size_t count = a->view.rule[c->rule].locals;
    TcTerm *local = calloc(count + 1, sizeof *local);
    if (!local) { a->failed = true; return 0; }
    TcTerm found = 0;
    uint32_t n = tc_length(t, request);
    for (uint32_t at = 3; at < tc_length(t, table); at++) {
        TcTerm tuple = tc_item(t, table, at);
        if (n < 3 || tc_length(t, tuple) != n-2 || !a->fuel) { found = 0; break; }
        --a->fuel;
        memcpy(local, c->locals, count * sizeof *local);
        Match status = INSTANCE;
        for (uint32_t j = 3; j < n && status == INSTANCE; j++)
            status = match(a, tc_item(t, request, j), tc_item(t, tuple, j-2), local);
        if (status == GENERAL || (status == INSTANCE && found && found != tuple)) { found = 0; break; }
        if (status == INSTANCE) found = tuple;
    }
    free(local);
    if (!found) return 0;
    for (uint32_t j = 3; j < n; j++)
        if (match(a, tc_item(t, request, j), tc_item(t, found, j-2), c->locals) != INSTANCE) return 0;
    TcTerm fields[] = {sym(t, "fact"), name, sorts, found};
    return tc_expression(t, fields, 4);
}

static bool propose(Attempt *a, TcTerm sort, TcTerm input, Answer *answer) {
    if (a->capacity && a->fuel) {
        Answer *saved = slot(a,sort,input);
        if (saved->value) {
            --a->fuel;
            ++a->hits;
            *answer = *saved;
            return true;
        }
    }
    if (!push(a, sort, input)) return false;
    TcTerms *t = a->t;
    while (a->depth && a->fuel) {
        --a->fuel;
        Call *c = &a->frames[a->depth-1];
        if (!c->locals && !advance(a, c)) return false;
        if (!c->locals) {
            if (!c->result.value) return false;
            *answer = c->result;
            *slot(a, c->sort, c->input) = *answer;
            ++a->size;
            --a->depth;
            continue;
        }
        const TcStoredRule *r = &a->view.rule[c->rule];
        if (c->position < r->reads) {
            TcTerm p = a->view.term[r->terms + 1 + c->position];
            TcTerm evidence = 0;
            if (tc_form_head(t, p, "step") && tc_length(t, p) == 4) {
                TcTerm s = category(a, tc_item(t, p, 1), c->locals);
                TcTerm x = instance(a, tc_item(t, p, 2), c->locals);
                if (!s || !x) return false;
                Answer *child = slot(a, s, x);
                if (!child->input) {
                    if (!push(a, s, x)) return false;
                    continue;
                }
                if (!child->value) return false;
                Match m = match(a, tc_item(t, p, 3), child->value, c->locals);
                if (m == GENERAL) return false;
                ++a->hits;
                if (m == DIFFERENT) {
                    free(c->locals);
                    c->locals = NULL;
                    continue;
                }
                TcTerm fields[] = {sym(t, "step"), s, x, child->value, child->witness};
                evidence = tc_expression(t, fields, 5);
            } else if (tc_form_head(t, p, "relation") && tc_length(t, p) >= 3)
                evidence = fact(a, c, p);
            if (!evidence) return false;
            c->children[++c->position] = evidence;
            continue;
        }
        TcTerm end = instance(a, a->view.term[r->terms + 1 + r->reads], c->locals);
        if (!end || (c->result.value && c->result.value != end)) return false;
        c->children[0] = sym(t, "premises");
        TcTerm premises = r->reads ? tc_expression(t, c->children, r->reads+1) : 0;
        if (r->reads && !premises) return false;
        TcContextMove move = {.value = end, .rule = c->rule, .premises = premises};
        TcTerm edge = tc_witness_edge(t, &a->view, move, NULL);
        if (!edge) return false;
        TcTerm fields[] = {sym(t, "witness"), edge};
        TcTerm witness = tc_expression(t, fields, 2);
        if (!witness) return false;
        c->result = (Answer){c->sort, c->input, end, witness};
        free(c->locals);
        c->locals = NULL;
    }
    return !a->depth;
}

static TcCallStatus outcome(TcDecision d) {
    if (d == TC_DECIDED_INTERRUPTED) return TC_CALL_UNFINISHED;
    if (d == TC_DECIDED_DECLINED) return TC_CALL_UNRESOLVED;
    return d == TC_DECIDED_ADMITTED ? TC_CALL_CHECKED : TC_CALL_FAILED;
}

/* Exhaust the endpoint cursor before claiming uniqueness. In particular,
 * two paths to one value and two different values have different meanings. */
static TcCallStatus search(TcTerms *t, ProgramView *view, const TcInterpretation *how,
                           TcGoal goal, uint64_t *fuel, TcCheckedCall *out) {
    TcProofCursor *cursor = NULL;
    TcDecision d = tc_proof_cursor_open(t, view, how, goal, (TcOpenScope){0}, fuel, &cursor);
    if (d != TC_DECIDED_ADMITTED) return outcome(d);
    TcCallStatus status = TC_CALL_UNRESOLVED;
    for (;;) {
        if (!*fuel) { status = TC_CALL_UNFINISHED; break; }
        TcProofAnswer answer = tc_proof_cursor_next(cursor, fuel);
        if (answer.status != TC_DECIDED_ADMITTED && answer.status != TC_DECIDED_DECLINED) {
            status = outcome(answer.status);
            break;
        }
        if (answer.value) {
            if (out->value && out->value != answer.value) { status = TC_CALL_AMBIGUOUS; break; }
            out->value = answer.value;
            out->claim = answer.claim;
            status = TC_CALL_CHECKED;
        }
        if (!answer.more) break;
    }
    tc_proof_cursor_free(cursor);
    return status;
}

TcCheckedCall tc_functional_call(const TcFunctional *plan, const TcInterpretation *how,
                                 const TcTerm *relations, size_t count,
                                 TcTerm sort, TcTerm input, uint64_t *remaining) {
    TcCheckedCall out = {.status = TC_CALL_FAILED};
    if (!plan || !how || !remaining || !tc_ground(plan->terms, sort) ||
        !tc_ground(plan->terms, input) || (count && (!relations || plan->program.relations))) return out;
    TcTerms *t = plan->terms;
    ProgramView view = plan->program;
    if (count) {
        view.relation = relations;
        view.relations = count;
        /* Rows often share almost all their subterms. Formation is
         * reusable only inside this immutable set of relations. */
        TcTermMemo sorts = {0};
        TcFormationTable facts = {.sort = &sorts, .count = t->nodes};
        view.formed = &facts;
        for (size_t i = 0; i < count; ++i) {
            TcDecision valid = tc_check_relation_definition(t, &view, relations[i], remaining);
            if (valid != TC_DECIDED_ADMITTED || !tc_ground(t, relations[i])) {
                out.status = valid == TC_DECIDED_INTERRUPTED ? TC_CALL_UNFINISHED : TC_CALL_FAILED;
                free(sorts.slots);
                return out;
            }
            if (tc_relation_table(t, &view, tc_item(t, relations[i], 1),
                                  tc_item(t, relations[i], 2)) != relations[i]) {
                free(sorts.slots);
                return out;
            }
        }
        free(sorts.slots);
        view.formed = plan->program.formed;
    }
    TcGoal goal = {.sort = sort, .target_sort = sort, .source = input, .step = true};
    if (plan->indexed && how->internal == TC_INTERNAL_PRESENTATION) {
        /* Reserve at least half the allowance for the ordinary cursor if
         * a mode is insufficient, including recursion with no progress. */
        Attempt a = {.plan = plan, .view = view, .t = t, .fuel = *remaining / 2};
        Proposals *prior = snapshot(plan, relations, count);
        if (prior) {
            a.memo = prior->memo;
            a.size = prior->size;
            a.capacity = prior->capacity;
            prior->memo = NULL;
            prior->size = prior->capacity = 0;
        }
        size_t initial = a.size;
        uint64_t allowance = a.fuel;
        Answer answer;
        bool proposed = propose(&a, sort, input, &answer);
        *remaining -= allowance - a.fuel;
        out.calls = a.size - initial;
        size_t children = out.calls ? out.calls - 1 : 0;
        out.hits = a.hits >= children ? a.hits - children : 0;
        for (size_t i = 0; i < a.depth; i++) free(a.frames[i].locals);
        free(a.frames);
        if (a.failed) { free(a.memo); return out; }
        if (proposed) {
            goal.target = answer.value;
            TcTerm claim = tc_close_proof_claim(t, goal, (TcOpenScope){0}, answer.witness);
            if (!claim) { free(a.memo); return out; }
            TcDecision d = tc_check_proof_claim(t, &view, how, claim, remaining, NULL, false);
            if (d == TC_DECIDED_ADMITTED) {
                if (prior && prior->generation == t->collections) {
                    prior->memo = a.memo;
                    prior->size = a.size;
                    prior->capacity = a.capacity;
                } else free(a.memo);
                out.status = TC_CALL_CHECKED;
                out.value = answer.value;
                out.claim = claim;
                return out;
            }
            if (d != TC_DECIDED_DECLINED) { free(a.memo); out.status = outcome(d); return out; }
            goal.target = 0;
        }
        /* A failed attempt can contain unfinished frames. */
        free(a.memo);
    }
    out.searched = true;
    out.status = search(t, &view, how, goal, remaining, &out);
    if (out.status == TC_CALL_CHECKED)
        out.status = outcome(tc_check_proof_claim(t, &view, how, out.claim, remaining, NULL, false));
    if (out.status != TC_CALL_CHECKED) out.value = out.claim = 0;
    return out;
}
