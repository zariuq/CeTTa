#include "internal.h"
#include <assert.h>

Goal *pl_goal(Pl *p, Op op, Term *t, Goal *rest, Handler *handler, size_t cut) {
    Goal *g = pl_raw(p->heap, sizeof(*g));
    g->op = op;
    g->term = t;
    g->next = rest;
    g->handler = handler;
    g->cut = cut;
    return g;
}
static Goal *invoke(Pl *p, Term *t, Goal *rest, Handler *h, size_t cut) {
    return pl_goal(p, pl_opcode(t), t, rest, h, cut);
}
static Goal *meta(Pl *p, Term *target, Goal *rest, Handler *h, size_t cut) {
    return pl_goal(p, META, unary(p, "call", target), rest, h, cut);
}
static Goal *execute(Pl *p, Code *code, Term **slots, Goal *rest, Handler *h, size_t cut) {
    if (code->op == SUCCEED)
        return rest;
    if (code->op == BOTH || code->op == EITHER || code->op == IF || code->op == ARITHMETIC ||
        pl_binary_term_op(code->op)) {
        Goal *g = pl_goal(p, code->op, NULL, rest, h, cut);
        g->compiled.code = code;
        g->compiled.slots = slots;
        g->compiled.frame = NULL;
        return g;
    }
    return pl_goal(p, code->op, pl_instance(p, code->term, slots), rest, h, cut);
}
/* Convert only the unfinished instruction spine. A choice can still
 * point at any suffix of the old spine, which must stay immutable. */
Goal *pl_cell_goals(Pl *p, Goal *first) {
    Goal *result = NULL, **tail = &result;
    for (Goal *g = first; g; g = g->next) {
        if (g->op == ENTER_ATOMS || g->op == ARITHMETIC || g->op == BOTH || g->op == IF ||
            g->op == EITHER) {
            *tail = g->compiled.code ? execute(p, g->compiled.code, g->compiled.frame->cells, NULL,
                                               g->handler, g->cut)
                                     : invoke(p, g->compiled.imported, NULL, g->handler, g->cut);
        } else {
            assert(g->op == CUT || g->op == COMMIT || g->op == REJECT || g->op == FAIL ||
                   g->op == SUCCEED);
            *tail = pl_goal(p, g->op, NULL, NULL, g->handler, g->cut);
        }
        if (*tail)
            tail = &(*tail)->next;
    }
    return result;
}
static Goal *child(Pl *p, Goal *g, bool right, Goal *next, size_t cut) {
    if (g->term)
        return invoke(p, raw_arg(g->term, right), next, g->handler, cut);
    Code *code = g->compiled.code;
    if (!code)
        return pl_syntax_goal(p, g->compiled.syntax->expr.elems[1 + right], next, cut);
    if (g->compiled.frame)
        return pl_shared_code(p, right ? code->right : code->left, g->compiled.frame, next, cut);
    return execute(p, right ? code->right : code->left, g->compiled.slots, next, g->handler, cut);
}
void pl_choice(Pl *p, Goal *resume) {
    if (p->run.scan && p->run.projection)
        resume = pl_scan_save(p, resume);
    Choice c = {mark(p), resume};
    PUSH(p->run.choices, p->run.depth, p->run.capacity, c);
}
/* A retry has just restored and popped its choice. Advance its cursor
 * in place before allocating or binding anything for the next answer. */
Goal *pl_alternative(Pl *p, Goal *g, Op op, size_t cut) {
    if (g->op == op) {
        assert(p->run.depth < p->run.capacity && p->run.choices[p->run.depth].resume == g);
        assert(p->run.choices[p->run.depth].mark.trail == p->run.trailed &&
               p->run.choices[p->run.depth].mark.heap.live_bytes == p->heap->live_bytes);
        p->run.depth++;
        return g;
    }
    Goal *retry = pl_goal(p, op, g->term, g->next, g->handler, cut);
    pl_choice(p, retry);
    return retry;
}

void pl_retry(Pl *p, Goal *current, uint64_t pos, void *data) {
    Goal *retry = pl_alternative(p, current, RETRY_BUILTIN, current->cut);
    retry->retry.pos = pos;
    retry->retry.data = data;
}
/* An environment query enumerates the set at entry. Later changes are
 * visible to a new call. A retry holds only immutable terms, with shared
 * variables in the arguments enforced by ordinary unification. */
struct PlRow {
    Row *next;
    Term *values[3];
};
void pl_add_row(Pl *p, Rows *rows, Term *a, Term *b, Term *c) {
    Row *row = pl_raw(p->heap, sizeof(*row));
    *row = (Row){NULL, {a, b, c}};
    if (rows->last)
        rows->last->next = row;
    else
        rows->first = row;
    rows->last = row;
}
static bool next_row(Pl *p, Goal *g, Row *row) {
    if (!row)
        return false;
    if (row->next)
        pl_alternative(p, g, NEXT_ROW, g->cut)->row = row->next;
    Term *call = deref(g->term);
    for (unsigned i = 0; i < pl_arity(call); i++)
        if (!unify(p, raw_arg(call, i), row->values[i]))
            return false;
    return true;
}
bool pl_rows(Pl *p, Goal *g, Rows rows) {
    return next_row(p, g, rows.first);
}

static bool backtrack(Pl *p) {
    if (!p->run.depth)
        return false;
    Choice *c = &p->run.choices[--p->run.depth];
    pl_reset(p, c->mark);
    p->run.todo =
        c->resume && c->resume->op == RESTORE_ATOMS ? pl_scan_restore(p, c->resume) : c->resume;
    return true;
}
static bool dispatch_clause(Pl *p, Goal *g, Cursor cursor, size_t cut) {
    Clause *c = pl_take(&cursor);
    if (!c)
        return false;
    Cursor probe = cursor;
    if (pl_take(&probe))
        pl_alternative(p, g, TRY_CLAUSE, cut)->cursor = cursor;
    Term **slots;
    if (!pl_match_head(p, c, g->term, &slots))
        return false;
    /* step already installed the continuation. A fact has no body. */
    if (c->code != &p->fact)
        p->run.todo = execute(p, c->code, slots, g->next, g->handler, cut);
    return true;
}

/* A catch frame belongs to the protected goals, never to the continuation
 * reached on their success. A later retry restores the frame with the goal. */
static bool handle(Pl *p, Handler *h) {
    if (!h)
        return false;
    ArenaMark saved = arena_mark(p->saved);
    bool memory = p->error == p->memory_error;
    Term *packet = memory ? p->memory_error : pl_copy(p, p->saved, p->error, false);
    p->error = NULL;
    for (; h; h = h->outer) {
        p->run.memory_handler = h->outer;
        if (memory)
            p->error = packet;
        pl_prune(p, h->depth);
        p->error = NULL;
        pl_reset(p, h->mark);
        if (memory)
            arena_release_spare(p->heap, 0);
        /* Even the permanent error must enter the heap through a copy.
         * A later evacuation can forward any cell bound to the catcher. */
        Term *ball = pl_copy(p, p->heap, packet, false);
        if (unify(p, h->pattern, ball)) {
            arena_reset(p->saved, saved);
            p->run.todo = meta(p, h->recovery, h->rest, h->outer, h->depth);
            return true;
        }
    }
    p->error = packet;
    return false;
}

static bool branch(Pl *p, Goal *g, Goal *otherwise) {
    size_t before = p->run.depth;
    if (otherwise)
        pl_choice(p, otherwise);
    Goal *then = child(p, g, true, g->next, g->cut);
    Goal *commit = pl_goal(p, COMMIT, NULL, then, g->handler, before);
    p->run.todo = child(p, g, false, commit, p->run.depth);
    return true;
}
static Goal *called(Pl *p, Goal *g, Term *term, Goal *rest) {
    if (term)
        return invoke(p, term, rest, g->handler, p->run.depth);
    Goal *target = g->target;
    target->next = rest;
    target->cut = p->run.depth;
    return target;
}
/* Neither an arithmetic instruction nor a conjunction pushes a
 * choice. When the allowance covers both transitions, the remainder
 * can stay in the code tree until we reach an observable boundary. */
static bool arithmetic_prefix(Pl *p, Goal *g, int64_t *budget) {
    Code *code = g->compiled.code;
    PlFrame *frame = g->compiled.frame;
    Term **slots = frame ? NULL : g->compiled.slots;
    for (;;) {
        /* The caller has already charged the conjunction. */
        ++p->run.steps;
        if (*budget > 0)
            --*budget;
        Term *t = code->left->term;
        if (!(frame ? pl_frame_arithmetic(p, t, frame) : pl_arithmetic(p, t, slots)))
            return false;
        code = code->right;
        if (code->op != BOTH || code->left->op != ARITHMETIC || (*budget >= 0 && *budget < 2))
            break;
        ++p->run.steps;
        if (*budget > 0)
            --*budget;
    }
    p->run.todo = frame ? pl_shared_code(p, code, frame, g->next, g->cut)
                        : execute(p, code, slots, g->next, g->handler, g->cut);
    return true;
}
static bool step(Pl *p, Goal *g, int64_t *budget) {
    Term *t = g->term ? deref(g->term) : NULL;
    p->run.todo = g->next;
    switch (g->op) {
    case BOTH: {
        if (!t && g->compiled.code && g->compiled.code->left->op == ARITHMETIC && *budget)
            return arithmetic_prefix(p, g, budget);
        Goal *right = child(p, g, true, g->next, g->cut);
        p->run.todo = child(p, g, false, right, g->cut);
        return true;
    }
    case EITHER: {
        Goal *right = child(p, g, true, g->next, g->cut);
        Goal *left = child(p, g, false, g->next, g->cut);
        /* Compiling true returns the continuation itself. A subsequent
         * if-then belongs to both branches, even if the left is empty. */
        if (left && left != g->next && left->op == IF) {
            if (!right)
                right = pl_goal(p, SUCCEED, NULL, g->next, g->handler, g->cut);
            return branch(p, left, right);
        }
        pl_choice(p, right);
        p->run.todo = left;
        return true;
    }
    case IF: return branch(p, g, NULL);
    case COMMIT:
    case CUT: pl_prune(p, g->cut); return true;
    case NEGATE: {
        Term *target = t ? pl_goal_term(p, arg(t, 0)) : NULL;
        if (t && !target)
            return false;
        size_t depth = p->run.depth;
        pl_choice(p, g->next);
        Goal *no = pl_goal(p, REJECT, NULL, NULL, g->handler, depth);
        p->run.todo = called(p, g, target, no);
        return true;
    }
    case REJECT: pl_prune(p, g->cut); return false;
    case FAIL: return false;
    case SUCCEED: return true;
    case META: {
        Term *target = NULL;
        p->context = "call";
        p->context_arity = 1;
        if (t) {
            target = pl_tag(g->term) == VARIABLE ? t : arg(t, 0);
            if (pl_tag(target) == VARIABLE)
                return pl_instantiation(p);
            target = pl_goal_term(p, target);
            if (!target)
                return false;
        }
        p->run.todo = called(p, g, target, g->next);
        return true;
    }
    case CATCH_GOAL: {
        Handler *h = pl_alloc(p->heap, sizeof(*h));
        h->outer = g->handler;
        h->pattern = raw_arg(t, 1);
        h->recovery = raw_arg(t, 2);
        h->rest = g->next;
        h->depth = p->run.depth;
        h->mark = mark(p);
        p->run.todo = meta(p, raw_arg(t, 0), g->next, h, p->run.depth);
        return true;
    }
    case THROW_GOAL:
        p->context = "throw";
        p->context_arity = 1;
        if (pl_tag(arg(t, 0)) == VARIABLE)
            return pl_instantiation(p);
        p->error = arg(t, 0);
        return false;
    case UNIFY:
    case CHECK_UNIFY:
    case REFUTE_UNIFY:
    case IDENTICAL:
    case DISTINCT:
    case COPY_TERM: {
        /* Compiled operands read directly from the activation. A dynamic
         * call already owns the corresponding argument terms. */
        Term *root = t ? t : g->compiled.code->term;
        p->context = pl_name(root);
        p->context_arity = 2;
        Term *a = t ? arg(t, 0) : pl_instance(p, raw_arg(root, 0), g->compiled.slots);
        Term *b = t ? arg(t, 1) : pl_instance(p, raw_arg(root, 1), g->compiled.slots);
        if (g->op == REFUTE_UNIFY) {
            Mark m = mark(p);
            bool ok = unify(p, a, b);
            pl_reset(p, m);
            return !ok;
        }
        if (g->op == IDENTICAL || g->op == DISTINCT)
            return (pl_compare(p, a, b) == 0) == (g->op == IDENTICAL);
        if (g->op == COPY_TERM)
            return unify(p, b, pl_copy(p, p->heap, a, false));
        return pl_unify(p, a, b, g->op == CHECK_UNIFY);
    }
    case ARITHMETIC:
        if (!t && g->compiled.frame)
            return pl_frame_arithmetic(p, g->compiled.code->term, g->compiled.frame);
        return t ? pl_arithmetic(p, t, NULL)
                 : pl_arithmetic(p, g->compiled.code->term, g->compiled.slots);
    case MATCH_ATOMS: return pl_scan_step(p, g);
    case ENTER_ATOMS:
    case RESTORE_ATOMS: abort();
    case TRY_CLAUSE: return dispatch_clause(p, g, g->cursor, g->cut);
    case COLLECT:
    case FINISH_BAG:
    case SAVE_SOLUTION:
    case TRY_BAG: return pl_collection(p, g);
    case NEXT_ROW: return next_row(p, g, g->row);
    case RETRY_BUILTIN:
    case CALL: {
        if (pl_tag(t) != FUNCTOR)
            return pl_type(p, "callable", t);
        p->context = pl_name(t);
        p->context_arity = pl_arity(t);
        Pred *pred = pl_pred(p, pl_name(t), pl_arity(t), false);
        if (pred && pred->defined)
            return dispatch_clause(p, g, pl_cursor(p, pred, t), p->run.depth);
        bool found = false;
        bool ok = pl_builtin(p, g, &found);
        if (!found && !p->error && p->extension)
            ok = p->extension(p, g, &found);
        if (found || p->error)
            return ok;
        if (!strcmp(p->unknown, "warning"))
            fprintf(p->err, "warning: unknown predicate %s/%u\n", pl_name(t), pl_arity(t));
        if (strcmp(p->unknown, "error"))
            return false;
        return pl_error(p, "existence_error", "procedure",
                        pl_indicator(p, pl_name(t), pl_arity(t)));
    }
    }
    abort();
}
void pl_prepare(Pl *p) {
    p->active = true;
    p->run.yielded = p->run.finished = p->run.failed = false;
    pl_prune(p, 0);
    p->run.steps = 0;
    p->run.memory_handler = NULL;
    p->error = NULL;
    p->load_mark = (Mark){0};
    p->collect_after = 1u << 20;
}
void pl_begin(Pl *p, Term *query) {
    pl_prepare(p);
    Term *goal = pl_goal_term(p, query);
    p->run.todo = goal ? invoke(p, goal, NULL, NULL, 0) : NULL;
}
static PlStatus advance(Pl *p, int64_t budget) {
    if (p->halt)
        return PL_HALT;
    if (p->error)
        return PL_EXCEPTION;
    if (p->run.finished || !p->active)
        return PL_DONE;
    if (!budget)
        return PL_PENDING;
    if (p->run.yielded) {
        p->run.yielded = false;
        p->run.failed = true;
    }
    for (;;) {
        if (p->run.failed) {
            if (!backtrack(p)) {
                p->run.finished = true;
                return PL_DONE;
            }
            p->run.failed = false;
        }
        Goal *current = p->run.todo;
        if (!current) {
            if (p->run.scan && p->run.vars.len)
                pl_scan_readout(p);
            p->run.yielded = true;
            return PL_ANSWER;
        }
        if (!budget)
            return PL_PENDING;
        if (budget > 0)
            budget--;
        p->run.steps++;
        p->run.memory_handler = current->handler;
        if (current->op == ENTER_ATOMS)
            current = pl_scan_prepare(p, current);
        if (current->op == CALL && (p->heap->live_bytes > p->collect_after || pl_reclaim_due(p)))
            current = pl_compact_tail(p, current);
        Handler *scope = current->handler;
        if (!step(p, current, &budget)) {
            if (p->error) {
                bool thrown =
                    current->op == THROW_GOAL && pl_tag(arg(current->term, 0)) != VARIABLE;
                if (!handle(p, scope)) {
                    /* Only an explicit ball escaping every catch becomes a
                     * system error. Preserve the ball for the host diagnostic. */
                    if (thrown)
                        p->error = binary(p, "error", atom(p, "system_error"),
                                          unary(p, "uncaught", p->error));
                    p->run.finished = true;
                    return PL_EXCEPTION;
                }
            } else
                p->run.failed = true;
        }
        if (p->halt)
            return PL_HALT;
    }
}

static PlStatus resume(Pl *p, int64_t budget) {
    if (!p->active || p->halt || p->error || p->run.finished || !budget)
        return advance(p, budget);
    /* Keep one C recovery boundary per host call, outside the dispatch
     * loop. The transition that ran out of space has spent its fuel. */
    PlGuard guard;
    Vars names = p->run.vars;
    uint64_t before = p->run.steps;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        p->run.vars = names;
        pl_memory_fault(p, &guard);
        if (!handle(p, p->run.memory_handler)) {
            p->run.finished = true;
            pl_leave(&guard);
            return PL_EXCEPTION;
        }
    }
    if (p->run.scan && !p->run.steps && !pl_scan_enter(p)) {
        p->run.finished = true;
        if (!p->error)
            p->error = p->memory_error;
    }
    PlStatus status = advance(p, budget < 0 ? budget : budget - (int64_t)(p->run.steps - before));
    pl_leave(&guard);
    return status;
}

PlStatus cetta_prolog_next(Pl *p, int64_t budget) {
    if (p->suspended)
        return PL_PENDING;
    if (!p->run.scan || g_symbols == p->symbols)
        return resume(p, budget);
    CettaTermDomainScope scope = {0};
    if (!cetta_term_domain_enter(p->domain, &scope)) {
        p->error = p->memory_error;
        return PL_EXCEPTION;
    }
    PlStatus result = resume(p, budget);
    cetta_term_domain_leave(&scope);
    return result;
}
