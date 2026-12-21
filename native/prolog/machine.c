#include "activation.h"
#include <assert.h>

static Goal *invoke(Pl *p, Term *t, Goal *rest, Handler *h, size_t cut) {
    return pl_goal(p, pl_opcode(p, t), t, rest, h, cut);
}
static Goal *meta(Pl *p, Term *target, Goal *rest, Handler *h, size_t cut) {
    return pl_goal(p, META, unary(p, "call", target), rest, h, cut);
}
static Goal *execute(Pl *p, Code *code, Term **slots, Goal *rest, Handler *h, size_t cut) {
    if (code->op == SUCCEED)
        return rest;
    if (pl_branch(code->op) || code->op == ARITHMETIC || pl_binary_term_op(code->op)) {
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
        if (g->op == ENTER_ATOMS || g->op == ARITHMETIC || pl_branch(g->op)) {
            *tail = g->compiled.code ? execute(p, g->compiled.code, g->compiled.frame->cells, NULL,
                                               g->handler, g->cut)
                                     : invoke(p, g->compiled.imported, NULL, g->handler, g->cut);
        } else if (g->op == SAVE_SOLUTION || g->op == TABLE_SAVE || g->op == TABLE_JOIN) {
            *tail = pl_goal(p, g->op, g->imported_capture, NULL, g->handler, g->cut);
            if (g->op == SAVE_SOLUTION)
                (*tail)->collector = g->collector;
        } else {
            assert(g->op == CUT || g->op == COMMIT || g->op == PRUNE_ELSE || g->op == REJECT ||
                   g->op == FAIL || g->op == SUCCEED);
            *tail = pl_goal(p, g->op, NULL, NULL, g->handler, g->cut);
        }
        if (*tail) {
            (*tail)->conditional = g->conditional;
            tail = &(*tail)->next;
        }
    }
    return result;
}
static Goal *child_goal(Pl *p, Goal *g, bool right, Goal *next, size_t cut) {
    if (g->term)
        return invoke(p, raw_arg(g->term, right), next, g->handler, cut);
    Code *code = g->compiled.code;
    if (!code)
        return pl_syntax_goal(p, g->compiled.syntax->expr.elems[1 + right], next, cut);
    if (g->compiled.frame)
        return pl_shared_code(p, right ? code->right : code->left, g->compiled.frame, next, cut);
    return execute(p, right ? code->right : code->left, g->compiled.slots, next, g->handler, cut);
}
static Goal *child(Pl *p, Goal *g, bool right, Goal *next, size_t cut) {
    Goal *result = child_goal(p, g, right, next, cut);
    if (result && result != next)
        result->conditional = g->conditional || (!right && (g->op == IF || g->op == SOFT_IF));
    return result;
}
void pl_choice(Pl *p, Goal *resume) {
    if (p->run.scan && p->run.projection)
        resume = pl_scan_save(p, resume);
    if (p->run.depth == p->run.capacity)
        p->run.choices = pl_grow(p->run.choices, &p->run.capacity, sizeof(Choice), false);
    Choice *next = &p->run.choices[p->run.depth++];
    next->mark = mark(p);
    next->resume = resume;
}
/* A retry has just restored and popped its choice. Advance its cursor
 * in place before allocating or binding anything for the next answer. */
Goal *pl_alternative(Pl *p, Goal *g, Op op, size_t cut) {
    if (g->op == op) {
        assert(p->run.depth < p->run.capacity && p->run.choices[p->run.depth].resume == g);
        assert(p->run.choices[p->run.depth].mark.trail == p->run.trailed &&
               (p->run.choices[p->run.depth].mark.heap.live_bytes == p->heap->live_bytes ||
                (p->globals && p->globals->frozen.heap.live_bytes == p->heap->live_bytes)));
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
    if (row->next) {
        /* The shared choice restores the binding and arena marks before
         * re-entering this cursor. Only its remaining rows advance. */
        if (g->term)
            pl_alternative(p, g, NEXT_ROW, g->cut)->row = row->next;
        else {
            g->row = row->next;
            pl_choice(p, g);
        }
    }
    for (unsigned i = 0; i < 3 && row->values[i]; ++i)
        if (!pl_match_column(p, g, i, row->values[i]))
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
    /* Older scopes may also have returned through this choice. An
     * exception after re-entry belongs to their protected goal again. */
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer)
        if (m->cleanup.returned > p->run.depth)
            m->cleanup.returned = 0;
    if (!c->resume || c->resume->op != RESTORE_ATOMS)
        PL_OBSERVE(p, PL_SEEN_CELL_ROLLBACK);
    /* Restoring a slot inspects its outgoing value. Release the
     * clause arenas it can refer to only after the trail is undone. */
    p->run.todo =
        c->resume && c->resume->op == RESTORE_ATOMS ? pl_scan_restore(p, c->resume) : c->resume;
    pl_reset(p, c->mark);
    return true;
}
bool pl_dispatch(Pl *p, Goal *g, Cursor cursor, size_t cut) {
    Clause *c = pl_take(&cursor);
    if (!c)
        return false;
    Cursor probe = cursor;
    if (pl_take(&probe))
        pl_alternative(p, g, TRY_CLAUSE, cut)->cursor = cursor;
    Term **slots;
    PL_OBSERVE(p, PL_SEEN_CELL_HEAD);
    if (!pl_match_head(p, c, g->term, &slots))
        return false;
    /* step already installed the continuation. A fact has no body. */
    if (c->code != &p->fact)
        p->run.todo = execute(p, c->code, slots, g->next, g->handler, cut);
    return true;
}

static Atom *operand(Pl *p, Goal *scope, unsigned index) {
    Code *code = scope->compiled.code;
    return code ? pl_frame_atom(p, &p->run.scan->terms, raw_arg(code->term, index),
                                scope->compiled.frame)
                : scope->compiled.syntax->expr.elems[index + 1];
}

/* Protected and recovery goals are implicit meta-calls. Keep that
 * transition even when their callable structure is already known. */
static Goal *protected_call(Pl *p, Handler *h, bool recovery) {
    Goal *scope = h->scope;
    Handler *active = recovery ? h->outer : h;
    Code *code = scope->compiled.code;
    if (code)
        code = recovery ? code->right : code->left;
    if (code) {
        Goal *body = pl_shared_code(p, code, scope->compiled.frame, NULL, 0);
        if (!body)
            body = pl_goal(p, SUCCEED, NULL, NULL, active, 0);
        body->handler = active;
        Goal *call = pl_goal(p, META, NULL, h->rest, active, h->depth);
        call->target = body;
        return call;
    }
    Atom *goal = operand(p, scope, recovery ? 2 : 0);
    SymbolId id = symbol_try_intern_cstr(p->symbols, "call");
    Atom *name = id ? atom_symbol_canonical(id) : NULL;
    Atom *call = name ? atom_expr2(&p->run.scan->terms, name, goal) : NULL;
    if (!call)
        pl_exhausted();
    Goal *next = pl_syntax_goal(p, call, h->rest, h->depth);
    next->handler = active;
    return next;
}

static void restore_handler(Pl *p, Handler *h, bool memory) {
    p->run.step_handler = h->outer;
    if (memory)
        p->error = p->memory_error;
    pl_prune(p, h->depth);
    p->error = NULL;
    if (h->checkpoint) {
        Scan *s = p->run.scan;
        if (h->original)
            h->scope->compiled.frame->slots[h->scope->compiled.code->output - 1] = h->original;
        pl_scan_restore(p, h->checkpoint);
        if (memory)
            arena_release_spare(&s->terms, 0);
    }
    pl_reset(p, h->mark);
    if (memory)
        arena_release_spare(p->heap, 0);
}

/* A flat throw and catcher in the same activation can pass their
 * fields directly. A closed input already outlives the checkpoint.
 * For a free input, the catcher's first fresh slot is its copy. A
 * repeated input must select that very same slot. A partial match
 * must never change a slot before rollback. */
static bool pass_fields(Pl *p, Handler *h, Goal *origin) {
    if (!origin->compiled.code)
        return false;
    Term *packet = raw_arg(origin->compiled.code->term, 0);
    unsigned n = pl_arity(packet);
    enum { LOCAL_FIELDS = 8 };
    if (!n || n > LOCAL_FIELDS)
        return false;
    PlFrame *f = origin->compiled.frame;
    Code *code;
    Term *pattern;
    for (;;) {
        if (!h || !h->checkpoint || !(code = h->scope->compiled.code) ||
            h->scope->compiled.frame != f)
            return false;
        pattern = raw_arg(code->term, 1);
        if (pl_tag(pattern) != FUNCTOR)
            return false;
        if (pl_name(pattern) == pl_name(packet) && pl_arity(pattern) == n)
            break;
        /* A different rigid root cannot match. A skipped handler
         * must have no direct slot write to undo. */
        if (h->original)
            return false;
        h = h->outer;
    }
    if (!code->pattern)
        return false;
    Atom *sources[LOCAL_FIELDS], *fields[LOCAL_FIELDS];
    unsigned first = code->pattern - 1, count = 0;
    for (unsigned i = 0; i < n; ++i) {
        Term *target = raw_arg(pattern, i), *source = raw_arg(packet, i);
        if (pl_tag(source) != VARIABLE)
            return false;
        uint32_t slot = pl_variable_id(source);
        Atom *value = f->slots[slot];
        if (pl_tag(target) != VARIABLE) {
            if (pl_arity(target) ||
                !p->run.scan->equal(value, pl_frame_atom(p, &p->run.scan->terms, target, f)))
                return false;
            continue;
        }
        if (pl_variable_id(target) != first + count || slot + 1 == code->output)
            return false;
        sources[count] = value;
        if (!atom_has_vars(value))
            fields[count] = value;
        else {
            if (value->kind != ATOM_VAR || pl_scan_resolve(p, value) != value)
                return false;
            unsigned j = 0;
            while (j < count &&
                   !(sources[j]->kind == ATOM_VAR && var_id_eq(sources[j]->var_id, value->var_id)))
                ++j;
            fields[count] = j < count ? fields[j] : f->slots[first + count];
        }
        ++count;
    }
    restore_handler(p, h, false);
    memcpy(f->slots + first, fields, count * sizeof(*fields));
    p->run.todo = protected_call(p, h, true);
    return true;
}

static Term *checked_action(Pl *p, Term *action) {
    Name module = NULL;
    Term *plain = pl_strip_module(p, action, &module);
    if (!plain)
        return NULL;
    if (!pl_callable(plain)) {
        pl_type(p, "callable", plain);
        return NULL;
    }
    plain = pl_goal_term(p, plain);
    if (plain && module)
        return binary(p, ":", atom(p, module), plain);
    return plain;
}

/* Setup commits to its first proof before installing an obligation.
 * Until that proof there is no cleanup on failure or exception. */
bool pl_start_cleanup(Pl *p, Goal *g) {
    Term *call = deref(g->term);
    size_t depth = p->run.depth;
    /* Reserve the obligation and its rollback slot before asking
     * setup to acquire a resource. The setup may use the slot first. */
    if (depth == p->run.capacity)
        p->run.choices = pl_grow(p->run.choices, &p->run.capacity, sizeof(Choice), false);
    Goal *arm = pl_goal(p, ARM_CLEANUP, call, g->next, g->handler, depth);
    if (pl_arity(call) == 2)
        p->run.todo = arm;
    else {
        p->context = "sig_atomic";
        p->context_arity = 1;
        Term *setup = checked_action(p, arg(call, 0));
        if (!setup)
            return false;
        p->run.todo = invoke(p, setup, arm, g->handler, depth);
    }
    return true;
}

/* A guarded scope returns only its first proof.
 * Put its exit below the body's alternatives, so inner cleanups finish
 * before publication and a discarded continuation always rolls back. */
static bool start_scope(Pl *p, Goal *g, int64_t *budget) {
    Mark before = mark(p);
    Term *call = g->term;
    Term *target = checked_action(
        p, arg(call, has(call, "with_mutex", 2) || has(call, "with_output_to", 2) ? 1 : 0));
    if (!target)
        return false;
    size_t depth = p->run.depth + 1;
    Goal *marker = pl_goal(p, SCOPE_FAIL, call, NULL, g->handler, depth);
    marker->cleanup.outer = p->run.cleanup;
    marker->cleanup.returned = 0;
    Goal *finish = pl_goal(p, SCOPE_SUCCEED, NULL, g->next, g->handler, depth);
    finish->conditional = true;
    Goal *body = invoke(p, target, finish, g->handler, depth);
    if (!pl_enter_scope(p, call, marker)) {
        if (p->error)
            return false;
        pl_reset(p, before);
        p->run.todo = g;
        *budget = 0;
        return true;
    }
    p->run.cleanup = marker;
    p->run.todo = body;
    return true;
}

static bool arm_cleanup(Pl *p, Goal *g) {
    Term *call = g->term;
    unsigned n = pl_arity(call);
    Term *cleanup = arg(call, n - 1);
    p->context = pl_name(call);
    p->context_arity = n;
    Name module = NULL;
    cleanup = pl_strip_module(p, cleanup, &module);
    if (!cleanup || !pl_callable(cleanup))
        return cleanup && pl_type(p, "callable", cleanup);
    size_t depth = p->run.depth + 1;
    Goal *rest = g->next;
    g->op = CLEANUP_FAIL;
    g->next = NULL;
    g->cut = depth;
    g->cleanup.outer = p->run.cleanup;
    g->cleanup.returned = 0;
    pl_choice(p, g);
    p->run.cleanup = g;
    Goal *leave = pl_goal(p, CLEANUP_EXIT, NULL, rest, g->handler, depth);
    Term *action = checked_action(p, arg(call, n == 2 ? 0 : 1));
    if (!action)
        return false;
    p->run.todo = invoke(p, action, leave, g->handler, depth);
    return true;
}

/* Once the marker leaves the choice stack no path can run it twice.
 * A failed cleanup takes its private alternative. Success discards
 * that alternative and any other cleanup proofs, keeping bindings. */
static bool finalize(Pl *p, Goal *marker, Termination reason, Goal *after, Handler *outer,
                     Term *exception) {
    Term *call = marker->term;
    unsigned n = pl_arity(call);
    p->run.todo = after;
    if (n == 4) {
        static const Name labels[] = {[CLEAN_EXIT] = "exit",
                                      [CLEAN_FAIL] = "fail",
                                      [CLEAN_CUT] = "!",
                                      [CLEAN_ERROR] = "exception",
                                      [CLEAN_EXTERNAL] = "external_exception"};
        Term *why = exception ? unary(p, labels[reason], pl_copy(p, p->heap, exception, false))
                              : atom(p, labels[reason]);
        if (!unify(p, raw_arg(call, 2), why))
            return true;
    }
    Handler *h = pl_alloc(p->heap, sizeof(*h));
    h->outer = outer;
    h->depth = p->run.depth;
    h->finalizer = reason;
    h->rest = after;
    h->mark = mark(p);
    Goal *done = pl_goal(p, CLEANUP_DONE, NULL, NULL, h, h->depth);
    Goal *commit = pl_goal(p, COMMIT, NULL, done, h, h->depth);
    Goal *body = meta(p, raw_arg(call, n - 1), commit, h, h->depth + 1);
    pl_choice(p, done);
    ++p->run.finishing;
    p->run.todo = body;
    return true;
}

static void detach(Pl *p, Goal *marker) {
    assert(marker == p->run.cleanup && marker->cut);
    p->run.cleanup = marker->cleanup.outer;
    pl_prune(p, marker->cut - 1);
    /* An outer result can be waiting on the same alternative. A retry
     * within the cleanup must not re-enter that outer goal. */
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer)
        if (m->cleanup.returned > p->run.depth)
            m->cleanup.returned = p->run.depth;
}

/* Cut preserves the selected branch. A failed search or a throw
 * restores the state just after setup. Revisit the cut instruction
 * after each cleanup so nested cleanups run inside out. */
static bool commit(Pl *p, Goal *g) {
    Goal *marker = p->run.cleanup;
    if (marker && marker->cut > g->cut) {
        detach(p, marker);
        if (marker->op == SCOPE_FAIL) {
            pl_leave_scope(p, marker, false);
            p->run.todo = g;
            return true;
        }
        return finalize(p, marker, CLEAN_CUT, g, g->handler, NULL);
    }
    pl_prune(p, g->cut);
    if (g->op == ARM_CLEANUP)
        return arm_cleanup(p, g);
    if (g->op == SCOPE_SUCCEED) {
        assert(marker && marker->op == SCOPE_FAIL && marker->cut == g->cut);
        detach(p, marker);
        return pl_leave_scope(p, marker, true);
    }
    return g->op != REJECT;
}

static int urgency(Term *t) {
    if (has(t, "unwind", 1)) {
        Term *reason = arg(t, 0);
        if (has(reason, "halt", 1))
            return 6;
        if (has(reason, "thread_exit", 1))
            return 5;
        if (has(reason, "abort", 0))
            return 4;
    }
    if (has(t, "time_limit_exceeded", 0))
        return 3;
    if (has(t, "error", 2))
        return has(arg(t, 0), "resource_error", 1) ? 2 : 1;
    return 0;
}

/* SWI chooses a handler before unwinding. Trial unification cannot
 * change the branch or the ball. ISO matches only after rollback. */
static bool sees_ball(Pl *p, Handler *h, Atom *raised, Term *packet) {
    if (h->checkpoint && pl_tag(deref(h->live_pattern)) == VARIABLE) {
        Scan *s = p->run.scan;
        Goal *saved = pl_scan_save(p, NULL);
        assert(saved);
        Atom *ball = raised ? pl_fresh_image(s, raised) : pl_capture_term(p, packet, &s->terms);
        if (!ball)
            pl_exhausted();
        bool matches = meet(s, operand(p, h->scope, 1), ball, CETTA_CYCLE_CLOSE);
        pl_scan_restore(p, saved);
        return matches;
    }
    Term *pattern = h->checkpoint ? arg(deref(h->live_pattern), 0) : h->pattern;
    Mark before = mark(p);
    bool matches = unify(p, pattern, packet);
    pl_reset(p, before);
    return matches;
}

static Goal *propagate(Pl *p, Term *packet, Handler *h, bool thrown, Term *notice) {
    Goal *goal = pl_goal(p, PROPAGATE, packet, NULL, h, 0);
    goal->propagation.notice = notice;
    goal->propagation.explicit_ball = thrown;
    goal->propagation.selected = false;
    return goal;
}

/* A cut finishes pruning every affected alternative, even when a
 * cleanup throws. On an external exception the original handler is
 * already selected. Other discarded choices observe any new ball,
 * while the selected handler still receives the original. */
static bool secondary_throw(Pl *p, Handler *h, Term *packet, bool thrown) {
    Goal *rest = h->rest;
    if (h->finalizer == CLEAN_EXTERNAL) {
        if (!rest->propagation.notice || urgency(packet) > urgency(rest->propagation.notice))
            rest->propagation.notice = pl_copy(p, p->heap, packet, false);
    } else if (h->finalizer == CLEAN_CUT) {
        /* A local commit (a condition or negation) is interrupted by
         * a throw. An enclosing clause cut finishes its entire range. */
        if (rest->conditional)
            return false;
        Goal *earlier = rest->op == COMMIT ? rest->next : NULL;
        if (!earlier || earlier->op != PROPAGATE || urgency(earlier->term) < urgency(packet)) {
            Goal *send = propagate(p, pl_copy(p, p->heap, packet, false), h->outer, thrown, NULL);
            rest = pl_goal(p, COMMIT, NULL, send, h->outer, rest->cut);
        }
    } else if (h->finalizer == CLEAN_ERROR) {
        /* Cleanup can change the pending value. It cannot change
         * which recovery was selected at the original throw. */
        if (urgency(packet) > urgency(rest->term)) {
            rest->term = packet == p->memory_error ? packet : pl_copy(p, p->heap, packet, false);
            rest->propagation.explicit_ball = thrown;
        }
    } else
        return false;
    p->run.todo = rest;
    return true;
}

/* A catch frame belongs to the protected goals, never to the continuation
 * reached on their success. A later retry restores the frame with the goal.
 * Keep the thrown value outside both arenas being rolled back. A transfer
 * to cells inside a handler can still return to the saved activation. */
static bool handle(Pl *p, Handler *h, Goal *origin, bool thrown, Goal *delivery) {
    Term *notice = delivery ? delivery->propagation.notice : NULL;
    bool selected = delivery && delivery->propagation.selected;
    if (origin && h && !pl_swi(p) && pass_fields(p, h, origin))
        return true;
    Atom *raised = origin ? operand(p, origin, 0) : NULL;
    if (!h && !p->run.cleanup) {
        if (raised)
            p->error = pl_observe_term(p, p->run.scan->projection, raised);
        return false;
    }
    ArenaMark saved = arena_mark(p->saved);
    bool memory = p->error == p->memory_error;
    Term *packet = NULL;
    if (raised) {
        raised = atom_deep_copy(p->saved, pl_ordered_image(p, raised));
        if (!raised)
            pl_exhausted();
    } else
        packet = memory ? p->memory_error : pl_copy(p, p->saved, p->error, false);
    p->error = NULL;
    if (notice)
        notice = pl_copy(p, p->saved, notice, false);
    /* A transaction or mutex runs a delimited call. Choose handlers
     * inside it before unwinding. The caller sees the final exception
     * after rollback, with its own bindings restored. */
    Goal *boundary = p->run.cleanup;
    while (boundary && boundary->op != SCOPE_FAIL)
        boundary = boundary->cleanup.outer;
    size_t floor = boundary ? boundary->cut : 0;
    for (; h || p->run.cleanup; h = h->outer) {
        if (pl_swi(p) && !memory && !selected)
            while (h && h->depth >= floor && !h->finalizer && !sees_ball(p, h, raised, packet))
                h = h->outer;
        if (!h && !p->run.cleanup)
            break;
        Goal *marker = p->run.cleanup;
        if (marker && (!h || marker->cut > h->depth)) {
            assert(packet && marker->cut <= p->run.depth);
            Mark entry = p->run.choices[marker->cut - 1].mark;
            p->run.step_handler = h;
            detach(p, marker);
            if (marker->op == SCOPE_FAIL)
                pl_leave_scope(p, marker, false);
            pl_reset(p, entry);
            Term *ball = memory ? p->memory_error : pl_copy(p, p->heap, packet, false);
            bool external = marker->cleanup.returned != 0;
            notice = external && notice ? pl_copy(p, p->heap, notice, false) : NULL;
            arena_reset(p->saved, saved);
            Goal *send = propagate(p, ball, h, thrown, notice);
            send->propagation.selected =
                selected || (!memory && h && h->depth >= floor && !h->finalizer);
            if (marker->op == SCOPE_FAIL) {
                p->run.todo = send;
                return true;
            }
            return finalize(p, marker, external ? CLEAN_EXTERNAL : CLEAN_ERROR, send, h,
                            notice ? notice : ball);
        }
        restore_handler(p, h, memory);
        if (h->finalizer) {
            assert(p->run.finishing && packet);
            --p->run.finishing;
            if (p->run.closing && !p->run.finishing) {
                arena_reset(p->saved, saved);
                p->run.todo = NULL;
                return true;
            }
            if (secondary_throw(p, h, packet, thrown)) {
                arena_reset(p->saved, saved);
                return true;
            }
            continue;
        }
        if (h->checkpoint) {
            Scan *s = p->run.scan;
            Atom *ball = !raised                 ? pl_capture_term(p, packet, &s->terms)
                         : atom_has_vars(raised) ? pl_fresh_image(s, raised)
                                                 : atom_deep_copy(&s->terms, raised);
            if (!ball)
                pl_exhausted();
            if (!raised && atom_has_vars(ball)) {
                PlFrame *vars = pl_variable_frame(s, ball);
                vars->parent = s->frames;
                s->frames = vars;
            }
            if (!pl_match_catcher(p, h->scope, ball) && !selected)
                continue;
            arena_reset(p->saved, saved);
            p->run.todo = protected_call(p, h, true);
        } else {
            assert(packet);
            /* A later evacuation can forward any cell bound to the catcher. */
            Term *ball = pl_copy(p, p->heap, packet, false);
            if (!unify(p, h->pattern, ball) && !selected)
                continue;
            arena_reset(p->saved, saved);
            p->run.todo = meta(p, h->recovery, h->rest, h->outer, h->depth);
        }
        return true;
    }
    p->error = raised ? pl_observe_term(p, NULL, raised) : packet;
    return false;
}

static bool branch(Pl *p, Goal *g, Goal *otherwise) {
    if (g->op == SOFT_IF) {
        Goal *then = child(p, g, true, g->next, g->cut);
        if (otherwise) {
            /* The guard belongs to this invocation. Never edit the
             * continuation shared with other proofs of the condition. */
            pl_choice(p, pl_goal(p, SUCCEED, NULL, otherwise, g->handler, g->cut));
            then = pl_goal(p, PRUNE_ELSE, NULL, then, g->handler, p->run.depth);
        }
        p->run.todo = child(p, g, false, then, p->run.depth);
        return true;
    }
    size_t before = p->run.depth;
    if (otherwise)
        pl_choice(p, otherwise);
    Goal *then = child(p, g, true, g->next, g->cut);
    Goal *commit = pl_goal(p, COMMIT, NULL, then, g->handler, before);
    commit->conditional = true;
    p->run.todo = child(p, g, false, commit, p->run.depth);
    return true;
}
bool pl_builtin_call(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    p->context = pl_name(t);
    p->context_arity = pl_arity(t);
    *found = false;
    bool ok = pl_builtin(p, g, found);
    if (!*found && !p->error && p->extension)
        ok = p->extension(p, g, found);
    return ok;
}
static Goal *called(Pl *p, Goal *g, Term *term, Goal *rest) {
    if (term)
        return invoke(p, term, rest, g->handler, p->run.depth);
    Goal *target = g->target;
    target->next = rest;
    target->cut = p->run.depth;
    return target;
}
static bool test_operand(Code *code, Term **slots) {
    Term *value = raw_arg(code->term, 0);
    if (pl_tag(value) == VARIABLE)
        value = deref(slots[pl_variable_id(value)]);
    Tag tag = pl_arity(value) ? PL_NULLARY : pl_tag(value);
    return (code->supply.accepted & (1u << tag)) != 0;
}
static bool consecutive(Pl *p, Code *code, PlFrame *f) {
    if (p->run.delays.service)
        return false;
    return code->op == ARITHMETIC ||
           (f ? !f->pending && pl_static_term(code)
              : code->op == CALL && code->supply.kind == PL_SUPPLY_TEST);
}
static void resume_code(Pl *p, Goal *g, Code *code) {
    PlFrame *frame = g->compiled.frame;
    Term **slots = frame ? NULL : g->compiled.slots;
    p->run.todo = frame ? pl_shared_code(p, code, frame, g->next, g->cut)
                        : execute(p, code, slots, g->next, g->handler, g->cut);
    if (p->run.todo && p->run.todo != g->next)
        p->run.todo->conditional = g->conditional;
}

static bool direct_operand(Pl *p, Code *code, PlFrame *frame, Term **slots) {
    if (code->op == ARITHMETIC)
        return frame ? pl_frame_arithmetic(p, code->term, frame)
                     : pl_arithmetic(p, code->term, slots);
    if (frame)
        return pl_run_primitive(p, code, frame);
    if (code->op == CALL)
        return test_operand(code, slots);
    assert(code->op == IDENTICAL || code->op == DISTINCT);
    p->context = pl_name(code->term);
    p->context_arity = 2;
    Term *x = pl_instance(p, raw_arg(code->term, 0), slots);
    Term *y = pl_instance(p, raw_arg(code->term, 1), slots);
    return (pl_compare(p, x, y) == 0) == (code->op == IDENTICAL);
}

/* No conditional choice can escape a read-only guard. Execute the
 * tests in order and enter only the selected branch. A throw still
 * reaches the enclosing handler. */
static bool guarded(Pl *p, Goal *g, int64_t *budget, Code *code) {
    PlFrame *frame = g->compiled.frame;
    Term **slots = frame ? NULL : g->compiled.slots;
    for (Code *test = code->left->left;; test = test->right) {
        bool both = test->op == BOTH;
        if (both)
            pl_charge_step(p, budget);
        pl_charge_step(p, budget);
        if (!direct_operand(p, both ? test->left : test, frame, slots)) {
            if (p->error)
                return false;
            resume_code(p, g, code->right);
            /* A terminal true in the fallback still has one step. */
            if (!p->run.todo)
                p->run.todo = pl_goal(p, SUCCEED, NULL, NULL, g->handler, g->cut);
            return true;
        }
        if (!both)
            break;
    }
    pl_charge_step(p, budget);
    resume_code(p, g, code->left->right);
    return true;
}

/* Neither a deterministic term operation nor a conjunction pushes a
 * choice. When the allowance covers both transitions, the remainder
 * can stay in the code tree until we reach an observable boundary. */
static bool direct_prefix(Pl *p, Goal *g, int64_t *budget) {
    Code *code = g->compiled.code;
    PlFrame *frame = g->compiled.frame;
    Term **slots = frame ? NULL : g->compiled.slots;
    for (;;) {
        /* The caller has already charged the conjunction. */
        pl_charge_step(p, budget);
        Code *left = code->left;
        if (!direct_operand(p, left, frame, slots))
            return false;
        code = code->right;
        if (code->op != BOTH || !consecutive(p, code->left, frame) || (*budget >= 0 && *budget < 2))
            break;
        pl_charge_step(p, budget);
    }
    resume_code(p, g, code);
    return true;
}
static bool step(Pl *p, Goal *g, int64_t *budget) {
    Term *t = g->term ? deref(g->term) : NULL;
    p->run.todo = g->next;
    switch (g->op) {
    case BOTH: {
        if (!t && g->compiled.code && *budget &&
            consecutive(p, g->compiled.code->left, g->compiled.frame))
            return direct_prefix(p, g, budget);
        Goal *right = child(p, g, true, g->next, g->cut);
        p->run.todo = child(p, g, false, right, g->cut);
        return true;
    }
    case EITHER: {
        Code *code = t ? NULL : g->compiled.code;
        if (code && code->guard_steps && (*budget < 0 || *budget >= code->guard_steps) &&
            !p->run.delays.service && (!g->compiled.frame || !g->compiled.frame->pending))
            return guarded(p, g, budget, code);
        Goal *right = child(p, g, true, g->next, g->cut);
        Goal *left = child(p, g, false, g->next, g->cut);
        /* Compiling true returns the continuation itself. A subsequent
         * if-then belongs to both branches, even if the left is empty. */
        if (left && left != g->next && (left->op == IF || left->op == SOFT_IF)) {
            if (!right)
                right = pl_goal(p, SUCCEED, NULL, g->next, g->handler, g->cut);
            return branch(p, left, right);
        }
        pl_choice(p, right);
        p->run.todo = left;
        return true;
    }
    case SOFT_IF:
    case IF: return branch(p, g, NULL);
    case PRUNE_ELSE: {
        /* Only the fallback dies. Leave younger choices at their
         * original depths until the last success or exhaustion. */
        assert(p->run.depth >= g->cut);
        if (p->run.depth == g->cut)
            --p->run.depth;
        else {
            Goal *guard = p->run.choices[g->cut - 1].resume;
            if (guard->op == RESTORE_ATOMS)
                guard = guard->next;
            assert(guard->op == SUCCEED || guard->op == FAIL);
            guard->op = FAIL;
            guard->next = NULL;
        }
        return true;
    }
    case SCOPE_BEGIN: return start_scope(p, g, budget);
    case SCOPE_FAIL:
        detach(p, g);
        pl_leave_scope(p, g, false);
        return false;
    case SCOPE_SUCCEED:
    case ARM_CLEANUP:
    case COMMIT:
    case CUT:
    case REJECT: return commit(p, g);
    case CLEANUP_EXIT: {
        Goal *marker = p->run.choices[g->cut - 1].resume;
        assert(marker && marker->op == CLEANUP_FAIL);
        if (p->run.depth > g->cut) {
            marker->cleanup.returned = p->run.depth;
            return true;
        }
        detach(p, marker);
        return finalize(p, marker, CLEAN_EXIT, g->next, g->handler, NULL);
    }
    case CLEANUP_FAIL: {
        detach(p, g);
        Goal *fail = pl_goal(p, FAIL, NULL, NULL, g->handler, 0);
        return finalize(p, g, CLEAN_FAIL, fail, g->handler, NULL);
    }
    case CLEANUP_DONE: {
        Handler *h = g->handler;
        Goal *rest = h->rest;
        assert(p->run.finishing);
        --p->run.finishing;
        p->run.todo = rest;
        /* Once a cut carries an exception, later cleanups retain
         * their effects, but their results cannot escape that cut. */
        if (h->finalizer == CLEAN_CUT && rest->op == COMMIT && rest->next &&
            rest->next->op == PROPAGATE)
            pl_reset(p, h->mark);
        return true;
    }
    case PROPAGATE: p->error = g->term; return false;
    case NEGATE: {
        Term *target = t ? pl_goal_term(p, arg(t, 0)) : NULL;
        if (t && !target)
            return false;
        size_t depth = p->run.depth;
        pl_choice(p, g->next);
        Goal *no = pl_goal(p, REJECT, NULL, NULL, g->handler, depth);
        no->conditional = true;
        p->run.todo = called(p, g, target, no);
        p->run.todo->conditional = true;
        return true;
    }
    case LEAVE_SNAPSHOT: p->run.snapshot = p->run.snapshot->outer; return true;
    case FAIL: return false;
    case SUCCEED: return true;
    case UNFREEZE: return pl_unfreeze(p, g, t);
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
        if (!t && pl_swi(p))
            h->live_pattern = variable(p);
        h->rest = g->next;
        h->depth = p->run.depth;
        h->mark = mark(p);
        if (t) {
            h->pattern = raw_arg(t, 1);
            h->recovery = raw_arg(t, 2);
            p->run.todo = meta(p, raw_arg(t, 0), g->next, h, h->depth);
        } else {
            h->scope = g;
            Code *code = g->compiled.code;
            if (code && code->output)
                h->original = g->compiled.frame->slots[code->output - 1];
            h->checkpoint = pl_scan_save(p, NULL);
            assert(h->checkpoint);
            p->run.todo = protected_call(p, h, false);
        }
        return true;
    }
    case THROW_GOAL:
        p->context = "throw";
        p->context_arity = 1;
        if (!t) {
            if (g->compiled.code && pl_tag(raw_arg(g->compiled.code->term, 0)) != VARIABLE)
                return false;
            const Atom *value = pl_scan_resolve(p, operand(p, g, 0));
            return value->kind == ATOM_VAR ? pl_instantiation(p) : false;
        }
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
        if (g->op == COPY_TERM) {
            if (p->run.delays.service)
                return pl_copy_attributes(p, a, b, NULL);
            return unify(p, b, pl_copy(p, p->heap, a, false));
        }
        PL_OBSERVE(p, PL_SEEN_CELL_UNIFY);
        return pl_unify_operands(p, root, a, b, g->op == CHECK_UNIFY);
    }
    case ARITHMETIC:
        if (!t && g->compiled.frame)
            return pl_frame_arithmetic(p, g->compiled.code->term, g->compiled.frame);
        return t ? pl_arithmetic(p, t, NULL)
                 : pl_arithmetic(p, g->compiled.code->term, g->compiled.slots);
    case MATCH_ATOMS: return pl_scan_step(p, g);
    case INSPECT_ATOMS: return pl_inspect_step(p, g);
    case BUILD_OUTPUT: return pl_build_step(p, g, budget);
    case ENTER_ATOMS:
    case RESTORE_ATOMS: abort();
    case TRY_CLAUSE: return pl_dispatch(p, g, g->cursor, g->cut);
    case COLLECT:
    case FINISH_BAG:
    case SAVE_SOLUTION:
    case TRY_BAG: return pl_collection(p, g);
    case TABLE_ENTER: return pl_table_call(p, g, g->table.predicate);
    case TABLE_SAVE:
    case TABLE_JOIN:
    case TABLE_FINISH:
    case TABLE_NEXT: return pl_table_step(p, g);
    case WORK_STEP: return pl_work_step(p, g, budget);
    case NEXT_SPLIT: return pl_next_split(p, g);
    case NEXT_SLICE: return pl_next_slice(p, g);
    case NEXT_ROW: return next_row(p, g, g->row);
    case RETRY_BUILTIN: {
        /* A retry continues the built-in that left it, never a user
         * definition of its name made since. */
        bool found;
        bool ok = pl_builtin_call(p, g, &found);
        assert(found || p->error);
        return ok;
    }
    case CALL: {
        if (pl_tag(t) != FUNCTOR)
            return pl_type(p, "callable", t);
        p->context = pl_name(t);
        p->context_arity = pl_arity(t);
        PL_OBSERVE_CALL(p, pl_name(t), pl_arity(t));
        if (pl_swi(p) && has(t, ":", 2))
            return pl_qualified_call(p, g, t);
        Pred *pred = pl_pred(p, pl_name(t), pl_arity(t), false);
        if (pred && pred->defined) {
            if (pred->meta_arguments)
                return pl_call_meta_predicate(p, g, pred, NULL, t);
            if (pred->tabled)
                return pl_table_call(p, g, pred);
            return pl_dispatch(p, g, pl_cursor(p, pred, t), p->run.depth);
        }
        if (p->autoload &&
            (has(t, "predicate_property", 2) || has(t, "clause", 2) || has(t, "clause", 3))) {
            if (pl_auto_reflection(p, g, t))
                return true;
            if (p->error)
                return false;
        }
        bool found;
        bool ok = pl_builtin_call(p, g, &found);
        if (found || p->error)
            return ok;
        if (p->autoload) {
            if (pl_auto_call(p, g, NULL, pl_name(t), pl_arity(t)))
                return true;
            if (p->error)
                return false;
        }
        if (!strcmp(p->unknown, "warning"))
            fprintf(p->err, "warning: unknown predicate %s/%u\n", pl_name(t), pl_arity(t));
        if (strcmp(p->unknown, "error"))
            return false;
        if (g->next && g->next->op == CLEANUP_EXIT) {
            Term *call = p->run.choices[g->next->cut - 1].resume->term;
            p->context = pl_name(call);
            p->context_arity = pl_arity(call);
        }
        return pl_error(p, "existence_error", "procedure",
                        pl_indicator(p, pl_name(t), pl_arity(t)));
    }
    }
    abort();
}
void pl_prepare(Pl *p) {
    p->active = true;
    p->run.yielded = p->run.finished = p->run.failed = p->run.first = p->run.named = false;
    pl_prune(p, 0);
    p->run.steps = 0;
    p->run.step_handler = NULL;
    p->run.snapshot = NULL;
    assert(!p->run.cleanup && !p->run.finishing);
    p->run.closing = p->run.halting = false;
    p->error = NULL;
    p->load_mark = (Mark){0};
    p->collect_after = 1u << 20;
}
/* A first-answer entry commits to its first proof as once/1 does: the
 * same commit instruction at the entry depth, scheduled when the goal's
 * continuation is complete. Pending cleanups finish and every
 * alternative is dropped before the answer is reported. Each pending
 * cleanup owns an alternative, so with none left the commit would
 * change nothing and takes no transition. The assertion checks that
 * invariant only. While it holds, removing it changes no execution. */
static Goal *first_answer(Pl *p) {
    p->run.first = false;
    if (!p->run.depth) {
        assert(!p->run.cleanup);
        return NULL;
    }
    PL_OBSERVE(p, PL_SEEN_FIRST_COMMIT);
    return pl_goal(p, COMMIT, NULL, NULL, NULL, 0);
}
void pl_begin(Pl *p, Term *query, bool first) {
    PL_OBSERVE(p, PL_SEEN_CELL_BEGIN);
    pl_prepare(p);
    p->run.first = first;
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
        /* Redo crosses the answer even with no remaining choice.
         * Exhaustion rolls back the query's reversible assignments.
         * Closing on the answer instead commits them. */
        p->run.yielded = false;
        p->run.failed = true;
    }
    Goal stop = {.op = COMMIT};
    for (;;) {
        if (p->run.closing && !p->run.finishing) {
            /* Never run the caller's continuation when dropping a cursor.
             * Account for a pause exactly on the setup or return boundary. */
            Goal *next = p->run.todo;
            if (p->run.failed || !next ||
                (next->op != ARM_CLEANUP && next->op != CLEANUP_EXIT && next->op != CLEANUP_FAIL)) {
                if (!p->run.cleanup)
                    return PL_DONE;
                p->run.failed = false;
                p->run.todo = &stop;
            }
        }
        if (p->run.failed) {
            if (!backtrack(p)) {
                p->run.finished = true;
                return PL_DONE;
            }
            p->run.failed = false;
        }
        Goal *current = p->run.todo;
        if (!current && p->run.first)
            current = p->run.todo = first_answer(p);
        if (!current) {
            p->run.step_handler = NULL;
            if (p->run.scan && p->run.vars.len && p->run.named)
                pl_scan_readout(p);
            p->run.yielded = true;
            return PL_ANSWER;
        }
        if (!budget)
            return PL_PENDING;
        pl_charge_step(p, &budget);
        p->run.step_handler = current->handler;
        Goal outcome;
        if (current->op == ENTER_ATOMS)
            current = pl_scan_prepare(p, current, &outcome);
        if (current->op == CALL && (p->heap->live_bytes > p->collect_after || pl_reclaim_due(p)))
            current = pl_compact_tail(p, current, false);
        PL_OBSERVE_STEP(p, current);
        Handler *scope = current->handler;
        if (!step(p, current, &budget)) {
            if (p->error || current->op == THROW_GOAL) {
                bool thrown = current->op == PROPAGATE
                                  ? current->propagation.explicit_ball
                                  : current->op == THROW_GOAL &&
                                        (current->term ? pl_tag(arg(current->term, 0)) != VARIABLE
                                                       : !p->error);
                Goal *raised = thrown && !current->term ? current : NULL;
                if (!handle(p, scope, raised, thrown, current->op == PROPAGATE ? current : NULL)) {
                    if (p->run.halting) {
                        p->error = NULL;
                        p->halt = true;
                        return PL_HALT;
                    }
                    /* Only an explicit ball escaping every catch becomes a
                     * system error. Preserve the ball for the host diagnostic. */
                    /* An enclosing host catches the original ball. Only
                     * an uncaught top-level throw gets the ISO wrapper. */
                    if (thrown && !p->host)
                        p->error = binary(p, "error", atom(p, "system_error"),
                                          unary(p, "uncaught", p->error));
                    p->run.finished = true;
                    return PL_EXCEPTION;
                }
            } else
                p->run.failed = true;
        }
        if (p->run.delays.service &&
            (p->run.delays.seen < p->run.trailed || (!p->run.depth && !p->run.step_handler)) &&
            !p->run.failed && !p->halt)
            pl_wake(p);
        if (p->halt) {
            if (!p->run.cleanup)
                return PL_HALT;
            p->halt = false;
            p->run.halting = true;
            p->error = unary(p, "unwind", unary(p, "halt", integer(p, p->exit_code)));
            if (!handle(p, NULL, NULL, false, NULL)) {
                p->halt = true;
                return PL_HALT;
            }
        }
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
        if (!handle(p, p->run.step_handler, NULL, false, NULL)) {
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
    /* A meta-call or table lookup can reach the term graph even when
     * the caller entered with mutable arguments. Use the session's
     * symbol and variable identities for every such transition. */
    if (g_symbols == p->symbols)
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

/* Host cancellation commits the visible branch and drains outstanding
 * cleanup code. Dropping a scheduler handle uses this same path. */
void pl_finish_query(Pl *p) {
    if (!p->active || !pl_swi(p) ||
        (!p->run.cleanup && !p->run.finishing &&
         !(!p->run.finished && !p->error && p->run.todo && p->run.todo->op == ARM_CLEANUP)))
        return;
    p->run.closing = true;
    p->run.finished = false;
    p->error = NULL;
    (void)cetta_prolog_next(p, -1);
    /* A finalizer can itself run out of memory or suspend on a lock. */
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer)
        if (m->op == SCOPE_FAIL)
            pl_leave_scope(p, m, false);
    p->run.cleanup = NULL;
    p->run.finishing = 0;
    p->run.closing = false;
}
