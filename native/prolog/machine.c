#include "activation.h"
#include "gc_budget.h"
#include <assert.h>

static Goal *child_goal(Pl *p, Goal *g, bool right, Goal *next, size_t cut) {
    Code *code = g->compiled.code;
    return code ? pl_shared_code(p, right ? code->right : code->left, g->compiled.frame, next, cut)
                : pl_goal_inside(p, g, g->compiled.syntax->expr.elems[1 + right], next, cut);
}
/* Descending a control tree preserves clause entry even where the
 * child has a narrower cut boundary. A debugger may precede the call. */
static void body_position(const Goal *parent, Goal *child, bool final) {
    if (child->op == DEBUG_PORT && child->port == PL_DEBUG_CALL)
        child = child->next;
    if (child->op == ENTER_ATOMS || pl_branch(child->op)) {
        child->compiled.entered = parent->compiled.entered;
        child->last_call = parent->last_call && final;
    }
}
static Goal *child(Pl *p, Goal *g, bool right, Goal *next, size_t cut) {
    Goal *result = child_goal(p, g, right, next, cut);
    /* In SWI-Prolog a true/0 at the end of a clause keeps the call before it from being the
     * last one, and thus the frame of the clause. */
    if (right && result == next && g->op == BOTH && g->last_call && g->compiled.code && pl_swi(p) &&
        g->compiled.code->right->op == SUCCEED) {
        result = pl_goal(p, SUCCEED, next, p->run.step_handler, cut);
        result->compiled.code = g->compiled.code->right;
        result->compiled.frame = g->compiled.frame;
        result->last_call = true;
        return result;
    }
    if (result && result != next) {
        result->conditional = g->conditional || (!right && (g->op == IF || g->op == SOFT_IF));
        body_position(g, result, right || g->op == EITHER);
    }
    return result;
}
/* The same serials order debugger observations and pending returns.
 * Never wrap an issued serial back into a live interval. */
static uint64_t issue_choice(Pl *p) {
    if (p->choices_made == UINT64_MAX)
        pl_exhausted();
    return ++p->choices_made;
}

static void push_choice(Pl *p, Goal *resume) {
    assert(p->run.depth < p->run.capacity);
    uint64_t serial = issue_choice(p);
    Choice *next = &p->run.choices[p->run.depth++];
    next->mark = mark(p);
    next->resume = resume;
    next->number = serial;
}
void pl_choice(Pl *p, Goal *resume) {
    resume = pl_scan_save(p, resume);
    if (p->run.depth == p->run.capacity)
        p->run.choices = pl_grow(p->run.choices, &p->run.capacity, sizeof(Choice), false);
    push_choice(p, resume);
}
/* A local control transfer consumes no inference. Returning from a
 * failed call to a suspended arm re-enters its caller. The marker has
 * the handler of the arm, even if its first instruction is elided. */
static void arm_choice(Pl *p, const Goal *owner, Goal *resume) {
    if (owner->handler && owner->handler->limit) {
        resume = pl_goal(p, SUCCEED, resume, owner->handler, owner->cut);
        resume->body_retry = true;
    }
    pl_choice(p, resume);
}
/* The caller runs CURRENT on an image and keeps the choice. */
void pl_retry(Goal *current, uint64_t pos) {
    current->retry.pos = pos;
    current->retry.data = current;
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
        /* The choice restores the bindings before it enters this cursor
         * again. Only its remaining rows advance. */
        g->row = row->next;
        pl_choice(p, g);
    }
    unsigned n = 0;
    while (n < 3 && row->values[n])
        ++n;
    return pl_match_terms(p, g->row_inputs, row->values, n, NULL);
}
bool pl_rows(Goal *g, Rows rows) {
    g->op = NEXT_ROW;
    g->row = rows.first;
    return rows.first != NULL;
}

size_t pl_undo_bytes(const PlControl *run) {
    return run->undo_log
               ? cetta_gc_budget_add(sizeof(*run->undo_log),
                                     arena_accounted_live_bytes(&run->undo_log->store))
               : 0;
}

void pl_drop_undos(Pl *p) {
    if (p->run.undo_log) {
        arena_free(&p->run.undo_log->store);
        free(p->run.undo_log);
        p->run.undo_log = NULL;
    }
    p->run.undos = NULL;
    p->run.undo_pending = false;
}

/* Only logical restoration crosses action marks. Moving a store or
 * discarding alternatives at a cut does not run any actions. */
static void reset_branch(Pl *p, Mark m) {
    pl_reset(p, m);
    p->run.nesting = m.nesting;
    if (p->run.undos != m.undos) {
        p->run.undos = m.undos;
        p->run.undo_pending = true;
    }
}

static void restore_handler(Pl *, Handler *, bool);

/* An answer can leave several protected goals pending on earlier
 * alternatives. On retry a choice re-enters exactly the goals that
 * returned after it was issued. A cut does not re-enter any of them.
 * Markers already own stable choice slots, even across collection. */
static Goal *return_at(Pl *p, size_t slot) {
    assert(slot && slot <= p->run.capacity);
    Goal *m = p->run.choices[slot - 1].resume->next;
    assert(m && m->op == CLEANUP_FAIL && m->cut == slot);
    return m;
}

static void forget_return(Pl *p, Goal *m) {
    size_t earlier = m->cleanup.earlier, later = m->cleanup.later;
    if (earlier)
        return_at(p, earlier)->cleanup.later = later;
    if (later)
        return_at(p, later)->cleanup.earlier = earlier;
    else
        p->run.last_return = earlier;
    m->cleanup.returned = 0;
}

static void note_return(Pl *p, Goal *m) {
    if (m->cleanup.returned)
        forget_return(p, m);
    size_t last = p->run.last_return;
    m->cleanup.returned = p->choices_made;
    m->cleanup.earlier = last;
    m->cleanup.later = 0;
    if (last)
        return_at(p, last)->cleanup.later = m->cut;
    p->run.last_return = m->cut;
}

static Goal *trace_redo(Pl *, Goal *);
static void reenter_trace(Pl *, uint64_t);
static void profile_here(Pl *, size_t depth);
static void profile_unwind(Pl *, size_t stop);
static bool backtrack(Pl *p) {
    Handler *h = p->run.step_handler;
    if (p->run.undos) {
        /* A failing protected goal can leave a catcher without crossing
         * a choice. Its actions can still raise a ball for that catcher. */
        while (h && h->depth == p->run.depth) {
            if (h->mark.undos != p->run.undos && !h->finalizer) {
                restore_handler(p, h, false);
                h->checkpoint = pl_scan_save(p, NULL);
                p->run.step_handler = h;
                p->run.todo = pl_goal(p, FAIL, NULL, h->outer, 0);
                return true;
            }
            h = h->outer;
        }
    }
    if (!p->run.depth) {
        if (!p->run.undos)
            return false;
        p->run.undos = NULL;
        p->run.undo_pending = true;
        p->run.step_handler = NULL;
        p->run.todo = pl_goal(p, FAIL, NULL, NULL, 0);
        return true;
    }
    Choice *c = &p->run.choices[--p->run.depth];
    if (p->debug)
        reenter_trace(p, c->number);
    while (p->run.last_return) {
        Goal *m = return_at(p, p->run.last_return);
        if (m->cleanup.returned < c->number)
            break;
        forget_return(p, m);
    }
    /* Restoring a slot inspects its outgoing value. Release the
     * clause arenas it can refer to only after that. */
    p->run.todo = pl_scan_restore(p, c->resume);
    if (p->run.todo && p->run.todo->op == SUCCEED && p->run.todo->body_retry &&
        p->run.nesting.observer == c->mark.nesting.observer &&
        p->run.nesting.level <= c->mark.nesting.level)
        p->run.todo = p->run.todo->next;
    reset_branch(p, c->mark);
    if (p->run.profiled)
        profile_here(p, p->run.depth);
    else if (p->run.tracing && (p->trace.visible & 8))
        p->run.todo = trace_redo(p, p->run.todo);
    if (p->run.undo_pending) {
        /* An empty alternative returns without entering a call. Its
         * continuation supplies the first live exception context. */
        Goal *next = p->run.todo;
        while (next && next->op == SUCCEED)
            next = next->next;
        p->run.step_handler = next ? next->handler : NULL;
    }
    return true;
}
static Atom *operand(Pl *p, Goal *scope, unsigned index) {
    Code *code = scope->compiled.code;
    return code ? pl_frame_atom(p, &p->run.scan->terms, raw_arg(code->term, index),
                                scope->compiled.frame)
                : scope->compiled.syntax->expr.elems[index + 1];
}

/* A call of GOAL whose cuts are its own. */
static Goal *shared_call(Pl *p, Atom *goal, Goal *rest, Handler *h, size_t cut) {
    SymbolId id = symbol_try_intern_cstr(p->symbols, "call");
    Atom *name = id ? atom_symbol_canonical(id) : NULL;
    Atom *call = name ? atom_expr2(&p->run.scan->terms, name, goal) : NULL;
    if (!call)
        pl_exhausted();
    Goal *next = pl_syntax_goal(p, call, rest, cut);
    next->handler = h;
    next->inside = true; /* implicit call within a protected body */
    return next;
}

static Handler *new_handler(Pl *p, Handler *outer) {
    Handler *h = pl_alloc(p->heap, sizeof(*h));
    h->choice = issue_choice(p);
    h->outer = outer;
    h->limit = outer ? outer->limit : NULL;
    return h;
}

static Handler *catcher(Pl *p, Goal *g) {
    Handler *h = new_handler(p, g->handler);
    h->rest = g->next;
    h->depth = p->run.depth;
    h->mark = mark(p);
    h->scope = g;
    /* What the head has woken can come back to before this goal. */
    Code *code = g->compiled.code;
    if (code && code->output && !p->run.delays.service)
        h->original = g->compiled.frame->slots[code->output - 1];
    h->checkpoint = pl_scan_save(p, NULL);
    return h;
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
            body = pl_goal(p, SUCCEED, NULL, active, 0);
        body->handler = active;
        body->last_call = false;
        Goal *call = pl_goal(p, META, h->rest, active, h->depth);
        call->target = body;
        return call;
    }
    return shared_call(p, operand(p, scope, recovery ? 2 : 0), h->rest, active, h->depth);
}

/* After a refused request, what a rollback has freed serves all owners. */
static void release_spare(Pl *p) {
    arena_release_spare(&p->run.scan->terms, 0);
    arena_release_spare(p->heap, 0);
}
static void restore_handler(Pl *p, Handler *h, bool memory) {
    p->run.step_handler = h->outer;
    if (memory)
        p->error = p->memory_error;
    pl_prune(p, h->depth);
    p->error = NULL;
    if (h->original)
        h->scope->compiled.frame->slots[h->scope->compiled.code->output - 1] = h->original;
    pl_scan_restore(p, h->checkpoint);
    reset_branch(p, h->mark);
    if (memory)
        release_spare(p);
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
        if (!h || h->finalizer || !(code = h->scope->compiled.code) ||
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

/* Setup commits to its first proof before installing an obligation.
 * Until that proof there is no cleanup on failure or exception. */
Goal *pl_cleanup_goal(Pl *p, Goal *g, Atom *call) {
    size_t depth = p->run.depth;
    /* Reserve the obligation and its rollback slot before asking
     * setup to acquire a resource. The setup may use the slot first. */
    if (depth == p->run.capacity)
        p->run.choices = pl_grow(p->run.choices, &p->run.capacity, sizeof(Choice), false);
    Goal *arm = pl_goal(p, ARM_CLEANUP, g->next, g->handler, depth);
    arm->cleanup.call = call;
    ++p->run.nesting.atomic;
    if (call->expr.len == 3)
        return arm;
    p->context = "sig_atomic";
    p->context_arity = 1;
    return pl_call_atom(p, call->expr.elems[1], arm, g->handler, depth);
}

/* A guarded scope returns only its first proof.
 * Put its exit below the body's alternatives, so inner cleanups finish
 * before publication and a discarded continuation always rolls back. */
static bool start_scope(Pl *p, Goal *g, int64_t *budget) {
    Mark before = mark(p);
    Atom *call = g->cleanup.call;
    size_t depth = p->run.depth + 1;
    Goal *marker = pl_goal(p, SCOPE_FAIL, NULL, g->handler, depth);
    marker->cleanup.outer = p->run.cleanup;
    marker->cleanup.returned = 0;
    Goal *finish = pl_goal(p, SCOPE_SUCCEED, g->next, g->handler, depth);
    finish->conditional = true;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(call->expr.elems[0]));
    Goal *body = pl_call_atom(p, call->expr.elems[*name == 'w' ? 2 : 1], finish, g->handler, depth);
    if (!body)
        return false;
    if (!pl_enter_scope(p, marker, g)) {
        if (p->error)
            return false;
        pl_reset(p, before);
        p->run.todo = g;
        if (!p->run.wake_at)
            *budget = 0;
        return true;
    }
    p->run.cleanup = marker;
    p->run.todo = body;
    return true;
}

static bool arm_cleanup(Pl *p, Goal *g) {
    Atom *call = g->cleanup.call;
    unsigned n = call->expr.len - 1;
    p->context = pl_symbol_spelling(p, atom_symbol_current_id(call->expr.elems[0]));
    p->context_arity = n;
    if (!pl_check_callable(p, call->expr.elems[n]))
        return false;
    size_t depth = p->run.depth + 1;
    Goal *rest = g->next;
    g->op = CLEANUP_FAIL;
    g->next = NULL;
    g->cut = depth;
    g->cleanup.outer = p->run.cleanup;
    g->cleanup.returned = 0;
    /* The setup has run. The obligation takes the slot reserved for it
     * before anything else asks for memory. */
    --p->run.nesting.atomic;
    push_choice(p, g);
    p->run.cleanup = g;
    p->run.choices[depth - 1].resume = pl_scan_save(p, g);
    Goal *leave = pl_goal(p, CLEANUP_EXIT, rest, g->handler, depth);
    Goal *body = pl_call_atom(p, call->expr.elems[n > 2 ? 2 : 1], leave, g->handler, depth);
    if (!body)
        return false;
    p->run.todo = body;
    return true;
}

static void detach(Pl *p, Goal *marker) {
    assert(marker == p->run.cleanup && marker->cut);
    if (marker->cleanup.returned)
        forget_return(p, marker);
    p->run.cleanup = marker->cleanup.outer;
    pl_prune(p, marker->cut - 1);
}

void pl_close_scope(Pl *p, Goal *marker, bool success) {
    assert(marker && marker->op == SCOPE_FAIL);
    detach(p, marker);
    pl_leave_scope(p, marker, success);
}

/* The term LABEL(A), or the atom LABEL. */
static Atom *labelled(Pl *p, Name label, Atom *a) {
    Scan *s = p->run.scan;
    Atom *name = atom_symbol_id(&s->terms, pl_name_symbol(p, intern(p, label)));
    Atom *term = !name ? NULL : a ? atom_expr2(&s->terms, name, a) : name;
    if (!term)
        pl_exhausted();
    return term;
}
/* The ball of an exception. The one for want of memory is made only when
 * something reads it. */
static Atom *ball_of(Pl *p, Atom *ball) {
    if (ball)
        return ball;
    ball = pl_capture_term(p, p->memory_error, &p->run.scan->terms);
    return pl_assigns(p) || atom_has_vars(ball) ? pl_fresh_image(p, ball) : ball;
}

/* What a small cleanup, such as closing a file, needs for itself. */
enum { CLEANUP_ROOM = 2048 };

/* What the catcher has woken runs after the cleanup, and not at all if the
 * call fails or raises. After a cut it follows all that the cut discards. */
static Goal *woken_after(Pl *p, Goal *after, Termination reason) {
    bool cut = reason == CLEAN_CUT;
    Goal *rest = p->run.todo = cut ? after->next : after;
    pl_wake(p);
    Goal *woken = p->run.todo;
    if (woken == rest || !(cut || reason == CLEAN_EXIT) || (rest && rest->op == PROPAGATE))
        return after;
    if (!cut)
        return woken;
    Goal *again = pl_raw(p->heap, sizeof(*again));
    *again = *after;
    again->next = woken;
    return again;
}

/* Once the marker leaves the choice stack no path can run it twice. It
 * leaves when all that its cleanup starts with is there. A request that is
 * refused before finds it in its place, so the cleanup runs for that error.
 * A failed cleanup takes its private alternative. Success discards
 * that alternative and any other cleanup proofs, keeping bindings. The
 * catcher gets a copy of the ball. */
static void finalize(Pl *p, Goal *marker, Termination reason, Goal *after, Handler *outer,
                     Atom *ball) {
    Scan *s = p->run.scan;
    Atom *call = marker->cleanup.call;
    unsigned n = call->expr.len - 1;
    p->run.todo = after;
    if (n == 4) {
        static const Name labels[] = {[CLEAN_EXIT] = "exit",
                                      [CLEAN_FAIL] = "fail",
                                      [CLEAN_CUT] = "!",
                                      [CLEAN_ERROR] = "exception",
                                      [CLEAN_EXTERNAL] = "external_exception"};
        bool raised = reason == CLEAN_ERROR || reason == CLEAN_EXTERNAL;
        Atom *why = labelled(p, labels[reason], raised ? ball_of(p, ball) : NULL);
        if (raised)
            why = pl_copy_waiting(p, why, false);
        if (!meet(p, call->expr.elems[3], why)) {
            p->error = NULL; /* that the catcher would contain itself */
            detach(p, marker);
            return;
        }
        if (p->run.delays.service)
            after = woken_after(p, after, reason);
    }
    Handler *h = new_handler(p, outer);
    h->depth = marker->cut - 1;
    h->finalizer = reason;
    h->rest = after;
    h->mark = mark(p);
    h->checkpoint = pl_scan_save(p, NULL);
    Goal *done = pl_goal(p, CLEANUP_DONE, NULL, h, h->depth);
    Goal *commit = pl_goal(p, COMMIT, done, h, h->depth);
    Goal *body = shared_call(p, call->expr.elems[n], commit, h, h->depth + 1);
    done = pl_scan_save(p, done);
    if (!arena_try_reserve(p->heap, CLEANUP_ROOM) || !arena_try_reserve(&s->terms, CLEANUP_ROOM))
        pl_exhausted();
    detach(p, marker);
    push_choice(p, done);
    ++p->run.finishing;
    p->run.todo = body;
}

/* Cut preserves the selected branch. A failed search or a throw
 * restores the state just after setup. Revisit the cut instruction
 * after each cleanup so nested cleanups run inside out. */
static bool commit(Pl *p, Goal *g, int64_t *budget) {
    if (p->run.producer && (g->op == CUT || g->op == COMMIT) && !pl_table_cut(p, g->cut))
        return false;
    Goal *marker = p->run.cleanup;
    if (marker && marker->cut > g->cut) {
        if (marker->op == SCOPE_FAIL) {
            Atom *undo = pl_scope_compensation(p, marker, false);
            pl_close_scope(p, marker, false);
            p->run.todo = undo ? pl_call_atom(p, undo, g, g->handler, p->run.depth) : g;
            return p->run.todo != NULL;
        }
        finalize(p, marker, CLEAN_CUT, g, g->handler, NULL);
        return true;
    }
    pl_prune(p, g->cut);
    if (g->op == ARM_CLEANUP)
        return arm_cleanup(p, g);
    if (g->op == SCOPE_SUCCEED) {
        assert(marker && marker->op == SCOPE_FAIL && marker->cut == g->cut);
        Atom *check;
        if (!pl_commit_check(p, marker, &check)) {
            if (p->error)
                return false;
            p->run.todo = g;
            if (!p->run.wake_at)
                *budget = 0;
            return true;
        }
        if (check) {
            p->run.todo = pl_call_atom(p, check, g, g->handler, g->cut);
            return p->run.todo != NULL;
        }
        /* The scope is still open while its text is handed over, so an
         * error on the way closes it like any other. */
        bool delivered = pl_deliver_output(p, marker);
        Atom *undo = pl_scope_compensation(p, marker, true);
        pl_close_scope(p, marker, true);
        if (undo) {
            p->run.todo = pl_call_atom(p, undo, g->next, g->handler, p->run.depth);
            return p->run.todo != NULL;
        }
        return delivered;
    }
    return g->op != REJECT;
}

static bool unwinds(Pl *p, Atom *ball) {
    const Atom *t = pl_scan_resolve(p, ball);
    return t->kind == ATOM_EXPR && t->expr.len == 2 && atom_is_symbol(t->expr.elems[0], "unwind");
}
/* A ball unwind(_) is for the outermost level. In SWI-Prolog a recovery sees it,
 * for one answer, and then it goes on, unless the recovery is '$unwound'. */
static Goal *recovery(Pl *p, Handler *h, Atom *ball) {
    if (h->limit == h) {
        Goal *result = pl_goal(p, LIMIT_RESULT, h->rest->next, h->outer, h->depth);
        result->limit = h->rest->limit;
        result->otherwise = true;
        return result;
    }
    if (!pl_swi(p) || !unwinds(p, ball))
        return protected_call(p, h, true);
    Atom *goal = operand(p, h->scope, 2);
    PlQualified bare = pl_qualified(goal);
    while (pl_next_module(p, &bare))
        ;
    if (atom_is_symbol(bare.value, "$unwound"))
        return protected_call(p, h, true);
    Atom *once = pl_term(p, "once", goal), *again = pl_term(p, "throw", ball);
    return shared_call(p, pl_term(p, "call_cleanup", once, again), h->rest, h->outer, h->depth);
}
/* Which of two exceptions goes on. BALL is a live term, NULL the error for
 * want of memory. */
static int urgency(Pl *p, Atom *ball) {
    Atom *t = ball ? (Atom *)pl_scan_resolve(p, ball) : NULL;
    if (!t)
        return 2;
    if (atom_is_symbol(t, "time_limit_exceeded"))
        return 3;
    if (t->kind != ATOM_EXPR || t->expr.len < 2)
        return 0;
    Atom *of = (Atom *)pl_scan_resolve(p, t->expr.elems[1]);
    bool compound = of->kind == ATOM_EXPR && of->expr.len == 2;
    if (unwinds(p, t))
        return compound && atom_is_symbol(of->expr.elems[0], "halt")          ? 6
               : compound && atom_is_symbol(of->expr.elems[0], "thread_exit") ? 5
               : atom_is_symbol(of, "abort")                                  ? 4
                                                                              : 0;
    if (t->expr.len == 3 && atom_is_symbol(t->expr.elems[0], "error"))
        return compound && atom_is_symbol(of->expr.elems[0], "resource_error") ? 2 : 1;
    return 0;
}

static PlStoredTerm kept_ball(Pl *p, Atom *live) {
    return pl_store_term(p, p->saved, live);
}
static Atom *bare(const PlStoredTerm *ball) {
    return ball->waits ? ball->term->expr.elems[1] : ball->term;
}
static Goal *propagate(Pl *p, Atom *ball, Handler *h, bool thrown, Atom *notice) {
    Goal *goal = pl_goal(p, PROPAGATE, NULL, h, 0);
    goal->propagation.ball = ball;
    goal->propagation.notice = notice;
    goal->propagation.explicit_ball = thrown;
    goal->propagation.selected = goal->propagation.condition_threw = false;
    return goal;
}

/* The condition runs inside its own exception boundary. Failure
 * retries at the outer handler. First success commits to recovery. */
static Goal *guard_condition(Pl *p, Handler *outer, Goal *accept, Goal *reject) {
    Handler *test = new_handler(p, outer);
    test->depth = p->run.depth;
    test->finalizer = CHECK_CATCHER;
    test->rest = reject;
    test->mark = mark(p);
    test->checkpoint = pl_scan_save(p, NULL);
    pl_choice(p, reject);
    p->run.step_handler = test;
    return pl_goal(p, COMMIT, accept, test, test->depth);
}

/* Test an attributed catcher in the state at the throw. Keep the
 * exception independent of the test's bindings. The selected handler
 * is known before unwinding cleanups. */
static void check_catcher(Pl *p, Handler *h, Atom *condition, const PlStoredTerm *kept, bool thrown,
                          bool condition_threw) {
    Atom *original = pl_restore_term(p, kept);
    Goal *accept = propagate(p, original, h, thrown, NULL);
    Goal *reject = propagate(p, original, h->outer, thrown, NULL);
    reject->propagation.condition_threw = condition_threw;
    accept->propagation.selected = true;
    Goal *commit = guard_condition(p, h, accept, reject);
    p->run.todo = pl_syntax_goal(p, condition, commit, p->run.depth);
}

/* Publish only complete entries. A refusal while copying a term must
 * leave neither a scheduled action nor part of its image in the log. */
static bool save_undo(Pl *p, PlUndoLog *log, Atom *goal) {
    ArenaMark before = arena_mark(&log->store);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        arena_reset(&log->store, before);
        pl_leave(&guard);
        pl_exhausted();
    }
    PlStoredTerm saved = pl_store_term(p, &log->store, goal);
    PlUndo *item = pl_raw(&log->store, sizeof(*item));
    pl_leave(&guard);
    if (pl_undo_bytes(&p->run) > p->stack_limit) {
        arena_reset(&log->store, before);
        return pl_stack_exhausted(p);
    }
    *item = (PlUndo){p->run.undos, before, saved.term, saved.waits};
    p->run.undos = log->top = item;
    return true;
}

/* undo/1 has one deterministic answer. Registration must not itself
 * introduce a retry. The saved goal owns its variables, including those
 * whose values change between registration and rollback. */
bool pl_register_undo(Pl *p, const PlCall *call) {
    Atom *goal = call->args[0];
    if (p->run.finishing)
        for (Handler *h = p->run.step_handler; h; h = h->outer)
            if (h->finalizer == CLEAN_UNDO) {
                Atom *value = pl_value(p, goal);
                if (!pl_has(value, ":", 2))
                    value = pl_term(p, ":", pl_module_atom(p, NULL), value);
                p->context = "$undo";
                return pl_atom_permission(p, "undo", "goal", value);
            }
    if (!p->run.undo_log) {
        PlUndoLog *log = calloc(1, sizeof(*log));
        if (!log || !arena_try_init_detached(&log->store)) {
            free(log);
            pl_exhausted();
        }
        p->run.undo_log = log;
    }
    return save_undo(p, p->run.undo_log, goal);
}

/* A protected action has one local commit. Its failure continues
 * at the same point as its first success. */
static Handler *action_handler(Pl *p, Goal *rest, Termination reason) {
    Handler *h = new_handler(p, rest->handler);
    h->depth = p->run.depth;
    h->finalizer = reason;
    h->rest = rest;
    h->mark = mark(p);
    h->checkpoint = pl_scan_save(p, NULL);
    return h;
}
static void run_action(Pl *p, Handler *h, Atom *call) {
    Goal *done = pl_goal(p, CLEANUP_DONE, NULL, h, h->depth);
    Goal *cut = pl_goal(p, COMMIT, done, h, h->depth);
    Goal *body = shared_call(p, call, cut, h, h->depth + 1);
    pl_choice(p, done);
    ++p->run.finishing;
    p->run.todo = body;
}
/* Deliver the most urgent exception after exhausting the undo batch. */
static bool undo_next(Pl *p, Goal *g) {
    PlUndoLog *log = p->run.undo_log;
    PlUndo *item = log->top;
    if (item == p->run.undos) {
        Atom *ball = g->propagation.ball;
        if (ball)
            p->run.todo = propagate(p, ball, g->handler, g->propagation.explicit_ball, NULL);
        else
            p->run.depth = g->cut; /* hand the protected slot back to its owner */
        return true;
    }
    Handler *h = action_handler(p, g, CLEAN_UNDO);
    Atom *call = pl_restore_term(p, &(PlStoredTerm){item->goal, item->waits});
    run_action(p, h, call);
    log->top = item->previous;
    arena_reset(&log->store, item->before);
    return true;
}

/* A cut finishes pruning every affected alternative, even when a
 * cleanup throws. On an external exception the original handler is
 * already selected. Other discarded choices observe any new ball,
 * while the selected handler still receives the original. */
static bool secondary_throw(Pl *p, Handler *h, const PlStoredTerm *kept, bool thrown) {
    Goal *rest = h->rest;
    if (h->finalizer == CLEAN_COMPENSATE) {
        /* A program exception from a rollback listener cannot replace
         * the original ball. An actual allocation refusal has no stored
         * term and must reach the ordinary memory recovery path. */
        if (!kept->term)
            return false;
        p->run.todo = rest;
        return true;
    }
    if (h->finalizer == CLEAN_UNDO) {
        Atom *ball = pl_restore_term(p, kept);
        if (!rest->propagation.ball ||
            urgency(p, rest->propagation.ball) < urgency(p, ball)) {
            rest->propagation.ball = ball_of(p, ball);
            rest->propagation.explicit_ball = thrown;
        }
        p->run.todo = rest;
        return true;
    }
    if (h->finalizer == CLEAN_CUT && rest->conditional)
        /* A local commit (a condition or negation) is interrupted by
         * a throw. An enclosing clause cut finishes its entire range. */
        return false;
    if (h->finalizer != CLEAN_EXTERNAL && h->finalizer != CLEAN_CUT && h->finalizer != CLEAN_ERROR)
        return false;
    Atom *ball = pl_restore_term(p, kept);
    int weight = urgency(p, ball);
    if (h->finalizer == CLEAN_EXTERNAL) {
        if (!rest->propagation.notice || weight > urgency(p, rest->propagation.notice))
            rest->propagation.notice = ball_of(p, ball);
    } else if (h->finalizer == CLEAN_CUT) {
        Goal *earlier = rest->op == COMMIT ? rest->next : NULL;
        if (!earlier || earlier->op != PROPAGATE ||
            urgency(p, earlier->propagation.ball) < weight)
            rest = pl_goal(p, COMMIT, propagate(p, ball, h->outer, thrown, NULL), h->outer,
                           rest->cut);
    } else if (weight > urgency(p, rest->propagation.ball)) {
        /* Cleanup can change the pending value. It cannot change
         * which recovery was selected at the original throw. */
        rest->propagation.ball = ball;
        rest->propagation.explicit_ball = thrown;
    }
    p->run.todo = rest;
    return true;
}

/* A catch frame belongs to the protected goals, never to the continuation
 * reached on their success. A later retry restores the frame with the goal.
 * ORIGIN threw the ball or passes it on. Without it the ball is the error of
 * a built-in. In SWI-Prolog a handler is chosen before the search goes back.
 * Trial unification cannot change the branch or the ball, so all trials share
 * one image of it. ISO matches only after rollback. */
static bool trace_exception(Pl *, Handler *, size_t, const PlStoredTerm *,
                            const PlStoredTerm *, bool, bool, bool);

static bool unwind_ball(Pl *p, Handler *h, Goal *origin, bool thrown) {
    if (p->run.refused > 1) {
        /* Not even the memory of what it protected was enough. */
        detach(p, p->run.cleanup);
        p->run.refused = 0;
    }
    bool sent = origin && origin->op == PROPAGATE;
    bool selected = sent && origin->propagation.selected;
    bool condition_threw = sent && origin->propagation.condition_threw;
    if (origin && !sent && h && !pl_swi(p) && pass_fields(p, h, origin))
        return true;
    Scan *s = p->run.scan;
    Atom *ball = sent ? origin->propagation.ball : origin ? operand(p, origin, 0) : NULL;
    bool memory = sent ? !ball : p->error == p->memory_error;
    bool shows = !memory && p->run.tracing && !p->run.profiled && (p->trace.visible & 256);
    bool show = shows && (!sent || origin->port != PL_DEBUG_EXCEPTION);
    if (!h && !p->run.cleanup && !show) {
        if (origin)
            p->error = ball ? pl_observe_term(p, s->projection, ball) : p->memory_error;
        return false;
    }
    ArenaMark saved = arena_mark(p->saved);
    PlStoredTerm kept = {0};
    if (origin)
        kept = kept_ball(p, ball);
    else if (!memory)
        kept.term = pl_capture_term(p, p->error, p->saved);
    PlStoredTerm notice = kept_ball(p, sent ? origin->propagation.notice : NULL);
    p->error = NULL;
    /* If the ball leaves what was done for a signal, the others wait no longer. */
    p->run.postponed = 0;
    /* A transaction or mutex runs a delimited call. Choose handlers
     * inside it before unwinding. The caller sees the final exception
     * after rollback, with its own bindings restored. */
    Goal *boundary = p->run.cleanup;
    while (boundary && boundary->op != SCOPE_FAIL)
        boundary = boundary->cleanup.outer;
    size_t floor = boundary ? boundary->cut : 0;
    for (; h || p->run.cleanup || show; h = h->outer) {
        Atom *image = NULL;
        if (pl_swi(p) && !memory && !selected)
            for (; h && h->depth >= floor && !h->finalizer; h = h->outer) {
                if (!image)
                    image = pl_fresh_image(p, bare(&kept));
                Atom *condition = NULL;
                if (pl_try_catcher(p, h->scope, image, &condition))
                    break;
                if (condition) {
                    check_catcher(p, h, condition, &kept, thrown, condition_threw);
                    arena_reset(p->saved, saved);
                    return true;
                }
                if (!p->error)
                    continue;
                /* The catcher would contain itself. That error goes on
                 * from here, and the ball is forgotten. */
                kept = (PlStoredTerm){.term = pl_capture_term(p, p->error, p->saved)};
                p->error = NULL;
                thrown = false;
                image = NULL;
            }
        Goal *marker = p->run.cleanup;
        size_t stop = h ? h->depth : 0;
        if (marker && marker->cut > stop)
            stop = marker->cut;
        if (p->run.profiled)
            profile_unwind(p, stop);
        if (show) {
            bool known = selected || (h && h->depth >= floor && !h->finalizer);
            if (trace_exception(p, h, stop, &kept, &notice, thrown, known, condition_threw)) {
                arena_reset(p->saved, saved);
                return true;
            }
        }
        show = shows;
        if (!h && !marker)
            break;
        if (marker && (!h || marker->cut > h->depth)) {
            assert(marker->cut <= p->run.depth);
            Choice entry = p->run.choices[marker->cut - 1];
            p->run.step_handler = h;
            PlStoredTerm undo = {0};
            if (marker->op == SCOPE_FAIL) {
                if (!memory)
                    undo = kept_ball(p, pl_scope_compensation(p, marker, false));
                pl_close_scope(p, marker, false);
            } else {
                pl_prune(p, marker->cut);
                ++p->run.refused;
            }
            pl_scan_restore(p, entry.resume);
            reset_branch(p, entry.mark);
            if (memory)
                release_spare(p);
            ball = pl_restore_term(p, &kept);
            bool external = marker->cleanup.returned != 0;
            Atom *told = external ? pl_restore_term(p, &notice) : NULL;
            Atom *compensate = undo.term ? pl_restore_term(p, &undo) : NULL;
            arena_reset(p->saved, saved);
            Goal *send = propagate(p, ball, h, thrown, told);
            send->propagation.condition_threw = condition_threw;
            send->propagation.selected =
                selected || (!memory && h && h->depth >= floor && !h->finalizer);
            if (marker->op == SCOPE_FAIL) {
                if (compensate)
                    run_action(p, action_handler(p, send, CLEAN_COMPENSATE), compensate);
                else
                    p->run.todo = send;
                return true;
            }
            finalize(p, marker, external ? CLEAN_EXTERNAL : CLEAN_ERROR, send, h,
                     told ? told : ball);
            p->run.refused = 0;
            return true;
        }
        restore_handler(p, h, memory);
        if (h->finalizer == CHECK_CATCHER) {
            /* A new exception wins ties during a constraint test.
             * Nothing in the untested recovery is protected by it. */
            Goal *reject = h->rest;
            reject->propagation.condition_threw = true;
            Atom *other = pl_restore_term(p, &kept);
            if (urgency(p, other) >= urgency(p, reject->propagation.ball)) {
                reject->propagation.ball = other;
                reject->propagation.explicit_ball = thrown;
            }
            p->run.todo = reject;
            p->run.step_handler = reject->handler;
            arena_reset(p->saved, saved);
            return true;
        }
        if (h->finalizer) {
            assert(p->run.finishing);
            --p->run.finishing;
            if (p->run.closing && !p->run.finishing && h->finalizer != CLEAN_UNDO) {
                arena_reset(p->saved, saved);
                p->run.todo = NULL;
                return true;
            }
            if (secondary_throw(p, h, &kept, thrown)) {
                arena_reset(p->saved, saved);
                return true;
            }
            continue;
        }
        ball = memory ? ball_of(p, NULL) : pl_restore_term(p, &kept);
        /* The ball has outlasted a retry: it was stored for good. */
        if (ball->kind != ATOM_SYMBOL)
            pl_note_stored(p);
        if (pl_swi(p) && !selected && pl_waits(p)) {
            /* Memory refusal has to release the protected branch before
             * testing the condition. Keep its priority during the test. */
            Goal *on = propagate(p, memory ? NULL : ball, h->outer, thrown, NULL);
            Goal *commit = guard_condition(p, h->outer, recovery(p, h, ball), on);
            arena_reset(p->saved, saved);
            p->run.todo = pl_match_catcher(p, h->scope, ball)
                              ? commit
                              : pl_goal(p, FAIL, NULL, commit->handler, h->depth);
            return true;
        }
        if (!pl_match_catcher(p, h->scope, ball) && !selected)
            continue;
        arena_reset(p->saved, saved);
        if (selected && p->run.delays.service) {
            /* The trial's writes have been undone. Queue the actual
             * bindings now, and run their goals at recovery's first
             * return to the scheduler. */
            p->run.todo = NULL;
            pl_wake(p);
            p->run.after_entry = p->run.todo;
            p->run.entry = ENTER_RECOVERY;
        }
        p->run.todo = recovery(p, h, ball);
        return true;
    }
    p->error = kept.term ? pl_observe_term(p, NULL, bare(&kept)) : p->memory_error;
    return false;
}

static bool handle(Pl *p, Handler *h, Goal *origin, bool thrown) {
    p->run.after_entry = NULL;
    bool caught = unwind_ball(p, h, origin, thrown);
    if (!caught && (p->run.undos || p->run.undo_pending)) {
        Atom *ball = p->error == p->memory_error ? NULL
            : pl_capture_term(p, p->error, &p->run.scan->terms);
        p->error = NULL;
        p->run.undos = NULL;
        p->run.undo_pending = true;
        p->run.todo = propagate(p, ball, NULL, thrown, NULL);
        caught = true;
    }
    if (caught && p->run.undo_pending)
        p->run.step_handler = p->run.todo ? p->run.todo->handler : NULL;
    return caught;
}

/* A protected call owns an allowance up to its next answer. A retry
 * re-enters that same protection. Work done by the caller between
 * answers has its own handlers and consumes none of the allowance. */
bool pl_inference_limit(Pl *p, const PlCall *call) {
    Atom *value = pl_value(p, call->args[1]);
    uint64_t allowance = UINT64_MAX;
    p->context = "$inference_limit";
    p->context_arity = 2;
    if (!atom_is_symbol(value, "infinite")) {
        if (value->kind == ATOM_SYMBOL || cetta_term_is_nil(value, p->lists))
            return pl_atom_domain(p, "inference_limit", value);
        int64_t most;
        if (!pl_int_argument(p, value, &most))
            return false;
        if (most < 0)
            return pl_atom_domain(p, "not_less_than_zero", value);
        allowance = (uint64_t)most;
    }
    p->context = "catch";
    p->context_arity = 3;
    Goal *g = call->goal;
    Goal *end = pl_goal(p, LIMIT_RESULT, g->next, g->handler, p->run.depth);
    end->limit.result = call->args[2];
    end->limit.allowance = allowance;
    end->limit.until = 0;
    /* Use the same handler selection and cleanup order as catch/3.
     * The marker alone is matched. The result unifies after rollback. */
    Goal *scope = pl_goal(p, CATCH_GOAL, end, g->handler, p->run.depth);
    Atom *yes = pl_symbol_atom(p, "true");
    scope->compiled.code = NULL;
    scope->compiled.syntax = pl_term(p, "catch", yes,
                                     pl_symbol_atom(p, "inference_limit_exceeded"), yes);
    Handler *h = catcher(p, scope);
    h->limit = h;
    Goal *body = pl_call_atom(p, call->args[0], end, h, h->depth);
    if (!body)
        return false;
    p->run.asked = pl_goal(p, SUCCEED, body, g->handler, g->cut);
    return true;
}

/* Nested allowances intersect. Cache the first forbidden call rather
 * than decrementing every enclosing counter at every step. A retry can
 * re-enter several enclosing calls at once. Thread the inactive entries
 * back from the outermost, without recursion or allocation. */
static void renew_limits(Handler *h, uint64_t now) {
    Goal *inner = NULL;
    for (; h && !h->rest->limit.until; h = h->outer ? h->outer->limit : NULL) {
        h->rest->limit.inner = inner;
        inner = h->rest;
    }
    uint64_t last = h ? h->rest->limit.until : UINT64_MAX;
    while (inner) {
        Goal *g = inner;
        inner = g->limit.inner;
        if (now < last && g->limit.allowance < last - now)
            last = now + g->limit.allowance;
        g->limit.until = last;
    }
}

static bool debit_inference(PlControl *run, Handler *h) {
    uint64_t now = run->inferences;
    if (!h->rest->limit.until)
        renew_limits(h, now);
    if (now < h->rest->limit.until) {
        ++run->inferences;
        return true;
    }
    /* A catcher within the protected call can intercept the exception.
     * Leave room for its recovery and for mandatory cleanup. */
    h->rest->limit.until = UINT64_MAX;
    return false;
}

/* Calls and redos are observations. Rearranging a conjunction, suspending
 * and resuming it, or reclaiming its store consumes no inferences. */
static bool enters_procedure(const Code *code) {
    if (code->called_goal)
        return true;
    if (code->op == CALL && code->inline_test && pl_names_procedure(code))
        return pl_settles(pl_effective_pred(code->declaration));
    return ((code->op == ARITHMETIC || code->op == CALL) && !code->inline_test) ||
           code->op == COPY_TERM || code->op == CHECK_UNIFY || code->op == REFUTE_UNIFY ||
           code->op == CATCH_GOAL || code->op == THROW_GOAL ||
           (code->op == FAIL && has(code->term, "false", 0));
}
static bool inference(const Goal *g) {
    switch (g->op) {
    case SUCCEED: return g->body_retry;
    case ARITHMETIC: return enters_procedure(g->compiled.code);
    case ENTER_ATOMS: {
        const Code *code = g->compiled.code;
        if (code)
            return enters_procedure(code);
        const Atom *goal = g->compiled.syntax;
        /* Negation and an in-body meta-call transfer control to their
         * operand. The operand is counted when entered. */
        return !pl_has(goal, "\\+", 1) && !(g->inside && pl_has(goal, "call", 1));
    }
    case RETRY_BUILTIN:
    case TABLE_NEXT:
    case NEXT_ROW: return true;
    default: return false;
    }
}

/* A depth cutoff rejects a branch. A shallower alternative may still
 * prove the goal. The boundary reports a cutoff only if search up to
 * the next answer was incomplete. Nested depth observations are local. */
bool pl_depth_limit(Pl *p, const PlCall *call) {
    size_t bound;
    p->context = "$depth_limit";
    p->context_arity = 3;
    if (!pl_count_argument(p, call->args[1], &bound))
        return false;
    if (bound == PL_ANY_COUNT)
        return pl_instantiation(p);
    if (p->run.depth >= UINT32_MAX)
        return pl_stack_exhausted(p);
    p->context = "catch";
    p->context_arity = 3;
    Goal *g = call->goal;
    size_t index = p->run.depth + 1;
    Goal *stop = pl_goal(p, DEPTH_FAILED, g->next, g->handler, index);
    Goal *end = pl_goal(p, DEPTH_ANSWER, g->next, g->handler, index);
    end->limit.result = stop->limit.result = call->args[2];
    stop->limit.allowance = bound;
    stop->limit.until = 0;
    Goal *body = pl_call_atom(p, call->args[0], end, g->handler, index);
    if (!body)
        return false;
    Goal *target = body->target;
    bool composite = pl_branch(target->op) || target->op == NEGATE ||
                     (target->op == ENTER_ATOMS && !target->compiled.code &&
                      pl_has(target->compiled.syntax, "\\+", 1));
    Goal *start = pl_goal(p, SUCCEED, body, g->handler, g->cut);
    pl_choice(p, stop);
    p->run.nesting.observer = (uint32_t)index;
    p->run.nesting.level = composite;
    p->run.asked = start;
    return true;
}

static Goal *depth_observer(Pl *p) {
    uint32_t i = p->run.nesting.observer;
    assert(i && i <= p->run.depth);
    Goal *stop = p->run.choices[i - 1].resume->next;
    assert(stop && stop->op == DEPTH_FAILED);
    return stop;
}

static bool observe_level(Pl *p, uint64_t level) {
    Goal *stop = depth_observer(p);
    if (level > stop->limit.until)
        stop->limit.until = level;
    return level <= stop->limit.allowance;
}

/* Save a level only when another goal needs it on success. A chain of
 * final calls returns to the oldest such level in one step. Choices
 * and catchers restore their own levels on retry and recovery. */
static Goal *descend(Pl *p, Goal *g) {
    uint64_t level = p->run.nesting.level;
    if (p->run.nesting.observer && !observe_level(p, level + 1))
        return NULL;
    if (level == UINT32_MAX) {
        pl_stack_exhausted(p);
        return NULL;
    }
    if (!g->next || g->next->op != DEPTH_RETURN) {
        Goal *copy = pl_raw(p->heap, sizeof(*copy));
        *copy = *g;
        copy->next = pl_goal(p, DEPTH_RETURN, g->next, g->handler, level);
        g = copy;
    }
    ++p->run.nesting.level;
    return g;
}

static bool branch(Pl *p, Goal *g, Goal *otherwise) {
    if (g->op == SOFT_IF) {
        Goal *then = child(p, g, true, g->next, g->cut);
        if (otherwise) {
            /* The guard belongs to this invocation. Never edit the
             * continuation shared with other proofs of the condition. */
            arm_choice(p, g, pl_goal(p, SUCCEED, otherwise, g->handler, g->cut));
            then = pl_goal(p, PRUNE_ELSE, then, g->handler, p->run.depth);
        }
        p->run.todo = child(p, g, false, then, p->run.depth);
        return true;
    }
    size_t before = p->run.depth;
    if (otherwise)
        arm_choice(p, g, otherwise);
    Goal *then = child(p, g, true, g->next, g->cut);
    Goal *commit = pl_goal(p, COMMIT, then, g->handler, before);
    commit->conditional = true;
    commit->otherwise = otherwise != NULL;
    p->run.todo = child(p, g, false, commit, p->run.depth);
    return true;
}
bool pl_builtin_call(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    p->context = pl_name(t);
    p->context_arity = pl_arity(t);
    *found = false;
    bool ok = pl_builtin(p, g, found);
    return !*found && !p->error && p->extension ? p->extension(p, g, found) : ok;
}
/* A protected or negated goal, whose cuts are its own. */
static Goal *called(Pl *p, Goal *g, Goal *rest) {
    Goal *target = g->target;
    /* A source observation precedes the protected goal. Link the
     * caller's continuation to the goal, leaving the observer in place. */
    if (target->op == DEBUG_PORT && target->port == PL_DEBUG_CALL) {
        target->cut = p->run.depth;
        target->next->handler = target->handler;
        target = target->next;
    }
    target->next = rest;
    target->cut = p->run.depth;
    return g->target;
}
static bool consecutive(Pl *p, Code *code, const PlFrame *f) {
    if ((p->run.counted || p->run.lender) && enters_procedure(code))
        return false;
    return !p->run.delays.service &&
           (code->op == ARITHMETIC || (!f->pending && pl_static_term(code)));
}
static void resume_code(Pl *p, Goal *g, Code *code) {
    p->run.todo = pl_shared_code(p, code, g->compiled.frame, g->next, g->cut);
    if (p->run.todo && p->run.todo != g->next) {
        p->run.todo->conditional = g->conditional;
        body_position(g, p->run.todo, true);
    }
}

/* No conditional choice can escape a read-only guard. Execute the
 * tests in order and enter only the selected branch. A throw still
 * reaches the enclosing handler. */
static bool guarded(Pl *p, Goal *g, int64_t *budget, Code *code) {
    PlFrame *frame = g->compiled.frame;
    Scan *s = pl_assigns(p) ? p->run.scan : NULL;
    ChoicePoint before = s ? search_context_save(&s->search) : (ChoicePoint){0};
    uint32_t placed = s ? s->placed : 0;
    for (Code *test = code->left->left;; test = test->right) {
        bool both = test->op == BOTH;
        if (both)
            pl_charge_step(p, budget);
        pl_charge_step(p, budget);
        if (!pl_run_direct(p, both ? test->left : test, frame)) {
            if (p->error)
                return false;
            /* A failed test has not used any variable. */
            if (s && s->placed != placed) {
                search_context_rollback(&s->search, before);
                s->placed = placed;
            }
            resume_code(p, g, code->right);
            /* A terminal true in the fallback still has one step. */
            if (!p->run.todo)
                p->run.todo = pl_goal(p, SUCCEED, NULL, g->handler, g->cut);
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
    for (;;) {
        /* The caller has already charged the conjunction. */
        pl_charge_step(p, budget);
        Code *left = code->left;
        bool ok = pl_run_direct(p, left, frame);
        if (!ok && p->run.interrupted) {
            p->run.interrupted = false;
            resume_code(p, g, code);
            return true;
        }
        code = code->right;
        if (p->run.scan->open_position) {
            resume_code(p, g, code);
            p->run.todo = pl_each_argument(p, g, left, p->run.todo);
            return true;
        }
        if (!ok)
            return false;
        if (code->op != BOTH || !consecutive(p, code->left, frame) || (*budget >= 0 && *budget < 2))
            break;
        pl_charge_step(p, budget);
    }
    resume_code(p, g, code);
    return true;
}
static const Goal *choice_body(const Pl *p, size_t depth) {
    const Goal *body = p->run.choices[depth - 1].resume;
    return body && body->op == RESTORE_ATOMS ? body->next : body;
}

/* A resumed condition can retire alternatives below a live reader.
 * The slots retain their numbers and restoration records. They no
 * longer make a result nondeterministic. An explicit fail still does. */
static size_t live_depth(const Pl *p, size_t depth, size_t floor) {
    while (depth > floor) {
        const Goal *body = choice_body(p, depth);
        if (!body || body->op != RETIRED_RETRY)
            break;
        --depth;
    }
    return depth;
}
/* The observation's own retry is private. A user choice that precedes
 * the observation remains visible through any number of such retries. */
static size_t observed_depth(const Pl *p, size_t depth, size_t floor) {
    while ((depth = live_depth(p, depth, floor)) > floor) {
        const Goal *g = choice_body(p, depth);
        if (!g || g->op != DEBUG_PORT ||
            (g->port != PL_DEBUG_FAILURE && g->port != PL_DEBUG_SKIP_FAILURE))
            break;
        --depth;
    }
    return depth;
}

static bool tail_reporting(Pl *p) {
    if (p->debug)
        return false;
    Name flag = pl_flag_atom(p, "last_call_optimisation");
    return !flag || !strcmp(flag, "true");
}

/* Failure and success are two exits of the same check. Neither the
 * selected predicate nor its declaration changes what it will prune. */
static Goal *failure_exit(Pl *p, const Goal *check) {
    if (p->run.depth <= check->cut)
        return NULL;
    const Goal *resume = p->run.choices[check->cut].resume;
    Goal *failed = resume && resume->op == RESTORE_ATOMS ? resume->next : NULL;
    return failed && failed->op == UNDETERMINED ? failed : NULL;
}

/* A direct test on a clause slot can fail in the current activation.
 * The same test on a constructed value has its own procedure indicator. */
static bool local_test(const Code *code) {
    Term *call = code->term;
    if (code->op == CALL)
        return (code->supply.kind == PL_SUPPLY_TEST || has(call, "string", 1) ||
                has(call, "rational", 1)) &&
               pl_tag(raw_arg(call, 0)) == VARIABLE;
    if (code->op != UNIFY && code->op != IDENTICAL && code->op != DISTINCT)
        return false;
    Term *a = raw_arg(call, 0), *b = raw_arg(call, 1);
    return (pl_tag(a) == VARIABLE || pl_tag(b) == VARIABLE) &&
           (code->op == UNIFY || (!pl_arity(a) && !pl_arity(b)));
}

/* A direct last call can inherit the caller's check when the caller
 * leaves no choice. A guard also reports where the call was written
 * when debugging keeps that caller alive. */
static void determination_tail(Pl *p, const Goal *g) {
    Goal *check = g->next;
    if (!check || check->op != DETERMINED || check->once.call ||
        !check->once.predicate || !g->compiled.code)
        return;
    const Code *code = g->compiled.code;
    const PlFrame *f = g->compiled.frame;
    if (!f || f->label_base == PL_OWN_LABELS || !f->origin ||
        f->origin->owner != check->once.predicate || local_test(code))
        return;
    Pred *callee = NULL;
    Term *call = code->term;
    if (code->op == CALL) {
        if (pl_names_procedure(code)) {
            if (code->supply.called)
                return;
            callee = pl_effective_pred(code->declaration);
            call = pl_plain_goal(code);
        }
    } else if (code->op != ARITHMETIC && !pl_binary_term_op(code->op) && code->op != FAIL)
        return;
    if (!call || pl_tag(call) != FUNCTOR)
        return;
    Goal *failed = failure_exit(p, check);
    if (!failed)
        return;
    size_t depth = live_depth(p, p->run.depth, check->cut + 1);
    if (!strcmp(check->once.declared, "guard")) {
        /* An ordinary disjunction's first arm still has the other
         * arm as a continuation. A prior goal's choice is different. */
        if (depth > check->cut + 1) {
            const Goal *other = choice_body(p, depth);
            if (other && other->next == check)
                return;
        }
        check->once.declared = failed->once.declared = "guard_in_caller";
    }
    if (depth != check->cut + 1) {
        check->once.kept = true;
        return;
    }
    if (check->once.kept || !tail_reporting(p))
        return;
    if (callee && callee->defined)
        check->once.predicate = failed->once.predicate = callee;
    else
        check->term = failed->term = call;
}

/* G starts what has to succeed exactly once and goes on with NEXT. An
 * alternative below it tells when it failed, and the check after it whether it
 * left others. If it is the last thing in another of its kind, those of the
 * other do for both. */
static Goal *determined(Pl *p, const Goal *g, Pred *pred, Atom *call, Name declared, Goal *next) {
    p->run.determined = true;
    if (next && next->op == DETERMINED &&
        live_depth(p, p->run.depth, next->cut + 1) == next->cut + 1) {
        if (pred && next->once.predicate && !strcmp(next->once.declared, "property") &&
            !tail_reporting(p)) {
            Goal *failed = failure_exit(p, next);
            if (failed)
                next->once.predicate = failed->once.predicate = pred;
        }
        return next;
    }
    if (pred && p->run.depth && !strcmp(declared, "property")) {
        const Goal *outer = choice_body(p, p->run.depth);
        if (outer && outer->op == UNDETERMINED && outer->once.predicate &&
            !strcmp(outer->once.declared, "property") && tail_reporting(p))
            pred = outer->once.predicate;
    }
    Goal *both[2];
    for (unsigned i = 0; i < 2; ++i) {
        both[i] = pl_goal(p, i ? UNDETERMINED : DETERMINED, next, g->handler, p->run.depth);
        both[i]->once.predicate = pred;
        both[i]->once.call = call;
        both[i]->once.declared = declared;
        both[i]->once.kept = false;
    }
    pl_choice(p, both[1]);
    return both[0];
}
/* It failed, or has other answers LEFT. The flag determinism_error says what
 * becomes of that. */
static bool undetermined(Pl *p, Goal *g, bool left) {
    Name action = pl_flag_atom(p, "determinism_error");
    bool warn = action && !strcmp(action, "warning"), silent = action && !strcmp(action, "silent");
    Term *what = pl_indicator(p, "<meta-call>", 1);
    if (g->term)
        what = pl_indicator(p, pl_name(g->term), pl_arity(g->term));
    else if (g->once.predicate)
        what = pl_owner_indicator(p, g->once.predicate);
    else if (g->once.call)
        for (what = deref(pl_image(p, g->once.call).goal); has(what, ":", 2);)
            what = arg(what, 1);
    if (left && (warn || silent)) {
        if (g->once.call)
            pl_prune(p, g->cut);
        else {
            Goal *failed = p->run.choices[g->cut].resume->next;
            assert(failed->op == UNDETERMINED || failed->op == FAIL);
            failed->op = FAIL;
            failed->next = NULL;
        }
    }
    if (silent)
        return left;
    Term *formal = functor(p, "determinism_error", 4);
    Term *fields[] = {what, atom(p, "det"), atom(p, left ? "nondet" : "fail"),
                      atom(p, g->once.declared)};
    pl_fill(formal, 0, fields, 4);
    Term *context = g->once.call || warn ? variable(p) : binary(p, "context", what, variable(p));
    Term *error = binary(p, "error", formal, context);
    if (!warn) {
        p->error = error;
        return false;
    }
    Goal *rest = left ? g->next : pl_goal(p, FAIL, NULL, g->handler, 0);
    p->run.todo = pl_call_term(p, binary(p, "print_message", atom(p, "warning"), error), rest,
                               g->handler);
    return true;
}
/* The goals of a body that has not come to them yet. */
static bool waits_in_body(const Goal *g) {
    switch (g->op) {
    case ENTER_ATOMS:
    case ARITHMETIC:
    case CUT:
    case COMMIT:
    case PRUNE_ELSE:
    case REJECT:
    case SUCCEED:
    case FAIL:
    case UNFREEZE:
    case SETTLE:
    case ANNOUNCE:
    case DETERMINE_REST: return true;
    default: return pl_branch(g->op);
    }
}
/* Choice handles are names in the session. A retry or a new query can
 * occupy the same depth, but never has the same handle. An exception
 * boundary can sit between two alternatives at the same stack depth. */
typedef struct {
    size_t depth;
    const Handler *handler;
} ChoiceView;

static bool handler_here(ChoiceView view) {
    return view.handler && view.handler->depth == view.depth;
}
static ChoiceView visible_choice(const Pl *p, size_t depth, const Handler *handler) {
    return (ChoiceView){observed_depth(p, depth, handler ? handler->depth : 0), handler};
}
static uint64_t choice_name(const Pl *p, ChoiceView view) {
    if (handler_here(view))
        return view.handler->choice;
    return view.depth ? p->run.choices[view.depth - 1].number : p->run.root_choice;
}
static bool previous_choice(const Pl *p, ChoiceView *view) {
    if (handler_here(*view))
        view->handler = view->handler->outer;
    else if (view->depth)
        --view->depth;
    else
        return false;
    *view = visible_choice(p, view->depth, view->handler);
    return true;
}
static Name choice_type(const Pl *p, ChoiceView view) {
    if (handler_here(view))
        return "catch";
    if (!view.depth)
        return "top";
    const Goal *body = choice_body(p, view.depth);
    if (!body)
        return "jump";
    switch (body->op) {
    case MATCH_ATOMS: return "clause";
    case RETRY_BUILTIN:
    case INSPECT_ATOMS:
    case NEXT_ROW:
    case TABLE_NEXT: return "foreign";
    case CLEANUP_FAIL:
    case CLEANUP_DONE: return "catch";
    default: return "jump";
    }
}

/* A returned cleanup is pending on an ordinary choice. Committing to
 * an older choice must run it, innermost first. An active finalizer,
 * collector or producer still owns a continuation below the call. */
static bool cut_to(Pl *p, const PlCall *call, size_t to) {
    const Goal *current = call->goal;
    if (p->run.step_handler && p->run.step_handler->depth > to)
        goto protected;
    for (size_t i = p->run.depth; i > to; --i) {
        const Goal *body = choice_body(p, i);
        if (!body)
            continue;
        switch (body->op) {
        case CLEANUP_FAIL:
            if (!body->cleanup.returned)
                goto protected;
            break;
        case FINISH_BAG:
        case TABLE_FINISH:
        case SCOPE_FAIL:
        case CLEANUP_DONE:
        case UNDETERMINED:
        case WORK_STEP:
        case DEPTH_FAILED: goto protected;
        default: break;
        }
    }

    /* A caller can have entered after the requested choice. Its
     * lexical cuts now stop at TO. Copy only the affected prefix and
     * leave every older alternative's continuation unchanged. */
    Goal *rest = current->next, *end = rest;
    while (end && end->cut > to) {
        if (!waits_in_body(end))
            goto protected;
        end = end->next;
    }
    Goal *cut = pl_goal(p, CUT, end, current->handler, to);
    Goal **link = &cut->next;
    for (Goal *x = rest; x != end; x = x->next) {
        if (x->op == PRUNE_ELSE)
            continue;
        Goal *copy = pl_raw(p->heap, sizeof(*copy));
        *copy = *x;
        copy->cut = to;
        *link = copy;
        link = &copy->next;
    }
    *link = end;
    p->run.asked = pl_goal(p, SUCCEED, cut, current->handler, to);
    return true;

protected:
    return pl_atom_permission(p, "cut", "choice", call->args[0]);
}

/* Observe the live continuation. A conjunction may contribute several
 * pending goals of one activation. Tail calls need no return record.
 * The allocation chain also contains expired activations and backtracking
 * states, so it cannot serve as the caller chain. */
typedef struct {
    Goal *site;
    PlFrame *activation;
    size_t ceiling;
    bool pending_call;
    uint64_t retry;
} FrameView;

static FrameView next_frame(Goal *g, PlFrame *skip, size_t ceiling) {
    for (; g; g = g->next) {
        if (g->op != ENTER_ATOMS && g->op != ARITHMETIC && !pl_branch(g->op) &&
            g->op != DEBUG_RESUME && g->op != DEBUG_PORT && !(g->op == SUCCEED && g->last_call))
            continue;
        if (g->op == DEBUG_RESUME && !g->compiled.code)
            return (FrameView){.site = g, .pending_call = true, .ceiling = ceiling};
        PlFrame *f = g->compiled.code ? g->compiled.frame : NULL;
        if (f && f != skip && f->origin)
            return (FrameView){.site = g, .activation = f, .ceiling = ceiling};
    }
    return (FrameView){.ceiling = ceiling};
}

static bool parent_frame(FrameView *view) {
    Goal *g = view->site;
    if (!g) return false;
    if (view->pending_call && view->activation) {
        view->pending_call = false;
        return true;
    }
    if (view->pending_call && (g->port == PL_DEBUG_UNIFY || g->port == PL_DEBUG_REDO ||
        g->port == PL_DEBUG_CUT_CALL || g->port == PL_DEBUG_CUT_EXIT)) {
        /* The body following an intermediate port is still this
         * activation. The caller resumes after the matching exit. */
        for (Goal *at = g->next; at; at = at->next)
            if (at->op == DEBUG_PORT && at->port == PL_DEBUG_RETURN &&
                at->compiled.call_frame == g->compiled.call_frame) {
                g = at;
                break;
            }
    }
    *view = next_frame(g->next, view->activation, g->cut);
    return true;
}

static uint64_t frame_name(Pl *p, FrameView view) {
    if (view.pending_call)
        return view.site->compiled.call_frame;
    if (!p->run.root_frame)
        p->run.root_frame = ++p->serial;
    if (view.retry)
        return view.retry;
    return view.activation ? pl_frame_base(p, view.activation) : p->run.root_frame;
}

/* A jump belongs to the activation of its next instruction. A
 * suspended predicate or catch has its own call, even when its first
 * answer has already returned to the caller. Name that call in the
 * checkpoint, whose lifetime ends on retry or cut. */
static bool choice_frame(Pl *p, ChoiceView choice, Goal *observer, FrameView *frame) {
    bool caught = handler_here(choice);
    if (!caught && !choice.depth) {
        *frame = (FrameView){0};
        return true;
    }
    Goal *checkpoint = caught ? choice.handler->checkpoint
                              : p->run.choices[choice.depth - 1].resume;
    if (!checkpoint || checkpoint->op != RESTORE_ATOMS)
        return false;
    Goal *body = caught ? choice.handler->scope : checkpoint->next;
    if (!body)
        return false;
    if (caught) {
        if (body->op != CATCH_GOAL)
            return false;
    } else if (body->op != RETRY_BUILTIN && !pl_choice_owner(body)) {
        if (body->op != ENTER_ATOMS && body->op != ARITHMETIC && !pl_branch(body->op) &&
            body->op != DEBUG_PORT && body->op != DEBUG_RESUME)
            return false;
        if (!body->compiled.code || !body->compiled.frame || !body->compiled.frame->origin)
            return false;
        *frame = (FrameView){.site = body, .activation = body->compiled.frame,
                             .ceiling = choice.depth};
        if (observer)
            checkpoint->retry_frame = frame_name(p, *frame);
        return true;
    }
    if (observer && !checkpoint->retry_frame && body->op == MATCH_ATOMS) {
        /* The first proof may still be executing inside this clause.
         * Its cut boundary identifies this call even under recursion. */
        FrameView live = next_frame(observer, NULL, p->run.depth);
        const Pred *owner = pl_choice_owner(body);
        while (live.site && live.ceiling >= choice.depth) {
            if (live.site->cut + 1 == choice.depth && live.activation &&
                live.activation->origin->owner == owner) {
                checkpoint->retry_frame = frame_name(p, live);
                *frame = live;
                return true;
            }
            if (!parent_frame(&live))
                break;
        }
    }
    if (!checkpoint->retry_frame && observer)
        checkpoint->retry_frame = ++p->serial;
    if (!checkpoint->retry_frame)
        return false;
    *frame = (FrameView){.site = body, .ceiling = choice.depth, .retry = checkpoint->retry_frame};
    return true;
}

static bool find_frame(Pl *p, FrameView *view, Atom *handle) {
    Atom *id = pl_value(p, handle);
    if (pl_has(id, "none", 0)) return false;
    if (id->kind == ATOM_VAR) return pl_instantiation(p);
    if (p->run.root_frame && pl_is_int64(id) && id->ground.ival > 0) {
        uint64_t wanted = (uint64_t)id->ground.ival;
        do {
            if (view->site && view->site->op == DEBUG_RESUME &&
                view->site->compiled.call_frame == wanted) {
                view->pending_call = true;
                return true;
            }
            if (!view->pending_call &&
                (view->activation ? view->activation->label_base : p->run.root_frame) == wanted)
                return true;
        } while (parent_frame(view));
        ChoiceView choice = visible_choice(p, p->run.depth, p->run.step_handler);
        do {
            FrameView suspended;
            if (choice_frame(p, choice, NULL, &suspended) &&
                (suspended.retry ? suspended.retry == wanted
                                 : suspended.activation && suspended.activation->label_base == wanted)) {
                *view = suspended;
                return true;
            }
        } while (previous_choice(p, &choice));
    }
    return pl_atom_type(p, "frame_reference", handle);
}

static bool frame_choice(const Pl *p, FrameView view) {
    if (view.retry)
        return view.site->op != CATCH_GOAL;
    if (view.pending_call)
        return view.site->alternatives;
    size_t floor = view.site ? view.site->cut : 0;
    size_t top = view.ceiling < p->run.depth ? view.ceiling : p->run.depth;
    return observed_depth(p, top, floor) > floor;
}

static size_t frame_level(FrameView view) {
    size_t n = 0;
    while (parent_frame(&view)) ++n;
    return n;
}

static bool frame_skipped(const Pl *p, FrameView view) {
    if (view.pending_call)
        return view.site->skipped;
    if (!view.activation || !view.site)
        return false;
    /* A skipped parent still executes its children. Only its own
     * entry carries the request to stop at the eventual return. */
    size_t i = view.site->cut;
    if (i > p->run.depth)
        i = p->run.depth;
    while (i) {
        const Goal *g = choice_body(p, i--);
        if (g && g->op == DEBUG_PORT &&
            (g->port == PL_DEBUG_FAILURE || g->port == PL_DEBUG_SKIP_FAILURE) &&
            !g->compiled.returned && g->debug_clause == view.activation->origin)
            return g->port == PL_DEBUG_SKIP_FAILURE;
    }
    return false;
}

/* Source ordinals count executable sites, starting after entry. The
 * next instruction of the caller begins where its suspended call ends. */
static size_t resume_site(FrameView caller) {
    if (!caller.site || !caller.activation) return 0;
    const Code *needle = caller.site->compiled.code;
    const Code *code = caller.activation->origin->code, **pending = NULL;
    size_t n = 0, room = 0, position = 1;
    for (;;) {
        if (code == needle) break;
        if (pl_branch(code->op)) {
            PUSH_TEMP(pending, n, room, code->right);
            code = code->left;
        } else if (code->op == NEGATE && code->left) {
            code = code->left;
        } else {
            if (!n) {
                position = 0;
                break;
            }
            ++position;
            code = pending[--n];
        }
    }
    pl_drop(pending);
    return position;
}

/* A collection before the first observation may already have removed
 * arguments that no remaining instruction could read. */
static Atom *inspect_template(Pl *p, PlFrame *f, Term *term, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        if (i < f->count && f->slots[i])
            continue;
        PlFrame *copy = pl_raw(&p->scratch, sizeof(*f) + count * sizeof(Atom *));
        *copy = (PlFrame){.count = count};
        Atom *gone = pl_symbol_atom(p, "<garbage_collected>");
        for (uint32_t j = 0; j < count; ++j)
            copy->slots[j] = j < f->count && f->slots[j] ? f->slots[j] : gone;
        f = copy;
        break;
    }
    return pl_frame_atom(p, &p->run.scan->terms, term, f);
}
/* The protected goal and the recovery goal are closures in the
 * containing clause's module. The catcher itself is ordinary data. */
static Atom *catch_frame_head(Pl *p, const Goal *g) {
    PlFrame *source = g->compiled.code ? g->compiled.frame : NULL;
    Atom *call = source ? inspect_template(p, source, g->compiled.code->term, source->count)
                        : g->compiled.syntax;
    Name module = source && source->origin ? source->origin->owner->module : NULL;
    Atom *parts[3];
    for (unsigned i = 0; i < 3; ++i) {
        Atom *arg = call->expr.elems[i + 1];
        parts[i] = i == 1 || pl_has(pl_scan_resolve(p, arg), ":", 2)
                       ? arg : pl_term(p, ":", pl_module_atom(p, module), arg);
    }
    return pl_term_of(p, "catch", parts, 3);
}
static Atom *frame_head(Pl *p, FrameView view) {
    Scan *s = p->run.scan;
    PlFrame *f = view.activation;
    if (view.retry)
        return view.site->op == CATCH_GOAL ? catch_frame_head(p, view.site)
                                           : pl_choice_call(p, view.site);
    if (view.pending_call) {
        if (!f)
            return view.site->compiled.pending->goal;
        const Code *code = view.site->compiled.code;
        Term *t = code->term;
        if (code->op == CALL && code->supply.kind == PL_SUPPLY_QUALIFIED)
            t = raw_arg(t, 1);
        Atom *call = pl_frame_atom(p, &s->terms, t, f);
        return pl_tag(t) == VARIABLE ? pl_term(p, "call", call) : call;
    }
    if (!f) {
        Atom *top = s->goal ? s->goal : pl_symbol_atom(p, "<garbage_collected>");
        return pl_term(p, "<meta-call>", pl_term(p, ":", pl_module_atom(p, NULL), top));
    }
    const Clause *c = f->origin;
    return inspect_template(p, f, c->head, c->head_slots);
}

static void count_argument_use(void *state, uint32_t slot) {
    uint8_t *count = state;
    if (count[slot] < 2)
        ++count[slot];
}

/* Clause inspection and the debugger use the same positions. A head
 * argument owns the first occurrence of a bare variable. Other
 * argument positions are reserved. Extra positions name repeated
 * variables without an argument of their own, in first-use order. */
size_t pl_clause_slots(Pl *p, const Clause *c, uint32_t **slots) {
    size_t arity = c->owner->arity;
    uint32_t *layout = pl_raw(&p->scratch, (arity + c->slots + 1) * sizeof(*layout));
    enum { REPEATED = 2, OWN_ARGUMENT = 3 };
    uint8_t *uses = pl_alloc(&p->scratch, ((size_t)c->slots + 1) * sizeof(*uses));
    for (unsigned i = 0; i < arity; ++i) {
        Term *t = raw_arg(c->head, i);
        layout[i] = UINT32_MAX;
        if (pl_tag(t) == VARIABLE && !uses[pl_variable_id(t)]) {
            layout[i] = (uint32_t)pl_variable_id(t);
            uses[layout[i]] = OWN_ARGUMENT;
        } else
            pl_visit_slots(p, t, count_argument_use, uses);
    }
    pl_visit_slots(p, c->body, count_argument_use, uses);
    size_t count = arity;
    for (uint32_t i = 0; i < c->slots; ++i)
        if (uses[i] == REPEATED)
            layout[count++] = i;
    *slots = layout;
    return count;
}

static Atom *frame_argument(Pl *p, FrameView view, size_t n) {
    if (view.pending_call || view.retry) {
        Atom *call = frame_head(p, view);
        return call->kind == ATOM_EXPR && n < call->expr.len ? call->expr.elems[n] : NULL;
    }
    PlFrame *f = view.activation;
    const Clause *c = f ? f->origin : NULL;
    unsigned arity = c ? c->owner->arity : 1;
    if (n <= arity)
        return pl_value(p, frame_head(p, view))->expr.elems[n];
    if (!c || n - arity > f->count) return NULL;
    uint32_t *slots;
    size_t count = pl_clause_slots(p, c, &slots);
    return n <= count && slots[n - 1] < f->count - f->pending ? f->slots[slots[n - 1]] : NULL;
}

static const Pred *frame_predicate(FrameView view) {
    if (view.retry)
        return pl_choice_owner(view.site);
    if (view.pending_call) {
        Code *code = view.site->compiled.code;
        if (!code)
            return view.site->compiled.pending->predicate;
        return code->op == CALL && pl_names_procedure(code) ?
               pl_effective_pred(code->declaration) : NULL;
    }
    return view.activation ? view.activation->origin->owner : NULL;
}

/* A module that does not have the predicate stands for the one that asks, as each does in
 * SWI-Prolog. */
static bool ancestor_goal(Pl *p, FrameView view, Name module, Atom *target, Atom *parent) {
    Name asking = module;
    Atom *plain = pl_unqualified(p, target, "atom", &module);
    if (!plain) return false;
    if (plain->kind == ATOM_VAR) return pl_instantiation(p);
    unsigned arity;
    Name name = pl_called(p, plain, &arity);
    if (!name) return pl_atom_type(p, "callable", target);
    const Pred *wanted = pl_lookup_procedure(p, module, name, arity);
    if (!wanted || !wanted->defined)
        wanted = pl_lookup_procedure(p, asking, name, arity);
    if (!wanted)
        return false;
    wanted = pl_effective_pred((Pred *)wanted);
    do {
        const Pred *pred = frame_predicate(view);
        if (!pred || pl_effective_pred((Pred *)pred) != wanted)
            continue;
        if (!meet(p, plain, frame_head(p, view))) {
            if (p->error) return false;
            continue;
        }
        return !parent || (parent_frame(&view) &&
                           meet(p, parent, pl_integer_atom(p, frame_name(p, view))));
    } while (parent_frame(&view));
    return false;
}

/* Traverse the shared return chain once for a whole trace. An explicit
 * starting frame denotes a call, whereas the other locations describe
 * the site at which a caller is suspended. */
static bool frame_chain(Pl *p, const PlCall *call, FrameView view) {
    Atom *start = pl_value(p, call->args[0]), *count = pl_value(p, call->args[1]);
    bool here = pl_has(start, "here", 0);
    if (!here && !find_frame(p, &view, start))
        return false;
    if (count->kind == ATOM_VAR) return pl_instantiation(p);
    if (!pl_is_int64(count)) return pl_atom_type(p, "integer", count);
    bool goals = pl_has(pl_value(p, call->args[2]), "true", 0);
    size_t max = count->ground.ival < 0 ? SIZE_MAX : (size_t)count->ground.ival;
    size_t level = max ? frame_level(view) : 0, n = 0, room = 0;
    Atom **items = NULL;
    while (n < max) {
        const Clause *c = view.activation ? view.activation->origin : NULL;
        const Pred *pred = frame_predicate(view);
        size_t pc = (here || n) && !view.pending_call ? resume_site(view) : 0;
        Atom *where;
        if (pc) {
            if (!n) ++pc;
            Atom *ref = pl_reference_atom(p, &p->run.scan->terms, c);
            where = pl_term(p, "clause", ref, pl_integer_atom(p, pc));
        } else {
            Atom *pi = pred ? pl_indicator_atom(p, pred->name, pred->arity)
                            : pl_indicator_atom(p, "<meta-call>", 1);
            Atom *m = pl_module_atom(p, pred ? pred->module : p->system);
            where = pl_term(p, pred ? "call" : "foreign", pl_term(p, ":", m, pi));
        }
        Atom *goal = goals ? frame_head(p, view) : pl_integer_atom(p, 0);
        if (goals && pred && pred->module && !pl_is_system(p, pred->module))
            goal = pl_term(p, ":", pl_module_atom(p, pred->module), goal);
        PUSH_TEMP(items, n, room, pl_term(p, "frame", pl_integer_atom(p, level), where, goal));
        if (!parent_frame(&view)) break;
        --level;
    }
    Atom *frames = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return meet(p, call->args[3], frames);
}

/* The next clause, if any, was saved before entering this clause.
 * A choice in the body can reuse its depth after a cut. Compare the
 * identities of live alternatives, independently of the scope of !. */
static bool deterministic(Pl *p, const Goal *g) {
    size_t depth = observed_depth(p, p->run.depth, 0);
    if (!depth)
        return true;
    uint64_t newest = p->run.choices[depth - 1].number;
    if (newest > g->compiled.entered)
        return false;
    /* Last-call elimination exposes the caller's continuation. */
    if (g->last_call && depth <= g->cut && g->next && tail_reporting(p)) {
        const Goal *rest = g->next;
        /* A protected call returns through the handler. A retained
         * clause alternative with this return belongs to the caller
         * itself, even if its entire remaining body was a tail call. */
        if (g->handler && rest == g->handler->rest && depth <= g->handler->depth)
            return true;
        const Goal *older = choice_body(p, depth);
        if (older && older->op == MATCH_ATOMS && older->next == rest)
            return true;
        if (rest->op == SAVE_SOLUTION || (rest->op == COMMIT && rest->otherwise))
            return false;
        if (rest->op == ENTER_ATOMS || pl_branch(rest->op))
            return newest <= rest->compiled.entered;
    }
    return true;
}

bool pl_frame_operation(Pl *p, const PlCall *call) {
    if (!strcmp(call->signature->name, "deterministic"))
        return meet(p, call->args[0], pl_symbol_atom(p, deterministic(p, call->goal)
                                                       ? "true" : "false"));
    FrameView view = next_frame(call->goal, NULL, p->run.depth);
    if (call->signature->arity == 4)
        return frame_chain(p, call, view);
    if (call->signature->arity == 1)
        return meet(p, call->args[0], pl_integer_atom(p, frame_name(p, view)));
    Name context = view.activation ? view.activation->origin->owner->module : NULL;
    if (!find_frame(p, &view, call->args[0]))
        return false;
    Atom *key = pl_value(p, call->args[1]), *value = call->args[2], *answer = NULL;
    const Clause *c = view.activation ? view.activation->origin : NULL;
    const Pred *pred = frame_predicate(view);
    if (view.pending_call)
        c = view.site->debug_clause;
    Name module = pred ? pred->module : p->system;
    if (key->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (pl_has(key, "parent", 0)) {
        if (parent_frame(&view))
            answer = pl_integer_atom(p, frame_name(p, view));
    } else if (pl_has(key, "level", 0)) {
        answer = pl_integer_atom(p, frame_level(view));
    } else if (pl_has(key, "context_module", 0)) {
        answer = pl_module_atom(p, view.pending_call && view.activation
                                  ? view.activation->origin->owner->module
                                  : pred ? pred->module : NULL);
    } else if (pl_has(key, "clause", 0)) {
        if (c)
            answer = pl_reference_atom(p, &p->run.scan->terms, c);
    } else if (pl_has(key, "predicate_indicator", 0)) {
        if (view.pending_call || view.retry) {
            unsigned arity;
            Name name = pl_called(p, frame_head(p, view), &arity);
            if (!name)
                return false;
            answer = pl_indicator_atom(p, name, arity);
        } else
            answer = pred ? pl_indicator_atom(p, pred->name, pred->arity)
                          : pl_indicator_atom(p, "<meta-call>", 1);
        if (module && module != context)
            answer = pl_term(p, ":", pl_module_atom(p, module), answer);
    } else if (pl_has(key, "goal", 0)) {
        answer = frame_head(p, view);
        if (pred && module && module != context)
            answer = pl_term(p, ":", pl_module_atom(p, module), answer);
    } else if (pl_has(key, "parent_goal", 0) || pl_has(key, "parent_goal", 1)) {
        return ancestor_goal(p, view, call->module, value,
                             key->kind == ATOM_EXPR ? key->expr.elems[1] : NULL);
    } else if (pl_has(key, "argument", 1)) {
        Atom *number = pl_part(p, key, 0);
        size_t n;
        if (number->kind == ATOM_VAR) return pl_instantiation(p);
        if (!pl_count_argument(p, number, &n)) return false;
        if (!n) return pl_atom_domain(p, "natural", number);
        answer = frame_argument(p, view, n);
    } else if (pl_has(key, "has_alternatives", 0)) {
        answer = pl_symbol_atom(p, frame_choice(p, view) ? "true" : "false");
    } else if (pl_has(key, "alternative", 0)) {
        while (parent_frame(&view))
            if (frame_choice(p, view)) {
                answer = pl_integer_atom(p, frame_name(p, view));
                break;
            }
    } else if (pl_has(key, "pc", 0)) {
        size_t pc = parent_frame(&view) ? resume_site(view) : 0;
        if (pc) answer = pl_integer_atom(p, pc);
    } else if (pl_has(key, "hidden", 0)) {
        answer = pl_symbol_atom(p, pred && (pred->marks & PL_HIDDEN) ? "true" : "false");
    } else if (pl_has(key, "top", 0)) {
        answer = pl_symbol_atom(p, view.site ? "false" : "true");
    } else if (pl_has(key, "skipped", 0)) {
        answer = pl_symbol_atom(p, frame_skipped(p, view) ? "true" : "false");
    } else {
        return pl_atom_domain(p, "frame_attribute", key);
    }
    return answer && meet(p, value, answer);
}

bool pl_choice_operation(Pl *p, const PlCall *call) {
    ChoiceView view = visible_choice(p, p->run.depth, p->run.step_handler);
    Atom *id = call->args[0];
    if (!strcmp(call->signature->name, "prolog_current_choice"))
        return meet(p, id, pl_integer_atom(p, (int64_t)choice_name(p, view)));
    Atom *word = pl_value(p, id);
    if (!pl_is_int64(word))
        return pl_atom_type(p, "choice", id);
    uint64_t wanted = (uint64_t)word->ground.ival;
    while (choice_name(p, view) != wanted)
        if (!previous_choice(p, &view))
            return pl_atom_existence(p, "choice", id);
    if (call->signature->arity == 1)
        return cut_to(p, call, view.depth);
    Atom *key = pl_value(p, call->args[1]), *value = call->args[2];
    if (key->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", key);
    if (pl_has(key, "parent", 0))
        return previous_choice(p, &view) &&
               meet(p, value, pl_integer_atom(p, (int64_t)choice_name(p, view)));
    if (pl_has(key, "type", 0))
        return meet(p, value, pl_symbol_atom(p, choice_type(p, view)));
    if (pl_has(key, "clause", 0)) {
        if (!view.depth || handler_here(view))
            return false;
        const Clause *c = pl_choice_clause(p, choice_body(p, view.depth));
        return c && meet(p, value, pl_reference_atom(p, &p->run.scan->terms, c));
    }
    if (pl_has(key, "pc", 0) || pl_has(key, "frame", 0)) {
        bool pc = pl_has(key, "pc", 0);
        FrameView frame;
        if (pc && (handler_here(view) || !view.depth || strcmp(choice_type(p, view), "jump")))
            return false;
        if (!choice_frame(p, view, pc ? NULL : call->goal, &frame))
            return false;
        uint64_t answer = pc ? resume_site(frame) : frame_name(p, frame);
        return answer && meet(p, value, pl_integer_atom(p, (int64_t)answer));
    }
    return pl_atom_domain(p, "key", key);
}

/* $/0 cuts like !/0, also from within a condition, and what follows in the
 * body has to succeed exactly once. The goals that wait there, up to the mark
 * at the end or something that no body holds, are copied with a new end. Their
 * cuts now stop above the alternative that tells of a failure. The goal of
 * $/1 has to do so anyway. */
static bool determine_rest(Pl *p, Goal *g) {
    Goal *end = g->next;
    while (end && waits_in_body(end))
        end = end->next;
    if (end && end->op == DETERMINED && end->once.call) {
        g->cut = end->cut + 1;
        return commit(p, g, NULL);
    }
    Pred *pred = NULL;
    Goal *next = end;
    if (end && end->op == REST_END) {
        g->cut = end->cut;
        next = end->next;
        if (end->compiled.code)
            pred = end->compiled.code->declaration;
    }
    if (!commit(p, g, NULL))
        return false;
    if (p->run.todo != g->next) /* a cleanup comes before the cut */
        return true;
    Goal *check = determined(p, g, pred, NULL, "guard", next), **link = &p->run.todo;
    for (Goal *x = g->next; x != end; x = x->next) {
        if (x->op == PRUNE_ELSE) /* the other branch went with the cut */
            continue;
        Goal *copy = pl_goal(p, x->op, NULL, x->handler, p->run.depth);
        *copy = *x;
        copy->cut = p->run.depth;
        *link = copy;
        link = &copy->next;
    }
    *link = check;
    return true;
}
static Goal *debug_marker(Pl *p, const Goal *source, PlDebugPort port, Goal *next) {
    Goal *g = pl_goal(p, DEBUG_PORT, next, source->handler, source->cut);
    g->debug_clause = source->debug_clause;
    g->compiled = source->compiled;
    g->compiled.syntax = NULL;
    g->port = port;
    g->conditional = source->conditional;
    return g;
}

/* A port in the middle of a call belongs to the same observation
 * as its entry and exit. It owns neither a new retry nor a cut. */
static const Goal *trace_return(const Goal *rest) {
    for (const Goal *g = rest; g; g = g->next) {
        if (g->op == DEBUG_PORT && g->port == PL_DEBUG_RETURN)
            return g;
        if (g->op == SAVE_SOLUTION || g->op == TABLE_SAVE || g->op == DEBUG_RESUME)
            break;
    }
    return NULL;
}

static size_t trace_position(Goal *g) {
    if (!g->compiled.code || !g->compiled.frame || !g->compiled.frame->origin)
        return 0;
    return resume_site((FrameView){.site = g, .activation = g->compiled.frame});
}

Goal *pl_trace_cut(Pl *p, Goal *cut) {
    const Goal *owner = trace_return(cut->next);
    if (!owner || !(p->trace.visible & (64 | 128)) || p->run.profiled)
        return cut;
    Atom *pc = pl_integer_atom(p, (int64_t)trace_position(cut));
    if (p->trace.visible & 128) {
        Goal *exit = debug_marker(p, owner, PL_DEBUG_CUT_EXIT, cut->next);
        exit->compiled.syntax = pc;
        exit->handler = cut->handler;
        cut->next = exit;
    }
    if (!(p->trace.visible & 64))
        return cut;
    Goal *entry = debug_marker(p, owner, PL_DEBUG_CUT_CALL, cut);
    entry->compiled.syntax = pc;
    entry->handler = cut->handler;
    return entry;
}

static Goal *trace_redo(Pl *p, Goal *resume) {
    if (!resume)
        return NULL;
    size_t pc = 0;
    const Goal *owner;
    if (resume->op == MATCH_ATOMS || resume->op == RETRY_BUILTIN ||
        resume->op == TABLE_NEXT || resume->op == NEXT_ROW) {
        owner = resume->next;
        if (!owner || owner->op != DEBUG_PORT || owner->port != PL_DEBUG_RETURN)
            return resume;
    } else if ((resume->op == DEBUG_PORT && resume->port == PL_DEBUG_CALL) ||
               resume->op == ENTER_ATOMS || pl_branch(resume->op)) {
        owner = trace_return(resume->next);
        if (!owner || !(pc = trace_position(resume)))
            return resume;
    } else
        return resume;
    Goal *redo = debug_marker(p, owner, PL_DEBUG_REDO, resume);
    redo->handler = resume->handler;
    redo->compiled.syntax = pl_integer_atom(p, (int64_t)pc);
    return redo;
}

static bool trace_inside(const Goal *g) {
    return g->port == PL_DEBUG_UNIFY || g->port == PL_DEBUG_REDO ||
           g->port == PL_DEBUG_CUT_CALL || g->port == PL_DEBUG_CUT_EXIT ||
           g->port == PL_DEBUG_EXCEPTION;
}

static Atom *trace_port(Pl *p, Goal *g, bool entering, bool failed) {
    if (g->port == PL_DEBUG_EXCEPTION)
        return pl_term(p, "exception", g->compiled.syntax);
    if (g->port == PL_DEBUG_UNIFY)
        return pl_symbol_atom(p, "unify");
    if (trace_inside(g)) {
        Name name = g->port == PL_DEBUG_REDO ? "redo"
                    : g->port == PL_DEBUG_CUT_CALL ? "cut_call" : "cut_exit";
        return pl_term(p, name, g->compiled.syntax);
    }
    return pl_symbol_atom(p, entering ? "call" : failed ? "fail" : "exit");
}

/* A failed attempt can return to this choice for an ordinary failure
 * report or an explicit retry. The serial of the pending call disambiguates
 * a slot reused after a cut. */
static Goal *debug_boundary(Pl *p, const Goal *g) {
    size_t slot = g->compiled.boundary;
    if (!slot || slot > p->run.depth)
        return NULL;
    Goal *body = p->run.choices[slot - 1].resume;
    if (body && body->op == RESTORE_ATOMS)
        body = body->next;
    return body && body->op == DEBUG_PORT &&
           (body->port == PL_DEBUG_FAILURE || body->port == PL_DEBUG_SKIP_FAILURE) &&
           body->compiled.call_frame == g->compiled.call_frame ? body : NULL;
}

static void release_debug_boundary(Pl *p, const Goal *g) {
    size_t slot = g->compiled.boundary;
    Goal *entry = debug_boundary(p, g);
    if (!entry)
        return;
    if (live_depth(p, p->run.depth, slot) == slot)
        pl_prune(p, slot - 1);
    else
        entry->compiled.returned = p->choices_made;
}

static Goal *trace_entry(Pl *p, size_t depth) {
    Goal *g = p->run.choices[depth - 1].resume;
    if (g && g->op == RESTORE_ATOMS)
        g = g->next;
    return g && g->op == DEBUG_PORT &&
           (g->port == PL_DEBUG_FAILURE || g->port == PL_DEBUG_SKIP_FAILURE) ? g : NULL;
}

void pl_trace_clause(Pl *p, Goal *rest, const Clause *clause) {
    if (!rest || rest->op != DEBUG_PORT ||
        (rest->port != PL_DEBUG_RETURN && rest->port != PL_DEBUG_SKIPPED))
        return;
    rest->debug_clause = clause;
    Goal *entry = debug_boundary(p, rest);
    if (entry)
        entry->debug_clause = clause;
}

static bool trace_alternatives(Pl *p, const Goal *g) {
    if (!debug_boundary(p, g))
        return false;
    /* A younger debugger boundary owns the alternatives beyond it. */
    for (size_t i = g->compiled.boundary; i < p->run.depth;) {
        const Goal *alternative = choice_body(p, ++i);
        if (alternative && alternative->op == RETIRED_RETRY)
            continue;
        return !trace_entry(p, i);
    }
    return false;
}

/* An exception in a later sibling cannot belong to a call that has
 * already returned. Retrying one of that call's choices opens it again. */
static void reenter_trace(Pl *p, uint64_t choice) {
    for (size_t i = p->run.depth; i; --i) {
        Goal *entry = trace_entry(p, i);
        if (entry && entry->compiled.returned >= choice) {
            entry->compiled.returned = 0;
            if (p->run.profiled && entry->compiled.place)
                pl_profile_retry(p, entry->compiled.place);
        }
    }
}
/* Whatever runs next below DEPTH belongs to the last call there that is still open. */
static void profile_here(Pl *p, size_t depth) {
    uint64_t place = 0;
    for (; depth && !place; --depth) {
        const Goal *entry = trace_entry(p, depth);
        place = entry && !entry->compiled.returned ? entry->compiled.place : 0;
    }
    pl_profile_at(p, place);
}
/* An exception leaves the calls above STOP. They count once, even if it is sent again. */
static void profile_unwind(Pl *p, size_t stop) {
    for (size_t i = p->run.depth; i > stop; --i) {
        Goal *entry = trace_entry(p, i);
        if (entry && !entry->compiled.returned && entry->compiled.place) {
            pl_profile_leave(p, entry->compiled.place, true);
            entry->compiled.returned = 1;
        }
    }
    profile_here(p, stop);
}
/* A port of the profiler. A call gets the same two goals as one that is traced: one
 * behind it for its exit, and a choice before it for its failure. */
static bool profile_port(Pl *p, Goal *g) {
    if (g->port == PL_DEBUG_FAILURE && !g->compiled.returned)
        pl_profile_leave(p, g->compiled.place, false);
    if (g->port == PL_DEBUG_RETURN) {
        pl_profile_leave(p, g->compiled.place, true);
        release_debug_boundary(p, g);
    }
    if (g->port != PL_DEBUG_CALL)
        return g->port != PL_DEBUG_FAILURE;
    const Code *code = g->compiled.code;
    const Pred *pred = !code ? g->compiled.pending->predicate
                       : code->op == CALL && pl_names_procedure(code) ? pl_effective_pred(code->declaration)
                                                                      : NULL;
    Term *called = code ? code->term : NULL;
    /* The body of a fact is no call. */
    if (called && has(called, "true", 0))
        return true;
    bool open = called && !is_atom(called) && pl_tag(called) != FUNCTOR;
    uint64_t place = pred ? pl_profile_call(p, pred->module, pred->name, pred->arity)
                     : open ? pl_profile_call(p, p->system, intern(p, "call"), 1)
                            : pl_profile_call(p, p->system, pl_name(called), pl_arity(called));
    Goal *target = g->next;
    target->conditional = g->conditional;
    if (!place)
        return true;
    Goal *done = debug_marker(p, g, PL_DEBUG_RETURN, target->next);
    Goal *failure = debug_marker(p, g, PL_DEBUG_FAILURE, target);
    failure->compiled.call_frame = done->compiled.call_frame = ++p->serial;
    failure->compiled.place = done->compiled.place = place;
    failure->compiled.returned = 0;
    pl_choice(p, failure);
    done->compiled.boundary = p->run.depth;
    Goal *copy = pl_raw(p->heap, sizeof(*copy));
    *copy = *target;
    copy->next = done;
    p->run.todo = copy;
    return true;
}

/* Present only the frames crossed before the next cleanup or catcher.
 * The ordinary propagation goal carries the original ball, its notice,
 * and the already selected handler. A hook gets a separate observation. */
static bool trace_exception(Pl *p, Handler *h, size_t stop, const PlStoredTerm *kept,
                            const PlStoredTerm *notice, bool thrown, bool selected, bool changed) {
    Goal *next = NULL;
    for (size_t i = stop; i < p->run.depth;) {
        Goal *entry = trace_entry(p, ++i);
        if (!entry || entry->compiled.returned)
            continue;
        if (!next) {
            next = propagate(p, pl_restore_term(p, kept), h, thrown, pl_restore_term(p, notice));
            next->port = PL_DEBUG_EXCEPTION;
            next->propagation.selected = selected;
            next->propagation.condition_threw = changed;
        }
        next = debug_marker(p, entry, PL_DEBUG_EXCEPTION, next);
        next->compiled.boundary = i;
        next->compiled.syntax = pl_restore_term(p, kept);
    }
    if (!next)
        return false;
    p->run.todo = next;
    return true;
}

/* Whether SCOPE is the catch/3 around the call of the hook. */
static bool guards_hook(Pl *p, const Goal *scope) {
    if (!scope || scope->op != CATCH_GOAL)
        return false;
    unsigned arity = 0;
    Name name;
    if (scope->compiled.code) {
        Term *goal = raw_arg(scope->compiled.code->term, 0);
        goal = has(goal, ":", 2) ? raw_arg(goal, 1) : goal;
        if (is_atom(goal) || pl_tag(goal) != FUNCTOR)
            return false;
        name = pl_name(goal);
        arity = pl_arity(goal);
    } else {
        PlQualified goal = pl_qualified(scope->compiled.syntax->expr.elems[1]);
        while (pl_next_module(p, &goal))
            ;
        name = pl_called(p, (Atom *)goal.value, &arity);
    }
    return name && arity == 5 && !strcmp(name, "prolog_exception_hook");
}
static bool within_hook(Pl *p, const Handler *h) {
    for (PlControl *run = &p->run; run; run = run->lender) {
        bool own = run == &p->run;
        if (!own && !run->hooked)
            continue;
        for (h = own ? h : run->step_handler; run->hooked && h; h = h->outer)
            if (guards_hook(p, h->scope))
                return true;
        run->hooked = false;
    }
    return false;
}
bool pl_within_exception_hook(Pl *p) {
    return p->run.hooked && within_hook(p, p->run.step_handler);
}
/* The frame of the catch/3 that will get the ball, or none. A catcher whose test wakes goals counts.
 * LEAVES says whether the ball leaves a cleanup that runs because of another one. */
static Atom *catcher_frame(Pl *p, const Handler *h, Goal *current, const PlStoredTerm *kept, bool *leaves) {
    Atom *image = NULL;
    *leaves = false;
    for (; h; h = h->outer) {
        *leaves |= h->finalizer == CLEAN_ERROR || h->finalizer == CLEAN_EXTERNAL;
        if (h->finalizer || !h->scope || h->limit == h)
            continue;
        if (!image)
            image = pl_fresh_image(p, bare(kept));
        Atom *condition = NULL;
        FrameView at;
        bool gets = pl_try_catcher(p, h->scope, image, &condition) || condition;
        if (gets && choice_frame(p, (ChoiceView){h->depth, h}, current, &at))
            return pl_integer_atom(p, frame_name(p, at));
        if (gets || p->error)
            break;
    }
    p->error = NULL;
    return pl_symbol_atom(p, "none");
}
/* The call that raised an exception, for a hook to look at. If there is none by itself, its caller is
 * the one. */
static PlPendingCall *raising_call(Pl *p, const Goal *g) {
    if (g->op == FAIL ? !g->raises : g->op != THROW_GOAL && g->op != ARITHMETIC && g->op != ENTER_ATOMS)
        return NULL;
    const Code *code = g->compiled.code;
    if (!code && !g->compiled.syntax)
        return NULL;
    PlPendingCall *call = pl_alloc(&p->run.scan->terms, sizeof(*call));
    if (!code) {
        call->goal = g->compiled.syntax;
        return call;
    }
    Term *t = code->term;
    if (code->op == CALL && code->supply.kind == PL_SUPPLY_QUALIFIED)
        t = raw_arg(t, 1);
    call->goal = inspect_template(p, g->compiled.frame, t, g->compiled.frame->count);
    if (pl_tag(t) == VARIABLE)
        call->goal = pl_term(p, "call", call->goal);
    call->predicate = code->op == CALL && pl_names_procedure(code) ? pl_effective_pred(code->declaration)
                                                                   : NULL;
    return call;
}
/* In SWI-Prolog prolog:prolog_exception_hook/5 sees a ball before anybody gets it, while the goal that
 * raised it is still there, and can put another one in its place. It does not see a resource error, nor
 * one that competes with the ball because of which a cleanup runs. */
static bool meets_hook(Pl *p, Handler *h, Goal *current, bool thrown) {
    if (!pl_swi(p) || p->error == p->memory_error)
        return false;
    const Pred *hook = pl_own_pred(p, intern(p, "prolog"), intern(p, "prolog_exception_hook"), 5);
    if (!hook || !hook->defined || !hook->all.first || within_hook(p, h))
        return false;
    ArenaMark saved = arena_mark(p->saved);
    PlStoredTerm kept = {0};
    if (thrown)
        kept = kept_ball(p, operand(p, current, 0));
    else
        kept.term = pl_capture_term(p, p->error, p->saved);
    Atom *ball = pl_restore_term(p, &kept);
    Atom *formal = pl_has(ball, "error", 2) ? pl_part(p, ball, 0) : ball;
    bool hidden = ball->kind == ATOM_VAR || unwinds(p, ball) ||
                  (formal != ball && pl_has(formal, "resource_error", 1) &&
                   pl_part(p, formal, 0)->kind != ATOM_VAR);
    Term *error = p->error;
    p->error = NULL;
    Atom *catcher = hidden ? NULL : catcher_frame(p, h, current, &kept, &hidden);
    arena_reset(p->saved, saved);
    if (hidden) {
        p->error = error;
        return false;
    }
    Arena *pool = &p->run.scan->terms;
    Atom *passed = pl_new_variable(p, pool, &(PlMade){0});
    Goal *next = propagate(p, passed, h, thrown, NULL);
    next->next = current->next; /* for the hook to see who called */
    PlPendingCall *call = raising_call(p, current);
    uint64_t frame = frame_name(p, next_frame(current->next, NULL, p->run.depth));
    bool alone = !call;
    if (alone) {
        call = pl_alloc(pool, sizeof(*call));
        call->goal = pl_term(p, "throw", ball);
    }
    next = pl_goal(p, DEBUG_RESUME, next, h, current->cut);
    next->port = PL_DEBUG_RAISED;
    next->compiled.code = NULL;
    next->compiled.pending = call;
    next->compiled.syntax = ball;
    next->compiled.call_frame = ++p->serial;
    next->stepping = p->run.tracing;
    if (!alone)
        frame = next->compiled.call_frame;
    Atom *seen = pl_term(p, "$raised", ball, passed, pl_integer_atom(p, frame), catcher,
                         pl_symbol_atom(p, p->debug ? "true" : "false"));
    p->run.traces_after = p->run.tracing;
    p->run.tracing = false;
    p->run.hooked = true;
    p->run.todo = pl_call_atom(p, seen, next, h, p->run.depth);
    return p->run.todo != NULL;
}

/* The observation and the activation may both name an enclosing call.
 * A choice in a sibling that has already returned is not an ancestor. */
static size_t trace_ancestor(Pl *p, const Goal *g, uint64_t wanted) {
    const Goal *below = g;
    size_t i = debug_boundary(p, g) ? g->compiled.boundary - 1 : p->run.depth;
    for (; i; --i) {
        Goal *entry = trace_entry(p, i);
        if (!entry || entry->compiled.returned)
            continue;
        if (!wanted || entry->compiled.call_frame == wanted ||
            (below->compiled.code && below->compiled.frame->label_base == wanted))
            return i;
        below = entry;
    }
    return 0;
}

static bool trace_hidden(Pl *p) {
    for (size_t i = p->run.depth; i; --i) {
        Goal *entry = trace_entry(p, i);
        if (entry && entry->port == PL_DEBUG_SKIP_FAILURE && !entry->compiled.returned)
            return true;
    }
    return false;
}

static bool resume_port(Pl *, Goal *);

/* The next machine goal stays in its original cut scope. A debugger
 * runs a separate goal before it, with a live view of that pending
 * call and its parent. Retrying an earlier choice visits the port
 * again, whereas suspending the observer resumes its decision. */
static bool observe_port(Pl *p, Goal *g) {
    if (p->run.profiled && (g->port == PL_DEBUG_CALL || g->compiled.place))
        return profile_port(p, g);
    PlFrame *frame = g->compiled.code ? g->compiled.frame : NULL;
    bool end = g->port == PL_DEBUG_EXIT;
    bool entering = g->port == PL_DEBUG_CALL || g->port == PL_DEBUG_RETRY;
    bool failed = g->port == PL_DEBUG_FAILURE || g->port == PL_DEBUG_SKIP_FAILURE;
    bool force = g->port == PL_DEBUG_SKIP_FAILURE || g->port == PL_DEBUG_RETRY;
    bool skipped = g->port == PL_DEBUG_SKIP_FAILURE;
    if (g->port == PL_DEBUG_SKIPPED || g->port == PL_DEBUG_RETURN ||
        g->port == PL_DEBUG_EXCEPTION) {
        Goal *boundary = debug_boundary(p, g);
        force = boundary ? boundary->port == PL_DEBUG_SKIP_FAILURE : g->port == PL_DEBUG_SKIPPED;
        if (boundary && force) {
            skipped = true;
            boundary->port = PL_DEBUG_FAILURE;
        }
    }
    if (entering)
        g->next->conditional = g->conditional;
    bool stepping = p->run.tracing || force;
    if (!p->debug || (!stepping && ((!end && !entering) || (frame && !frame->origin->observed)))) {
        if (!entering && !end && !failed && !trace_inside(g))
            release_debug_boundary(p, g);
        return !failed;
    }
    Arena *pool = &p->run.scan->terms;
    FrameView view = frame ? (FrameView){.site = g, .activation = frame, .ceiling = p->run.depth}
                           : next_frame(g->next, NULL, p->run.depth);
    uint64_t parent = frame_name(p, view);
    uint64_t id = end ? parent : entering ? ++p->serial : g->compiled.call_frame;
    /* A skipped call may later be retried after its first exit.
     * Keep its retry boundaries and suppress only the intervening stops. */
    if (stepping && !force && trace_hidden(p)) {
        Goal silent = *g;
        silent.compiled.syntax = pl_symbol_atom(p, "continue");
        silent.compiled.call_frame = id;
        return resume_port(p, &silent);
    }
    uint64_t choice = choice_name(p, visible_choice(p, p->run.depth, g->handler));
    Atom *position;
    if (stepping) {
        position = pl_term(p, "step", trace_port(p, g, entering, failed));
    } else if (!frame)
        position = pl_symbol_atom(p, "spy");
    else if (end)
        position = pl_symbol_atom(p, "exit");
    else {
        size_t site = resume_site(view);
        if (!site)
            return true;
        position = pl_integer_atom(p, site);
    }
    p->run.tracing = false;
    Atom *result = pl_new_variable(p, pool, &(PlMade){0});
    const Pred *called = frame ? NULL : g->compiled.pending->predicate;
    Atom *source = frame    ? pl_reference_atom(p, pool, frame->origin)
                   : called ? pl_owner_atom(p, called)
                            : pl_symbol_atom(p, "none");
    Atom *hook = pl_term(p, "$breakpoint_event", source,
                         position, pl_integer_atom(p, id), pl_integer_atom(p, parent),
                         pl_integer_atom(p, choice), result);
    hook = pl_term(p, ":", pl_symbol_atom(p, "prolog_breakpoints"), hook);
    Goal *resume = debug_marker(p, g, g->port, g->next);
    resume->op = DEBUG_RESUME;
    resume->stepping = stepping;
    resume->skipped = skipped;
    if (entering || failed)
        resume->debug_clause = NULL;
    else
        resume->alternatives = trace_alternatives(p, g);
    resume->compiled.syntax = result;
    resume->compiled.call_frame = end ? 0 : id;
    p->run.todo = pl_call_atom(p, hook, resume, g->handler, p->run.depth);
    return p->run.todo != NULL;
}

static bool resume_port(Pl *p, Goal *g) {
    if (g->port == PL_DEBUG_RAISED) {
        p->run.tracing = p->run.traces_after;
        p->run.hooked = false;
        /* If the hook has started the tracer, the calls until here have no ports. The one
         * that raised the exception gets one, so that the tracer stops there. */
        if (p->run.tracing && !g->stepping && (p->trace.visible & 256)) {
            Goal *port = pl_goal(p, DEBUG_PORT, g->next, g->handler, g->cut);
            port->port = PL_DEBUG_EXCEPTION;
            port->compiled = g->compiled;
            port->compiled.boundary = 0;
            p->run.todo = port;
        }
        return true;
    }
    Atom *action = pl_value(p, g->compiled.syntax);
    bool entering = g->port == PL_DEBUG_CALL || g->port == PL_DEBUG_RETRY;
    bool failed = g->port == PL_DEBUG_FAILURE || g->port == PL_DEBUG_SKIP_FAILURE;
    bool ignore = pl_has(action, "ignore", 0), skip = pl_has(action, "skip", 0);
    bool fail = pl_has(action, "fail", 0), retry = pl_has(action, "retry", 0);
    bool again = pl_has(action, "retry", 1), finish = pl_has(action, "skip", 1);
    bool up = pl_has(action, "up", 0);
    size_t slot = 0;
    if (again || finish || up) {
        uint64_t wanted = 0;
        if (!up) {
            Atom *id = pl_part(p, action, 0);
            if (!pl_is_int64(id) || id->ground.ival <= 0)
                return pl_atom_type(p, "frame_reference", id);
            wanted = (uint64_t)id->ground.ival;
        }
        slot = trace_ancestor(p, g, wanted);
        if (!slot && !up)
            return pl_atom_permission(p, again ? "retry" : "skip", "frame", action);
        if (slot && !again)
            trace_entry(p, slot)->port = PL_DEBUG_SKIP_FAILURE;
    }
    p->run.tracing = pl_has(action, "continue", 0) || skip || finish || (up && slot) ||
                     ((fail || ignore) && g->stepping);
    if (retry || again) {
        if (retry && (entering || failed)) {
            p->run.todo = debug_marker(p, g, PL_DEBUG_RETRY, g->next);
            return true;
        }
        Goal *entry = again ? trace_entry(p, slot) : debug_boundary(p, g);
        if (!entry)
            return pl_atom_permission(p, "retry", "frame", action);
        /* Commit inner alternatives through the ordinary cleanup path,
         * then restore the caller's entry bindings by one backtrack. */
        Goal *back = pl_goal(p, FAIL, NULL, entry->handler, entry->cut);
        p->run.todo = pl_goal(p, COMMIT, back, entry->handler, again ? slot : g->compiled.boundary);
        entry->port = PL_DEBUG_RETRY;
        return true;
    }
    if (failed) {
        if (ignore)
            p->run.todo = g->next->next;
        return ignore;
    }
    if (g->port == PL_DEBUG_EXCEPTION)
        return true;
    if (fail) {
        if (!entering && debug_boundary(p, g)) {
            Goal *back = pl_goal(p, FAIL, NULL, g->handler, g->cut);
            p->run.todo = pl_goal(p, COMMIT, back, g->handler, g->compiled.boundary - 1);
            return true;
        }
        return false;
    }
    if (!entering && g->port != PL_DEBUG_EXIT && !trace_inside(g))
        release_debug_boundary(p, g);
    if (entering && (p->run.tracing || skip || ignore)) {
        Goal *target = g->next;
        Goal *done = debug_marker(p, g, skip || ignore ? PL_DEBUG_SKIPPED : PL_DEBUG_RETURN,
                                  target->next);
        if (ignore) {
            done->compiled.boundary = 0;
            p->run.todo = done;
        } else {
            Goal *failure = debug_marker(p, g, skip ? PL_DEBUG_SKIP_FAILURE : PL_DEBUG_FAILURE,
                                         target);
            failure->compiled.returned = 0;
            pl_choice(p, failure);
            done->compiled.boundary = p->run.depth;
            Goal *copy = pl_raw(p->heap, sizeof(*copy));
            *copy = *target;
            copy->next = done;
            p->run.todo = copy;
        }
    }
    return true;
}

/* The dispatcher has a single caller. Keep the current goal and its
 * continuation in the loop even as the set of suspended operations grows. */
static inline __attribute__((always_inline)) bool step(Pl *p, Goal *g, int64_t *budget) {
    p->run.todo = g->next;
    switch (g->op) {
    case DEBUG_PORT: return observe_port(p, g);
    case DEBUG_RESUME: return resume_port(p, g);
    case BOTH: {
        if (g->compiled.code && *budget && !p->debug &&
            consecutive(p, g->compiled.code->left, g->compiled.frame))
            return direct_prefix(p, g, budget);
        Goal *right = child(p, g, true, g->next, g->cut);
        p->run.todo = child(p, g, false, right, g->cut);
        return true;
    }
    case EITHER: {
        Code *code = g->compiled.code;
        if (code && code->guard_steps && !p->debug && !p->run.counted && !p->run.lender &&
            (*budget < 0 || *budget >= code->guard_steps) &&
            !p->run.delays.service && !g->compiled.frame->pending)
            return guarded(p, g, budget, code);
        Goal *right = child(p, g, true, g->next, g->cut);
        Goal *left = child(p, g, false, g->next, g->cut);
        /* Compiling true returns the continuation itself. A subsequent
         * if-then belongs to both branches, even if the left is empty. */
        if (left && left != g->next && (left->op == IF || left->op == SOFT_IF)) {
            if (!right)
                right = pl_goal(p, SUCCEED, g->next, g->handler, g->cut);
            return branch(p, left, right);
        }
        /* A final true/0 has no execution step. Its location belongs
         * to this disjunction even if the continuation is in a caller.
         * Retain the source site with the retry and skip it on restore. */
        bool empty = pl_swi(p) && !(g->handler && g->handler->limit) &&
                     code && right == g->next && code->right->op == SUCCEED &&
                     g->compiled.frame && g->compiled.frame->origin;
        if (empty) {
            right = pl_goal(p, ENTER_ATOMS, g->next, g->handler, g->cut);
            right->compiled.code = code->right;
            right->compiled.frame = g->compiled.frame;
        }
        arm_choice(p, g, right);
        if (empty) {
            Goal *saved = p->run.choices[p->run.depth - 1].resume;
            assert(saved->op == RESTORE_ATOMS);
            saved->empty_arm = true;
        }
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
            Goal *guard = p->run.choices[g->cut - 1].resume->next;
            assert(guard->op == SUCCEED || guard->op == RETIRED_RETRY);
            guard->op = RETIRED_RETRY;
            guard->next = NULL;
        }
        return true;
    }
    case SCOPE_BEGIN: return start_scope(p, g, budget);
    case SCOPE_FAIL: {
        Atom *undo = pl_scope_compensation(p, g, false);
        pl_close_scope(p, g, false);
        if (!undo)
            return false;
        Goal *fail = pl_goal(p, FAIL, NULL, g->handler, p->run.depth);
        p->run.todo = pl_call_atom(p, undo, fail, g->handler, p->run.depth);
        return p->run.todo != NULL;
    }
    case SCOPE_SUCCEED:
    case ARM_CLEANUP:
    case COMMIT:
    case CUT:
    case REJECT: return commit(p, g, budget);
    case CLEANUP_EXIT: {
        Goal *marker = return_at(p, g->cut);
        if (live_depth(p, p->run.depth, g->cut) > g->cut) {
            note_return(p, marker);
            return true;
        }
        finalize(p, marker, CLEAN_EXIT, g->next, g->handler, NULL);
        return true;
    }
    case CLEANUP_FAIL: {
        /* The retry has popped the marker, whose slot is still intact. */
        p->run.depth = g->cut;
        Goal *fail = pl_goal(p, FAIL, NULL, g->handler, 0);
        finalize(p, g, CLEAN_FAIL, fail, g->handler, NULL);
        return true;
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
            rest->next->op == PROPAGATE) {
            pl_scan_restore(p, h->checkpoint);
            reset_branch(p, h->mark);
        }
        return true;
    }
    case UNDO_NEXT: return undo_next(p, g);
    case LIMIT_RESULT: {
        Name result = g->otherwise ? "inference_limit_exceeded"
                      : live_depth(p, p->run.depth, g->cut) > g->cut ? "true" : "!";
        g->limit.until = 0;
        return meet(p, g->limit.result, pl_symbol_atom(p, result));
    }
    case DEPTH_RETURN:
        p->run.nesting.level = (uint32_t)g->cut;
        return true;
    case DEPTH_ANSWER: {
        Goal *stop = depth_observer(p);
        uint64_t reached = stop->limit.until;
        stop->limit.until = 0;
        pl_leave_observer(p, g->cut);
        if (live_depth(p, p->run.depth, g->cut) == g->cut)
            pl_prune(p, g->cut - 1);
        return meet(p, g->limit.result, pl_integer_atom(p, reached ? (int64_t)reached : 1));
    }
    case DEPTH_FAILED:
        return g->limit.until > g->limit.allowance &&
               meet(p, g->limit.result, pl_symbol_atom(p, "depth_limit_exceeded"));
    case PROPAGATE: p->run.todo = NULL; return false;
    case NEGATE: {
        size_t depth = p->run.depth;
        arm_choice(p, g, g->next);
        Goal *no = pl_goal(p, REJECT, g->next, g->handler, depth);
        no->conditional = no->otherwise = true;
        p->run.todo = called(p, g, no);
        p->run.todo->conditional = true;
        return true;
    }
    case DETERMINE: {
        Pred *pred = g->once.predicate;
        Atom *call = g->once.call;
        Goal *rest = determined(p, g, pred, pred ? NULL : call, g->once.declared, g->next);
        p->run.todo = pred ? pl_invoke_clauses(p, pred, call, rest)
                           : pl_goal_inside(p, g, call, rest, p->run.depth);
        return true;
    }
    case DETERMINE_REST: return determine_rest(p, g);
    case REST_END: return true;
    case LOOK_AGAIN: p->run.postponed = 0; /* fall through */
    case LEAVE_POST: --p->run.nesting.handling; return true;
    case LEAVE_ATOMIC: --p->run.nesting.atomic; return true;
    case BEATEN: return p->run.beaten = true;
    case DETERMINED:
        /* Only the alternative that tells of a failure is there. */
        if (live_depth(p, p->run.depth, g->cut + 1) != g->cut + 1)
            return undetermined(p, g, true);
        pl_prune(p, g->cut);
        return true;
    case UNDETERMINED: return undetermined(p, g, false);
    case LEAVE_SNAPSHOT: p->run.snapshot = p->run.snapshot->outer; return true;
    case RETIRED_RETRY:
    case FAIL: return false;
    case SUCCEED: return true;
    case UNFREEZE: return pl_unfreeze(p, g);
    case SETTLE: return pl_settle_integers(p, g);
    case ANNOUNCE: return pl_announce(p, g);
    case META:
        /* A call of true or fail has no separate predicate entry. */
        if (g->target->op == SUCCEED || g->target->op == FAIL) {
            if (g->handler && g->handler->limit && !debit_inference(&p->run, g->handler->limit)) {
                p->error = atom(p, "inference_limit_exceeded");
                return false;
            }
            if (p->run.nesting.observer &&
                !observe_level(p, (uint64_t)p->run.nesting.level + 1))
                return false;
            if (g->target->op == FAIL && g->handler && g->handler->limit) {
                if (p->run.nesting.level == UINT32_MAX)
                    return pl_stack_exhausted(p);
                ++p->run.nesting.level;
            }
        }
        p->context = "call";
        p->context_arity = 1;
        p->run.todo = called(p, g, g->next);
        return true;
    case CATCH_GOAL: {
        Handler *h = catcher(p, g);
        p->run.todo = protected_call(p, h, false);
        return true;
    }
    case THROW_GOAL: {
        p->context = "throw";
        p->context_arity = 1;
        if (g->compiled.code && pl_tag(raw_arg(g->compiled.code->term, 0)) != VARIABLE)
            return false;
        const Atom *value = pl_scan_resolve(p, operand(p, g, 0));
        return value->kind == ATOM_VAR ? pl_instantiation(p) : false;
    }
    case ARITHMETIC: return pl_frame_arithmetic(p, g->compiled.code->term, g->compiled.frame);
    case MATCH_ATOMS: {
        bool ok = pl_scan_step(p, g);
        if (ok && p->run.tracing && !p->run.profiled && (p->trace.visible & 16) && g->next &&
            g->next->op == DEBUG_PORT && g->next->port == PL_DEBUG_RETURN)
            p->run.todo = debug_marker(p, g->next, PL_DEBUG_UNIFY, p->run.todo);
        return ok;
    }
    case INSPECT_ATOMS: return pl_inspect_step(p, g);
    case BUILD_OUTPUT: return pl_build_step(p, g, budget);
    case FINISH_BAG:
    case SAVE_SOLUTION:
    case TRY_BAG: return pl_collection(p, g);
    case TABLE_ENTER: return pl_table_call(p, g, g->table.predicate);
    case TABLE_SAVE:
    case TABLE_JOIN:
    case TABLE_FINISH:
    case TABLE_RESUME:
    case TABLE_NEXT: return pl_table_step(p, g);
    case WORK_STEP: return pl_work_step(p, g, budget);
    case QUERY_NEXT: return pl_task_step(p, g, budget);
    case WAIT_MUTEX: return pl_mutex_step(p, g, budget);
    case WAIT_PROVIDER: return pl_python_step(p, g);
    case WAIT_OUTPUT: return pl_output_step(p, g);
    case WAIT_INPUT: return pl_input_step(p, g);
    case WAIT_PROCESS: return pl_process_step(p, g);
    case WAIT_CLOCK: {
        /* A signal can wake a clock waiter without ending the wait. */
        double left = g->work.deadline - pl_seconds();
        if (left > 0 && (pl_work_sleep(p, g->work.deadline) || pl_wait(p, NULL, 0, left) < 0))
            p->run.todo = g;
        return true;
    }
    case NEXT_ROW: return next_row(p, g, g->row);
    case RETRY_BUILTIN: return pl_next_answer(p, g);
    /* pl_scan_prepare opens a call. The others are parts of a clause, or a
     * state to return to, and no goals. */
    case ENTER_ATOMS:
    case CALL:
    case UNIFY:
    case CHECK_UNIFY:
    case REFUTE_UNIFY:
    case IDENTICAL:
    case DISTINCT:
    case COPY_TERM:
    case COLLECT:
    case RESTORE_ATOMS: break;
    }
    abort();
}
/* No definition, built-in or library answers this call. */
bool pl_unknown(Pl *p, Name module, Term *name, unsigned arity) {
    Name flag = pl_unknown_flag(p, module);
    if (!strcmp(flag, "warning"))
        fprintf(p->err, "warning: unknown predicate %s%s%s/%u\n", module ? module : "",
                module ? ":" : "", pl_name(name), arity);
    if (strcmp(flag, "error"))
        return false;
    Term *indicator = binary(p, "/", name, integer(p, arity));
    if (module)
        indicator = binary(p, ":", atom(p, module), indicator);
    return pl_error(p, "existence_error", "procedure", indicator);
}
void pl_prepare(Pl *p) {
    p->active = true;
    p->run.root_choice = issue_choice(p);
    p->run.last_return = 0;
    p->run.yielded = p->run.finished = p->run.failed = p->run.first = p->run.named = false;
    pl_prune(p, 0);
    p->run.lent = pl_unpaid_function_cost(p);
    p->run.steps = p->run.others = p->run.inferences = 0;
    p->run.deadline = p->run.wake_at = 0;
    p->run.notice = false;
    if (!p->caller)
        p->next_turn = 0;
    p->run.nesting = (PlNesting){0};
    p->run.counted = p->run.refused_credit = p->run.offered = false;
    p->run.asked = NULL;
    p->run.step_handler = NULL;
    p->run.snapshot = NULL;
    assert(!p->run.cleanup && !p->run.finishing);
    p->run.closing = p->run.interrupted = false;
    p->run.interrupted_input = NULL;
    p->run.injected = p->run.postponed = 0;
    p->error = NULL;
    p->load_mark = (Mark){.wake = p->run.delays.mark};
    p->collect_after = cetta_gc_budget_add(cetta_gc_budget_product(pl_terms_held(p), 2), 1u << 20);
    if (p->collect_after > p->stack_limit)
        p->collect_after = p->stack_limit;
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
    return pl_goal(p, COMMIT, NULL, NULL, 0);
}
/* The error is a ball that nothing has caught. */
static PlStatus uncaught(Pl *p, bool thrown) {
    Term *ball = p->error, *halt = has(ball, "unwind", 1) ? arg(ball, 0) : NULL;
    if (pl_swi(p) && halt && has(halt, "halt", 1) && pl_tag(arg(halt, 0)) == INTEGER) {
        if (p->ending && p->run.self && p->run.self->thread) {
            p->error = NULL;
            p->run.finished = true;
            return PL_DONE;
        }
        p->exit_code = (int)pl_i64(arg(halt, 0));
        p->error = NULL;
        p->halt = true;
        return PL_HALT;
    }
    /* An enclosing host catches the original ball. Only one that was thrown and
     * leaves the program gets the ISO wrapper. */
    if (thrown && !p->host)
        p->error = binary(p, "error", atom(p, "system_error"), unary(p, "uncaught", ball));
    p->run.finished = true;
    return PL_EXCEPTION;
}
/* Closing a cursor commits the surviving prefix. An already crossed
 * checkpoint still owes the remainder of its rollback batch. */
static bool rolling_back(const PlControl *run) {
    return run->undo_pending || (run->todo && run->todo->op == UNDO_NEXT);
}

/* The recovery has one implicit call. Entering it and traversing
 * conjunctions, choices and their commit marks does no work of the
 * recovery itself. Deliver on the first successful operation, including
 * an explicit meta-call. A failed arm can still have a sibling. */
static void dispatch_after_entry(PlControl *run, Op before, Op op) {
    if (run->todo) {
        if (op == META && run->entry == ENTER_RECOVERY) {
            run->entry = ENTER_TARGET;
            return;
        }
        if (pl_branch(op)) {
            run->entry = ENTER_BODY;
            return;
        }
        if (run->entry == ENTER_BODY &&
            (before == SUCCEED || op == COMMIT || op == PRUNE_ELSE))
            return;
    }
    Goal *first = run->after_entry, *last = first;
    while (last->next)
        last = last->next;
    last->next = run->todo;
    run->todo = first;
    run->after_entry = NULL;
}

/* Check the live prefix only. Popped slots may already belong to a
 * different branch. Their serials must not constrain the current one. */
bool pl_check_control(Pl *p) {
    const PlControl *r = &p->run;
    if (r->depth > r->capacity || (r->depth && !r->choices) ||
        r->nesting.observer > r->depth || r->last_return > r->depth)
        return pl_error(p, "system_error", NULL, NULL);
    uint64_t last = 0;
    for (size_t i = 0; i < r->depth; ++i) {
        const Choice *c = &r->choices[i];
        if (!c->number || c->number <= last || c->number > p->choices_made ||
            c->mark.nesting.observer > i)
            return pl_error(p, "system_error", NULL, NULL);
        last = c->number;
    }
    return true;
}

/* The flag heartbeat asks for prolog:heartbeat/0 before the goal G, which then has its
 * turn, whatever the interval. The hook can fail, and an exception of it is one of the
 * program. What it calls itself has no beat. */
static Goal *beat(Pl *p, Goal *g) {
    if (p->run.beaten) {
        p->run.beaten = false;
        p->run.since_beat = 0;
        return g;
    }
    if (++p->run.since_beat < p->heartbeat)
        return g;
    p->run.since_beat = 0;
    const Pred *hook = pl_pred_in(p, intern(p, "prolog"), intern(p, "heartbeat"), 0, false);
    if (!hook || !hook->all.count || pl_signals_wait(&p->run))
        return g;
    p->run.step_handler = g->handler;
    Atom *goal = pl_term(p, ":", pl_symbol_atom(p, "prolog"), pl_symbol_atom(p, "heartbeat"));
    goal = pl_term(p, "sig_atomic", pl_term(p, "ignore", goal));
    p->run.beaten = true;
    return p->run.todo = pl_syntax_goal(p, goal, pl_goal(p, BEATEN, g, g->handler, g->cut), p->run.depth);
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
        /* Dropping a nested continuation can enter a cleanup which
         * joins its children. The retiring rank itself is not runnable. */
        if ((!p->caller && p->workers && !p->run.closing && p->run.steps >= p->next_turn) ||
            (p->run.wake_at && (!p->caller || p->run.closing))) {
            if (!budget)
                return PL_PENDING;
            pl_worker_turn(p, &budget);
            if (p->halt)
                return PL_HALT;
            if (p->run.refused_credit) {
                p->run.refused_credit = false;
                p->run.wake_at = 0;
                p->run.notice = false;
                pl_drop_io_wait(p);
                p->error = atom(p, "inference_limit_exceeded");
                if (!handle(p, p->run.step_handler, NULL, false))
                    return uncaught(p, false);
                continue;
            }
            if (p->run.wake_at)
                continue;
        }
        bool resumed = p->run.failed;
        if (p->run.closing && !p->run.finishing && !rolling_back(&p->run)) {
            p->run.after_entry = NULL;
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
        if (p->run.undo_pending) {
            Goal *next = pl_goal(p, UNDO_NEXT, p->run.todo, p->run.step_handler, p->run.depth);
            next->propagation.ball = next->propagation.notice = NULL;
            next->propagation.explicit_ball = next->propagation.selected = false;
            next->propagation.condition_threw = false;
            /* The popped retry may still own resources at this depth.
             * Protect its slot until dispatch resumes. This also keeps
             * cuts in a callback local to that callback. */
            if (resumed && next->next)
                pl_choice(p, next->next);
            p->run.todo = next;
            p->run.undo_pending = false;
        }
        Goal *current = p->run.todo;
        if (!current && p->run.first)
            current = p->run.todo = first_answer(p);
        if (!current) {
            /* A final sleep or explicit publication precedes the answer. */
            if (p->run.wake_at || p->run.offered)
                return PL_PENDING;
            p->run.step_handler = NULL;
            if ((p->runtime_topics & PL_CHECK_CONTROL) && !pl_check_control(p))
                return uncaught(p, false);
            if (p->run.vars.len && p->run.named)
                pl_scan_readout(p);
            p->run.yielded = true;
            return PL_ANSWER;
        }
        if (!budget)
            return PL_PENDING;
        if (p->run.lender && p->run.wake_at)
            return PL_PENDING;
        if (p->run.lender && !p->run.finishing && !p->run.closing) {
            if (p->run.offered || p->run.refused_credit)
                return PL_PENDING;
            /* A nested producer spends every enclosing grant. Deliver
             * refusal to its owner, outside the inner catchers. */
            for (PlControl *borrower = &p->run; borrower->lender; borrower = borrower->lender) {
                PlControl *owner = borrower->lender;
                if (owner->deadline && owner->deadline == pl_wake_deadline(p) &&
                    pl_seconds() >= owner->deadline)
                    return PL_PENDING;
                Handler *limit = owner->step_handler ? owner->step_handler->limit : NULL;
                if (limit && inference(current) && !debit_inference(owner, limit)) {
                    borrower->refused_credit = true;
                    return PL_PENDING;
                }
            }
        }
        /* What goes on after a failure still owns the place of its choice. */
        if (pl_waiting_event(p) && !resumed && !p->run.closing && current->op != PROPAGATE &&
            current->op != SCOPE_FAIL && current->op != CLEANUP_FAIL && current->op != UNDO_NEXT)
            current = pl_look_at_signals(p, current);
        pl_charge_step(p, &budget);
        p->run.step_handler = current->handler;
        bool limited = current->handler && current->handler->limit;
        p->run.counted = budget >= 0 || limited || p->run.nesting.observer || p->heartbeat;
        if (p->heartbeat && !resumed && !p->run.closing && inference(current))
            current = beat(p, current);
        if (limited && inference(current) && !debit_inference(&p->run, current->handler->limit)) {
            p->error = atom(p, "inference_limit_exceeded");
            if (!handle(p, current->handler, NULL, false))
                return uncaught(p, false);
            continue;
        }
        if ((p->run.nesting.observer || limited) &&
            (current->op == ENTER_ATOMS || current->op == ARITHMETIC) && inference(current)) {
            Goal *deeper = descend(p, current);
            if (!deeper) {
                if (!p->error)
                    p->run.failed = true;
                else if (!handle(p, current->handler, NULL, false))
                    return uncaught(p, false);
                continue;
            }
            p->run.todo = current = deeper;
        }
        Goal outcome;
        Op before = current->op;
        if (p->run.determined && (before == ENTER_ATOMS || before == ARITHMETIC))
            determination_tail(p, current);
        if (before == ENTER_ATOMS)
            current = pl_scan_prepare(p, current, &outcome);
        Handler *scope = current->handler;
        Op op = current->op;
        bool success = step(p, current, &budget);
        if (p->run.emissions)
            pl_schedule_writes(p, scope, success);
        if (!success) {
            bool sent = current->op == PROPAGATE;
            if (p->error || sent || current->op == THROW_GOAL) {
                bool thrown = sent ? current->propagation.explicit_ball : !p->error;
                if (!sent && meets_hook(p, scope, current, thrown))
                    continue;
                if (!handle(p, scope, sent || thrown ? current : NULL, thrown))
                    return uncaught(p, thrown);
            } else {
                if (p->run.after_entry && p->run.depth <= p->run.after_entry->cut)
                    p->run.after_entry = NULL;
                p->run.failed = true;
            }
        } else if (p->run.after_entry)
            dispatch_after_entry(&p->run, before, op);
        if (p->run.delays.service && !p->run.failed && !p->halt) {
            Goal *rest = p->run.todo;
            pl_wake(p);
            /* A throw from a catcher's condition may be handled by
             * ordinary unification. Do not recursively start another
             * condition while searching for that handler. */
            const Handler *h = p->run.step_handler;
            if (rest != p->run.todo && h && h->finalizer == CHECK_CATCHER &&
                h->rest->propagation.condition_threw)
                p->run.failed = true;
        }
        if (p->halt) {
            if (!pl_swi(p) || p->ends)
                return PL_HALT;
            /* What the program protects is cleaned up before it ends. */
            p->halt = false;
            p->error = unary(p, "unwind", unary(p, "halt", integer(p, p->exit_code)));
            if (!handle(p, scope, NULL, false))
                return uncaught(p, false);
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
        if (!handle(p, p->run.step_handler, NULL, false)) {
            p->run.finished = true;
            pl_leave(&guard);
            return PL_EXCEPTION;
        }
    }
    if (!p->run.steps && !pl_scan_enter(p)) {
        p->run.finished = true;
        if (!p->error)
            p->error = p->memory_error;
    }
    PlStatus status = advance(p, budget < 0 ? budget : budget - (int64_t)(p->run.steps - before));
    if (status == PL_PENDING && p->run.lender && !p->run.offered)
        pl_work_park(p);
    pl_leave(&guard);
    return status;
}

PlStatus cetta_prolog_next(Pl *p, int64_t budget) {
    if (p->suspended)
        return PL_PENDING;
    /* A meta-call or table lookup can reach the term graph even when
     * the caller entered with mutable arguments. Use the session's
     * symbol and variable identities for every such transition. */
    CettaTermDomainScope scope = {0};
    if (g_symbols != p->symbols && !cetta_term_domain_enter(p->domain, &scope)) {
        p->error = p->memory_error;
        return PL_EXCEPTION;
    }
    if (!p->caller)
        p->guest = cetta_host_keeps_process();
    PlStatus result = resume(p, budget);
    if (p->handoff && !p->caller)
        pl_workers_stop(p);
    if (scope.domain)
        cetta_term_domain_leave(&scope);
    return result;
}

/* Host cancellation commits the visible branch and drains outstanding
 * cleanup code. Dropping a scheduler handle uses this same path. */
void pl_finish_query(Pl *p) {
    if (!p->caller) {
        pl_drop_io_wait(p);
        p->run.wake_at = 0;
        p->run.notice = false;
    }
    if (!p->active || !pl_swi(p) || p->ends ||
        (!p->run.cleanup && !p->run.finishing && !rolling_back(&p->run) &&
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
    p->run.last_return = 0;
    p->run.refused = 0;
    p->run.finishing = 0;
    p->run.closing = false;
}
