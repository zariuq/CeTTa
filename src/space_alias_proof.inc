/* Ground equality proofs. A batch declares its finite vocabulary once
 * and moves between branches on the SMT closure's undo trail. A proof
 * is ordinary data and can be rechecked in a later batch. */

typedef struct {
    Atom *left, *right;
    Atom *tag;                 /* NULL for a Space occurrence */
    uint32_t row, offset;      /* alias row, then adjacent pair, from zero */
    uint32_t a, b;
} EqPremise;

typedef struct {
    Atom **aliases;
    size_t count;
    EqPremise *premises;
    uint32_t *active;
    uint32_t nactive;
} EqEnvironment;

typedef struct {
    Arena *arena;
    AliasBuilder *terms;
    EqPremise *premises;
    Atom **steps;
    size_t count, capacity;
} EqWriter;

static bool eq_form(const Atom *x, const char *name, CettaExprLen arity) {
    return x && x->kind == ATOM_EXPR && x->expr.len == arity + 1u &&
           atom_is_symbol(x->expr.elems[0], name);
}

static bool eq_index(const Atom *x, size_t limit, uint32_t *out) {
    if (!x || x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT ||
        x->ground.ival < 0 || (uint64_t)x->ground.ival >= limit ||
        (uint64_t)x->ground.ival >= UINT32_MAX) return false;
    *out = (uint32_t)x->ground.ival;
    return true;
}

static EqPremise *eq_assumption(const EqEnvironment *env, Atom *tag) {
    for (uint32_t i = 0; i < env->nactive; ++i) {
        EqPremise *p = &env->premises[env->active[i]];
        if (atom_eq(p->tag, tag)) return p;
    }
    return NULL;
}

static bool eq_write(void *ctx, EufRule rule, uint32_t value,
                     const uint32_t *refs, uint32_t count) {
    EqWriter *w = ctx;
    Arena *a = w->arena;
    Atom *step = NULL;
    switch (rule) {
    case EUF_INPUT: {
        const EqPremise *p = &w->premises[value];
        Atom *left = atom_deep_copy(a, p->left), *right = atom_deep_copy(a, p->right);
        if (!left || !right) return false;
        if (p->row == UINT32_MAX)
            step = atom_expr2(a, atom_symbol(a, "refl"), left);
        else if (p->tag)
            step = atom_expr(a, (Atom *[]){atom_symbol(a, "hyp"), atom_deep_copy(a, p->tag),
                                           left, right}, 4);
        else
            step = atom_expr(a, (Atom *[]){atom_symbol(a, "eq-occ"), atom_int(a, p->row),
                                           atom_int(a, p->offset), left, right}, 5);
        break;
    }
    case EUF_REFL: {
        Atom *term = term_universe_get_atom(w->terms->universe, w->terms->nodes[value].id);
        if (!term) return false;
        step = atom_expr2(a, atom_symbol(a, "refl"), atom_deep_copy(a, term));
        break;
    }
    case EUF_SYMMETRY:
        step = atom_expr2(a, atom_symbol(a, "sym"), atom_int(a, refs[0]));
        break;
    case EUF_TRANSITIVITY:
        step = atom_expr3(a, atom_symbol(a, "trans"), atom_int(a, refs[0]), atom_int(a, refs[1]));
        break;
    case EUF_CONGRUENCE: {
        Atom *args = atom_expr_builder_begin(a, count);
        if (!args) return false;
        for (uint32_t i = 0; i < count; ++i)
            args->expr.elems[i] = atom_int(a, refs[i]);
        step = atom_expr2(a, atom_symbol(a, "cong"), atom_expr_builder_finish(a, args));
        break;
    }
    }
    if (!step) return false;
    if (w->count == w->capacity) {
        if (w->capacity > SIZE_MAX / 2u / sizeof(*w->steps)) return false;
        size_t capacity = w->capacity ? 2 * w->capacity : 16u;
        Atom **steps = cetta_realloc(w->steps, sizeof(*steps) * capacity);
        if (!steps) return false;
        w->steps = steps;
        w->capacity = capacity;
    }
    w->steps[w->count++] = step;
    return true;
}

/* This checker never asks congruence closure for a judgment. A reference
 * must point backwards. Congruence reconstructs both applications,
 * including their heads, from the equalities already established. */
typedef struct { Atom *left, *right; bool used; } EqConclusion;

static EqConclusion *eq_reference(EqConclusion *rows, uint32_t n, Atom *index) {
    uint32_t j;
    if (!eq_index(index, n, &j)) return NULL;
    rows[j].used = true;
    return &rows[j];
}

static bool eq_replay_step(const EqEnvironment *env, Arena *a, EqConclusion *rows,
                           uint32_t n, Atom *step) {
    if (step->kind != ATOM_EXPR) return false;
    Atom **v = step->expr.elems;
    EqConclusion *c = &rows[n];
    if (eq_form(step, "eq-occ", 4)) {
        uint32_t row, pos;
        if (!eq_index(v[1], env->count, &row)) return false;
        Atom *source = env->aliases[row];
        if (!alias_equation(source) || !eq_index(v[2], source->expr.len - 2u, &pos))
            return false;
        c->left = source->expr.elems[pos + 1u];
        c->right = source->expr.elems[pos + 2u];
        return !atom_has_vars(c->left) && !atom_has_vars(c->right) &&
               atom_eq(c->left, v[3]) && atom_eq(c->right, v[4]);
    }
    if (eq_form(step, "hyp", 3)) {
        EqPremise *p = eq_assumption(env, v[1]);
        if (!p || !atom_eq(p->left, v[2]) || !atom_eq(p->right, v[3])) return false;
        c->left = p->left;
        c->right = p->right;
        return true;
    }
    if (eq_form(step, "refl", 1)) {
        c->left = c->right = v[1];
        return true;
    }
    if (eq_form(step, "sym", 1)) {
        EqConclusion *p = eq_reference(rows, n, v[1]);
        if (!p) return false;
        c->left = p->right;
        c->right = p->left;
        return true;
    }
    if (eq_form(step, "trans", 2)) {
        EqConclusion *p = eq_reference(rows, n, v[1]), *q = eq_reference(rows, n, v[2]);
        if (!p || !q || !atom_eq(p->right, q->left)) return false;
        c->left = p->left;
        c->right = q->right;
        return true;
    }
    if (!eq_form(step, "cong", 1) || v[1]->kind != ATOM_EXPR || !v[1]->expr.len)
        return false;
    CettaExprLen arity = v[1]->expr.len;
    Atom *left = atom_expr_builder_begin(a, arity), *right = atom_expr_builder_begin(a, arity);
    if (!left || !right) return false;
    for (CettaExprIndex i = 0; i < arity; ++i) {
        EqConclusion *p = eq_reference(rows, n, v[1]->expr.elems[i]);
        if (!p) return false;
        left->expr.elems[i] = p->left;
        right->expr.elems[i] = p->right;
    }
    c->left = atom_expr_builder_finish(a, left);
    c->right = atom_expr_builder_finish(a, right);
    return c->left && c->right;
}

static bool eq_verify(const EqEnvironment *env, Arena *scratch, Atom *left, Atom *right,
                      Atom *proof) {
    if (!eq_form(proof, "EqProof", 2) || atom_has_vars(proof)) return false;
    Atom *steps = proof->expr.elems[1];
    if (steps->kind != ATOM_EXPR || steps->expr.len >= UINT32_MAX) return false;
    uint32_t root;
    if (!eq_index(proof->expr.elems[2], steps->expr.len, &root) ||
        root + 1u != steps->expr.len) return false;
    EqConclusion *rows = alias_calloc(steps->expr.len, sizeof(*rows));
    if (!rows) return false;
    bool ok = true;
    for (uint32_t i = 0; ok && i <= root; ++i)
        ok = eq_replay_step(env, scratch, rows, i, steps->expr.elems[i]);
    for (uint32_t i = 0; ok && i < root; ++i) ok = rows[i].used;
    ok = ok && atom_eq(rows[root].left, left) && atom_eq(rows[root].right, right);
    free(rows);
    return ok;
}

static bool eq_assert(EufCC *cc, const EqPremise *premises, uint32_t i) {
    return euf_merge(cc, premises[i].a, premises[i].b, i);
}

/* Optional deletion test for an irredundant support. Rebuild only the
 * selected equalities in a private closure. The live trail stays intact.
 * The resulting support is inclusion-minimal, not necessarily shortest. */
static EufCC *eq_core(EufCC *cc, const AliasBuilder *terms, EqPremise *premises,
                      uint32_t a, uint32_t b) {
    uint32_t *ids = NULL, count = 0u;
    if (!euf_explain(cc, a, b, &ids, &count)) return NULL;
    EufCC *trial = alias_congruence(terms);
    if (!trial) { free(ids); return NULL; }
    for (uint32_t drop = 0; drop <= count; ++drop) {
        euf_undo(trial, 0);
        for (uint32_t i = 0; i < count; ++i) {
            if (i == drop || ids[i] == UINT32_MAX) continue;
            if (!eq_assert(trial, premises, ids[i])) {
                euf_free(trial);
                free(ids);
                return NULL;
            }
        }
        if (drop < count && euf_equal(trial, a, b)) ids[drop] = UINT32_MAX;
    }
    free(ids);
    return trial;
}

typedef enum { EQ_PUSH, EQ_POP, EQ_ASSUME, EQ_EXPLAIN, EQ_CORE, EQ_CHECK } EqOp;
typedef struct { EqOp op; Atom *atom; uint32_t a, b; } EqCommand;
typedef struct { uint32_t height, nactive; } EqMark;

static Atom *eq_execute(Arena *out, Arena *scratch, EqEnvironment *env, AliasBuilder *terms,
                        EufCC *cc, EqCommand *commands, uint32_t n) {
    EqMark *stack = arena_alloc(scratch, (size_t)n * sizeof(*stack));
    Atom **answers = arena_alloc(scratch, (size_t)n * sizeof(*answers));
    if (n && (!stack || !answers)) return NULL;
    uint32_t depth = 0u, used = 0u;
    for (uint32_t i = 0; i < n; ++i) {
        EqCommand *cmd = &commands[i];
        if (cmd->op == EQ_PUSH) {
            stack[depth++] = (EqMark){euf_height(cc), env->nactive};
        } else if (cmd->op == EQ_POP) {
            if (!depth) return atom_symbol(out, "UnbalancedScope");
            EqMark m = stack[--depth];
            euf_undo(cc, m.height);
            env->nactive = m.nactive;
        } else if (cmd->op == EQ_ASSUME) {
            EqPremise *p = &env->premises[cmd->a];
            if (eq_assumption(env, p->tag)) return atom_symbol(out, "DuplicateAssumption");
            env->active[env->nactive++] = cmd->a;
            if (cc && !eq_assert(cc, env->premises, cmd->a)) return NULL;
        } else if (cmd->op == EQ_CHECK) {
            Atom **v = cmd->atom->expr.elems;
            answers[used++] = atom_symbol(out, eq_verify(env, scratch, v[1], v[2], v[3])
                                              ? "EqVerified" : "EqRejected");
        } else if (!euf_equal(cc, cmd->a, cmd->b)) {
            answers[used++] = atom_symbol(out, "NoEquality");
        } else {
            EufCC *proof_cc = cmd->op == EQ_CORE
                ? eq_core(cc, terms, env->premises, cmd->a, cmd->b) : cc;
            EqWriter writer = {.arena = out, .terms = terms, .premises = env->premises};
            uint32_t root;
            bool ok = proof_cc && euf_prove(proof_cc, cmd->a, cmd->b, eq_write, &writer, &root);
            if (proof_cc != cc) euf_free(proof_cc);
            Atom *steps = ok ? atom_expr(out, writer.steps, writer.count) : NULL;
            free(writer.steps);
            if (!steps) return NULL;
            /* The consumer checks the proof in its own premise environment.
             * In particular, a prover may first discharge ground instances
             * against the original universally quantified laws. */
            answers[used++] = atom_expr3(out, atom_symbol(out, "EqProof"), steps, atom_int(out, root));
        }
        if (used && !answers[used - 1u]) return NULL;
    }
    if (depth) return atom_symbol(out, "UnbalancedScope");
    return atom_expr2(out, atom_symbol(out, "Answers"), atom_expr(out, answers, used));
}

static bool eq_decode(EqCommand *cmd, Atom *term) {
    /* A live identity has no stable name in the batch's term universe. */
    if (atom_has_identity_grounded(term)) return false;
    cmd->atom = term;
    if (atom_is_symbol(term, "Push")) cmd->op = EQ_PUSH;
    else if (atom_is_symbol(term, "Pop")) cmd->op = EQ_POP;
    else if (eq_form(term, "Assume", 3)) cmd->op = EQ_ASSUME;
    else if (eq_form(term, "Explain", 2)) cmd->op = EQ_EXPLAIN;
    else if (eq_form(term, "Core", 2)) cmd->op = EQ_CORE;
    else if (eq_form(term, "Check", 3)) {
        cmd->op = EQ_CHECK;
        return !atom_has_vars(term->expr.elems[1]) && !atom_has_vars(term->expr.elems[2]);
    } else return false;
    return !atom_has_vars(term);
}

static bool eq_capture(Space *s, Arena *scratch, EqEnvironment *env) {
    CETTA_SCOPED_SPACE_OBSERVE(proof_cut, s);
    if (!space_collect_aliases(s, NULL, &env->aliases, &env->count)) return false;
    for (size_t i = 0; i < env->count; ++i) {
        env->aliases[i] = atom_deep_copy(scratch, env->aliases[i]);
        if (!env->aliases[i]) return false;
    }
    return true;
}

static Atom *eq_run(Space *s, Arena *out, Arena *scratch, Atom *program, AliasBuilder *terms) {
    if (!program || program->kind != ATOM_EXPR || program->expr.len >= UINT32_MAX)
        return atom_symbol(out, "InvalidCommands");
    uint32_t n = program->expr.len;
    EqCommand *cmds = arena_alloc(scratch, (size_t)n * sizeof(*cmds));
    if (n && !cmds) return NULL;
    bool solve = false;
    for (uint32_t i = 0; i < n; ++i) {
        if (!eq_decode(&cmds[i], program->expr.elems[i]))
            return atom_symbol(out, "InvalidCommand");
        solve |= cmds[i].op == EQ_EXPLAIN || cmds[i].op == EQ_CORE;
    }

    EqEnvironment env = {0};
    Atom *answer = NULL;
    EufCC *cc = NULL;
    if (!eq_capture(s, scratch, &env) || env.count >= UINT32_MAX) goto done;
    size_t slots = n;
    if (solve) {
        for (size_t i = 0; i < env.count; ++i) {
            Atom *row = env.aliases[i];
            if (!alias_equation(row)) continue;
            slots += row->expr.len - 2u;
            if (slots >= UINT32_MAX) goto done;
        }
    }
    env.premises = arena_alloc(scratch, slots * sizeof(*env.premises));
    env.active = arena_alloc(scratch, (size_t)n * sizeof(*env.active));
    if ((slots && !env.premises) || (n && !env.active)) goto done;
    uint32_t count = 0;
    for (uint32_t i = 0; solve && i < env.count; ++i) {
        Atom *row = env.aliases[i];
        if (!alias_equation(row)) continue;
        for (uint32_t j = 1u; j + 1u < row->expr.len; ++j) {
            Atom *l = row->expr.elems[j], *r = row->expr.elems[j + 1u];
            if (atom_has_vars(l) || atom_has_vars(r) || atom_eq(l, r)) continue;
            env.premises[count++] = (EqPremise){.left = l, .right = r, .row = i, .offset = j - 1u};
        }
    }
    uint32_t base = count;
    for (uint32_t i = 0; i < n; ++i) {
        EqCommand *cmd = &cmds[i];
        if (cmd->op == EQ_ASSUME) {
            Atom **v = cmd->atom->expr.elems;
            cmd->a = count;
            env.premises[count++] = (EqPremise){.left = v[2], .right = v[3], .tag = v[1]};
        } else if (cmd->op == EQ_EXPLAIN || cmd->op == EQ_CORE) {
            cmd->a = alias_builder_intern_term(terms, cmd->atom->expr.elems[1]);
            cmd->b = alias_builder_intern_term(terms, cmd->atom->expr.elems[2]);
            if (cmd->a == UINT32_MAX || cmd->b == UINT32_MAX) goto done;
        }
    }
    if (solve) {
        for (uint32_t i = 0; i < count; ++i) {
            EqPremise *p = &env.premises[i];
            p->a = alias_builder_intern_term(terms, p->left);
            p->b = alias_builder_intern_term(terms, p->right);
            if (p->a == UINT32_MAX || p->b == UINT32_MAX) goto done;
        }
        cc = alias_congruence(terms);
        if (!cc) goto done;
        bool numbers;
        if (!alias_link_numbers(terms, &numbers)) goto done;
        if (numbers) {
            size_t extra = 0u;
            for (uint32_t i = 0; i < terms->node_len; ++i)
                extra += terms->nodes[i].parent != i;
            if (extra >= UINT32_MAX - count) goto done;
            if (extra) {
                EqPremise *all = arena_alloc(scratch, (count + extra) * sizeof(*all));
                if (!all) goto done;
                memcpy(all, env.premises, count * sizeof(*all));
                env.premises = all;
            }
            for (uint32_t i = 0; i < terms->node_len; ++i) {
                uint32_t j = terms->nodes[i].parent;
                if (i == j) continue;
                env.premises[count] = (EqPremise){.a = i, .b = j, .row = UINT32_MAX,
                    .left = term_universe_get_atom(terms->universe, terms->nodes[i].id),
                    .right = term_universe_get_atom(terms->universe, terms->nodes[j].id)};
                if (!eq_assert(cc, env.premises, count++)) goto done;
            }
        }
        for (uint32_t i = 0; i < base; ++i)
            if (!eq_assert(cc, env.premises, i)) goto done;
    }
    answer = eq_execute(out, scratch, &env, terms, cc, cmds, n);
done:
    euf_free(cc);
    free(env.aliases);
    return answer;
}

Atom *space_alias_proof_batch(Space *s, Arena *out, Atom *program) {
    if (!s || !out) return NULL;
    Arena scratch;
    arena_init(&scratch);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &scratch);
    AliasBuilder terms = {.universe = &universe};
    Atom *answer = eq_run(s, out, &scratch, program, &terms);
    alias_builder_free(&terms);
    term_universe_free(&universe);
    arena_free(&scratch);
    return answer;
}
