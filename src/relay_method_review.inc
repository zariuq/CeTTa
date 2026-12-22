/* A register plan is a derivation read from its conclusions.  At a
 * consumer, each temporary must be justified by the preceding producer
 * and its own operands.  No instruction is emitted, no proposed code is
 * run, and the producer's register numbering is immaterial. */
typedef enum {
    RELAY_PLAN_MATCH, RELAY_PLAN_DIFFERENT, RELAY_PLAN_OUTSIDE, RELAY_PLAN_INCOMPLETE
} RelayPlanResult;

typedef struct {
    Atom *block;
    const TmEquation *definition;
    bool seen;
} RelayPlanHead;

typedef struct {
    const TmProgram *program;
    CettaEvalCStackBoundary stack;
    CettaGsltU32IndexV1 heads, written;
    RelayPlanHead *uses;
    uint32_t *pending;
    uint32_t count;
    RelayPlanResult miss;
    /* Only the entry has captures. Other blocks bind their own formals. */
    Atom *env;
    const TmEquation *definition;
    Atom **code;
    uint32_t arity, base;
} RelayReview;

static bool relay_review_stop(RelayReview *r, RelayPlanResult why) {
    r->miss = why;
    return false;
}

static bool relay_review_fresh(RelayReview *r, CettaGsltU32IndexV1 *map,
                               uint32_t key, uint32_t value) {
    switch (cetta_gslt_u32_index_insert_unique_v1(map, key, value)) {
    case CETTA_GSLT_U32_INDEX_INSERTED_V1: return true;
    case CETTA_GSLT_U32_INDEX_DUPLICATE_V1: return false;
    default: return relay_review_stop(r, RELAY_PLAN_INCOMPLETE);
    }
}

static bool relay_review_room(RelayReview *r) {
    uintptr_t here = (uintptr_t)__builtin_frame_address(0), base = r->stack.anchor;
    return (here > base ? here - base : base - here) < r->stack.budget_bytes ||
        relay_review_stop(r, RELAY_PLAN_INCOMPLETE);
}

static bool relay_plan_uint(Atom *x, uint32_t *out) {
    if (!relay_word(x) || (uint64_t)x->ground.ival >= UINT32_MAX) return false;
    *out = (uint32_t)x->ground.ival;
    return true;
}

static bool relay_plan_slot(Atom *x, uint32_t *slot) {
    return relay_tagged(x, "Slot") && x->expr.len == 2 && relay_plan_uint(x->expr.elems[1], slot);
}

/* A call is a reference, not a request to inline another proof. Mark
 * first use before reading the body, including in a recursive component. */
static bool relay_review_use(RelayReview *r, Atom *head, uint32_t arity, bool call) {
    if (!relay_plain_head(r->program, head, arity))
        return relay_review_stop(r, RELAY_PLAN_OUTSIDE);
    uint32_t i;
    if (!cetta_gslt_u32_index_find_v1(&r->heads, atom_symbol_current_id(head), &i)) return false;
    RelayPlanHead *use = &r->uses[i];
    if (call) {
        uint32_t n;
        if (!use->block || !relay_plan_uint(use->block->expr.elems[1], &n) || n != arity)
            return false;
        if (!use->seen) {
            use->definition = relay_unique_rule(r->program, head, n);
            if (!use->definition) return relay_review_stop(r, RELAY_PLAN_OUTSIDE);
        }
    } else if (use->block) return false;
    if (!use->seen) {
        use->seen = true;
        r->pending[r->count++] = i;
    }
    return true;
}

static bool relay_review_value(RelayReview *, Atom *, Atom *, uint32_t *);

static bool relay_review_call(RelayReview *r, Atom *expr, Atom *callee, Atom *args,
                              uint32_t *cursor) {
    if (tm_expression_opcode(expr, true) != TM_CALL || expr->expr.len < 2 ||
        expr->expr.len > PPN_MAX_ARITY + 1u) return false;
    Atom **src = expr->expr.elems;
    uint32_t n = (uint32_t)expr->expr.len - 1;
    if (callee->kind != ATOM_SYMBOL || src[0]->kind != ATOM_SYMBOL ||
        !atom_symbols_equal(src[0], callee) || relay_integer_op(callee) >= 0 ||
        args->kind != ATOM_EXPR || args->expr.len != n ||
        !relay_review_use(r, callee, n, true)) return false;
    for (uint32_t i = n; i; --i)
        if (!relay_review_value(r, src[i], args->expr.elems[i-1], cursor)) return false;
    return true;
}

static bool relay_review_binary(RelayReview *r, Atom *expr, Atom **ins,
                                bool test, uint32_t *cursor) {
    TmOpcode kind = tm_expression_opcode(expr, true);
    if ((kind != TM_CALL && !(test && kind == TM_EQUAL)) || expr->expr.len != 3) return false;
    Atom **src = expr->expr.elems;
    int op = relay_integer_op(src[0]);
    if (op < 0 || (op >= PPN_EQ) != test ||
        ins[2]->kind != ATOM_SYMBOL || !atom_symbols_equal(src[0], ins[2]) ||
        !relay_review_use(r, src[0], 2, false)) return false;
    return relay_review_value(r, src[2], ins[4], cursor) &&
           relay_review_value(r, src[1], ins[3], cursor);
}

static bool relay_review_value(RelayReview *r, Atom *x, Atom *operand, uint32_t *cursor) {
    if (!relay_review_room(r)) return false;
    uint32_t slot;
    if (relay_word(x)) return relay_word(operand) && x->ground.ival == operand->ground.ival;
    if (r->definition && x->kind == ATOM_VAR) {
        uint32_t k;
        return bindings_frame_schema_find_slot(r->definition->schema, x->var_id, &k) &&
            relay_plan_slot(operand, &slot) && slot == r->definition->projection[k] - 1u;
    }
    if (!r->definition && relay_tagged(x, "idx") && x->expr.len == 2) {
        uint32_t k;
        if (!relay_plan_uint(x->expr.elems[1], &k)) return false;
        if (!k) return relay_plan_slot(operand, &slot) && !slot;
        if (!r->env || k >= r->env->expr.len) return false;
        Atom *v = r->env->expr.elems[r->env->expr.len - k];
        return relay_word(v) && relay_word(operand) && operand->ground.ival == v->ground.ival;
    }
    if (!*cursor || !relay_plan_slot(operand, &slot) || slot < r->arity) return false;
    Atom *producer = r->code[--*cursor];
    uint32_t dst;
    if (producer->kind != ATOM_EXPR || producer->expr.len < 2 ||
        !relay_plan_uint(producer->expr.elems[1], &dst) || slot != dst ||
        !relay_review_fresh(r, &r->written, dst, 0)) return false;
    Atom **ins = producer->expr.elems;
    if (producer->expr.len == 5 && tm_named(ins[0], "Set"))
        return relay_review_binary(r, x, ins, false, cursor);
    return producer->expr.len == 4 && tm_named(ins[0], "Call") &&
           relay_review_call(r, x, ins[2], ins[3], cursor);
}

/* A region ends at its declared boundary. The first non-producing
 * instruction accounts for the complete straight-line prefix. Branches
 * partition the remaining interval; neither may jump into a sibling. */
static bool relay_review_region(RelayReview *r, Atom *body, uint32_t lo, uint32_t hi) {
    if (!relay_review_room(r)) return false;
    uint32_t pc = lo;
    while (pc < hi && (relay_tagged(r->code[pc], "Set") || relay_tagged(r->code[pc], "Call")))
        ++pc;
    if (pc == hi) return false;
    Atom *last = r->code[pc];
    if (last->kind != ATOM_EXPR || last->expr.len < 2) return false;
    Atom **ins = last->expr.elems;
    uint32_t cursor = pc;
    if (tm_expression_opcode(body, true) == TM_IF) {
        uint32_t target;
        if (last->expr.len != 5 || !tm_named(ins[0], "Unless") ||
            !relay_plan_uint(ins[1], &target) || target < r->base) return false;
        uint32_t cut = target - r->base;
        Atom **e = body->expr.elems;
        return pc + 1 < cut && cut < hi && relay_review_binary(r, e[1], ins, true, &cursor) &&
            cursor == lo && relay_review_region(r, e[2], pc + 1, cut) &&
            relay_review_region(r, e[3], cut, hi);
    }
    if (pc + 1 != hi) return false;
    if (tm_named(ins[0], "Return") && last->expr.len == 2)
        return relay_review_value(r, body, ins[1], &cursor) && cursor == lo;
    return tm_named(ins[0], "Tail") && last->expr.len == 3 &&
        relay_review_call(r, body, ins[1], ins[2], &cursor) && cursor == lo;
}

static bool relay_review_block(RelayReview *r, Atom *block, Atom *body) {
    cetta_gslt_u32_index_reset_v1(&r->written);
    Atom **fields = block->expr.elems;
    r->code = fields + 3;
    return relay_plan_uint(fields[1], &r->arity) && relay_plan_uint(fields[2], &r->base) &&
        relay_review_region(r, body, 0, (uint32_t)(block->expr.len - 3));
}

static bool relay_review_blocks(RelayReview *r, Atom *body, Atom *plan) {
    Atom **fields = plan->expr.elems;
    Atom *deps = fields[1];
    if (deps->kind != ATOM_EXPR || deps->expr.len > UINT32_MAX ||
        plan->expr.len - 3 > deps->expr.len) return false;
    size_t n = deps->expr.len;
    if (n) {
        r->uses = calloc(n, sizeof *r->uses);
        r->pending = calloc(n, sizeof *r->pending);
        if (!r->uses || !r->pending) return relay_review_stop(r, RELAY_PLAN_INCOMPLETE);
    }
    for (uint32_t i = 0; i < n; ++i) {
        Atom *name = deps->expr.elems[i];
        if (name->kind != ATOM_SYMBOL || atom_symbol_current_id(name) == SYMBOL_ID_NONE ||
            !relay_review_fresh(r, &r->heads, atom_symbol_current_id(name), i)) return false;
    }
    uint32_t next = 0;
    for (size_t j = 2; j < plan->expr.len; ++j) {
        Atom *block = fields[j];
        uint32_t base, arity;
        if (block->kind != ATOM_EXPR || block->expr.len < 4 ||
            block->expr.len - 3 > UINT32_MAX - next ||
            !relay_plan_uint(block->expr.elems[2], &base) || base != next ||
            !relay_plan_uint(block->expr.elems[1], &arity)) return false;
        next += (uint32_t)(block->expr.len - 3);
        Atom *name = block->expr.elems[0];
        if (j == 2) {
            if (!tm_named(name, "Entry") || arity != 1) return false;
        } else {
            uint32_t i;
            if (name->kind != ATOM_SYMBOL ||
                !cetta_gslt_u32_index_find_v1(&r->heads, atom_symbol_current_id(name), &i) ||
                r->uses[i].block) return false;
            r->uses[i].block = block;
        }
    }
    if (!relay_review_block(r, fields[2], body)) return false;
    for (uint32_t j = 0; j < r->count; ++j) {
        RelayPlanHead *use = &r->uses[r->pending[j]];
        if (use->definition) {
            r->definition = use->definition;
            if (!relay_review_block(r, use->block, r->definition->body->source)) return false;
        }
    }
    return r->count == n;
}

static RelayPlanResult relay_review_plan(const TmProgram *program, Atom *fn, Atom *plan) {
    RelayReview r = {.program = program, .miss = RELAY_PLAN_DIFFERENT};
    Atom *body = relay_integer_body(fn, &r.env);
    if (!body || !relay_plain_theory(program)) return RELAY_PLAN_OUTSIDE;
    TmOpcode kind = tm_expression_opcode(body, true);
    if (!relay_word(body) && kind != TM_CALL && kind != TM_IF) return RELAY_PLAN_OUTSIDE;
    if (!relay_tagged(plan, "IntegerMethod") || plan->expr.len < 3)
        return RELAY_PLAN_DIFFERENT;
    eval_c_stack_boundary_capture(&r.stack);
    bool ok = relay_review_blocks(&r, body, plan);
    cetta_gslt_u32_index_free_v1(&r.heads);
    cetta_gslt_u32_index_free_v1(&r.written);
    free(r.uses);
    free(r.pending);
    return ok ? RELAY_PLAN_MATCH : r.miss;
}
