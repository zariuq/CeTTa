/* Compiling a method retains code, not an outcome. The ordinary
 * closure is always kept. Only deterministic machine-integer regions
 * are sent to the existing checked-word t-ISA lowering. */
#include "prepared_pure_native.h"

static const char relay_method_kind[] = "relay-method";

typedef struct {
    Arena arena;
    Atom *source, *plan, *reads;
    PpnImage *native;
    SpaceTheoryToken tested;
    SpaceTheoryReads footprint;
    bool valid;
    int64_t entries, general, checked;
    const char *reason;
} RelayMethod;

static void relay_free_method(void *ptr) {
    RelayMethod *f = ptr;
    if (f->native) ppn_free(f->native);
    arena_free(&f->arena);
    free(f);
}

/* Symbols can be carried through a call or select an admitted callee.
 * Arithmetic and results still require integer operands. */
typedef struct {
    const TmEquation *equation;
    PpnSymbols symbols;
} RelayRule;

typedef struct {
    const TmProgram *program;
    PpnView view;
    CettaEvalCStackBoundary stack;
    RelayRule *rules;
    const TmEquation *active;
    PpnSymbols symbols;
    Atom *env;
    uint32_t registers;
    SymbolId *reads;
    size_t code_cap, arg_cap, head_cap, match_cap, read_len, read_cap, decl_cap, eq_cap;
} RelayLower;

static void relay_lower_drop(RelayLower *l) {
    free(l->view.code);
    free(l->view.args);
    free(l->view.match_ops);
    free(l->view.heads);
    free(l->view.equations);
    free(l->rules);
    free(l->reads);
}

static bool relay_word(Atom *x) {
    return x && x->kind == ATOM_GROUNDED && x->ground.gkind == GV_INT &&
        !(x->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID);
}

static void *relay_reserve(void *items, size_t width, size_t *cap, size_t want) {
    if (*cap >= want) return items;
    if (want > UINT32_MAX || want > SIZE_MAX / width) return NULL;
    size_t n = *cap ? *cap : 16;
    while (n < want) {
        if (n > SIZE_MAX / width / 2) { n = want; break; }
        n *= 2;
    }
    void *array = realloc(items, n * width);
    if (array) *cap = n;
    return array;
}

static bool relay_emit(RelayLower *l, PpnCode ins) {
    PpnView *v = &l->view;
    PpnCode *items = relay_reserve(v->code, sizeof *items, &l->code_cap, v->code_len + 1);
    if (!items) return false;
    v->code = items;
    items[v->code_len++] = ins;
    return true;
}

/* Each entered symbol is resolved in the live registry. A binding can
 * redirect a primitive too, independently of the Space's revision. */
static bool tm_ordinary_demand(const TmProgram *program, Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL || atom_symbol_current_id(head) == SYMBOL_ID_NONE ||
        tm_named(head, "&self")) return false;
    for (TmStrategy *p = program->strategies; p; p = p->next)
        if (atom_symbol_current_id(head) == p->head) return false;
    return true;
}

static bool relay_undeclared_head(const TmProgram *program, Atom *head) {
    return tm_ordinary_demand(program, head) && !tm_declaration(program, head);
}

static bool relay_plain_head(const TmProgram *program, Atom *head, uint32_t arity) {
    return relay_undeclared_head(program, head) &&
        !abt_signature_lookup(&program->binders, atom_symbol_current_id(head), arity);
}

static int relay_integer_op(Atom *head) {
    if (tm_named(head, "+")) return PPN_ADD;
    if (tm_named(head, "-")) return PPN_SUB;
    if (tm_named(head, "*")) return PPN_MUL;
    if (tm_named(head, "<")) return PPN_LT;
    if (tm_named(head, "<=")) return PPN_LE;
    if (tm_named(head, ">")) return PPN_GT;
    if (tm_named(head, ">=")) return PPN_GE;
    if (tm_named(head, "==")) return PPN_EQ;
    return -1;
}

/* TMeTTa declares its integer operations. The checked word lowering
 * supplies two numbers and returns a number or a truth value. An
 * overflow retries with the original operands in the source evaluator.
 * A different demand, overload or result type needs the full contract. */
static bool tm_word_contract(Atom *head, uint32_t arity, const TmDeclaration *d) {
    int op = relay_integer_op(head);
    if (op < 0 || arity != 2u || d->dependent || d->next != UINT32_MAX ||
        d->count != 2u || d->type->kind != ATOM_EXPR || d->type->expr.len != 4u)
        return false;
    Atom **t = d->type->expr.elems;
    if (!tm_named(t[0], "->")) return false;
    if (op == PPN_EQ)
        return t[1]->kind == ATOM_VAR && t[2]->kind == ATOM_VAR &&
               var_id_eq(t[1]->var_id, t[2]->var_id) && tm_named(t[3], "Bool");
    return tm_named(t[1], "Number") && tm_named(t[2], "Number") &&
           tm_named(t[3], op < PPN_EQ ? "Number" : "Bool");
}

static bool relay_read_head(RelayLower *l, Atom *head, uint32_t arity) {
    if (!tm_ordinary_demand(l->program, head) ||
        abt_signature_lookup(&l->program->binders, atom_symbol_current_id(head), arity))
        return false;
    const TmDeclaration *d = tm_declaration(l->program, head);
    if (d && (l->program->relay || !tm_word_contract(head, arity, d))) return false;
    for (size_t i = 0; i < l->read_len; ++i)
        if (atom_symbol_current_id(head) == l->reads[i]) return true;
    SymbolId *r = relay_reserve(l->reads, sizeof *r, &l->read_cap, l->read_len + 1);
    if (!r) return false;
    l->reads = r;
    r[l->read_len++] = atom_symbol_current_id(head);
    return true;
}

static bool relay_equation_head(Atom *head, uint32_t arity) {
    if (!head || head->kind != ATOM_SYMBOL || primitive(head) != SYMBOL_ID_NONE ||
        tm_named(head, "App") || tm_named(head, "Lam") || tm_named(head, "Closure") ||
        relay_eliminator(head, arity) || relay_judgment_head(head, arity) ||
        tm_named(head, "Fst") || tm_named(head, "Snd") || tm_named(head, "idx") ||
        tm_named(head, "search") || tm_named(head, "take") || tm_named(head, "preview") ||
        tm_named(head, "commit") || tm_named(head, "propose")) return false;
    /* Namespaced service calls are interpreted at the live boundary.  A
     * module's name, memory::keep, is a program's as any other. */
    const char *name = atom_name_cstr(head), *colon = name ? strchr(name, ':') : NULL;
    return name && name[0] != '&' && name[0] != '?' && (!colon || colon[1] == ':');
}

static const TmEquation *relay_unique_rule(const TmProgram *program, Atom *head,
                                          uint32_t arity) {
    if (!arity || arity > PPN_MAX_ARITY || !relay_equation_head(head, arity)) return NULL;
    size_t i, end;
    tm_equation_range(program, atom_symbol_current_id(head), &i, &end);
    if (end - i != 1) return NULL;
    const TmEquation *eq = program->equations[program->by_head[i].ordinal];
    if (!eq->projection || eq->left->expr.len != arity + 1u) return NULL;
    return eq;
}

static bool relay_callee(RelayLower *l, Atom *head, uint32_t arity,
                         const PpnSymbols *symbols, uint32_t *index) {
    const TmEquation *eq = relay_unique_rule(l->program, head, arity);
    if (!eq) return false;
    for (size_t j = 0; j < l->view.head_len; ++j) {
        if (l->rules[j].equation == eq) {
            *index = (uint32_t)j;
            return ppn_symbols_agree(&l->rules[j].symbols, symbols);
        }
    }
    RelayRule *rules = relay_reserve(l->rules, sizeof *rules, &l->head_cap,
                                     l->view.head_len + 1);
    if (!rules) return false;
    l->rules = rules;
    *index = (uint32_t)l->view.head_len;
    rules[l->view.head_len++] = (RelayRule){eq, *symbols};
    return true;
}

static PpnOperand relay_literal(Atom *x) {
    return (PpnOperand){.literal = true, .literal_type = PPN_TYPE_INT, .value = x->ground.ival};
}

static bool relay_formal(const RelayLower *l, const Atom *x, uint32_t *position) {
    uint32_t slot;
    if (!l->active || x->kind != ATOM_VAR ||
        !bindings_frame_schema_find_slot(l->active->schema, x->var_id, &slot))
        return false;
    *position = l->active->projection[slot] - 1u;
    return *position < PPN_MAX_ARITY;
}

static Atom *relay_call_head(const RelayLower *l, TmCode *code) {
    Atom *head = code->head->source;
    uint32_t position;
    return relay_formal(l, head, &position) && l->symbols.id[position]
        ? atom_symbol_canonical(l->symbols.id[position]) : head;
}

/* The de Bruijn indices of the outer lambda refer to actual captured
 * values. The named equation formals are separate lexical slots. */
static bool relay_slot(RelayLower *l, TmCode *code, PpnOperand *operand) {
    Atom *x = code->source;
    if (relay_word(x)) { *operand = relay_literal(x); return true; }
    if (l->active) {
        uint32_t position;
        if (!relay_formal(l, x, &position) || l->symbols.id[position]) return false;
        *operand = (PpnOperand){.reg = position};
        return true;
    }
    if (!relay_tagged(x, "idx") || x->expr.len != 2 || !relay_word(x->expr.elems[1])) return false;
    int64_t k = x->expr.elems[1]->ground.ival;
    if (k == 0) { *operand = (PpnOperand){.reg = 0}; return true; }
    Atom *env = l->env;
    if (!env || k < 0 || (uint64_t)k >= env->expr.len) return false;
    Atom *v = env->expr.elems[env->expr.len - (uint64_t)k];
    if (!relay_word(v)) return false;
    *operand = relay_literal(v);
    return true;
}

/* This is an optional traversal of potentially deep source syntax.
 * Decline before reaching the guard, leaving ordinary execution intact. */
static bool relay_lower_room(const RelayLower *l) {
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    uintptr_t base = l->stack.anchor;
    return (here > base ? here - base : base - here) < l->stack.budget_bytes;
}

static bool relay_lower_int(RelayLower *, TmCode *, PpnOperand *);

static bool relay_put_call(RelayLower *l, TmCode *code, bool tail, PpnOperand *operand) {
    uint32_t index;
    if (code->arity > PPN_MAX_ARITY || code->shared) return false;
    PpnSymbols symbols = {.arity = code->arity};
    PpnOperand args[PPN_MAX_ARITY];
    for (uint32_t i = 0; i < code->arity; ++i) {
        uint32_t position;
        if (relay_formal(l, code->children[i]->source, &position) && l->symbols.id[position]) {
            symbols.id[i] = l->symbols.id[position];
            args[i] = (PpnOperand){.reg = position};
        } else if (!relay_lower_int(l, code->children[i], &args[i])) return false;
    }
    if (!relay_callee(l, relay_call_head(l, code), code->arity, &symbols, &index)) return false;
    PpnView *v = &l->view;
    PpnOperand *all = relay_reserve(v->args, sizeof *all, &l->arg_cap, v->arg_len + code->arity);
    if (!all) return false;
    v->args = all;
    memcpy(all + v->arg_len, args, code->arity * sizeof *args);
    PpnCode ins = {.kind = tail ? PPN_TAIL_CALL : PPN_CALL, .callee = index,
                   .first_arg = (uint32_t)v->arg_len, .argc = code->arity};
    v->arg_len += code->arity;
    if (!tail) {
        if (l->registers == UINT32_MAX) return false;
        ins.dst = l->registers++;
        *operand = (PpnOperand){.reg = ins.dst};
    }
    return relay_emit(l, ins);
}

static bool relay_lower_int(RelayLower *l, TmCode *code, PpnOperand *operand) {
    if (!relay_lower_room(l)) return false;
    if (relay_slot(l, code, operand)) return true;
    if (code->op != TM_CALL || !code->head) return false;
    Atom *head = relay_call_head(l, code);
    if (!relay_read_head(l, head, code->arity)) return false;
    int op = relay_integer_op(head);
    if (op < 0) return relay_put_call(l, code, false, operand);
    PpnCode ins = {.kind = PPN_BINARY, .op = (uint8_t)op};
    if (op >= PPN_EQ || code->arity != 2 ||
        !relay_lower_int(l, code->children[0], &ins.a) ||
        !relay_lower_int(l, code->children[1], &ins.b) || l->registers == UINT32_MAX) return false;
    ins.dst = l->registers++;
    *operand = (PpnOperand){.reg = ins.dst};
    return relay_emit(l, ins);
}

static bool relay_lower_tail(RelayLower *l, TmCode *code) {
    if (!relay_lower_room(l)) return false;
    if (code->op == TM_IF) {
        TmCode *test = code->children[0];
        if ((test->op != TM_EQUAL && test->op != TM_CALL) || !test->head ||
            test->arity != 2 || !relay_read_head(l, test->head->source, 2)) return false;
        int op = relay_integer_op(test->head->source);
        if (op < PPN_EQ) return false;
        PpnCode ins = {.kind = PPN_BRANCH_BINARY, .op = (uint8_t)op};
        if (!relay_lower_int(l, test->children[0], &ins.a) ||
            !relay_lower_int(l, test->children[1], &ins.b)) return false;
        size_t branch = l->view.code_len;
        if (!relay_emit(l, ins) || !relay_lower_tail(l, code->children[1])) return false;
        l->view.code[branch].target = (uint32_t)l->view.code_len;
        return relay_lower_tail(l, code->children[2]);
    }
    if (code->op == TM_CALL && code->head && !relay_tagged(code->source, "idx") &&
        relay_integer_op(relay_call_head(l, code)) < 0) {
        if (!relay_read_head(l, relay_call_head(l, code), code->arity)) return false;
        return relay_put_call(l, code, true, NULL);
    }
    PpnCode ret = {.kind = PPN_RETURN};
    return relay_lower_int(l, code, &ret.a) && relay_emit(l, ret);
}

static bool relay_lower_heads(RelayLower *l);

static bool relay_plain_theory(const TmProgram *program) {
    size_t i, end;
    tm_equation_range(program, SYMBOL_ID_NONE, &i, &end);
    return i == end && !program->mixed.in_term_binders;
}

/* Return the body in its original lexical scope. */
static Atom *relay_integer_body(Atom *fn, Atom **env) {
    *env = NULL;
    if (relay_closure(fn)) {
        if (fn->expr.len == 4) return NULL;  /* calls more than operations */
        *env = fn->expr.elems[1];
        if (!relay_tagged(*env, "Env")) return NULL;
        fn = fn->expr.elems[2];
        for (size_t j = 1; j < (*env)->expr.len; ++j) {
            if (!relay_lambda(fn) || fn->expr.len != 2) return NULL;
            fn = fn->expr.elems[1];
        }
    }
    if (!relay_lambda(fn) || (fn->expr.len == 3 && !tm_named(fn->expr.elems[1], "Number")))
        return NULL;
    return fn->expr.elems[fn->expr.len-1];
}

static bool relay_lower(RelayLower *l, TmText *scratch, Atom *fn) {
    if (!relay_plain_theory(l->program)) return false;
    Atom *body = relay_integer_body(fn, &l->env);
    if (!body) return false;
    TmCode *root = tm_compile(scratch, body);
    PpnView *v = &l->view;
    l->registers = 1;
    if (!root || !relay_lower_tail(l, root)) return false;
    v->root_arguments = 1;
    v->root_argument_types[0] = PPN_TYPE_INT;
    v->root_registers = l->registers;
    return relay_lower_heads(l);
}

/* Common to an explicit closure and an ordinary equation entry. */
static bool relay_lower_heads(RelayLower *l) {
    PpnView *v = &l->view;
    v->root_end = (uint32_t)v->code_len;
    /* l->rules can grow as new heads are discovered. */
    for (size_t j = 0; j < v->head_len; ++j) {
        const TmEquation *eq = l->rules[j].equation;
        l->symbols = l->rules[j].symbols;
        uint32_t arity = (uint32_t)eq->left->expr.len - 1;
        PpnMatchOp *ops = relay_reserve(v->match_ops, sizeof *ops, &l->match_cap,
                                        v->match_op_len + arity);
        if (!ops) return false;
        v->match_ops = ops;
        PpnEquation e = {.arity = arity, .first_op = (uint32_t)v->match_op_len,
                         .op_count = arity, .first_code = (uint32_t)v->code_len};
        for (uint32_t k = 0; k < arity; ++k)
            ops[v->match_op_len++] = (PpnMatchOp){.kind = PPN_MATCH_BIND, .source = k, .operand = k};
        l->registers = arity;
        l->active = eq;
        if (!relay_lower_tail(l, eq->body)) return false;
        e.registers = l->registers;
        e.end_code = (uint32_t)v->code_len;
        PpnEquation *eqs = relay_reserve(v->equations, sizeof *eqs, &l->eq_cap, j + 1);
        if (!eqs) return false;
        v->equations = eqs;
        eqs[j] = e;
        PpnHead *heads = relay_reserve(v->heads, sizeof *heads, &l->decl_cap, j + 1);
        if (!heads) return false;
        v->heads = heads;
        heads[j] = (PpnHead){.arity = arity, .first_equation = (uint32_t)j, .equation_count = 1};
    }
    v->equation_len = v->head_len;
    return v->code_len <= UINT32_MAX - v->head_len && !tm_capacity_failed();
}

/* This is the complete admitted register language, not an arbitrary
 * PpnView reader. No submitted register code is executable. */
static Atom *relay_op_name(Arena *a, uint8_t op) {
    switch (op) {
    case PPN_ADD: return atom_symbol(a, "+");
    case PPN_SUB: return atom_symbol(a, "-");
    case PPN_MUL: return atom_symbol(a, "*");
    case PPN_EQ: return atom_symbol(a, "==");
    case PPN_LT: return atom_symbol(a, "<");
    case PPN_LE: return atom_symbol(a, "<=");
    case PPN_GT: return atom_symbol(a, ">");
    case PPN_GE: return atom_symbol(a, ">=");
    default: return NULL;
    }
}

static Atom *relay_operand(Arena *a, PpnOperand x) {
    if (x.literal) return atom_int(a, x.value);
    Atom *tag = atom_symbol(a, "Slot"), *r = atom_int(a, x.reg);
    return tag && r ? atom_expr2(a, tag, r) : NULL;
}

static Atom *relay_instruction(Arena *a, RelayLower *l, const PpnCode *c) {
    Atom *fields[5];
    size_t n;
    switch (c->kind) {
    case PPN_RETURN:
        fields[0] = atom_symbol(a, "Return");
        fields[1] = relay_operand(a, c->a);
        n = 2;
        break;
    case PPN_BRANCH_BINARY:
    case PPN_BINARY:
        fields[0] = atom_symbol(a, c->kind == PPN_BINARY ? "Set" : "Unless");
        fields[1] = atom_int(a, c->kind == PPN_BINARY ? c->dst : c->target);
        fields[2] = relay_op_name(a, c->op);
        fields[3] = relay_operand(a, c->a);
        fields[4] = relay_operand(a, c->b);
        n = 5;
        break;

case PPN_CALL:
    case PPN_TAIL_CALL: {
        Atom *args[PPN_MAX_ARITY];
        for (size_t j = 0; j < c->argc; ++j) {
            args[j] = relay_operand(a, l->view.args[c->first_arg + j]);
            if (!args[j]) return NULL;
        }
        n = 0;
        fields[n++] = atom_symbol(a, c->kind == PPN_CALL ? "Call" : "Tail");
        if (c->kind == PPN_CALL) fields[n++] = atom_int(a, c->dst);
        fields[n++] = atom_symbol_id(a, tm_equation_head(l->rules[c->callee].equation->left));
        fields[n++] = atom_expr(a, args, c->argc);
        break;
    }
    default: return NULL;
    }
    for (size_t i = 0; i < n; ++i) if (!fields[i]) return NULL;
    return atom_expr(a, fields, n);
}

static Atom *relay_block(Arena *a, RelayLower *l, Atom *name, uint32_t arity,
                         uint32_t begin, uint32_t end) {
    size_t count = (size_t)(end - begin) + 3;
    if (!name || count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = arena_alloc(a, count * sizeof *xs);
    if (!xs) return NULL;
    xs[0] = name;
    xs[1] = atom_int(a, arity);
    xs[2] = atom_int(a, begin);
    if (!xs[1] || !xs[2]) return NULL;
    for (size_t j = begin; j < end; ++j) {
        xs[j - begin + 3] = relay_instruction(a, l, &l->view.code[j]);
        if (!xs[j - begin + 3]) return NULL;
    }
    return atom_expr(a, xs, count);
}

static Atom *relay_plan(Arena *a, RelayLower *l, Atom **reads) {
    PpnView *v = &l->view;
    Atom **names = l->read_len ? arena_alloc(a, l->read_len * sizeof *names) : NULL;
    if (l->read_len && !names) return NULL;
    for (size_t j = 0; j < l->read_len; ++j)
        if (!(names[j] = atom_symbol_id(a, l->reads[j]))) return NULL;
    Atom **blocks = arena_alloc(a, (v->head_len + 3) * sizeof *blocks);
    if (!blocks) return NULL;
    blocks[0] = atom_symbol(a, "IntegerMethod");
    blocks[1] = atom_expr(a, names, l->read_len);
    blocks[2] = relay_block(a, l, atom_symbol(a, "Entry"), 1, 0, v->root_end);
    if (!blocks[0] || !blocks[1] || !blocks[2]) return NULL;
    *reads = blocks[1];
    for (size_t i = 0; i < v->head_len; ++i) {
        PpnEquation e = v->equations[i];
        Atom *name = atom_symbol_id(a, tm_equation_head(l->rules[i].equation->left));
        blocks[i+3] = relay_block(a, l, name, e.arity, e.first_code, e.end_code);
        if (!blocks[i+3]) return NULL;
    }
    return atom_expr(a, blocks, v->head_len + 3);
}

/* The route is observable in qualification builds without inspecting code
 * generation, instruction counts or a compiler's diagnostic wording. */
static void relay_plan_event(const char *event) {
    if (!ppn_debug_enabled()) return;
    const char *mode = getenv("CETTA_PREPARED_PURE_DEBUG");
    if (mode && !strcmp(mode, "events")) fprintf(stderr, "relay.plan.v1\t%s\n", event);
}

#include "relay_method_review.inc"

/* Preparation is the only author of a method. In particular checking a
 * method never provisions a scratch text, lowers code or runs a JIT. */
static void relay_prepare_image(const TmProgram *program, RelayMethod *f) {
    relay_plan_event("lower");
    TmText scratch = {.relay = true};
    if (!arena_try_init_detached(&scratch.arena)) return;
    RelayLower l = {.program = program};
    eval_c_stack_boundary_capture(&l.stack);
    if (relay_lower(&l, &scratch, f->source)) {
        f->plan = relay_plan(&f->arena, &l, &f->reads);
        if (f->plan) {
            for (size_t j = 0; j < l.read_len; ++j)
                space_theory_reads_note(&f->footprint, l.reads[j]);
            char why[256];
            f->native = ppn_compile(&l.view, why, sizeof why);
        }
    }
    relay_lower_drop(&l);
    tm_text_dispose(&scratch);
}

static void relay_capture_footprint(TmMachine *m, RelayMethod *f) {
    CETTA_SCOPED_SPACE_OBSERVE(observe, m->space);
    SpaceView view = space_view(m->space);
    if (space_theory_token_eq(view.token, f->tested))
        space_theory_reads_capture(&f->footprint, view);
    else
        f->footprint.source = (SpaceView){0};
}

static Atom *relay_method_prepare(TmMachine *m, Atom *fn) {
    if ((!relay_closure(fn) && !relay_lambda(fn)) || !relay_data(fn) || atom_has_vars(fn))
        return atom_symbol(&m->arena, "expected-closed-function");
    RelayMethod *f = calloc(1, sizeof *f);
    if (!f || !arena_try_init_detached(&f->arena)) { free(f); return NULL; }
    f->source = atom_deep_copy_single(&f->arena, fn);
    if (!f->source) { relay_free_method(f); return NULL; }
    relay_prepare_image(m->program, f);
    f->tested = m->program->token;
    f->valid = f->plan != NULL;
    if (f->valid) relay_capture_footprint(m, f);
    f->reason = f->native ? "prepared" : f->plan ? "not-emitted" : "general";
    return relay_publish(m, relay_method_kind, f, relay_free_method);
}

static bool relay_heads_current(TmMachine *m, const RelayMethod *f) {
    /* A binder or a strategy can be declared under a different name.
     * Only narrow equation edits. The dynamic registry is checked below. */
    CETTA_SCOPED_SPACE_OBSERVE(observe, m->space);
    return space_theory_token_matches_live_space(m->program->token, m->space) &&
        space_theory_token_declarations_current(f->footprint.source.token, m->space) &&
        relay_plain_theory(m->program) &&
        space_theory_reads_current(&f->footprint, m->space);
}

static bool relay_registry_clear(TmMachine *m, Atom *reads) {
    for (size_t j = 0; j < reads->expr.len; ++j)
        if (registry_lookup_id(m->registry, atom_symbol_current_id(reads->expr.elems[j]))) return false;
    return true;
}

static bool relay_method_current(TmMachine *m, RelayMethod *f, bool save) {
    if (!f->plan) return false;
    bool valid = f->valid;
    if (!space_theory_token_cacheable(f->tested) ||
        !space_theory_token_eq(m->program->token, f->tested)) {
        bool unchanged = valid && relay_heads_current(m, f);
        relay_plan_event(unchanged ? "retained" : "replay");
        if (!unchanged) {
            RelayPlanResult result = relay_review_plan(m->program, f->source, f->plan);
            if (result == RELAY_PLAN_INCOMPLETE) return false;
            valid = result == RELAY_PLAN_MATCH;
        }
        if (save && !tm_capacity_failed()) {
            f->valid = valid;
            f->tested = m->program->token;
            if (valid && !unchanged) relay_capture_footprint(m, f);
            if (f->checked < INT64_MAX) ++f->checked;
        }
    }
    return valid && relay_registry_clear(m, f->reads);
}

static bool relay_method_poll(void *unused) {
    (void)unused;
    return eval_native_interrupted();
}

struct RelayImage {
    const TmEquation *entry;
    PpnImage *image;
    SymbolId *reads;
    size_t read_len;
    PpnSymbols symbols;
};

void tm_relay_image_drop(struct RelayImage *entry) {
    if (!entry) return;
    ppn_free(entry->image);
    free(entry->reads);
    free(entry);
}

/* Enter the already selected head with the supplied values. A single
 * tail instruction supplies the argument permutation; body discovery
 * and admission are the same as for an explicit method. */
static bool relay_lower_entry(RelayLower *l, Atom *head, uint32_t arity, const PpnSymbols *symbols) {
    uint32_t index;
    if (l->program->mixed.in_term_binders ||
        !relay_read_head(l, head, arity) || !relay_callee(l, head, arity, symbols, &index))
        return false;
    PpnView *v = &l->view;
    v->args = relay_reserve(NULL, sizeof *v->args, &l->arg_cap, arity);
    if (!v->args) return false;
    v->root_arguments = v->root_registers = arity;
    v->arg_len = arity;
    for (uint32_t i = 0; i < arity; ++i) {
        v->root_argument_types[i] = symbols->id[i] ? PPN_TYPE_TERM : PPN_TYPE_INT;
        v->args[i] = (PpnOperand){.reg = i};
    }
    return relay_emit(l, (PpnCode){.kind = PPN_TAIL_CALL, .callee = index, .argc = arity}) &&
           relay_lower_heads(l);
}

/* No plan atoms or live values need to be retained. Symbols refer to
 * the same namespace as the immutable program owning this entry. */
static struct RelayImage *relay_promote(TmProgram *p, size_t ordinal, Atom *head,
                                        uint32_t arity, const PpnSymbols *symbols) {
    RelayLower l = {.program = p};
    eval_c_stack_boundary_capture(&l.stack);
    struct RelayImage *entry = NULL;
    if (relay_lower_entry(&l, head, arity, symbols)) {
        char why[256];
        PpnImage *image = ppn_compile(&l.view, why, sizeof why);
        if (image) {
            entry = malloc(sizeof *entry);
            if (entry) {
                *entry = (struct RelayImage){p->equations[ordinal], image, l.reads, l.read_len, *symbols};
                l.reads = NULL;
                tm_relay_image_drop(p->auto_method);
                p->auto_method = entry;
            } else ppn_free(image);
        }
    }
    /* Failure to specialize is not failure of the equation. Even an
     * allocation or platform refusal must not restart compilation at
     * every recursive call. A new theory starts with fresh counters. */
    if (!entry) {
        /* A declined symbol binding says nothing about the next one. */
        for (uint32_t i = 0; i < arity; ++i)
            if (symbols->id[i]) {
                relay_lower_drop(&l);
                return NULL;
            }
        p->visits[ordinal] = UINT32_MAX;
    }
    relay_lower_drop(&l);
    return entry;
}

/* A pure region may decline even after making progress. No caller
 * state changes until the native answer fits the promised type. */
static bool relay_native_run(TmMachine *m, TmBranch *b, PpnImage *image,
                             const uint64_t *args, uint32_t count, bool *handled) {
    uint64_t result = 0;
    PpnType ty = PPN_TYPE_UNKNOWN;
    ppn_begin(image);
    PpnRunResult status = ppn_run(image, args, count, relay_method_poll, NULL, &result, &ty);
    if (status == PPN_RUN_INTERRUPTED) {
        m->episode.completion = tm_capacity_failed() ?
            CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
        *handled = true;
    } else if (status == PPN_RUN_ANSWER && ty == PPN_TYPE_INT) {
        b->value = atom_int(&m->arena, (int64_t)result);
        if (!b->value) return false;
        b->code = NULL;
        *handled = true;
    } else {
        /* Do not attempt the same suffix at every recursive descent. */
        m->native_declined = m->program;
        *handled = false;
    }
    return true;
}

/* The event interface is independent of diagnostic prose. Encode the
 * symbol bytes so even quoted names cannot change record boundaries. */
static void tm_equation_route_event(const TmProgram *program, const char *event,
                                    Atom *head, uint32_t arity) {
    if (!ppn_debug_enabled()) return;
    const char *language = program->relay ? "relay" : "tmetta";
    const char *name = atom_name_cstr(head);
    const char *mode = getenv("CETTA_PREPARED_PURE_DEBUG");
    if (!mode || strcmp(mode, "events")) {
        fprintf(stderr, "%s equation: %s %s/%u\n", language, event, name, arity);
        return;
    }
    flockfile(stderr);
    fprintf(stderr, "%s.route.v1\t%s\t%u\t", language, event, arity);
    for (const unsigned char *p = (const unsigned char *)name; *p; ++p)
        fprintf(stderr, "%02x", (unsigned)*p);
    fputc('\n', stderr);
    funlockfile(stderr);
}

/* This only licenses replacing an already certified, deterministic,
 * effect-free call by its value. In a full depth-first traversal the
 * selected branch keeps the front of the queue until it yields. Neither
 * a waiting case nor a collector sees the private steps of that call.
 * The ordinary continuation still publishes each answer, selects the
 * arm, commits a first answer or discards the branch. A fair turn, a
 * bounded prefix or a live dependency trace can observe those steps.
 * TOLD: whoever runs the call counts its steps, and tells live work which
 * equations it has read. Then only a visit with a limit on its steps sees them
 * still, and live work that waits for types, which asks more than names. */
static bool tm_can_run_closed_value(const TmMachine *m, const TmBranch *b, bool told) {
    return m->answer_use == TM_VALUES_ONLY && !m->read_only && !m->transaction &&
           (told ? !(m->live && m->program && m->program->checks_values) &&
                   (m->live || !m->checkpoint.instance_id) &&
                   !m->rationed && !m->episode.budget_limited
                 : !m->live && !m->checkpoint.instance_id && !m->partial_demand &&
                   !cetta_eval_episode_counts(&m->episode)) &&
           !m->retain_reads && !m->committed_choice &&
           (!m->fifo || (!m->pending && !m->suspended)) &&
           !b->provider && !b->pull && !b->census && !b->delay &&
           !b->residual && !b->retry_constraints && !b->world &&
           m->episode.completion == CETTA_EVAL_COMPLETE && !m->error;
}

/* Count actual selected calls, not results and not elapsed time.
 * A hot region gets one cache entry on its immutable program. Replacing
 * that entry starts a new warm-up for the former owner. */
enum { TM_WARM_ENTRIES = 32 };

static bool tm_auto_apply(TmMachine *m, TmBranch *b, size_t ordinal, Atom *call,
                          bool *handled, bool *warming) {
    TmProgram *p = m->program;
    const TmEquation *eq = p->equations[ordinal];
    uint32_t *visits = &p->visits[ordinal];
    *handled = false;
    *warming = false;
    if (!eq->projection || *visits == UINT32_MAX || m->native_declined == p ||
        !tm_can_run_closed_value(m, b, false) ||
        b->code->op != TM_CALL || call->kind != ATOM_EXPR ||
        call->expr.len != eq->left->expr.len || call->expr.len < 2 ||
        call->expr.len > PPN_MAX_ARITY + 1u) return true;
    PpnAutoMode mode = ppn_auto_mode();
    if (mode == PPN_AUTO_OFF) return true;
    uint32_t arity = (uint32_t)call->expr.len - 1;
    uint64_t args[PPN_MAX_ARITY];
    PpnSymbols symbols = {.arity = arity};
    for (uint32_t i = 0; i < arity; ++i) {
        Atom *a = call->expr.elems[i+1];
        if (a->kind == ATOM_SYMBOL) {
            symbols.id[i] = atom_symbol_current_id(a);
            if (symbols.id[i] == SYMBOL_ID_NONE) return true;
            args[i] = ppn_word_from_symbol(symbols.id[i]);
        } else if (relay_word(a)) {
            args[i] = (uint64_t)a->ground.ival;
        } else return true;
    }
    struct RelayImage *entry = p->auto_method;
    Atom *head = call->expr.elems[0];
    if (!entry || entry->entry != eq || !ppn_symbols_agree(&entry->symbols, &symbols)) {
        if (mode != PPN_AUTO_EAGER && ++*visits < TM_WARM_ENTRIES) {
            /* The source evaluator observes each recursive entry. A
             * whole-call shortcut here would hide the remaining visits. */
            *warming = true;
            return true;
        }
        *visits = 0;
        entry = relay_promote(p, ordinal, head, arity, &symbols);
        if (!entry) {
            m->native_declined = p;
            return !tm_capacity_failed();
        }
        tm_equation_route_event(p, "compiled", head, arity);
    }
    for (size_t j = 0; j < entry->read_len; ++j)
        if (registry_lookup_id(m->registry, entry->reads[j])) {
            /* The registry is independent of the program's lifetime.
             * Leave the image alone, but skip this invocation's suffix. */
            m->native_declined = p;
            return true;
        }
    if (!space_theory_token_matches_live_space(p->token, m->space)) return true;
    bool ok = relay_native_run(m, b, entry->image, args, arity, handled);
    if (ok)
        tm_equation_route_event(p, !*handled ? "declined" :
            m->episode.completion == CETTA_EVAL_COMPLETE ? "native" : "interrupted", head, arity);
    return ok;
}

static bool relay_method_apply(TmMachine *m, TmBranch *b, RelayMethod *f, Atom *arg) {
    /* A speculative observation must not update even the diagnostics
     * of an object belonging to the caller. */
    if (m->read_only || m->transaction || b->collector->caller)
        return apply_lambda(m, b, f->source, arg);
    /* Running a region in one turn is not a valid refinement of a
     * scheduling race or a fuel-limited prefix. */
    if (!f->native) f->reason = f->plan ? "not-emitted" : "general";
    else if (!relay_word(arg)) f->reason = "outside-word";
    else if (m->pending || m->suspended || m->episode.budget_limited)
        f->reason = "observable-steps";
    else if (!relay_method_current(m, f, true)) f->reason = "changed";
    else {
        uint64_t input = (uint64_t)arg->ground.ival;
        bool handled;
        if (!relay_native_run(m, b, f->native, &input, 1, &handled)) return false;
        if (handled) {
            if (m->episode.completion == CETTA_EVAL_COMPLETE) {
                f->reason = "native";
                if (f->entries < INT64_MAX) ++f->entries;
            }
            return true;
        }
        f->reason = "declined";
    }
    if (f->general < INT64_MAX) ++f->general;
    return apply_lambda(m, b, f->source, arg);
}

static Atom *relay_method_stats(TmMachine *m, RelayMethod *f) {
    Arena *a = &m->arena;
    Atom *fields[] = {atom_symbol(a, "Executions"), atom_int(a, f->entries),
        atom_int(a, f->general), atom_int(a, f->checked), atom_symbol(a, f->reason)};
    for (size_t j = 0; j < 5; ++j) if (!fields[j]) return NULL;
    return atom_expr(a, fields, 5);
}

static bool relay_method_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    CettaExprLen n = call->expr.len;
    if (n < 2 || n > 3) return true;
    bool prepare = n == 2 && tm_named(xs[0], "method:prepare");
    bool plan = n == 2 && tm_named(xs[0], "method:plan");
    bool source = n == 2 && tm_named(xs[0], "method:source");
    bool valid = n == 2 && tm_named(xs[0], "method:valid");
    bool stats = n == 2 && tm_named(xs[0], "method:stats");
    bool check = n == 3 && tm_named(xs[0], "method:check");
    if (!prepare && !plan && !source && !valid && !stats && !check) return true;
    *handled = true;
    if ((stats || prepare) && (m->read_only || m->transaction || b->collector->caller)) {
        raise_error(m, call, "ReadOnlyEffect");
        return true;
    }
    Arena *a = &m->arena;
    Atom *answer;

    if (prepare) answer = relay_method_prepare(m, xs[1]);
    else if (check) {
        relay_plan_event("review");
        RelayPlanResult result = (relay_closure(xs[1]) || relay_lambda(xs[1])) &&
            relay_data(call) && !atom_has_vars(call) ?
            relay_review_plan(m->program, xs[1], xs[2]) : RELAY_PLAN_OUTSIDE;
        if (result == RELAY_PLAN_MATCH && !relay_registry_clear(m, xs[2]->expr.elems[1]))
            result = RELAY_PLAN_OUTSIDE;
        answer = atom_symbol(a, result == RELAY_PLAN_MATCH ? "matches" :
            result == RELAY_PLAN_OUTSIDE ? "outside-fragment" :
            result == RELAY_PLAN_INCOMPLETE ? "incomplete" : "different");
    } else {
        RelayMethod *f = cetta_native_handle_get_owned(m->context, relay_method_kind, xs[1]);
        if (!f) answer = atom_symbol(a, "not-method");
        else if (stats) answer = relay_method_stats(m, f);
        else if (valid) answer = atom_bool(a, relay_method_current(m, f,
            !m->read_only && !m->transaction && !b->collector->caller));
        else if (source) answer = atom_deep_copy_single(a, f->source);
        else answer = f->plan ? atom_deep_copy_single(a, f->plan) : atom_symbol(a, "outside-fragment");
    }
    if (!answer) return false;
    b->value = answer;
    b->code = NULL;
    return true;
}
