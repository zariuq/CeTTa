#include "activation.h"
#include "term_canon.h"
#include "string_ops.h"
#include "utf8.h"

bool pl_term_operation(Name name, unsigned arity, Op op) {
    switch (arity) {
    case 1:
        return !strcmp(name, "ground") || !strcmp(name, "acyclic_term") ||
               pl_type_test(name, VARIABLE, false) >= 0;
    case 2:
        return op == ARITHMETIC || pl_binary_term_op(op) || !strcmp(name, "subsumes_term") ||
               !strcmp(name, "term_variables") || !strcmp(name, "atom_length") ||
               !strcmp(name, "atom_chars") || !strcmp(name, "atom_codes") ||
               !strcmp(name, "char_code") || !strcmp(name, "=..");
    case 3: return !strcmp(name, "arg") || !strcmp(name, "functor");
    default: return false;
    }
}

static Atom *resolved(Pl *p, Atom *term) {
    while (term->kind == ATOM_VAR) {
        Atom *next = pl_scan_image(p, term->var_id);
        if (!next)
            break;
        term = next;
    }
    return term;
}
static Atom *image(Pl *p, Atom *term) {
    Scan *s = p->run.scan;
    if (term->kind == ATOM_VAR)
        term = (Atom *)pl_scan_resolve(p, term);
    if (term->kind == ATOM_VAR || !atom_has_vars(term))
        return term;
    Atom *out = bindings_apply_graph(&s->search.bindings.current, &s->terms, term);
    if (!out)
        pl_exhausted();
    return out;
}
/* Inspect a single constructor. A recursive child remains a graph
 * reference, so arg/3 never unfolds a list spine. */
static Atom *open_term(Scan *s, Atom *value) {
    Atom *node = term_graph_open_compound(&s->terms, value, s->constructors);
    if (!node)
        pl_exhausted();
    return node;
}
static bool cycle(const Atom *a, void *unused) {
    (void)unused;
    const CettaTermGraphRef *ref = atom_term_graph_ref(a);
    return ref && term_graph_infinite(ref->graph, ref->node);
}
static bool unary_test(Pl *p, Name name, Atom *x) {
    if (!strcmp(name, "ground"))
        return !atom_has_vars(image(p, x));
    if (!strcmp(name, "acyclic_term") || !strcmp(name, "cyclic_term")) {
        bool positive = *name == 'c';
        Atom *term = image(p, x);
        if (!atom_structural_has_rational(term))
            return !positive;
        bool complete = false;
        bool found = atom_graph_any_checked(term, cycle, NULL, NULL, SIZE_MAX, &complete);
        if (!complete)
            pl_exhausted();
        return found == positive;
    }
    Atom *v = open_term(p->run.scan, resolved(p, x));
    Tag tag;
    if (v->kind == ATOM_EXPR && v->expr.len == 1)
        return pl_type_test(name, PL_NIL, false) > 0;
    switch (v->kind) {
    case ATOM_VAR: tag = VARIABLE; break;
    case ATOM_SYMBOL:
    case ATOM_EXPR: tag = FUNCTOR; break;
    case ATOM_GROUNDED:
        if (v->ground.gkind == GV_INT)
            tag = INTEGER;
        else if (v->ground.gkind == GV_FLOAT)
            tag = REAL;
        else if (v->ground.gkind == GV_BIGINT)
            tag = PL_BIGINT;
        else if (pl_is_reference(v) || v->ground.gkind == GV_FOREIGN)
            tag = PL_OPAQUE;
        else if (v->ground.gkind == GV_STRING)
            tag = PL_TEXT_STRING;
        else
            pl_exhausted();
        break;
    default: pl_exhausted();
    }
    if (!strcmp(name, "string"))
        return tag == PL_TEXT_STRING;
    return pl_type_test(name, tag, v->kind == ATOM_EXPR) > 0;
}
static bool comparison(Scan *s, Atom *a, Atom *b, bool subsumes) {
    CettaTermMatchStatus status;
    if (subsumes) {
        CettaTermMatchPair pair = {a, b};
        CettaTermMatch images;
        status = term_graph_match_compounds(&s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD,
                                            s->constructors, s->equal, &images);
    } else
        status = term_graph_equal_compounds(a, b, s->constructors, s->equal);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    pl_exhausted();
}

/* Record age in logical first-occurrence order. A copy opens all
 * variables and its root in one frame, including graph parameters. */
PlFrame *pl_variable_frame(Scan *s, Atom *value) {
    /* An expression whose only variable is an immediate child
     * already carries that variable's identity. */
    Atom *only = value->kind == ATOM_VAR ? value : NULL;
    if (value->kind == ATOM_EXPR && !atom_structural_has_rational(value) &&
        !var_id_is_none(atom_single_variable_id(value))) {
        for (size_t i = 1; i < value->expr.len; ++i) {
            Atom *child = value->expr.elems[i];
            if (atom_has_vars(child)) {
                if (child->kind == ATOM_VAR)
                    only = child;
                break;
            }
        }
    }
    if (only) {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + 2 * sizeof(Atom *));
        *f = (PlFrame){.count = 1};
        f->slots[0] = only;
        return f;
    }
    CettaVarMap vars;
    if (term_graph_compound_variables(value, s->constructors, &vars) != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    size_t bytes = sizeof(PlFrame) + ((size_t)vars.len + 1) * sizeof(Atom *);
    if (!arena_try_reserve(&s->terms, bytes)) {
        cetta_var_map_free(&vars);
        pl_exhausted();
    }
    PlFrame *f = arena_alloc(&s->terms, bytes);
    *f = (PlFrame){.count = vars.len};
    for (uint32_t i = 0; i < vars.len; i++)
        f->slots[i] = vars.items[i].mapped_var;
    cetta_var_map_free(&vars);
    return f;
}
/* Copies and variable enumeration observe where a back edge first
 * closes. A finite prefix added to the same infinite unfolding can
 * change which free variable is encountered first. */
Atom *pl_ordered_image(Pl *p, Atom *input) {
    Scan *s = p->run.scan;
    Atom *value = image(p, input);
    if (s->equations && atom_structural_has_rational(value)) {
        value = cetta_unify_graph(&s->search, input, s->equations, s->constructors);
        if (!value)
            pl_exhausted();
    }
    return value;
}
Atom *pl_fresh_image(Scan *s, Atom *value) {
    if (!atom_has_vars(value))
        return value;
    PlFrame *f = pl_variable_frame(s, value);
    f->slots[f->count] = value;
    if (!cetta_instantiate_frame_terms(&s->terms, f->slots, (size_t)f->count + 1))
        pl_exhausted();
    f->parent = s->frames;
    s->frames = f;
    return f->slots[f->count];
}
static Atom *list(Scan *s, Atom *const *items, size_t count) {
    Atom *nil = cetta_term_nil(&s->terms, s->constructors);
    Atom *dot = atom_symbol_id(&s->terms, s->constructors.cell);
    while (count)
        nil = atom_expr3(&s->terms, dot, items[--count], nil);
    return nil;
}
static Term *pl_fault_culprit(Pl *p, Atom *term) {
    return pl_observe_term(p, p->run.scan->projection, term);
}
static bool type_error(Pl *p, Name type, Atom *value) {
    return pl_type(p, type, pl_fault_culprit(p, value));
}
/* The shared symbol already has its exact byte span. A zero byte is
 * an ordinary Unicode scalar here, even in the middle of an atom. */
static bool atom_length(Pl *p, Atom *x, Atom *y) {
    Atom *a = open_term(p->run.scan, resolved(p, x));
    if (a->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (a->kind != ATOM_SYMBOL)
        return type_error(p, "atom", x);
    Atom *length = resolved(p, y);
    if (length->kind != ATOM_VAR) {
        if (length->kind != ATOM_GROUNDED || length->ground.gkind != GV_INT)
            return type_error(p, "integer", y);
        if (length->ground.ival < 0)
            return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, y));
    }
    SymbolSpelling text = symbol_spelling(p->symbols, a->sym_id);
    size_t n;
    if (!cetta_utf8_count(text.bytes, text.len, &n, NULL))
        pl_exhausted();
    if (length->kind != ATOM_VAR)
        return (uint64_t)length->ground.ival == n;
    Scan *s = p->run.scan;
    Atom *value = atom_int(&s->terms, (int64_t)n);
    if (!value)
        pl_exhausted();
    return supply(p, y, value, CETTA_CYCLE_CLOSE);
}

static bool extent(Pl *p, Atom *orig, Atom *xs, size_t *n, bool *open) {
    CettaTermMatchStatus status = term_graph_compound_list(xs, p->run.scan->constructors, n, open);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return type_error(p, "list", orig);
    pl_exhausted();
}
bool pl_list_output(Pl *p, Atom *value) {
    size_t n;
    bool partial;
    return extent(p, value, image(p, value), &n, &partial);
}
/* The shared term domain stores ordinary UTF-8 byte spans, including
 * U+0000. Only the reader and cell interface need escaped spellings. */
static Atom *text_symbol(Pl *p, const uint8_t *bytes, size_t size) {
    SymbolId id = symbol_try_intern_bytes(p->symbols, bytes, size);
    Atom *a = id ? atom_symbol_id(&p->run.scan->terms, id) : NULL;
    if (!a)
        pl_exhausted();
    return a;
}
static bool character(Pl *p, Atom *raw, Atom *value, bool codes, uint32_t *scalar) {
    if (value->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (codes) {
        if (value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT)
            return type_error(p, "integer", raw);
        uint64_t n = value->ground.ival;
        if (n > 0x10ffff || !cetta_utf8_scalar_valid((uint32_t)n))
            return pl_error(p, "representation_error", "character_code", NULL);
        *scalar = n;
        return true;
    }
    if (value->kind == ATOM_SYMBOL) {
        SymbolSpelling t = symbol_spelling(p->symbols, value->sym_id);
        uint32_t width;
        if (cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, 0, scalar, &width) &&
            width == t.len)
            return true;
    }
    return type_error(p, "character", raw);
}
typedef struct {
    Atom *left, *right;
    SymbolSpelling text;
} Split;

/* Split points are byte offsets in the interned atom. Only complete
 * scalar boundaries produce choices, including the two empty ends. */
bool pl_next_split(Pl *p, Goal *g) {
    Split *s = g->retry.data;
    const uint8_t *bytes = (const uint8_t *)s->text.bytes;
    size_t i = g->retry.pos, n = s->text.len;
    if (i < n) {
        g->retry.pos = cetta_utf8_advance(s->text.bytes, n, i, 1);
        pl_choice(p, g);
    }
    return meet(p->run.scan, s->left, text_symbol(p, bytes, i), CETTA_CYCLE_CLOSE) &&
           meet(p->run.scan, s->right, text_symbol(p, bytes + i, n - i), CETTA_CYCLE_CLOSE);
}

Goal *pl_concat_goal(Pl *p, Goal *g, Atom *const *args) {
    p->context = "atom_concat";
    p->context_arity = 3;
    Scan *s = p->run.scan;
    Goal *ready = pl_goal(p, FAIL, NULL, g->next, g->handler, g->cut);
    SymbolSpelling spans[3] = {0};
    for (unsigned i = 0; i < 3; i++) {
        Atom *v = open_term(s, resolved(p, args[i]));
        if (v->kind == ATOM_VAR)
            continue;
        if (v->kind != ATOM_SYMBOL) {
            type_error(p, "atom", args[i]);
            return ready;
        }
        spans[i] = symbol_spelling(p->symbols, v->sym_id);
    }
    SymbolSpelling a = spans[0], b = spans[1], whole = spans[2];
    bool ok;
    if (a.bytes && b.bytes) {
        size_t len = (size_t)a.len + b.len;
        if (whole.bytes) {
            ok = len == whole.len && !memcmp(whole.bytes, a.bytes, a.len) &&
                 !memcmp(whole.bytes + a.len, b.bytes, b.len);
        } else {
            if (len < a.len)
                pl_exhausted();
            uint8_t *bytes = pl_raw(&s->terms, len ? len : 1);
            memcpy(bytes, a.bytes, a.len);
            memcpy(bytes + a.len, b.bytes, b.len);
            ok = meet(s, args[2], text_symbol(p, bytes, len), CETTA_CYCLE_CLOSE);
        }
    } else if (!whole.bytes) {
        pl_instantiation(p);
        return ready;
    } else if (!a.bytes && !b.bytes) {
        Split *split = pl_raw(&s->terms, sizeof(*split));
        *split = (Split){args[0], args[1], whole};
        ready->op = NEXT_SPLIT;
        ready->retry.data = split;
        ready->retry.pos = 0;
        return ready;
    } else {
        SymbolSpelling known = a.bytes ? a : b;
        if (known.len > whole.len)
            return ready;
        size_t remaining = whole.len - known.len;
        if (memcmp(known.bytes, whole.bytes + (a.bytes ? 0 : remaining), known.len))
            return ready;
        const uint8_t *start = (const uint8_t *)whole.bytes + (a.bytes ? a.len : 0);
        ok = meet(s, args[a.bytes ? 1 : 0], text_symbol(p, start, remaining), CETTA_CYCLE_CLOSE);
    }
    if (ok)
        ready->op = SUCCEED;
    return ready;
}

static bool char_code(Pl *p, Atom *x, Atom *a, Atom *y) {
    Scan *s = p->run.scan;
    Atom *b = open_term(s, resolved(p, y));
    uint32_t ch;
    if (a->kind == ATOM_VAR) {
        if (!character(p, y, b, true, &ch))
            return false;
        uint8_t bytes[4];
        size_t n = cetta_utf8_encode(ch, bytes);
        return meet(s, x, text_symbol(p, bytes, n), CETTA_CYCLE_CLOSE);
    }
    if (!character(p, x, a, false, &ch))
        return false;
    if (b->kind == ATOM_VAR)
        return meet(s, y, atom_int(&s->terms, ch), CETTA_CYCLE_CLOSE);
    uint32_t other;
    return character(p, y, b, true, &other) && other == ch;
}
static bool characters(Pl *p, Atom *x, Atom *a, Atom *y, bool codes) {
    Scan *s = p->run.scan;
    if (a->kind != ATOM_VAR && a->kind != ATOM_SYMBOL)
        return type_error(p, "atom", x);
    size_t n;
    bool partial;
    if (!extent(p, y, image(p, y), &n, &partial))
        return false;
    if (partial && a->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (n > (SIZE_MAX - 1) / 4)
        pl_exhausted();
    uint8_t *bytes = pl_raw(&s->terms, n * 4 + 1);
    size_t len = 0;
    Atom *cursor = y;
    for (size_t i = 0; i < n; ++i) {
        Atom *cell = open_term(s, resolved(p, cursor));
        Atom *raw = cell->expr.elems[1], *item = open_term(s, resolved(p, raw));
        cursor = cell->expr.elems[2];
        if (item->kind == ATOM_VAR) {
            partial = true;
            continue;
        }
        uint32_t ch;
        bool code = pl_swi(p) ? item->kind != ATOM_SYMBOL : codes;
        if (!character(p, raw, item, code, &ch))
            return false;
        len += cetta_utf8_encode(ch, bytes + len);
    }
    if (a->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        return meet(s, x, text_symbol(p, bytes, len), CETTA_CYCLE_CLOSE);
    }
    SymbolSpelling text = symbol_spelling(p->symbols, a->sym_id);
    if (!partial)
        return text.len == len && !memcmp(text.bytes, bytes, len);
    /* All supplied elements have passed validation, including those
     * after an unbound element. Unify the whole list in one trial. */
    const uint8_t *input = (const uint8_t *)text.bytes;
    Atom *nil = s->constructors.nil_is_term ? cetta_term_nil(&s->terms, s->constructors)
                                            : atom_symbol_canonical(s->constructors.nil);
    Atom *dot = atom_symbol_canonical(s->constructors.cell);
    if (!nil || !dot)
        pl_exhausted();
    AtomExprHead head;
    atom_expr_head_init(&head, dot);
    Atom *xs = nil;
    for (size_t end = text.len; end;) {
        size_t start = end - 1;
        while (start && (input[start] & 0xc0) == 0x80)
            --start;
        uint32_t ch, width;
        if (!cetta_utf8_decode_one(input, end, start, &ch, &width))
            pl_exhausted();
        Atom *item = codes ? atom_int(&s->terms, ch) : text_symbol(p, input + start, width);
        if (!item || !(xs = atom_expr_headed3(&s->terms, &head, dot, item, xs)))
            pl_exhausted();
        end = start;
    }
    return meet(s, y, xs, CETTA_CYCLE_CLOSE);
}

static bool construct(Pl *p, Atom *x, Atom *name, uint64_t n, Atom *items) {
    Scan *s = p->run.scan;
    if (name->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (name->kind == ATOM_EXPR && name->expr.len > 1)
        return type_error(p, n ? "atom" : "atomic", name);
    if (!n)
        return meet(s, x, name, CETTA_CYCLE_CLOSE);
    if (name->kind != ATOM_SYMBOL)
        return type_error(p, "atom", name);
    if (n > PL_MAX_ARITY)
        return pl_error(p, "representation_error", "max_arity", NULL);
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    if (items) {
        for (size_t i = 1; i <= n; i++) {
            Atom *cons = open_term(s, resolved(p, items));
            term->expr.elems[i] = cons->expr.elems[1];
            items = cons->expr.elems[2];
        }
    } else {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + n * sizeof(Atom *));
        *f = (PlFrame){.count = n, .parent = s->frames};
        pl_fresh_slots(s, f, 0);
        s->frames = f;
        memcpy(term->expr.elems + 1, f->slots, n * sizeof(Atom *));
    }
    return meet(s, x, atom_expr_builder_finish(&s->terms, term), CETTA_CYCLE_CLOSE);
}
static bool univ(Pl *p, Atom *x, Atom *y) {
    Scan *s = p->run.scan;
    size_t n;
    bool partial;
    Atom *xs = image(p, y);
    if (!extent(p, y, xs, &n, &partial))
        return false;
    /* Traverse the original spine for construction. Applying the
     * substitution to the elements here would lose shared roots. */
    Atom *cell = n ? open_term(s, resolved(p, y)) : NULL;
    Atom *first = n ? open_term(s, resolved(p, cell->expr.elems[1])) : NULL;
    if (x->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        if (!n)
            return pl_domain(p, "non_empty_list", pl_fault_culprit(p, xs));
        return construct(p, x, first, n - 1, cell->expr.elems[2]);
    }
    if (n && !partial) {
        if (n == 1 && (first->kind == ATOM_EXPR && first->expr.len > 1))
            return type_error(p, "atomic", first);
        if (n > 1 && first->kind != ATOM_VAR && first->kind != ATOM_SYMBOL)
            return type_error(p, "atom", first);
    }
    Atom *values = (x->kind == ATOM_EXPR && x->expr.len > 1) ? list(s, x->expr.elems, x->expr.len)
                                                             : list(s, &x, 1);
    return meet(s, y, values, CETTA_CYCLE_CLOSE);
}
static bool functor_op(Pl *p, Atom *x, Atom *y, Atom *z) {
    Scan *s = p->run.scan;
    if (x->kind != ATOM_VAR) {
        bool compound = (x->kind == ATOM_EXPR && x->expr.len > 1);
        Atom *name = compound ? x->expr.elems[0] : x;
        return meet(s, y, name, CETTA_CYCLE_CLOSE) &&
               meet(s, z, atom_int(&s->terms, compound ? x->expr.len - 1 : 0), CETTA_CYCLE_CLOSE);
    }
    if (y->kind == ATOM_VAR || z->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (z->kind != ATOM_GROUNDED || z->ground.gkind != GV_INT)
        return type_error(p, "integer", z);
    if (z->ground.ival < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, z));
    if (y->kind == ATOM_EXPR && y->expr.len > 1)
        return type_error(p, "atomic", y);
    return construct(p, x, y, z->ground.ival, NULL);
}
static bool argument(Pl *p, Atom *x, Atom *y, Atom *z) {
    if (x->kind == ATOM_VAR || y->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT)
        return type_error(p, "integer", x);
    if (y->kind != ATOM_EXPR || y->expr.len == 1)
        return type_error(p, "compound", y);
    int64_t i = x->ground.ival;
    if (i < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, x));
    return i > 0 && (uint64_t)i < y->expr.len &&
           meet(p->run.scan, z, y->expr.elems[i], CETTA_CYCLE_CLOSE);
}

bool pl_apply_term(Pl *p, Name name, unsigned arity, Op op, Atom *const *args) {
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = arity;
    Atom *x = args[0];
    if (arity == 1)
        return unary_test(p, name, x);
    if (op == ARITHMETIC)
        return pl_atom_arithmetic(p, name, args);
    Atom *y = args[1];
    if (op == UNIFY || op == CHECK_UNIFY)
        return supply(p, x, y, op == CHECK_UNIFY ? CETTA_CYCLE_FAIL : CETTA_CYCLE_CLOSE);
    if (op == REFUTE_UNIFY) {
        ChoicePoint before = search_context_save(&s->search);
        CettaCycleEquation *equations = s->equations;
        bool ok = meet(s, x, y, CETTA_CYCLE_CLOSE);
        s->equations = equations;
        search_context_rollback(&s->search, before);
        return !ok;
    }
    if (op == COPY_TERM)
        return meet(s, y, pl_fresh_image(s, pl_ordered_image(p, x)), CETTA_CYCLE_CLOSE);
    if (op == CALL && (!strcmp(name, "=@=") || !strcmp(name, "\\=@=")))
        return pl_variant(p, image(p, x), image(p, y)) == (*name == '=');
    if (op == CALL && !strcmp(name, "variant_hash")) {
        uint32_t hash = term_graph_variant_hash(image(p, x), s->constructors, atom_hash);
        return meet(s, y, atom_int(&s->terms, hash), CETTA_CYCLE_CLOSE);
    }
    if (op == IDENTICAL || op == DISTINCT || !strcmp(name, "subsumes_term")) {
        Atom *a = image(p, x), *b = image(p, y);
        return comparison(s, a, b, op == CALL) != (op == DISTINCT);
    }
    if (!strcmp(name, "term_variables")) {
        if (!pl_list_output(p, y))
            return false;
        PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, x));
        return meet(s, y, list(s, vars->slots, vars->count), CETTA_CYCLE_CLOSE);
    }
    if (arity == 2 && !strcmp(name, "atom_length"))
        return atom_length(p, x, y);
    Atom *a = open_term(s, resolved(p, x));
    if (arity == 2) {
        if (!strcmp(name, "char_code"))
            return char_code(p, x, a, y);
        if (!strcmp(name, "atom_chars") || !strcmp(name, "atom_codes"))
            return characters(p, x, a, y, !strcmp(name, "atom_codes"));
        return univ(p, a, y);
    }
    Atom *b = open_term(s, resolved(p, y));
    if (!strcmp(name, "arg"))
        return argument(p, a, b, args[2]);
    return functor_op(p, a, b, open_term(s, resolved(p, args[2])));
}
