#include "activation.h"
#include "term_canon.h"

bool pl_term_operation(Name name, unsigned arity, Op op) {
    switch (arity) {
    case 1: return pl_type_test_name(name);
    case 2:
        if (*name == '@')
            return !strcmp(name, "@<") || !strcmp(name, "@=<") ||
                   !strcmp(name, "@>") || !strcmp(name, "@>=");
        return op == ARITHMETIC || pl_binary_term_op(op) || !strcmp(name, "subsumes_term") ||
               !strcmp(name, "term_variables") || !strcmp(name, "=..") || !strcmp(name, "sort") ||
               !strcmp(name, "keysort") || !strcmp(name, "same_term");
    case 3: return !strcmp(name, "arg") || !strcmp(name, "functor") || !strcmp(name, "compare");
    default: return false;
    }
}

/* TERM with the values of its variables. One that contains itself becomes a
 * closed graph. Copies and variable enumeration observe where a back edge
 * first closes. A finite prefix added to the same infinite unfolding can
 * change which free variable is encountered first. */
Atom *pl_ordered_image(Pl *p, Atom *term) {
    Scan *s = p->run.scan;
    term = pl_scan_resolve(p, term);
    if (term->kind == ATOM_VAR || !atom_has_vars(term))
        return term;
    Atom *out = bindings_apply_graph(&s->search.bindings.current, &s->terms, term);
    if (out && s->marked && cetta_cycle_marked(out))
        out = cetta_unify_graph(&s->search, term, s->constructors);
    if (!out)
        pl_exhausted();
    return out;
}
/* Inspect a single constructor. A recursive child remains a graph
 * reference, so arg/3 never unfolds a list spine. */
Atom *pl_open_term(Scan *s, Atom *value) {
    const CettaTermGraphRef *ref = atom_term_graph_ref(value);
    if (ref && term_graph_kind(ref->graph, ref->node) == CETTA_TERM_GRAPH_COMPOUND &&
        !term_graph_arity(ref->graph, ref->node))
        return value;
    Atom *node = term_graph_open_compound(&s->terms, value, s->constructors);
    if (!node)
        pl_exhausted();
    return node;
}
static bool nullary(Scan *s, const Atom *value) {
    if (value->kind == ATOM_EXPR)
        return value->expr.len == 1 && !cetta_term_is_nil(value, s->constructors);
    const CettaTermGraphRef *ref = atom_term_graph_ref(value);
    return ref && term_graph_kind(ref->graph, ref->node) == CETTA_TERM_GRAPH_COMPOUND &&
           !term_graph_arity(ref->graph, ref->node);
}
bool pl_is_compound(Scan *s, const Atom *value) {
    return value->kind == ATOM_EXPR ? !cetta_term_is_nil(value, s->constructors) : nullary(s, value);
}
static bool cycle(const Atom *a, void *unused) {
    (void)unused;
    const CettaTermGraphRef *ref = atom_term_graph_ref(a);
    return ref && term_graph_infinite(ref->graph, ref->node);
}
bool pl_is_cyclic(Atom *term) {
    if (!atom_structural_has_rational(term))
        return false;
    bool complete = false, found = atom_graph_any_checked(term, cycle, NULL, NULL, SIZE_MAX, &complete);
    if (!complete)
        pl_exhausted();
    return found;
}
/* All compounds, including a zero-argument application, have the same
 * truth values for the ISO type tests. */
Tag pl_constructor_category(Scan *s, const Atom *v) {
    switch (v->kind) {
    case ATOM_VAR: return VARIABLE;
    case ATOM_SYMBOL: return FUNCTOR;
    case ATOM_EXPR: return cetta_term_is_nil(v, s->constructors) ? PL_NIL : PL_NULLARY;
    case ATOM_GROUNDED:
        if (v->ground.gkind == GV_INT)
            return INTEGER;
        if (v->ground.gkind == GV_FLOAT)
            return REAL;
        if (v->ground.gkind == GV_BIGINT)
            return PL_BIGINT;
        if (v->ground.gkind == GV_RATIONAL)
            return PL_FRACTION;
        if (v->ground.gkind == GV_STRING)
            return PL_TEXT_STRING;
        if (v->ground.gkind == GV_FOREIGN || pl_is_opaque(v))
            return PL_OPAQUE;
        if (nullary(s, v))
            return PL_NULLARY;
        pl_exhausted();
    default: pl_exhausted();
    }
}
/* The parts of a cyclic term repeat: whether a walk from part to part has met X
 * BEFORE. It asks at each part, with COUNT going up by one. */
static bool repeats(const Atom **before, size_t count, Atom *x) {
    if (x == *before || (*before && atom_is_rational_value(x) && atom_eq(x, (Atom *)*before)))
        return true;
    if (!(count & (count - 1)))
        *before = x;
    return false;
}
PlListPart pl_next_item(Pl *p, PlListWalk *walk, Atom **item) {
    Scan *s = p->run.scan;
    Atom *x = pl_scan_resolve(p, walk->rest);
    if (x->kind == ATOM_VAR)
        return PL_LIST_OPEN;
    if (repeats(&walk->before, walk->count, x)) {
        walk->rest = walk->whole;
        return PL_NO_LIST;
    }
    if (atom_is_rational_value(x))
        x = pl_open_term(s, x);
    if (x->kind != ATOM_EXPR || x->expr.len != 3 || x->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_symbol_current_id(x->expr.elems[0]) != s->constructors.cell)
        return cetta_term_is_nil(x, s->constructors) ? PL_LIST_END : PL_NO_LIST;
    *item = x->expr.elems[1];
    walk->rest = x->expr.elems[2];
    ++walk->count;
    return PL_ITEM;
}
PlListPart pl_list_end(Pl *p, PlListWalk *walk) {
    PlListPart part;
    Atom *item;
    while ((part = pl_next_item(p, walk, &item)) == PL_ITEM)
        ;
    return part;
}
Atom *pl_next_module(Pl *p, PlQualified *q) {
    Atom *x = pl_scan_resolve(p, q->value);
    bool back = repeats(&q->before, q->count++, x);
    q->value = atom_is_rational_value(x) ? pl_open_term(p->run.scan, x) : x;
    if (back || !pl_has(q->value, ":", 2))
        return NULL;
    q->pair = q->value;
    q->value = q->pair->expr.elems[2];
    return pl_part(p, q->pair, 0);
}
Atom *pl_unqualified(Pl *p, Atom *x, Name type, Name *module) {
    PlQualified q = pl_qualified(x);
    for (Atom *m; (m = pl_next_module(p, &q));) {
        if (m->kind != ATOM_SYMBOL) {
            pl_atom_type(p, type, m);
            return NULL;
        }
        *module = pl_module_name(p, m);
    }
    if (!pl_has(q.value, ":", 2))
        return q.value;
    pl_atom_type(p, "acyclic_term", q.value);
    return NULL;
}
int pl_truth(const Atom *v) {
    if (pl_is_int64(v))
        return v->ground.ival == 0 || v->ground.ival == 1 ? (int)v->ground.ival : -1;
    if (pl_has(v, "true", 0) || pl_has(v, "on", 0))
        return 1;
    return pl_has(v, "false", 0) || pl_has(v, "off", 0) ? 0 : -1;
}
bool pl_switch(Pl *p, Atom *x, bool *on) {
    int truth = pl_truth(pl_scan_resolve(p, x));
    *on = truth == 1;
    return truth >= 0 || pl_atom_type(p, "bool", x);
}
Atom *pl_option(Pl *p, Atom *option, Name *name) {
    Atom *x = pl_value(p, option), *key = pl_has(x, "=", 2) ? pl_part(p, x, 0) : NULL;
    if (key && key->kind == ATOM_SYMBOL) {
        *name = pl_symbol_spelling(p, atom_symbol_current_id(key));
        return pl_part(p, x, 1);
    }
    unsigned arity = 2;
    if (!(*name = pl_called(p, x, &arity)) || arity > 1) {
        pl_atom_type(p, "option", option);
        return NULL;
    }
    return arity ? pl_part(p, x, 0) : pl_symbol_atom(p, "true");
}
/* A dict can stand for a list of options. Each of its pairs is one. False after an error. */
static bool begins_options(Pl *p, PlListWalk *walk) {
    Atom *dict = pl_value(p, walk->rest);
    if (walk->count || !pl_is_dict(p, dict))
        return true;
    size_t n = 0;
    Atom **options = pl_raw(&p->scratch, dict->expr.len * sizeof(*options));
    for (CettaExprIndex i = 2; i + 1 < dict->expr.len; i += 2) {
        Atom *key = pl_value(p, dict->expr.elems[i + 1]);
        if (key->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", key);
        options[n++] = pl_term(p, pl_symbol_spelling(p, atom_symbol_current_id(key)), dict->expr.elems[i]);
    }
    *walk = pl_walk_list(pl_atom_list(p, options, n, NULL));
    return true;
}
Atom *pl_next_option(Pl *p, PlListWalk *walk, Atom **option, Name *name) {
    if (!begins_options(p, walk))
        return NULL;
    PlListPart part = pl_next_item(p, walk, option);
    if (part == PL_ITEM)
        return pl_option(p, *option, name);
    if (part != PL_LIST_END)
        pl_atom_type(p, "list", walk->rest);
    return NULL;
}
/* The options that SWI-Prolog's built-ins know. The flag unknown_option says what
 * becomes of any other. The argument with the list counts from 1. */
#define READ_OPTIONS "back_quotes character_escapes comments cycles dotlists double_quotes module "  \
                     "quasi_quotations singletons subterm_positions syntax_errors term_position "    \
                     "unicode_atoms var_prefix variable_names variables blob"
#define WRITE_OPTIONS "attributes back_quotes blobs brace_terms character_escapes "                  \
                      "character_escapes_unicode cycles dotlists float_format fullstop ignore_ops "  \
                      "integer_format max_depth max_text module nl no_lists numbervars partial "     \
                      "pattern_syntax_solo portable portray portray_goal portrayed priority "        \
                      "quote_non_ascii quoted spacing truncated variable_names $portrayed $attributes"
static const struct {
    Name name;
    unsigned char arity, argument;
    Name kind, known;
} option_lists[] = {
    {"open", 4, 4, "stream_option",
     "alias bom buffer close_on_abort create encoding encoding_errors eof_action locale lock newline "
     "reposition type unicode_atoms wait"},
    {"close", 2, 2, "close_option", "force"},
    {"read_term", 2, 2, "read_option", READ_OPTIONS},
    {"read_term", 3, 3, "read_option", READ_OPTIONS},
    {"read_clause", 3, 3, "read_option",
     "blob comments process_comment subterm_positions syntax_errors term_position unicode_atoms "
     "var_prefix variable_names"},
    {"read_term_from_atom", 3, 3, "read_option", READ_OPTIONS},
    {"write_term", 2, 2, "write_option", WRITE_OPTIONS},
    {"write_term", 3, 3, "write_option", WRITE_OPTIONS},
    {"thread_create", 3, 3, "thread_option",
     "affinity alias at_exit c_stack class debug detached inherit_from queue_max_size stack_limit"},
    {"thread_send_message", 3, 3, "timeout_option", "deadline signals timeout"},
    {"thread_get_message", 3, 3, "timeout_option", "deadline signals timeout"},
    {"message_queue_create", 2, 2, "queue_option", "alias max_size"},
    {"mutex_create", 2, 2, "mutex_option", "alias"},
    {"engine_create", 4, 4, "engine_option", "alias inherit_from stack_limit"},
    {"numbervars", 4, 4, "numbervar_option", "attvar functor_name singletons"},
    {"transaction", 2, 2, "transaction_option", "bulk"},
    {"create_prolog_flag", 3, 3, "prolog_flag_option",
     "access keep local shared type warn_not_accessed"},
    {"wildcard_match", 3, 3, "wildcard_option", "case_sensitive"},
    {"prolog_listen", 3, 3, "prolog_listen_option", "as name"},
    {"thread_update", 2, 2, "thread_update_options", "module notify"},
};
enum { OPTION_LISTS = sizeof(option_lists) / sizeof(*option_lists) };
static size_t option_list(Name name, unsigned arity) {
    size_t i = 0;
    while (i < OPTION_LISTS && (option_lists[i].arity != arity || strcmp(option_lists[i].name, name)))
        ++i;
    return i;
}
bool pl_takes_options(Name name, unsigned arity) {
    return option_list(name, arity) < OPTION_LISTS;
}
/* The goal that reports what the built-in does not know, or NULL. What is no
 * option at all is an error of the built-in itself. */
Atom *pl_unknown_options(Pl *p, Name name, unsigned arity, Atom *const *args) {
    size_t k = option_list(name, arity);
    if (k == OPTION_LISTS)
        return NULL;
    PlListWalk walk = pl_walk_list(args[option_lists[k].argument - 1]);
    if (!begins_options(p, &walk))
        return NULL;
    Atom *told = NULL;
    for (Atom *option; pl_next_item(p, &walk, &option) == PL_ITEM;) {
        Atom *x = pl_value(p, option), *key = pl_has(x, "=", 2) ? pl_part(p, x, 0) : NULL;
        unsigned given = 0;
        Name key_name = key && key->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(key))
                                                        : pl_called(p, x, &given);
        if (!key_name || given > 1 || pl_one_of(option_lists[k].known, key_name))
            continue;
        if (*p->unknown_option == 'e') {
            pl_atom_domain(p, option_lists[k].kind, option);
            return NULL;
        }
        Atom *message = pl_term(p, "print_message", pl_symbol_atom(p, "warning"),
                                pl_term(p, "unknown_option", pl_symbol_atom(p, option_lists[k].kind),
                                        option));
        told = told ? pl_term(p, ",", told, message) : message;
    }
    return told;
}
Name pl_called(Pl *p, const Atom *value, unsigned *arity) {
    if (value->kind == ATOM_SYMBOL) {
        *arity = 0;
        return pl_symbol_spelling(p, atom_symbol_current_id(value));
    }
    if (value->kind != ATOM_EXPR || cetta_term_is_nil(value, p->run.scan->constructors) ||
        value->expr.elems[0]->kind != ATOM_SYMBOL)
        return NULL;
    *arity = value->expr.len - 1;
    return pl_symbol_spelling(p, atom_symbol_current_id(value->expr.elems[0]));
}
static bool unary_test(Pl *p, Name name, Atom *x) {
    if (!strcmp(name, "is_list")) {
        PlListWalk walk = pl_walk_list(x);
        return pl_list_end(p, &walk) == PL_LIST_END;
    }
    if (!strcmp(name, "ground"))
        return !atom_has_vars(pl_ordered_image(p, x));
    if (!strcmp(name, "acyclic_term") || !strcmp(name, "cyclic_term"))
        return pl_is_cyclic(pl_ordered_image(p, x)) == (*name == 'c');
    Atom *v = pl_open_term(p->run.scan, pl_scan_resolve(p, x));
    Tag tag = pl_constructor_category(p->run.scan, v);
    if (!strcmp(name, "string"))
        return tag == PL_TEXT_STRING;
    if (!strcmp(name, "rational"))
        return tag == INTEGER || pl_exact_leaf(tag);
    return pl_type_test(name, tag, tag == PL_NULLARY) > 0 &&
           !(pl_is_dict(p, v) && !strcmp(name, "callable"));
}
/* What waits for the variables of a term belongs to it. */
static bool variants(Pl *p, Atom *x, Atom *y) {
    Atom *of_x = pl_with_waiting(p, x, NULL), *of_y = pl_with_waiting(p, y, NULL);
    return !of_x == !of_y && pl_variant(p, pl_ordered_image(p, of_x ? of_x : x),
                                        pl_ordered_image(p, of_y ? of_y : y));
}
static bool comparison(Pl *p, Atom *a, Atom *b, bool subsumes) {
    Scan *s = p->run.scan;
    CettaTermMatchStatus status;
    if (subsumes) {
        CettaTermMatchPair pair = {pl_ordered_image(p, a), pl_ordered_image(p, b)};
        CettaTermMatch images;
        status = term_graph_match_compounds(&s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD,
                                            s->constructors, s->equal, &images);
    } else if (atom_has_vars(a) || atom_has_vars(b))
        status = term_graph_equal_under(a, b, s->constructors, s->equal, pl_read_variable, p);
    else
        status = term_graph_equal_compounds(a, b, s->constructors, s->equal);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    pl_exhausted();
}

bool pl_subsumes(Pl *p, Atom *pattern, Atom *subject) {
    return comparison(p, pattern, subject, true);
}

/* Record age in logical first-occurrence order. A copy opens all
 * variables and its root in one frame, including graph parameters. */
static PlFrame *variable_frame(Scan *s, Atom *value, Pl *live) {
    /* An expression whose only variable is an immediate child
     * already carries that variable's identity. */
    Atom *only = value->kind == ATOM_VAR ? value : NULL;
    if (!live && value->kind == ATOM_EXPR && !atom_structural_has_rational(value) &&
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
    if (term_graph_variables_under(value, s->constructors, live ? pl_read_variable : NULL,
                                   live, &vars) != CETTA_TERM_MATCH_OK)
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
PlFrame *pl_variable_frame(Scan *s, Atom *value) {
    return variable_frame(s, value, NULL);
}
/* A copy with variables of its own, and with places in a program that assigns
 * arguments. A variable of the copy is the argument in which the walk first
 * meets it. In a term that is BUILT, an argument of an enclosing term takes it
 * over. If something waits for the variable, it is no argument: it is made
 * where the walk meets it, and the arguments refer to it. */
typedef struct {
    Pl *p;
    Arena *pool;
    PlMap seen; /* the copies of compounds, pending until they are finished */
    CettaVarMap vars;
    const CettaVarMap *rename; /* NULL renames every variable */
    CettaVarMap waited; /* something waits for these, */
    Atom *const *lists; /* by these lists, which are copied, too */
    size_t listed;
    PlMade made;
    Atom *shared;   /* this part is taken over as it is, */
    Atom *taken;    /* where it lasts, */
    Atom *link;     /* through a variable that refers to it */
    PlMap *closed;  /* so are these */
    const CettaAnswerStorage *loan; /* immutable subterms held for a pure reader */
    Atom *answer, *request; /* export the visible occurrences of a table answer */
    bool built;
    bool anew;    /* no part is shared with the original */
    bool live;    /* its variables have values */
    bool foreign; /* it lies elsewhere than what is copied from it */
    bool lasting; /* it survives a retry */
    bool cycles;  /* it can contain itself */
} Copier;
static bool retained(const CettaVarMap *rename, const Atom *variable) {
    return rename && !cetta_var_map_lookup(rename, variable->var_id);
}
typedef struct {
    Atom *source, *draft;
    const void *key;
    ArenaMark start;
    CettaExprLen next;
    bool places, changed;
} CopyLayer;
static Atom *copied_leaf(Copier *c, Atom *x) {
    if (!c->foreign || (x->kind == ATOM_SYMBOL && x->arena_id == c->pool->identity))
        return x;
    Atom *out = x->kind == ATOM_SYMBOL ? atom_symbol_canonical(atom_symbol_current_id(x)) : atom_deep_copy(c->pool, x);
    if (!out)
        pl_exhausted();
    return out;
}
/* A slot of a frame does not survive a retry. */
static Atom *new_variable(Copier *c) {
    Scan *s = c->p->run.scan;
    return c->lasting ? pl_field(s, c->pool, pl_new_fields(s, 1))
                      : pl_new_variable(c->p, c->pool, &c->made);
}
static Atom *copied_variable(Copier *c, const Atom *v) {
    Atom *known = cetta_var_map_lookup(&c->vars, v->var_id);
    if (!known) {
        known = new_variable(c);
        if (!cetta_var_map_add(&c->vars, v->var_id, known))
            pl_exhausted();
    }
    return known;
}
static bool waited_in(const Copier *c, const Atom *v) {
    return c->waited.len && cetta_var_map_position(&c->waited, v->var_id) != SIZE_MAX;
}
/* The copy of X, pending if X contains itself and its copy is being made. NULL
 * for a variable that is new and for a compound that is still to be walked. X
 * becomes what is to be walked then, a part of a closed graph opened. KEY
 * stands for that part each time it is met. */
static Atom *copied_part(Copier *c, Atom **from, const void **key) {
    Scan *s = c->p->run.scan;
    for (;;) {
        Atom *x = c->live ? pl_scan_resolve(c->p, *from) : *from;
        *key = *from = x;
        if (x->kind == ATOM_VAR)
            return retained(c->rename, x) ? x : cetta_var_map_lookup(&c->vars, x->var_id);
        if (c->loan && cetta_answer_storage_can_borrow(c->loan, x))
            return x;
        if (x == c->shared) {
            /* An open one stays where it is, linked. */
            if (!c->taken)
                c->taken = atom_has_vars(x) ? x : pl_lasting_term(c->p, x);
            return c->taken;
        }
        bool graph = atom_is_rational_value(x);
        if (!graph && c->closed && (!atom_has_vars(x) || pl_lookup(c->closed, x) == x))
            return x;
        if (graph && !(*key = term_graph_assumption_key(&s->keys, x, 0)))
            pl_exhausted();
        if (!graph && (x->kind != ATOM_EXPR || x->expr.len < 2))
            return copied_leaf(c, x);
        Atom *known = c->answer ? NULL : pl_lookup(&c->seen, *key);
        if (known)
            return known;
        if (!graph)
            return NULL;
        c->cycles = true;
        *from = pl_open_term(s, x);
        if ((*from)->kind != ATOM_VAR)
            return (*from)->kind == ATOM_EXPR && (*from)->expr.len > 1 ? NULL
                                                                       : copied_leaf(c, *from);
    }
}
static CopyLayer copied_layer(Copier *c, Atom *x, const void *key) {
    Pl *p = c->p;
    CettaExprLen n = x->expr.len;
    CopyLayer l = {.source = x, .key = key, .start = arena_mark(c->pool), .next = 1,
                   .places = !c->loan && x != c->answer &&
                             pl_assigned(p, pl_symbol_spelling(p, atom_symbol_current_id(x->expr.elems[0])), n - 1),
                   .changed = c->anew || (c->foreign && x->arena_id != c->pool->identity)};
    if (!(l.draft = atom_expr_builder_begin(c->pool, n)))
        pl_exhausted();
    if (c->cycles)
        pl_remember(p, &c->seen, key, pl_pend(l.draft));
    l.draft->expr.elems[0] = copied_leaf(c, x->expr.elems[0]);
    l.changed |= l.places;
    Scan *s = p->run.scan;
    uint32_t first = l.places ? pl_new_fields(s, n - 1) : 0;
    bool part_before = false;
    for (CettaExprLen i = 1; i < n; ++i) {
        Atom **at = &l.draft->expr.elems[i], *a = x->expr.elems[i];
        /* A rigid input cannot expose a location to this reader. The
         * match still checks its value, including any intervening edit. */
        if (x == c->answer && !atom_has_vars(a) &&
            !atom_has_vars(pl_scan_resolve(p, c->request->expr.elems[i]))) {
            *at = a;
            continue;
        }
        *at = first ? pl_field(s, c->pool, first + i - 1) : NULL;
        if (first)
            continue;
        if (c->live)
            a = pl_scan_resolve(p, a);
        if (a->kind != ATOM_VAR) {
            part_before |= atom_is_rational_value(a) || (a->kind == ATOM_EXPR && a->expr.len > 1);
            continue;
        }
        if (retained(c->rename, a)) {
            *at = a;
            continue;
        }
        l.changed = true;
        if (waited_in(c, a))
            continue;
        if (part_before && !cetta_var_map_lookup(&c->vars, a->var_id))
            *at = pl_pend(new_variable(c));
        else
            *at = copied_variable(c, a);
    }
    return l;
}
static Atom *copied(Copier *c, Atom *root) {
    Pl *p = c->p;
    Scan *s = p->run.scan;
    CopyLayer local[16], *layers = local;
    size_t n = 0, cap = 16;
    const void *key;
    Atom *x = root, *value = copied_part(c, &x, &key);
    if (!value && x->kind == ATOM_VAR)
        value = copied_variable(c, x);
    if (value)
        return value;
    size_t initial = c->pool->live_bytes;
    layers[n++] = copied_layer(c, x, key);
    for (;;) {
        if (c->answer && c->pool->live_bytes - initial > p->stack_limit) {
            pl_stack_exhausted(p);
            value = NULL;
            break;
        }
        bool own = false;
        CopyLayer *l = &layers[n - 1];
        if (l->next < l->source->expr.len) {
            Atom **at = &l->draft->expr.elems[l->next];
            bool reserved = pl_pending(*at);
            if (!l->places && *at && !reserved) {
                ++l->next;
                continue;
            }
            if (reserved)
                *at = pl_pend(*at);
            x = l->source->expr.elems[l->next];
            if (!(value = copied_part(c, &x, &key))) {
                if (x->kind != ATOM_VAR) {
                    if (n == cap)
                        layers = pl_spill(layers, local, &cap, sizeof(*layers));
                    layers[n++] = copied_layer(c, x, key);
                    continue;
                }
                /* A new variable in such an argument is the argument. */
                if (*at && !waited_in(c, x)) {
                    if (!cetta_var_map_add(&c->vars, x->var_id, *at))
                        pl_exhausted();
                    ++l->next;
                    continue;
                }
                value = copied_variable(c, x);
            }
            own = x->kind == ATOM_VAR && waited_in(c, x);
            if (reserved) {
                *at = c->built && !own ? pl_claim(p, *at, value) : value;
                ++l->next;
                continue;
            }
        } else {
            if (l->changed) {
                if (!(value = atom_expr_builder_finish(c->pool, l->draft)))
                    pl_exhausted();
            } else {
                arena_reset(c->pool, l->start);
                value = l->source;
            }
            if (!c->answer)
                pl_remember(p, &c->seen, l->key, value);
            if (!--n)
                break;
            l = &layers[n - 1];
        }
        Atom **at = &l->draft->expr.elems[l->next];
        bool closes = pl_pending(value), links = !closes && value == c->taken && atom_has_vars(value);
        if (closes)
            value = pl_mark(p, c->pool, pl_pend(value));
        if (!l->places && !closes && !links) {
            *at = value;
            l->changed |= value != l->source->expr.elems[l->next];
        } else if (!l->places && links && c->link)
            *at = c->link;
        else {
            if (!l->places)
                *at = new_variable(c);
            if (links && !l->places)
                c->link = *at;
            /* Without a mark and without a change that can be undone, no
             * cycle leads through the old value, now or after a retry. */
            if (links && (s->marked || s->replaced))
                pl_link(p, *at, value);
            else if (own || (!c->built && value->kind == ATOM_VAR))
                pl_refer(p, *at, value, c->lasting);
            else if (c->lasting)
                pl_hold(p, *at, value);
            else
                pl_into_place(p, *at, value);
        }
        l->changed |= closes || links;
        ++l->next;
    }
    if (layers != local)
        pl_drop(layers);
    return value;
}
static void copy_all(Copier *c, Atom **items, size_t n) {
    ArenaMark before = arena_mark(&c->p->scratch);
    pl_new_walk(c->p->run.scan);
    cetta_var_map_init(&c->vars);
    cetta_var_map_init(&c->waited);
    PlVarScope vars, waited;
    pl_guard_vars(&vars, &c->vars);
    pl_guard_vars(&waited, &c->waited);
    c->cycles = c->live && c->p->run.scan->marked;
    for (size_t i = 0; i < c->listed; ++i)
        if (c->lists[i])
            pl_waited_variables(c->p, c->lists[i], c->live, &c->waited);
    for (size_t i = 0; i < n; ++i)
        if (items[i])
            items[i] = copied(c, items[i]);
    pl_close_vars(&waited);
    pl_close_vars(&vars);
    arena_reset(&c->p->scratch, before);
}
/* The images ITEMS, which can share variables, become terms of the program.
 * The last LISTED of them tell what waits for the variables. */
void pl_build_images(Pl *p, Atom **items, size_t n, size_t listed) {
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .built = true,
                       .lists = items + n - listed, .listed = listed}, items, n);
}
/* An acyclic part is unchanged exactly when its support misses the
 * domain of the renaming. With no restriction this means ground. */
static void find_closed(Pl *p, PlMap *closed, Atom *root, const CettaVarMap *rename) {
    typedef struct {
        Atom *term;
        CettaExprLen next;
        bool closed;
    } Open;
    Open local[16], *stack = local;
    size_t n = 0, cap = 16;
    Atom *x = pl_scan_resolve(p, root);
    for (;;) {
        Atom *known = x->kind == ATOM_VAR || !atom_has_vars(x) ? NULL : pl_lookup(closed, x);
        bool graph = atom_is_rational_value(x), is = known ? known == x : !graph && !atom_has_vars(x);
        if (x->kind == ATOM_VAR && retained(rename, x))
            is = true;
        if (!known && !is && !graph && x->kind == ATOM_EXPR) {
            if (n == cap)
                stack = pl_spill(stack, local, &cap, sizeof(*stack));
            stack[n++] = (Open){x, 1, true};
            /* It is not closed if it is met again before it is done. */
            pl_remember(p, closed, x, x->expr.elems[0]);
        } else if (n)
            stack[n - 1].closed &= is;
        while (n && stack[n - 1].next == stack[n - 1].term->expr.len) {
            Open done = stack[--n];
            if (done.closed)
                pl_remember(p, closed, done.term, done.term);
            if (n)
                stack[n - 1].closed &= done.closed;
        }
        if (!n)
            break;
        x = pl_scan_resolve(p, stack[n - 1].term->expr.elems[stack[n - 1].next++]);
    }
    if (stack != local)
        pl_drop(stack);
}
/* copy_term/2 shares the parts without variables, duplicate_term/2 does not.
 * If TERM WAITS, it is a pair from pl_with_waiting. */
static Atom *copy_with_domain(Pl *p, Atom *term, bool duplicate, bool waits,
                              const CettaVarMap *rename) {
    ArenaMark before = arena_mark(&p->scratch);
    PlMap closed = {0};
    if (!duplicate)
        find_closed(p, &closed, term, rename);
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .live = true, .anew = duplicate,
                       .rename = rename,
                       .lists = waits ? &term->expr.elems[2] : NULL, .listed = waits,
                       .closed = duplicate ? NULL : &closed}, &term, 1);
    arena_reset(&p->scratch, before);
    return term;
}
Atom *pl_copied_term(Pl *p, Atom *term, bool duplicate, bool waits) {
    return copy_with_domain(p, term, duplicate, waits, NULL);
}
bool pl_copy_selected(Pl *p, const PlCall *call) {
    CettaVarMap rename;
    Atom *domain = pl_ordered_image(p, call->args[0]);
    if (term_graph_compound_variables(domain, p->run.scan->constructors, &rename) !=
        CETTA_TERM_MATCH_OK)
        pl_exhausted();
    PlVarScope scope;
    pl_guard_vars(&scope, &rename);
    Atom *result = copy_with_domain(p, call->args[1], false, false, &rename);
    pl_close_vars(&scope);
    return meet(p, call->args[2], result);
}
/* A copy that survives a retry and shares no compound with the original, as
 * somebody can assign its arguments later. OLD is what it replaces: a value
 * that is built from the old one takes that part over, and OLD is NULL
 * afterwards unless that part has to be linked. An IMAGE has no values for its
 * variables in the store. If VALUE WAITS, it is a pair from pl_with_waiting. */
Atom *pl_lasting_copy(Pl *p, Atom *value, Atom **old, bool image, bool waits) {
    Arena *pool = pl_kept(p->run.scan);
    Copier c = {.p = p, .pool = pool, .live = !image, .lasting = true, .foreign = true, .anew = true,
                .lists = waits ? &value->expr.elems[2] : NULL, .listed = waits,
                .shared = old && (*old)->kind == ATOM_EXPR ? *old : NULL};
    copy_all(&c, &value, 1);
    if (old && (!c.taken || c.taken->arena_id == pool->identity))
        *old = NULL;
    if (atom_has_vars(value))
        p->run.scan->held = p->run.scan->placed;
    return value;
}
/* The term itself, with its variables and places, where a retry leaves it. */
Atom *pl_lasting_term(Pl *p, Atom *value) {
    Scan *s = p->run.scan;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(pl_kept(s));
    Atom *out = copy ? atom_deep_copy_session_copy(copy, value) : NULL;
    atom_deep_copy_session_free(copy);
    if (!out)
        pl_exhausted();
    if (atom_has_vars(out))
        s->held = s->placed;
    return out;
}
/* The term of a record kept outside the store, with variables of its own. */
Atom *pl_read_image(Pl *p, Atom *value, const CettaAnswerStorage *loan) {
    if (loan ? !cetta_answer_storage_can_borrow(loan, value) : pl_assigns(p) || atom_has_vars(value))
        copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .foreign = true, .loan = loan},
                 &value, 1);
    return value;
}
Atom *pl_fresh_image(Pl *p, Atom *value) {
    return pl_read_image(p, value, NULL);
}
/* A table records a substitution up to renaming. It retains variable
 * identities, but the physical sharing of equal compound occurrences
 * belongs to its storage, not to the result of a new call. A sealed
 * graph still needs its back edges, so it uses the usual graph copy. */
Atom *pl_table_instance(Pl *p, Atom *call, Atom *value) {
    if (value->kind != ATOM_EXPR || call->kind != ATOM_EXPR ||
        call->expr.len != value->expr.len ||
        !(value->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) ||
        atom_structural_has_rational(value))
        return pl_fresh_image(p, value);
    if (!atom_has_vars(call) && !atom_has_vars(value))
        return value;
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .foreign = true,
                       .anew = true, .request = call, .answer = value}, &value, 1);
    return value;
}
Atom *pl_own_image(Pl *p, Atom *value) {
    if (pl_assigns(p) || atom_has_vars(value))
        return pl_fresh_image(p, value);
    Atom *copy = atom_deep_copy(&p->run.scan->terms, value);
    if (!copy)
        pl_exhausted();
    return copy;
}
/* The same for a pair from pl_with_waiting. */
Atom *pl_fresh_pair(Pl *p, Atom *pair) {
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .foreign = true,
                       .lists = &pair->expr.elems[2], .listed = 1}, &pair, 1);
    return pair;
}

PlStoredTerm pl_store_term(Pl *p, Arena *store, Atom *live) {
    if (!live)
        return (PlStoredTerm){0};
    Atom *pair = pl_with_waiting(p, live, NULL);
    PlStoredTerm stored = {atom_deep_copy(store, pl_ordered_image(p, pair ? pair : live)), pair != NULL};
    if (stored.term && pair)
        stored.term = term_graph_open_compound(store, stored.term, p->lists);
    if (!stored.term)
        pl_exhausted();
    return stored;
}
/* A copy with variables of its own in the present state of the store. */
Atom *pl_restore_term(Pl *p, const PlStoredTerm *stored) {
    if (!stored->term)
        return NULL;
    if (stored->waits) {
        Atom *list, *live = pl_without_waiting(p, pl_fresh_pair(p, stored->term), &list);
        pl_wait_again(p, list, false);
        return live;
    }
    return pl_own_image(p, stored->term);
}
/* Capture the entire graph and its waits before publishing either. */
PlMessage pl_message(Pl *p, Atom *value) {
    CettaAnswerStorage *s = cetta_answer_storage_new(&p->records);
    if (!s)
        pl_exhausted();
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        cetta_answer_storage_release(s);
        pl_exhausted();
    }
    arena_set_block_growth(&s->arena, 512);
    PlStoredTerm kept = pl_store_term(p, &s->arena, value);
    pl_leave(&guard);
    return (PlMessage){s, kept};
}
void pl_release_message(PlMessage *m) {
    if (m->storage)
        cetta_answer_storage_release(m->storage);
    *m = (PlMessage){0};
}
/* COUNT new variables of a program that assigns no arguments. */
static Atom **new_slots(Scan *s, size_t count) {
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + count * sizeof(*f->slots));
    *f = (PlFrame){.count = (uint32_t)count, .parent = s->frames};
    pl_fresh_slots(s, f, 0);
    s->frames = f;
    return f->slots;
}
Atom *pl_atom_list(Pl *p, Atom *const *items, size_t count, Atom *rest) {
    Scan *s = p->run.scan;
    if (!rest)
        rest = pl_require_atom(cetta_term_nil(&s->terms, s->constructors));
    if (count > INT32_MAX / 2)
        pl_exhausted();
    Atom *dot = count ? pl_require_atom(atom_symbol_canonical(s->constructors.cell)) : NULL;
    bool direct = !pl_assigns(p);
    if (!direct && items && !atom_has_vars(rest) &&
        !pl_assigned_before(p, pl_assigned_by_now(p), p->list_cons, 2, false)) {
        size_t k = 0;
        while (k < count && !atom_has_vars(items[k]))
            ++k;
        direct = k == count;
    }
    if (direct) {
        if (!items && count)
            items = new_slots(s, count);
        while (count)
            rest = pl_require_atom(atom_expr3(&s->terms, dot, items[--count], rest));
        return rest;
    }
    bool places = pl_assigned(p, p->list_cons, 2);
    if (!places || !count)
        rest = pl_settle(p, rest);
    unsigned each = places ? 2 : !items;
    uint32_t first = each && count ? pl_new_fields(s, each * (uint32_t)count) : 0;
    ArenaMark before = arena_mark(&p->scratch);
    Atom **heads = pl_raw(&p->scratch, count * sizeof(*heads));
    for (size_t i = 0; i < count; ++i) {
        heads[i] = each ? pl_field(s, &s->terms, first + each * i) : pl_settle(p, items[i]);
        if (places && items)
            pl_into_place(p, heads[i], items[i]);
    }
    while (count) {
        Atom *tail = rest;
        if (places) {
            tail = pl_field(s, &s->terms, first + 2 * --count + 1);
            pl_into_place(p, tail, rest);
        } else
            --count;
        rest = pl_require_atom(atom_expr3(&s->terms, dot, heads[count], tail));
    }
    arena_reset(&p->scratch, before);
    return rest;
}
static Atom *list(Pl *p, Atom *const *items, size_t count) {
    return pl_atom_list(p, items, count, NULL);
}
Term *pl_fault_culprit(Pl *p, Atom *term) {
    return pl_observe_term(p, p->run.scan->projection, term);
}
bool pl_atom_type(Pl *p, Name type, Atom *value) {
    return pl_type(p, type, pl_fault_culprit(p, value));
}
bool pl_atom_domain(Pl *p, Name domain, Atom *value) {
    return pl_domain(p, domain, pl_fault_culprit(p, value));
}
bool pl_atom_existence(Pl *p, Name type, Atom *value) {
    return pl_error(p, "existence_error", type, pl_fault_culprit(p, value));
}
bool pl_atom_permission(Pl *p, Name operation, Name type, Atom *value) {
    return pl_permission(p, operation, type, pl_fault_culprit(p, value));
}
static bool extent(Pl *p, Atom *orig, Atom *xs, size_t *n, bool *open, bool cover) {
    CettaTermConstructors syntax = p->run.scan->constructors;
    CettaTermMatchStatus status = cover ? term_graph_compound_list_cover(xs, syntax, n, open)
                                        : term_graph_compound_list(xs, syntax, n, open);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return pl_atom_type(p, "list", orig);
    pl_exhausted();
}
/* ISO rejects a result that no list can match. SWI-Prolog lets it fail. */
bool pl_list_output(Pl *p, Atom *value) {
    size_t n;
    bool partial;
    return pl_swi(p) || extent(p, value, pl_ordered_image(p, value), &n, &partial, false);
}
static bool sortable_pair(Pl *p, Atom *item, bool open) {
    if (item->kind == ATOM_VAR)
        return open || pl_instantiation(p);
    return (item->kind == ATOM_EXPR && item->expr.len == 3 &&
            atom_is_symbol(item->expr.elems[0], "-")) || pl_atom_type(p, "pair", item);
}
static bool sorted(Pl *p, Atom *x, Atom *y, bool keys, bool unique) {
    Scan *s = p->run.scan;
    Atom *xs = pl_ordered_image(p, x), *ys;
    size_t n, outputs;
    bool partial;
    if (!extent(p, x, xs, &n, &partial, unique && pl_swi(p)))
        return false;
    if (partial)
        return pl_instantiation(p);
    ys = pl_ordered_image(p, y);
    if (pl_swi(p))
        outputs = 0;
    else if (!extent(p, y, ys, &outputs, &partial, false))
        return false;
    if (n > SIZE_MAX / sizeof(Atom *))
        pl_exhausted();
    ArenaMark mark = arena_mark(&p->scratch);
    /* Order decides on the images. The result has the elements themselves
     * where they can be told apart from their images. */
    typedef struct { Atom *image, *element; } Item;
    bool live = pl_assigns(p);
    size_t width = live ? sizeof(Item) : sizeof(Atom *);
    char *items = n ? pl_raw(&p->scratch, n * width) : NULL;
    for (size_t i = 0; i < n; ++i) {
        Atom *node = pl_open_term(s, xs);
        Atom *item = node->expr.elems[1];
        if (keys)
            item = pl_open_term(s, item);
        *(Atom **)(items + i * width) = item;
        if (live) {
            Atom *cell = pl_open_term(s, pl_scan_resolve(p, x));
            ((Item *)items)[i].element = cell->expr.elems[1];
            x = cell->expr.elems[2];
        }
        if (keys && !sortable_pair(p, item, false))
            goto invalid;
        xs = node->expr.elems[2];
    }
    for (size_t i = 0; keys && i < outputs; ++i) {
        Atom *node = pl_open_term(s, ys);
        if (!sortable_pair(p, pl_open_term(s, node->expr.elems[1]), true))
            goto invalid;
        ys = node->expr.elems[2];
    }
    n = pl_sort_active(p, (Atom **)items, n, width, keys, unique);
    if (p->error)
        goto invalid;
    for (size_t i = 0; live && i < n; ++i)
        ((Atom **)items)[i] = ((Item *)items)[i].element;
    Atom *result = list(p, (Atom **)items, n);
    arena_reset(&p->scratch, mark);
    if (!result)
        pl_exhausted();
    return meet(p, y, result);
invalid:
    arena_reset(&p->scratch, mark);
    return false;
}
/* A term of the program with these arguments. */
Atom *pl_compose(Pl *p, Atom *name, Atom *const *args, uint32_t n) {
    Scan *s = p->run.scan;
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    uint32_t first =
        pl_assigned(p, pl_symbol_spelling(p, atom_symbol_current_id(name)), n) ? pl_new_fields(s, n) : 0;
    for (uint32_t i = 0; i < n; ++i) {
        term->expr.elems[i + 1] = first ? pl_field(s, &s->terms, first + i) : pl_settle(p, args[i]);
        if (first)
            pl_into_place(p, term->expr.elems[i + 1], args[i]);
    }
    if (!(term = atom_expr_builder_finish(&s->terms, term)))
        pl_exhausted();
    return term;
}
Atom *pl_symbol_atom(Pl *p, Name name) {
    return pl_require_atom(atom_symbol_canonical(pl_spelling_id(p->symbols, &p->scratch, name)));
}
Atom *pl_term_of(Pl *p, Name name, Atom *const *args, uint32_t n) {
    return pl_compose(p, pl_symbol_atom(p, name), args, n);
}
Atom *pl_general(Pl *p, Name name, unsigned arity, PlMade *made) {
    Arena *pool = &p->run.scan->terms;
    Atom *head = pl_symbol_atom(p, name);
    if (!arity)
        return head;
    Atom *term = atom_expr_builder_begin(pool, arity + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = head;
    for (unsigned i = 1; i <= arity; ++i)
        term->expr.elems[i] = pl_new_variable(p, pool, made);
    if (!(term = atom_expr_builder_finish(pool, term)))
        pl_exhausted();
    return term;
}
Atom *pl_indicator_atom(Pl *p, Name name, unsigned arity) {
    return pl_term(p, "/", pl_symbol_atom(p, name), pl_integer_atom(p, arity));
}
Atom *pl_owner_atom(Pl *p, const Pred *pred) {
    Atom *id = pl_indicator_atom(p, pred->name, pred->arity);
    bool named = pred->module && !pred->protected && !pl_is_system(p, pred->module);
    return named ? pl_term(p, ":", pl_symbol_atom(p, pred->module), id) : id;
}
bool pl_construct(Pl *p, Atom *x, Atom *name, uint64_t n, Atom *items) {
    Scan *s = p->run.scan;
    if (name->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (pl_is_compound(s, name))
        return pl_atom_type(p, n ? "atom" : "atomic", name);
    if (!n)
        return meet(p, x, name);
    if (name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", name);
    if (n > PL_MAX_ARITY)
        return pl_error(p, "representation_error", "max_arity", NULL);
    if (!pl_result_fits(p, sizeof(Atom) + sizeof(Atom *), n,
                        sizeof(Atom *) + (items ? 0 : sizeof(Atom))))
        return false;
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    bool numbered = pl_assigns(p), places = !items && numbered;
    if (numbered && !places)
        places = pl_assigned(p, pl_symbol_spelling(p, atom_symbol_current_id(name)), n);
    uint32_t first = places ? pl_new_fields(s, (uint32_t)n) : 0;
    for (size_t i = 1; places && i <= n; i++)
        term->expr.elems[i] = pl_field(s, &s->terms, first + i - 1);
    if (items) {
        for (size_t i = 1; i <= n; i++) {
            Atom *cons = pl_open_term(s, pl_scan_resolve(p, items));
            if (places)
                pl_into_place(p, term->expr.elems[i], cons->expr.elems[1]);
            else
                term->expr.elems[i] = pl_settle(p, cons->expr.elems[1]);
            items = cons->expr.elems[2];
        }
    } else if (!places)
        memcpy(term->expr.elems + 1, new_slots(s, n), n * sizeof(Atom *));
    return meet(p, x, atom_expr_builder_finish(&s->terms, term));
}
static bool list_cell(const Scan *s, const Atom *x) {
    return x->kind == ATOM_EXPR && x->expr.len == 3 && x->expr.elems[0]->kind == ATOM_SYMBOL &&
           atom_symbol_current_id(x->expr.elems[0]) == s->constructors.cell;
}
/* SWI-Prolog unifies the N parts of a term with the list Y one by one and
 * names the first rest of Y that is none. */
bool pl_gives_parts(Pl *p, Atom *const *items, size_t n, Atom *y) {
    Scan *s = p->run.scan;
    for (size_t i = 0; i <= n; ++i) {
        Atom *rest = pl_open_term(s, pl_scan_resolve(p, y));
        if (rest->kind == ATOM_VAR)
            return meet(p, rest, list(p, items + i, n - i));
        if (cetta_term_is_nil(rest, s->constructors))
            return i == n;
        if (!list_cell(s, rest))
            return pl_atom_type(p, "list", rest);
        if (i == n || !meet(p, rest->expr.elems[1], items[i]))
            return false;
        y = rest->expr.elems[2];
    }
    return true;
}
static bool univ(Pl *p, Atom *x, Atom *y) {
    Scan *s = p->run.scan;
    if (pl_swi(p)) {
        if (x->kind == ATOM_EXPR && x->expr.len > 1)
            return pl_gives_parts(p, x->expr.elems, x->expr.len, y);
        if (x->kind != ATOM_VAR)
            return pl_gives_parts(p, &x, 1, y);
        /* The name is judged before the rest of the list. */
        Atom *cell = pl_open_term(s, pl_scan_resolve(p, y));
        if (list_cell(s, cell) &&
            !cetta_term_is_nil(pl_scan_resolve(p, cell->expr.elems[2]), s->constructors)) {
            Atom *name = pl_open_term(s, pl_scan_resolve(p, cell->expr.elems[1]));
            if (name->kind == ATOM_VAR)
                return pl_instantiation(p);
            if (name->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", name);
        }
    }
    PlListWalk walk = pl_walk_list(y);
    PlListPart end = pl_list_end(p, &walk);
    if (end == PL_NO_LIST)
        return pl_atom_type(p, "list", y);
    bool partial = end == PL_LIST_OPEN;
    size_t n = walk.count;
    /* Traverse the original spine for construction. Applying the
     * substitution to the elements here would lose shared roots. */
    Atom *cell = n ? pl_open_term(s, pl_scan_resolve(p, y)) : NULL;
    Atom *first = n ? pl_open_term(s, pl_scan_resolve(p, cell->expr.elems[1])) : NULL;
    if (x->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        if (!n)
            return pl_atom_domain(p, "non_empty_list", y);
        return pl_construct(p, x, first, n - 1, cell->expr.elems[2]);
    }
    if (n && !partial) {
        if (n == 1 && pl_is_compound(s, first))
            return pl_atom_type(p, "atomic", first);
        if (n > 1 && first->kind != ATOM_VAR && first->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", first);
    }
    Atom *values = (x->kind == ATOM_EXPR && x->expr.len > 1) ? list(p, x->expr.elems, x->expr.len)
                                                             : list(p, &x, 1);
    return meet(p, y, values);
}
static bool functor_op(Pl *p, Atom *x, Atom *y, Atom *z) {
    Scan *s = p->run.scan;
    if (x->kind != ATOM_VAR) {
        bool compound = (x->kind == ATOM_EXPR && x->expr.len > 1);
        Atom *name = compound ? x->expr.elems[0] : x;
        return meet(p, y, name) &&
               meet(p, z, atom_int(&s->terms, compound ? x->expr.len - 1 : 0));
    }
    if (pl_swi(p) && y->kind != ATOM_VAR) {
        /* The name is judged first. */
        size_t n;
        if (pl_is_compound(s, y))
            return pl_atom_type(p, "atomic", y);
        if (!pl_count_argument(p, z, &n))
            return false;
        if (n != PL_ANY_COUNT)
            return pl_construct(p, x, y, n, NULL);
    }
    if (y->kind == ATOM_VAR || z->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (z->kind != ATOM_GROUNDED || z->ground.gkind != GV_INT)
        return pl_atom_type(p, "integer", z);
    if (z->ground.ival < 0)
        return pl_atom_domain(p, "not_less_than_zero", z);
    if (pl_is_compound(s, y))
        return pl_atom_type(p, "atomic", y);
    return pl_construct(p, x, y, z->ground.ival, NULL);
}
static bool argument(Pl *p, Atom *x, Atom *y, Atom **out) {
    bool swi = pl_swi(p);
    if (y->kind == ATOM_VAR || (x->kind == ATOM_VAR && !swi))
        return pl_instantiation(p);
    if (swi && !pl_is_compound(p->run.scan, y))
        return pl_atom_type(p, "compound", y);
    if (x->kind == ATOM_VAR) {
        /* SWI-Prolog tries every position. */
        p->run.scan->open_position = true;
        return false;
    }
    bool big = swi && x->kind == ATOM_GROUNDED && x->ground.gkind == GV_BIGINT;
    if (!big && (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT))
        return pl_atom_type(p, "integer", x);
    if (!pl_is_compound(p->run.scan, y))
        return pl_atom_type(p, "compound", y);
    int64_t i = big ? (*atom_bigint_cstr(x) == '-' ? -1 : 1) : x->ground.ival;
    if (i < 0)
        return pl_atom_domain(p, "not_less_than_zero", x);
    if (big || i == 0 || y->kind != ATOM_EXPR || (uint64_t)i >= y->expr.len)
        return false;
    *out = pl_settle(p, y->expr.elems[i]);
    return true;
}

static Atom *pl_order_symbol(Pl *p, Atom *a, Atom *b) {
    int cmp = pl_compare_active(p, a, b);
    Atom *symbol = atom_symbol(&p->run.scan->terms, cmp < 0 ? "<" : cmp > 0 ? ">" : "=");
    if (!symbol)
        pl_exhausted();
    return symbol;
}

/* A fresh local with a single definition can borrow its input directly.
 * The ordinary operation still handles aliases, tests and retries. */
static bool supply_locals(Pl *p, const Code *code, PlFrame *f) {
    Scan *s = p->run.scan;
    Atom **out = f->slots + code->supply.first;
    p->context = pl_name(code->term);
    p->context_arity = pl_arity(code->term);
    switch (code->supply.kind) {
    case PL_SUPPLY_LEFT:
    case PL_SUPPLY_RIGHT:
        *out = pl_input(p, code->term, f, code->supply.kind == PL_SUPPLY_LEFT);
        return true;
    case PL_SUPPLY_ORDER:
        *out = pl_order_symbol(p, pl_input(p, code->term, f, 1), pl_input(p, code->term, f, 2));
        return true;
    case PL_SUPPLY_FIELD: {
        Atom *i = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code->term, f, 0)));
        Atom *x = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code->term, f, 1)));
        return argument(p, i, x, out);
    }
    case PL_SUPPLY_FUNCTOR:
    case PL_SUPPLY_PARTS: {
        Atom *x = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code->term, f, 0)));
        if (x->kind == ATOM_VAR)
            return pl_instantiation(p);
        if (nullary(s, x))
            return pl_atom_domain(p, "compound_non_zero_arity", x);
        unsigned n = x->kind == ATOM_EXPR && x->expr.len > 1 ? x->expr.len - 1 : 0;
        out[0] = n ? x->expr.elems[0] : x;
        out[1] = code->supply.kind == PL_SUPPLY_FUNCTOR
                     ? atom_int(&s->terms, n)
                     : list(p, n ? x->expr.elems + 1 : NULL, n);
        if (!out[1])
            pl_exhausted();
        return true;
    }
    default: pl_exhausted();
    }
}

/* Comparing two leaves needs no pair inventory. The graph operation handles
 * constructors, rational roots and variables in their children. */
bool pl_identical(Pl *p, Atom *x, Atom *y) {
    Atom *a = x->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, x) : x;
    Atom *b = y->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, y) : y;
    if (a->kind != ATOM_EXPR && b->kind != ATOM_EXPR &&
        !atom_is_rational_value(a) && !atom_is_rational_value(b))
        return a == b || p->run.scan->equal(a, b);
    return comparison(p, a, b, false);
}

bool pl_run_primitive(Pl *p, const Code *code, PlFrame *f) {
    Term *t = code->term;
    if (code->op == IDENTICAL || code->op == DISTINCT) {
        p->context = pl_name(t);
        p->context_arity = 2;
        Atom *x = pl_input(p, code->term, f, 0), *y = pl_input(p, code->term, f, 1);
        return pl_identical(p, x, y) == (code->op == IDENTICAL);
    }
    if (code->supply.kind == PL_SUPPLY_TEST) {
        Scan *s = p->run.scan;
        Atom *v = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code->term, f, 0)));
        return (code->supply.accepted & (1u << pl_constructor_category(s, v))) != 0;
    }
    if (code->supply.kind > PL_SUPPLY_STANDARD && !f->slots[code->supply.first])
        return supply_locals(p, code, f);
    Atom *args[PL_CALL_ARITY];
    for (unsigned i = 0; i < pl_arity(t); ++i)
        args[i] = pl_input(p, code->term, f, i);
    if (code->supply.kind == PL_SUPPLY_STANDARD && code->signature)
        return pl_holds(p, &(PlCall){.signature = code->signature, .args = args});
    return pl_apply_term(p, pl_name(t), pl_arity(t), code->op, args);
}
/* A place belongs to one term. */
static bool same_places(Pl *p, const Atom *a, const Atom *b) {
    if (a->expr.len < 2 || a->expr.len != b->expr.len)
        return false;
    const Atom *v = a->expr.elems[1], *w = b->expr.elems[1];
    return pl_is_field(p->run.scan, v) && pl_is_field(p->run.scan, w) &&
           var_id_eq(v->var_id, w->var_id) &&
           atom_eq(a->expr.elems[0], b->expr.elems[0]) &&
           pl_assigned(p, pl_symbol_spelling(p, atom_symbol_current_id(a->expr.elems[0])), a->expr.len - 1);
}

typedef struct {
    Pl *p;
    PlEquation *items;
    size_t count, room;
} Unifier;
static bool note_equation(void *context, VarId v) {
    Unifier *u = context;
    PlEquation e = {.var = v, .value = pl_scan_image(u->p, v)};
    const Atom *end = pl_scan_resolve(u->p, e.value);
    if ((e.open = end->kind == ATOM_VAR))
        e.end = end->var_id;
    PUSH_TEMP(u->items, u->count, u->room, e);
    return true;
}
/* LEFT and RIGHT are not unified, and not just because they differ. With the
 * flag occurs_check at error the reason can be a cycle. That is raised if they
 * would unify but for cycles, of which the error names the last one. */
bool pl_not_unified(Pl *p, Atom *left, Atom *right, CettaUnifyStatus status) {
    if (status != CETTA_UNIFY_OCCURS)
        pl_exhausted();
    Scan *s = p->run.scan;
    ChoicePoint before = search_context_save(&s->search);
    ArenaMark scratch = arena_mark(&p->scratch);
    bool marked = s->marked;
    CettaUnifyCycle last = {0};
    CettaUnifyPolicy policy = pl_unification(s, CETTA_CYCLE_CLOSE, s->fields);
    policy.closed = &last;
    status = cetta_unify_compounds(&s->search, left, right, &policy);
    if (status != CETTA_UNIFY_OK && status != CETTA_UNIFY_MISMATCH)
        pl_exhausted();
    /* The term can lie in what is taken back now. */
    Atom *parts[2] = {NULL};
    if (status == CETTA_UNIFY_OK &&
        (!(parts[0] = atom_deep_copy(&p->scratch, last.variable)) ||
         !(parts[1] = atom_deep_copy(&p->scratch, last.term))))
        pl_exhausted();
    search_context_rollback(&s->search, before);
    s->marked = marked;
    if (parts[1]) {
        Atom *name = atom_symbol(&p->scratch, "occurs_check");
        Atom *error = name ? atom_expr3(&p->scratch, name, parts[0], parts[1]) : NULL;
        if (!error)
            pl_exhausted();
        pl_fault(p, pl_observe_term(p, NULL, pl_ordered_image(p, error)));
    }
    arena_reset(&p->scratch, scratch);
    return false;
}
/* What unifies X with Y. False if nothing does, with an error if that is one. */
bool pl_unifier(Pl *p, Atom *x, Atom *y, CettaCyclePolicy cycles, PlEquation **equations,
                size_t *count) {
    Scan *s = p->run.scan;
    BindingsBuilder *bb = search_context_builder(&s->search);
    ChoicePoint before = search_context_save(&s->search);
    BindingsBuilderWriteMark since = bindings_builder_write_mark(bb);
    Unifier u = {.p = p};
    /* From left to right, and of two free variables the younger is bound. */
    CettaUnifyPolicy policy = pl_unification(s, cycles, pl_assigns(p) ? s->fields : s->locals);
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, x, y, &policy);
    bool ok = status == CETTA_UNIFY_OK ||
              (status != CETTA_UNIFY_MISMATCH && pl_not_unified(p, x, y, status));
    if (ok && !bindings_builder_visit_bound_since(bb, since, note_equation, &u))
        pl_exhausted();
    /* The values can lie in what the unification built. */
    bindings_builder_rollback(bb, before.bindings_mark);
    for (size_t i = 0, j = u.count; i + 1 < j; ++i) {
        PlEquation e = u.items[i];
        u.items[i] = u.items[--j];
        u.items[j] = e;
    }
    /* A variable that waits is not the one to be bound to a plain one. */
    for (size_t i = 0; p->run.delays.service && i < u.count; ++i) {
        PlEquation *e = &u.items[i];
        if (!e->open || pl_waits_for(p, pl_scan_resolve(p, e->value)))
            continue;
        Atom *v = atom_var_with_literal(&s->terms, "_", e->var);
        if (!v)
            pl_exhausted();
        if (pl_waits_for(p, v))
            *e = (PlEquation){.var = e->end, .end = e->var, .open = true, .value = v};
    }
    *equations = u.items;
    *count = u.count;
    return ok;
}
/* The equations that make X and Y one, the latest first. Of two variables that
 * are given as such the first is the one that has a value. */
static bool unifiable(Pl *p, Atom *x, Atom *y, Atom *out) {
    Scan *s = p->run.scan;
    const Atom *a = pl_scan_resolve(p, x), *b = pl_scan_resolve(p, y);
    PlEquation *equations = NULL;
    size_t n = 0;
    bool plain = a->kind == ATOM_VAR || b->kind == ATOM_VAR;
    if ((!plain || p->cycles != CETTA_CYCLE_CLOSE) &&
        !pl_unifier(p, x, y, p->cycles, &equations, &n))
        return false;
    if (plain)
        n = a->kind != b->kind || !var_id_eq(a->var_id, b->var_id);
    Atom **items = pl_raw(&p->scratch, (n + 1) * sizeof(*items));
    Atom *equal = atom_symbol(&s->terms, "=");
    if (!equal)
        pl_exhausted();
    for (size_t i = 0; i < n; ++i) {
        Atom *sides[2] = {(Atom *)(a->kind == ATOM_VAR ? a : b), (Atom *)(a->kind == ATOM_VAR ? b : a)};
        if (!plain) {
            sides[0] = atom_var_with_literal(&s->terms, "_", equations[i].var);
            sides[1] = equations[i].value;
        }
        if (!sides[0])
            pl_exhausted();
        items[i] = pl_compose(p, equal, sides, 2);
    }
    return meet(p, out, list(p, items, n));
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
        return supply(p, x, y, op == CHECK_UNIFY ? CETTA_CYCLE_FAIL : p->cycles);
    if (op == REFUTE_UNIFY) {
        ChoicePoint before = search_context_save(&s->search);
        bool ok = meet(p, x, y);
        search_context_rollback(&s->search, before);
        return !ok && !p->error;
    }
    if (op == COPY_TERM || (*name == 'd' && !strcmp(name, "duplicate_term")))
        return meet(p, y, pl_copy_waiting(p, x, op != COPY_TERM));
    if (op == IDENTICAL || op == DISTINCT)
        return pl_identical(p, x, y) == (op == IDENTICAL);
    if (*name == '@') {
        int cmp = pl_compare_active(p, x, y);
        if (p->error)
            return false;
        if (name[1] == '<')
            return cmp < 0;
        if (name[1] == '=')
            return cmp <= 0;
        return name[2] == '=' ? cmp >= 0 : cmp > 0;
    }
    if (arity == 3 && !strcmp(name, "unifiable"))
        return unifiable(p, x, y, args[2]);
    if (arity == 3 && !strcmp(name, "compare")) {
        Atom *test = pl_scan_resolve(p, x);
        if (test->kind != ATOM_VAR) {
            if (test->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", test);
            if (!atom_is_symbol(test, "<") && !atom_is_symbol(test, "=") &&
                !atom_is_symbol(test, ">"))
                return pl_atom_domain(p, "order", test);
        }
        Atom *order = pl_order_symbol(p, y, args[2]);
        return !p->error && meet(p, x, order);
    }
    if (arity == 2 && (!strcmp(name, "sort") || !strcmp(name, "keysort") || !strcmp(name, "msort")))
        return sorted(p, x, y, *name == 'k', *name == 's');
    if (op == CALL && (!strcmp(name, "=@=") || !strcmp(name, "\\=@=")))
        return variants(p, x, y) == (*name == '=');
    if (op == CALL && !strcmp(name, "variant_hash")) {
        uint32_t hash = term_graph_variant_hash(pl_ordered_image(p, x), s->constructors, atom_hash);
        return meet(p, y, atom_int(&s->terms, hash));
    }
    if (!strcmp(name, "subsumes_term"))
        return pl_subsumes(p, x, y);
    if (!strcmp(name, "same_term")) {
        Atom *a = pl_scan_resolve(p, x), *b = pl_scan_resolve(p, y);
        return a == b || (cetta_term_is_nil(a, s->constructors) && cetta_term_is_nil(b, s->constructors)) ||
               (a->kind == ATOM_EXPR && b->kind == ATOM_EXPR ? same_places(p, a, b) :
                          a->kind != ATOM_EXPR && b->kind != ATOM_EXPR &&
                              pl_identical(p, a, b));
    }
    if (!strcmp(name, "term_variables")) {
        if (!pl_list_output(p, y))
            return false;
        /* A cycle's closing edge can decide the first occurrence. In a
         * finite substitution the left-to-right walk follows bindings
         * in place, without building the substituted term. */
        Atom *root = pl_scan_resolve(p, x);
        PlFrame *vars = s->marked || atom_structural_has_rational(root)
                            ? pl_variable_frame(s, pl_ordered_image(p, root))
                            : variable_frame(s, root, p);
        return meet(p, y, list(p, vars->slots, vars->count));
    }
    Atom *a = pl_open_term(s, pl_scan_resolve(p, x));
    if ((!strcmp(name, "functor") || !strcmp(name, "=..")) && nullary(s, a))
        return pl_atom_domain(p, "compound_non_zero_arity", a);
    if (arity == 2)
        return univ(p, a, y);
    Atom *b = pl_open_term(s, pl_scan_resolve(p, y));
    if (!strcmp(name, "arg")) {
        Atom *field;
        return argument(p, a, b, &field) && meet(p, args[2], field);
    }
    return functor_op(p, a, b, pl_open_term(s, pl_scan_resolve(p, args[2])));
}
