/* Canonical source atoms are data. Only an outer (run TERM) can
 * introduce the evaluation marker. No process-local identity, activated
 * variable or authority crosses this boundary. */
typedef struct {
    AtomId tree;
    size_t start, size, next;
} CanonFrame;

typedef struct {
    TermUniverse *u;
    Ground *ground;
    AtomId *variables, *children;
    CanonFrame *stack;
    size_t vars, var_cap, child_cap, frame_cap;
} Canon;

static bool canon_name(TermUniverse *u, AtomId id, const char *name) {
    if (tu_kind(u, id) != ATOM_SYMBOL) return false;
    SymbolId key = tu_sym(u, id);
    size_t n = strlen(name);
    return symbol_len(g_symbols, key) == n && !memcmp(symbol_bytes(g_symbols, key), name, n);
}

static void *canon_room(void *items, size_t *cap, size_t n, size_t width) {
    if (n <= *cap) return items;
    if (n > SIZE_MAX / 2 / width) return NULL;
    size_t size = n < 16 ? 32 : 2 * n;
    void *p = realloc(items, size * width);
    if (p) *cap = size;
    return p;
}

static AtomId canon_leaf(Canon *c, AtomId tree, AtomId tag, size_t width) {
    TermUniverse *u = c->u;
    bool var = canon_name(u, tag, "var");
    if (width != (var ? 3u : 2u)) return CETTA_ATOM_ID_NONE;
    AtomId payload = tu_child(u, tree, 1);
    if (tu_kind(u, payload) != ATOM_GROUNDED || tu_ground_kind(u, payload) != GV_STRING)
        return CETTA_ATOM_ID_NONE;
    if (canon_name(u, tag, "str")) return payload;
    const char *b = tu_string_cstr(u, payload);
    size_t n = tu_string_len(u, payload);
    if (!b || !n || n > UINT32_MAX || memchr(b, 0, n)) return CETTA_ATOM_ID_NONE;
    if (canon_name(u, tag, "gnd")) {
        AtomId id = ground_word(c->ground, (const uint8_t *)b, n);
        return id != CETTA_ATOM_ID_NONE && tu_kind(u, id) == ATOM_GROUNDED &&
            tu_ground_kind(u, id) != GV_STRING ? id : CETTA_ATOM_ID_NONE;
    }
    if (!var && !canon_name(u, tag, "sym")) return CETTA_ATOM_ID_NONE;
    SymbolId name = symbol_intern_bytes(g_symbols, (const uint8_t *)b, (uint32_t)n);
    if (name == SYMBOL_ID_NONE) return CETTA_ATOM_ID_NONE;
    if (!var) return tu_intern_symbol(u, name);

    AtomId number = tu_child(u, tree, 2);
    if (tu_kind(u, number) != ATOM_GROUNDED || tu_ground_kind(u, number) != GV_INT ||
        tu_int(u, number) < 0 || (uint64_t)tu_int(u, number) > c->vars) return CETTA_ATOM_ID_NONE;
    size_t i = (size_t)tu_int(u, number);
    if (i < c->vars)
        return tu_sym(u, c->variables[i]) == name ? c->variables[i] : CETTA_ATOM_ID_NONE;
    AtomId *vs = canon_room(c->variables, &c->var_cap, i + 1, sizeof *vs);
    if (!vs) return CETTA_ATOM_ID_NONE;
    c->variables = vs;
    VarId id;
    if (!fresh_var_id_try(&id)) return CETTA_ATOM_ID_NONE;
    return vs[c->vars++] = tu_intern_var(u, name, id);
}

static AtomId canon_term(Canon *c, AtomId tree) {
    TermUniverse *u = c->u;
    size_t top = 0, used = 0;
    c->vars = 0;
    for (;;) {
        if (tu_kind(u, tree) != ATOM_EXPR || tu_arity(u, tree) > SIZE_MAX - used)
            return CETTA_ATOM_ID_NONE;
        size_t len = (size_t)tu_arity(u, tree);
        AtomId first = len ? tu_child(u, tree, 0) : CETTA_ATOM_ID_NONE;
        if (len && tu_kind(u, first) == ATOM_EXPR) {
            CanonFrame *stack = canon_room(c->stack, &c->frame_cap, top + 1, sizeof *stack);
            if (!stack) return CETTA_ATOM_ID_NONE;
            c->stack = stack;
            AtomId *ids = canon_room(c->children, &c->child_cap, used + len, sizeof *ids);
            if (!ids) return CETTA_ATOM_ID_NONE;
            c->children = ids;
            stack[top++] = (CanonFrame){tree, used, len, 0};
            used += len;
            tree = first;
            continue;
        }
        AtomId done = len ? canon_leaf(c, tree, first, len) : tu_expr_from_ids(u, NULL, 0);
        for (;;) {
            if (!top || done == CETTA_ATOM_ID_NONE) return done;
            CanonFrame *parent = &c->stack[top - 1];
            c->children[parent->start + parent->next++] = done;
            if (parent->next < parent->size) {
                tree = tu_child(u, parent->tree, parent->next);
                break;
            }
            --top;
            used = parent->start;
            done = ground_expression(c->ground, c->children + used, parent->size);
        }
    }
}

int gslt_presentation_v1_read_canonical(GSLTPresentationGroundingKindV1 grounding,
    const char *text, size_t len, TermUniverse *u, AtomId **out, char *error, size_t size) {
    AtomId *source = NULL;
    *out = NULL;
    int count = gslt_presentation_v1_read_ids(gslt_presentation_v1_find("sexpr"),
        grounding, text, len, u, &source, error, size);
    if (count < 0) return -1;
    if (!count) { free(source); return 0; }
    Ground g;
    if (count > INT_MAX / 2 || (size_t)count > SIZE_MAX / 2 / sizeof *source ||
        !ground_open(&g, grounding, u)) {
        free(source);
        set_error(error, size, "canonical document exceeds reader capacity");
        return -1;
    }
    Canon c = {.u = u, .ground = &g};
    AtomId *ids = malloc((size_t)count * 2 * sizeof *ids);
    int n = 0, i = 0;
    for (; ids && i < count; ++i) {
        if (!ground_begin(&g)) break;
        AtomId tree = source[i];
        bool run = tu_kind(u, tree) == ATOM_EXPR && tu_arity(u, tree) == 2 &&
            canon_name(u, tu_child(u, tree, 0), "run");
        if (run) {
            ids[n] = ground_word(&g, (const uint8_t *)"!", 1);
            if (ids[n++] == CETTA_ATOM_ID_NONE) break;
            tree = tu_child(u, tree, 1);
        }
        AtomId term = canon_term(&c, tree);
        if (term == CETTA_ATOM_ID_NONE || (!run && canon_name(u, term, "!"))) break;
        ids[n++] = term;
    }
    ground_close(&g);
    free(c.stack); free(c.variables); free(c.children); free(source);
    if (i != count) {
        free(ids);
        set_error(error, size, "invalid canonical source or capacity at statement %d", i + 1);
        return -1;
    }
    *out = ids;
    return n;
}
