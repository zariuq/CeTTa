/* Lower-bound guards with constant multiset effects. A negative net
 * contribution is counted once per event, even when a port takes or
 * returns several occurrences. The extra stock required by one event
 * is its common take/return part. See JointRound.Resources.packet_iff.
 *
 * Only the free, ground constructor fragment is recognized here. The
 * execution witness still comes from the scoped Transform engine. */
typedef struct RelayStock {
    Atom *key;
    uint64_t have, loss, loan;
    uint64_t take, make;
    CettaExprIndex marker;
    struct RelayStock *bucket, *changed;
} RelayStock;

typedef struct {
    RelayStock **slots;
    size_t mask;
} RelayStockIndex;

static bool relay_stock_name(Atom *x) {
    if (!x || x->kind != ATOM_SYMBOL) return false;
    const unsigned char *s = (const unsigned char *)atom_name_cstr(x);
    if (!s || !((*s >= 'a' && *s <= 'z') || (*s >= 'A' && *s <= 'Z'))) return false;
    for (; *s; ++s) {
        if ((*s >= 'a' && *s <= 'z') || (*s >= 'A' && *s <= 'Z') ||
            (*s >= '0' && *s <= '9') || *s == '_' || *s == '-') continue;
        return false;
    }
    return true;
}

static bool relay_not_ground_constructor(const Atom *x, void *unused) {
    (void)unused;
    if (x->kind == ATOM_GROUNDED) return x->ground.gkind != GV_INT;
    if (x->kind == ATOM_SYMBOL) return !relay_stock_name((Atom *)x);
    if (x->kind != ATOM_EXPR || !x->expr.len) return true;
    Atom *head = x->expr.elems[0];
    if (!relay_stock_name(head)) return true;
    /* Constructor heads are capitalized; reserve lower-case heads for
     * variable, binder and collection syntax in the common grammar. */
    unsigned char c = (unsigned char)atom_name_cstr(head)[0];
    return c < 'A' || c > 'Z';
}

static bool relay_ground_constructor(Atom *x) {
    bool done = false;
    return !atom_graph_any_checked(x, relay_not_ground_constructor, NULL, NULL, SIZE_MAX, &done)
        && done;
}

static RelayStock *relay_balance(TmMachine *m, RelayStockIndex *index, Atom *key) {
    size_t slot = atom_hash(key) & index->mask;
    RelayStock *row = index->slots[slot];
    for (; row; row = row->bucket) if (atom_eq(row->key, key)) return row;
    row = work(m, sizeof *row);
    if (row) {
        row->key = key;
        row->bucket = index->slots[slot];
        index->slots[slot] = row;
    }
    return row;
}

static bool relay_stock_action(TmMachine *m, RelayStockIndex *index, RelayGrant *grant,
                               CettaExprIndex marker, bool *recognized) {
    Atom *forms = grant->rule->expr.elems[1];
    if (forms->expr.len != 2) return true;
    Atom *step = forms->expr.elems[0], *r = forms->expr.elems[1];
    if (!relay_tagged(step, "step") || step->expr.len != 2 || !tm_named(step->expr.elems[1], "one") ||
        !relay_tagged(r, "rule") || r->expr.len < 3 || !relay_stock_name(r->expr.elems[1])) return true;
    RelayStock *changed = NULL;
    for (CettaExprIndex i = 2; i < r->expr.len; ++i) {
        Atom *port = r->expr.elems[i];
        bool make = relay_tagged(port, "make");
        if (!make && !relay_tagged(port, "take")) return true;
        for (CettaExprIndex j = 1; j < port->expr.len; ++j) {
            Atom *resource = port->expr.elems[j];
            if (!relay_ground_constructor(resource)) return true;
            RelayStock *row = relay_balance(m, index, resource);
            if (!row) return false;
            if (row->marker != marker) {
                row->marker = marker;
                row->changed = changed;
                changed = row;
                row->take = row->make = 0;
            }
            uint64_t *field = make ? &row->make : &row->take;
            if (*field == UINT64_MAX) return true;
            ++*field;
        }
    }
    for (RelayStock *p = changed; p; p = p->changed) {
        uint64_t loan = p->take < p->make ? p->take : p->make;
        if (p->loan < loan) p->loan = loan;
        uint64_t loss = p->take - loan;
        if (loss > UINT64_MAX - p->loss) return true;
        p->loss += loss;
    }
    *recognized = true;
    return true;
}

/* Return the witness chosen by the ordinary engine. A derivation budget
 * refusal, or a mismatch with the fragment, never authorizes a write. */
static Atom *relay_witness(TmMachine *m, SpaceReadToken version, RelayGrant **grants,
                            Atom *members, Atom *facts) {
    Arena scratch[2];
    if (!arena_try_init_detached(&scratch[0])) return NULL;
    if (!arena_try_init_detached(&scratch[1])) { arena_free(&scratch[0]); return NULL; }
    ArenaMark mark[] = {arena_mark(&scratch[0]), arena_mark(&scratch[1])};
    Arena *a = &m->arena;
    Atom *answer = NULL;
    CettaExprLen n = members->expr.len;
    for (CettaExprIndex i = 0; i < n; ++i) {
        if (eval_native_interrupted()) {
            m->episode.completion = tm_capacity_failed() ?
                CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
            break;
        }
        Arena *temp = &scratch[i & 1];
        arena_reset(temp, mark[i & 1]);
        CettaExprLen count;
        Atom *rows = relay_step(m, temp, grants[i], facts, &count);
        if (!rows) break;
        if (count != 1) {
            answer = count ? atom_symbol(a, "outside-fragment") : atom_deep_copy(a, rows);
            break;
        }

        Atom *next = rows->expr.elems[1];
        if (i + 1 == n) {
            next = atom_deep_copy(a, next);
            Atom *cost = atom_expr2(a, atom_symbol(a, "cover"), atom_int(a, (int64_t)n));
            Atom *view = relay_project(m, next, grants, n);
            Atom *receipt = view && cost ? atom_expr3(a, atom_symbol(a, "Round"), cost, view) : NULL;
            if (receipt) answer = relay_transition(m, version, 0, next, members, receipt);
        } else {
            facts = atom_expr(temp, next->expr.elems + 1, next->expr.len - 1);
            if (!facts) break;
        }
    }
    arena_free(&scratch[1]);
    arena_free(&scratch[0]);
    return answer;
}

static Atom *relay_cover(TmMachine *m, Space *space, RelayGrant **grants, Atom *members, uint64_t limit) {
    if (!relay_guest_allowed(m)) return NULL;
    Arena *a = &m->arena;
    CettaExprLen n = members->expr.len;
    if (n > limit) return atom_symbol(a, "edge-budget");
    SpaceReadToken version = space_read_token(space);
    Atom *facts = relay_facts(m, space);
    if (!facts) return NULL;
    size_t slots = 16;
    while (slots < facts->expr.len || slots < n) {
        if (slots > SIZE_MAX / 2 / sizeof(RelayStock *)) return NULL;
        slots *= 2;
    }
    RelayStockIndex index = {work(m, slots * sizeof(RelayStock *)), slots - 1};
    if (!index.slots) return NULL;
    for (CettaExprIndex i = 0; i < facts->expr.len; ++i) {
        Atom *fact = facts->expr.elems[i];
        if (!relay_ground_constructor(fact)) return atom_symbol(a, "outside-fragment");
        RelayStock *p = relay_balance(m, &index, fact);
        if (!p) return NULL;
        ++p->have;
    }
    for (CettaExprIndex i = 0; i < n; ++i) {
        bool recognized = false;
        if (!relay_stock_action(m, &index, grants[i], i + 1, &recognized)) return NULL;
        if (!recognized) return atom_symbol(a, "outside-fragment");
    }
    for (size_t i = 0; i < slots; ++i) {
        for (RelayStock *p = index.slots[i]; p; p = p->bucket) {
            if (p->have < p->loss || p->have - p->loss < p->loan)
                return atom_expr2(a, atom_symbol(a, "Shortage"), p->key);
        }
    }
    return relay_witness(m, version, grants, members, facts);
}
