/* Whole problems against enumeration: relations between expressions over a few
 * variables, posted in any order, searched, joined, copied, and written as terms
 * and read again. Then laws that chase each other, with an eye on the memory. */
#include "integer_laws.h"
static long looks = 0;
static CettaLawSays counted_look(CettaLawTurn *t) {
    ++looks;
    return cetta_law_look(t);
}
#define cetta_law_look counted_look
#include "../src/delay_service.c"
#undef cetta_law_look
#include "symbol.h"

#include <stdio.h>

static int failures = 0;
static bool shows = false;
static char where[64];
#define CHECK(cond, what) do { \
    if (!(cond) && failures++ < 12) \
        fprintf(stderr, "FAIL: %s (line %d) %s\n", what, __LINE__, where); \
} while (0)

enum { VARS = 4, LOW = -2, HIGH = 5, WIDTH = HIGH - LOW + 1, MOST_LAWS = 5, MOST_SOLUTIONS = 4096 };
static Arena arena;
static CettaIntegers n = {&arena, false};
static uint32_t seed;
static uint32_t below(uint32_t limit) {
    seed = seed * 1103515245u + 12345u;
    return (seed >> 16) % limit;
}
static int between(int low, int high) {
    return low + (int)below((uint32_t)(high - low + 1));
}

/* ---- Terms ---- */

static uint64_t names_given;
/* The variable that stands for each one now, also for those that the laws need. */
enum { NAMES = 1024 };
static Atom *bound_to[NAMES + 1]; /* or its value */
static Atom *variable(VarId id) {
    char name[24];
    snprintf(name, sizeof(name), "x%u", (unsigned)id.base);
    return atom_var_with_id(&arena, name, id);
}
static Atom *open_term(void *context, Atom *a) {
    (void)context;
    while (a->kind == ATOM_VAR && bound_to[a->var_id.base])
        a = bound_to[a->var_id.base];
    return a;
}
static Atom *fresh_name(void *context) {
    (void)context;
    CHECK(names_given < NAMES, "there are names enough");
    return variable(var_id_from_base(++names_given));
}
static Atom *apply(void *context, const char *name, Atom *const *args, size_t count) {
    (void)context;
    Atom *parts[3] = {atom_symbol(&arena, name), args[0], count > 1 ? args[1] : NULL};
    return atom_expr(&arena, parts, (CettaExprLen)count + 1);
}
static const CettaLawTerms terms = {NULL, open_term, fresh_name, apply, false};

/* An expression as a small tree, so that it can be valued as often as needed. */
typedef struct {
    char op; /* 'x' a variable, 'k' a number, or the operation */
    int k, left, right;
} Node;
typedef struct {
    Node node[24];
    int count, left, right;
    CettaRelation relation;
} Relation;
static int random_node(Relation *r, int depth) {
    int at = r->count++;
    if (!depth || !below(3)) {
        r->node[at] = below(4) ? (Node){'x', (int)below(VARS), 0, 0} : (Node){'k', between(-3, 6), 0, 0};
        return at;
    }
    static const char operations[] = "++--**mMa/%";
    char op = operations[below(sizeof(operations) - 1u)];
    int left = random_node(r, depth - 1), right = op == 'a' ? left : random_node(r, depth - 1);
    r->node[at] = (Node){op, 0, left, right};
    return at;
}
static void random_relation(Relation *r) {
    r->count = 0;
    r->relation = below(3) ? below(6) : CETTA_EQUAL;
    r->left = random_node(r, 2);
    r->right = random_node(r, below(2));
}
static bool value_at(const Relation *r, int at, const int *x, long *value) {
    const Node *a = &r->node[at];
    long l = 0, m = 0;
    if (a->op == 'x' || a->op == 'k') {
        *value = a->op == 'x' ? x[a->k] : a->k;
        return true;
    }
    if (!value_at(r, a->left, x, &l) || (a->op != 'a' && !value_at(r, a->right, x, &m)))
        return false;
    switch (a->op) {
    case '+': *value = l + m; return true;
    case '-': *value = l - m; return true;
    case '*': *value = l * m; return true;
    case 'm': *value = l < m ? l : m; return true;
    case 'M': *value = l > m ? l : m; return true;
    case 'a': *value = l < 0 ? -l : l; return true;
    case '/': *value = m ? l / m : 0; return m;
    default: *value = m ? ((l % m) + m) % m : 0; return m;
    }
}
static bool holds(const Relation *r, const int *x) {
    long a, b;
    if (!value_at(r, r->left, x, &a) || !value_at(r, r->right, x, &b))
        return false;
    switch (r->relation) {
    case CETTA_EQUAL: return a == b;
    case CETTA_DIFFERENT: return a != b;
    case CETTA_UP_TO: return a <= b;
    case CETTA_BELOW: return a < b;
    case CETTA_FROM: return a >= b;
    case CETTA_ABOVE: return a > b;
    }
    return false;
}
static Atom *as_term(const Relation *r, int at) {
    const Node *a = &r->node[at];
    if (a->op == 'x')
        return variable(var_id_from_base(1u + (unsigned)a->k));
    if (a->op == 'k')
        return atom_int(&arena, a->k);
    const char *name = a->op == '+' ? "+" : a->op == '-' ? "-" : a->op == '*' ? "*" : a->op == 'm' ? "min"
                       : a->op == 'M' ? "max" : a->op == 'a' ? "abs" : a->op == '/' ? "//" : "mod";
    Atom *args[2] = {as_term(r, a->left), a->op == 'a' ? NULL : as_term(r, a->right)};
    return apply(NULL, name, args, a->op == 'a' ? 1 : 2);
}

/* ---- A client that binds what is found ---- */

/* A run can come in slices. */
static CettaSettled go_on(CettaDelayService *s, CettaDelayMark mark, CettaSettled said) {
    while (!said && cetta_delay_is_pending(s)) {
        long before = looks;
        said = cetta_delay_settle(s, mark);
        CHECK(!s->slice || looks - before <= (long)s->slice, "a slice has its end");
    }
    return said;
}
/* A cell can have its turn in two parts, with other goals in between. */
static CettaSettled meet(CettaDelayService *s, CettaDelayMark mark, VarId var, const Atom *value) {
    if (value->kind == ATOM_VAR || below(4))
        return cetta_delay_meet(s, mark, var, value);
    CettaSettled said = cetta_delay_note(s, mark, var, value);
    CHECK(!cetta_delay_is_pending(s) && !cetta_delay_has_woken(s), "nobody hears of what is noted");
    return said ? said : cetta_delay_announce(s, mark, below(2) ? var : VAR_ID_NONE);
}
static CettaSettled bind(CettaDelayService *s, CettaDelayMark mark, VarId var, Atom *value) {
    CettaDelayGoal goal;
    bound_to[var.base] = value;
    CHECK(cetta_delay_bound(s, mark, var, value), "bind");
    while (cetta_delay_take_woken(s, mark, &goal)) {
        CHECK(goal.client == CETTA_DELAY_CLIENT_SET, "only cells wait here");
        CettaSettled said = go_on(s, mark, meet(s, mark, goal.vars[0], value));
        if (said)
            return said;
    }
    return CETTA_SETTLED;
}
static void has_room(const CettaDelayService *s) {
    CHECK(s->log_cap - s->log_len >= (s->found.len - s->found.head) / 2u, "there is room to take all that was found");
}
static CettaSettled bind_found(CettaDelayService *s, CettaDelayMark mark) {
    CettaDelayFound found;
    CettaSettled said = CETTA_SETTLED;
    while (!said && (has_room(s), cetta_delay_take_found(s, mark, &found)))
        said = bind(s, mark, found.var, found.same ? variable(found.other) : cetta_end_atom(&n, found.value));
    return said;
}
static CettaSettled post(CettaDelayService *s, CettaDelayMark mark, const Relation *r) {
    Atom *culprit;
    CettaSettled said = cetta_delay_post(s, mark, &terms, r->relation, as_term(r, r->left), as_term(r, r->right), &culprit);
    said = go_on(s, mark, said);
    return said ? said : bind_found(s, mark);
}
static VarId fresh_variable(void *client) {
    return fresh_name(client)->var_id;
}
static CettaSettled post_formula(CettaDelayService *s, CettaDelayMark mark, Atom *formula) {
    CettaReading reading;
    Atom *culprit;
    cetta_delay_set_client(s, fresh_variable, NULL);
    CettaReadSays says = cetta_formula_read(&n, &terms, formula, &reading, &culprit);
    /* The last variable can have another value than 0 and 1 by now. */
    if (says == CETTA_READ_NO_FORMULA && culprit->kind != ATOM_EXPR)
        return CETTA_CONTRADICTION;
    CHECK(says == CETTA_READ, "a formula is read");
    CettaSettled said = go_on(s, mark, cetta_delay_enter(s, mark, &reading));
    return said ? said : bind_found(s, mark);
}
static CettaSettled tell(CettaDelayService *s, CettaDelayMark mark, int v, int low, int high) {
    Atom *a = open_term(NULL, variable(var_id_from_base(1u + (unsigned)v)));
    CettaEnd value;
    if (cetta_end_read(a, &value))
        return cetta_end_less(value, cetta_small(low)) || cetta_end_less(cetta_small(high), value) ? CETTA_CONTRADICTION : CETTA_SETTLED;
    /* The client can bind a variable itself. */
    CettaSettled said = low == high && below(2) ? bind(s, mark, a->var_id, atom_int(&arena, low))
        : cetta_delay_tell(s, mark, a->var_id, cetta_set_interval(&n, cetta_small(low), cetta_small(high)));
    said = go_on(s, mark, said);
    return said ? said : bind_found(s, mark);
}
static const CettaIntegerSet *known(const CettaDelayService *s, int v) {
    Atom *a = open_term(NULL, variable(var_id_from_base(1u + (unsigned)v)));
    CettaEnd value;
    if (cetta_end_read(a, &value))
        return cetta_set_interval(&n, value, value);
    const CettaIntegerSet *set = cetta_delay_known(s, a->var_id);
    return set ? set : cetta_all_integers;
}
static void nobody_is_bound(void) {
    memset(bound_to, 0, sizeof(bound_to));
}

typedef struct {
    int x[MOST_SOLUTIONS][VARS], count;
} Solutions;
/* The solutions of the whole problem, and what each variable was before the
 * changes at each mark. The search begins at the mark 2. */
static const Solutions *whole;
static Atom *names_at[VARS + 3][NAMES + 1];
static bool moves;
static long moved = 0, valued = 0;
static Atom *named(Atom *const *names, VarId id) {
    while (names[id.base] && names[id.base]->kind == ATOM_VAR)
        id = names[id.base]->var_id;
    return names[id.base] ? names[id.base] : variable(id);
}
/* What has a value under these names needs no name. */
static bool keep_open(void *names, size_t index, CettaDelayGoal *goal, uint32_t first, uint32_t last) {
    (void)index; (void)first; (void)last;
    size_t values = 0;
    for (size_t i = 0; i < goal->var_len; ++i)
        if (named(names, goal->vars[i])->kind != ATOM_VAR) {
            goal->vars[i] = VAR_ID_NONE;
            values++;
        }
    valued += goal->client == CETTA_DELAY_CLIENT_LAW && values;
    return goal->client == CETTA_DELAY_CLIENT_LAW || !values;
}
static bool agrees(const int *x, Atom *const *names) {
    CettaEnd value;
    for (unsigned v = 0; v < VARS; ++v) {
        Atom *a = named(names, var_id_from_base(1u + v));
        if (cetta_end_read(a, &value) && value != cetta_small(x[v]))
            return false;
        for (unsigned w = 0; w < v; ++w)
            if (a->kind == ATOM_VAR && var_id_eq(a->var_id, named(names, var_id_from_base(1u + w))->var_id) && x[v] != x[w])
                return false;
    }
    return true;
}
/* Each place of a law has the name of its cell. */
static bool has_names(void *context, const CettaDelayGoal *goal) {
    const CettaDelayService *t = context;
    bool law = goal->client == CETTA_DELAY_CLIENT_LAW;
    CHECK(!law || goal->var_len == goal->law->law.count, "a law has as many names as places");
    for (size_t i = 0; law && i < goal->var_len; ++i)
        CHECK(cetta_delay_known(t, goal->vars[i]) == t->goals[goal->law->cells[i]].goal.set, "a place has the name of its cell");
    return true;
}
static void search(CettaDelayService *s, CettaDelayMark mark, Solutions *all);
/* The search goes on in another service: a copy without a history, or one with
 * the states from some mark on, in which it can still go back to the first. */
static void search_elsewhere(CettaDelayService *s, CettaDelayMark mark, Solutions *all) {
    static Solutions again;
    CettaDelayMark marks[VARS + 2], from = 1u + (CettaDelayMark)below((int)mark - 1);
    uint32_t count = 0;
    for (CettaDelayMark i = from; i < mark; ++i)
        marks[count++] = i;
    bool history = below(2);
    Atom *names[NAMES + 1];
    memcpy(names, names_at[from + 1u], sizeof(names));
    CettaDelayService *t = history ? cetta_delay_service_project(s, marks, count, keep_open, names)
                                   : cetta_delay_service_clone(s);
    CHECK(t, "move the search");
    cetta_delay_visit_live(t, has_names, t);
    moves = false;
    search(t, history ? count + 1u : mark, all);
    if (history) {
        memcpy(bound_to, names, sizeof(bound_to));
        cetta_delay_rollback(t, 1);
        again.count = 0;
        search(t, 2, &again);
        int at = 0;
        for (int i = 0; i < whole->count; ++i)
            if (agrees(whole->x[i], names)) {
                CHECK(at < again.count && !memcmp(again.x[at], whole->x[i], sizeof(again.x[0])),
                      "a moved history leads back to its first state");
                at++;
            }
        CHECK(at == again.count, "and to nothing else");
    }
    moves = true;
    moved++;
    cetta_delay_service_free(t);
}
static bool show_goal(void *service, const CettaDelayGoal *goal) {
    atom_print(cetta_delay_statement(service, goal, &n, &terms), stdout);
    puts("  waits");
    return true;
}
/* All solutions one after the other: the first open variable gets its values
 * from below. */
static void search(CettaDelayService *s, CettaDelayMark mark, Solutions *all) {
    if (moves)
        memcpy(names_at[mark], bound_to, sizeof(bound_to));
    if (moves && !below(40)) {
        search_elsewhere(s, mark, all);
        return;
    }
    int v = 0;
    while (v < VARS && cetta_set_is_single(known(s, v)))
        ++v;
    if (v == VARS) {
        CHECK(!s->suspended, "nothing waits when all is decided");
        if (s->suspended && shows)
            cetta_delay_visit_live(s, show_goal, s);
        for (int i = 0; i < VARS && all->count < MOST_SOLUTIONS; ++i)
            all->x[all->count][i] = (int)(cetta_set_low(known(s, i)) / 2);
        all->count++;
        return;
    }
    Atom *names[NAMES + 1];
    memcpy(names, bound_to, sizeof(names));
    size_t bytes = cetta_delay_service_bytes(s);
    uint64_t given = names_given;
    CettaEnd value = CETTA_INF;
    while ((value = cetta_set_above(&n, known(s, v), value)) != CETTA_SUP) {
        if (!tell(s, mark, v, (int)(value / 2), (int)(value / 2)))
            search(s, mark + 1u, all);
        cetta_delay_rollback(s, mark);
        memcpy(bound_to, names, sizeof(names));
        names_given = given;
        CHECK(cetta_delay_service_bytes(s) == bytes, "going back gives the memory back");
    }
}
static void same_solutions(CettaDelayService *s, CettaDelayMark mark, const Solutions *right, const char *what) {
    static Solutions found;
    found.count = 0;
    whole = right;
    moves = right->count <= MOST_SOLUTIONS;
    search(s, mark, &found);
    moves = false;
    CHECK(found.count == right->count, what);
    if (shows && found.count != right->count)
        printf("found %d of %d\n", found.count, right->count);
    for (int i = 0; i < right->count && found.count == right->count; ++i)
        CHECK(!memcmp(found.x[i], right->x[i], sizeof(found.x[i])), what);
}

typedef struct {
    CettaDelayService *to;
    const CettaDelayService *from;
    CettaSettled said;
} Handing;
static bool laws_on(void *context, const CettaDelayGoal *goal);
/* What waits in one service is written as terms and read by another. */
static bool hand_on(void *context, const CettaDelayGoal *goal) {
    Handing *h = context;
    if (h->said)
        return true;
    if (goal->client == CETTA_DELAY_CLIENT_LAW &&
        (goal->law->law.kind == CETTA_LAW_DISTINCT || goal->law->law.kind == CETTA_LAW_TABLE))
        return laws_on(context, goal);
    Atom *t = cetta_delay_statement(h->from, goal, &n, &terms), *culprit;
    CettaRelation relation;
    const CettaIntegerSet *set;
    if (goal->client == CETTA_DELAY_CLIENT_SET) {
        CHECK(cetta_set_read(&n, &terms, t->expr.elems[2], &set, &culprit) == CETTA_READ, "a set is read again");
        h->said = cetta_delay_tell(h->to, 1, goal->vars[0], set);
    } else if (goal->law->law.kind == CETTA_LAW_FORMULA)
        h->said = post_formula(h->to, 1, t);
    else {
        CHECK(cetta_law_relation(symbol_bytes(g_symbols, atom_symbol_current_id(t->expr.elems[0])), &relation), "a law is a relation");
        h->said = cetta_delay_post(h->to, 1, &terms, relation, t->expr.elems[1], t->expr.elems[2], &culprit);
    }
    CHECK(h->said <= CETTA_CONTRADICTION, "what was written can be read");
    return true;
}

/* The same as data: cells first, then the laws, which are at rest there. */
static bool cells_on(void *context, const CettaDelayGoal *goal) {
    Handing *h = context;
    if (goal->client == CETTA_DELAY_CLIENT_SET && !cetta_delay_adds_nothing(h->from, goal))
        h->said = h->said ? h->said : cetta_delay_tell(h->to, 1, goal->vars[0], goal->set);
    return true;
}
static bool laws_on(void *context, const CettaDelayGoal *goal) {
    Handing *h = context;
    if (goal->client != CETTA_DELAY_CLIENT_LAW)
        return true;
    size_t from[16], over[16];
    CettaLawVariable open[16];
    CettaLaw law, back;
    CHECK(goal->var_len <= 16 && cetta_delay_law(h->from, goal, &n, &law, from), "a law without what is known");
    CettaEnd *row = arena_alloc(&arena, cetta_law_size(&law) * sizeof(*row));
    cetta_law_to_numbers(&law, row);
    CHECK(cetta_law_from_numbers(&n, row, cetta_law_size(&law), law.count, &back), "goes on as data");
    for (size_t i = 0; i < back.count; ++i) {
        open[i] = (CettaLawVariable){.id = goal->vars[from[i]]};
        over[i] = i;
    }
    CettaLawOver one = {.law = back, .over = over};
    const CettaReading reading = {.laws = &one, .count = 1, .variables = open, .variable_count = back.count};
    CHECK(cetta_delay_add_laws(h->to, 1, &reading, false), "and is a law again");
    return true;
}

static long solvable = 0, refused_early = 0, compared = 0, joined = 0, differing = 0;
/* While the client holds the laws, what it tells is only noted. Then they have
 * their turns in slices, and what comes of it is the same. FIRST is what came of
 * it before, or it has a NULL if there was a contradiction. */
static void in_slices(const Relation *laws, int count, const int *low, const int *high, const CettaIntegerSet *const *first,
                 const Solutions *right) {
    CettaDelayService *t = cetta_delay_service_new();
    Atom *culprit;
    CettaSettled said = CETTA_SETTLED;
    cetta_delay_set_slice(t, 3);
    nobody_is_bound();
    for (int again = 0; again < 2; ++again) {
        size_t bytes = cetta_delay_service_bytes(t);
        long before = looks;
        said = CETTA_SETTLED;
        CHECK(cetta_delay_hold(t, 1) && cetta_delay_is_held(t), "hold the laws");
        for (int i = 0; i < count && !said; ++i)
            said = cetta_delay_post(t, 1, &terms, laws[i].relation, as_term(&laws[i], laws[i].left),
                                    as_term(&laws[i], laws[i].right), &culprit);
        for (int i = 0; i < VARS && !said; ++i)
            said = cetta_delay_tell(t, 1, var_id_from_base(1u + (unsigned)i),
                                    cetta_set_interval(&n, cetta_small(low[i]), cetta_small(high[i])));
        CHECK(looks == before, "no law has a turn");
        for (int i = 0; i < VARS && !said; ++i)
            CHECK(cetta_set_high(known(t, i)) == cetta_small(high[i]), "what was told is known");
        if (!again) {
            cetta_delay_rollback(t, 1);
            CHECK(cetta_delay_is_at_rest(t) && cetta_delay_service_bytes(t) == bytes, "all of it is undone");
        }
    }
    long before = looks;
    said = said ? said : cetta_delay_settle(t, 1);
    CHECK(said || (!cetta_delay_is_held(t) && looks - before <= 3), "let them go, a few at first");
    said = go_on(t, 1, said);
    said = said ? said : bind_found(t, 1);
    CHECK(said <= CETTA_CONTRADICTION && (!said || !right->count), "it is refused only without a solution");
    if (shows) {
        printf("in slices %d:", said);
        for (int i = 0; i < VARS && !said; ++i) {
            fputs("  ", stdout);
            atom_print(cetta_set_write(&n, &terms, known(t, i)), stdout);
        }
        puts("");
    }
    /* A product of small sets is tried pair by pair. With one factor known it is
     * a sum, which keeps intervals. So the order can matter for what is known,
     * but it seldom does, and no solution is lost. */
    for (int i = 0; i < VARS && !said && first[0]; ++i) {
        differing += !cetta_set_equal(first[i], known(t, i));
        for (int j = 0; j < right->count && j < MOST_SOLUTIONS; ++j)
            CHECK(cetta_set_has(known(t, i), cetta_small(right->x[j][i])), "slices keep every solution");
    }
    if (!said)
        same_solutions(t, 2, right, "the search in slices lists every solution once, in order");
    cetta_delay_service_free(t);
}
static void one_problem(void) {
    Relation laws[MOST_LAWS];
    int count = 1 + (int)below(MOST_LAWS), low[VARS], high[VARS];
    static Solutions right;
    unsigned projection[VARS] = {0};
    right.count = 0;
    names_given = 100;
    for (int i = 0; i < count; ++i)
        random_relation(&laws[i]);
    for (int i = 0; i < VARS; ++i) {
        low[i] = between(LOW, HIGH);
        high[i] = between(low[i], HIGH);
    }
    int x[VARS];
    for (x[0] = low[0]; x[0] <= high[0]; ++x[0])
        for (x[1] = low[1]; x[1] <= high[1]; ++x[1])
            for (x[2] = low[2]; x[2] <= high[2]; ++x[2])
                for (x[3] = low[3]; x[3] <= high[3]; ++x[3]) {
                    bool all = true;
                    for (int i = 0; i < count && all; ++i)
                        all = holds(&laws[i], x);
                    if (!all)
                        continue;
                    if (right.count < MOST_SOLUTIONS)
                        memcpy(right.x[right.count], x, sizeof(x));
                    right.count++;
                    for (int i = 0; i < VARS; ++i)
                        projection[i] |= 1u << (x[i] - LOW);
                }
    if (right.count > 300)
        return;
    for (int i = 0; shows && i < count; ++i) {
        atom_print(as_term(&laws[i], laws[i].left), stdout);
        printf("  [%d]  ", laws[i].relation);
        atom_print(as_term(&laws[i], laws[i].right), stdout);
        puts("");
    }
    for (int i = 0; shows && i < VARS; ++i)
        printf("x%d in %d..%d\n", i + 1, low[i], high[i]);
    solvable += right.count > 0;

    /* In three orders: the sets first, twice, and the sets last. */
    const CettaIntegerSet *first[VARS] = {0};
    for (int way = 0; way < 3; ++way) {
        CettaDelayService *t = cetta_delay_service_new();
        CettaSettled now = CETTA_SETTLED;
        nobody_is_bound();
        for (int i = 0; i < VARS && !now && way < 2; ++i)
            now = tell(t, 1, way ? VARS - 1 - i : i, low[way ? VARS - 1 - i : i], high[way ? VARS - 1 - i : i]);
        for (int i = 0; i < count && !now; ++i)
            now = post(t, 1, &laws[way == 1 ? count - 1 - i : i]);
        for (int i = 0; i < VARS && !now && way == 2; ++i)
            now = tell(t, 1, i, low[i], high[i]);
        CHECK(now <= CETTA_CONTRADICTION, "the relations are read");
        CHECK(now != CETTA_CONTRADICTION || !right.count, "it is refused only without a solution");
        refused_early += now == CETTA_CONTRADICTION;
        if (shows) {
            printf("way %d says %d:", way, now);
            for (int i = 0; i < VARS && !now; ++i) {
                fputs("  ", stdout);
                atom_print(cetta_set_write(&n, &terms, known(t, i)), stdout);
            }
            puts("");
        }
        for (int i = 0; i < VARS && !now; ++i)
            for (int v = LOW; v <= HIGH; ++v)
                CHECK(!(projection[i] >> (v - LOW) & 1u) || cetta_set_has(known(t, i), cetta_small(v)),
                      "every solution stays");
        for (int i = 0; i < VARS && !now && !way; ++i)
            first[i] = cetta_set_copy(&n, known(t, i));
        if (way == 1 && !now && first[0]) {
            ++compared;
            for (int i = 0; i < VARS; ++i)
                CHECK(cetta_set_equal(first[i], known(t, i)), "the result does not depend on the order");
        }
        if (!now) {
            Atom *names[NAMES + 1];
            memcpy(names, bound_to, sizeof(names));
            same_solutions(t, 2, &right, "the search lists every solution once, in order");
            /* A copy, and all as terms. */
            CettaDelayService *copy = cetta_delay_service_clone(t);
            same_solutions(copy, 2, &right, "a copy has the same solutions");
            cetta_delay_service_free(copy);
            memcpy(bound_to, names, sizeof(names));
            Handing h = {cetta_delay_service_new(), t, CETTA_SETTLED};
            CHECK(cetta_delay_visit_live(t, hand_on, &h), "hand everything on");
            CHECK(h.said == CETTA_SETTLED && !bind_found(h.to, 1), "without a contradiction");
            for (int i = 0; i < VARS && !h.said; ++i)
                if (cetta_set_is_single(known(t, i)))
                    tell(h.to, 1, i, (int)(cetta_set_low(known(t, i)) / 2), (int)(cetta_set_low(known(t, i)) / 2));
            if (!h.said)
                same_solutions(h.to, 2, &right, "written and read again it has the same solutions");
            cetta_delay_service_free(h.to);
            memcpy(bound_to, names, sizeof(names));
            h = (Handing){cetta_delay_service_new(), t, CETTA_SETTLED};
            CHECK(cetta_delay_visit_live(t, cells_on, &h) && cetta_delay_visit_live(t, laws_on, &h) && !h.said, "as data");
            CHECK(cetta_delay_is_at_rest(h.to), "it is at rest there, too");
            for (int i = 0; i < VARS; ++i)
                CHECK(cetta_set_equal(known(h.to, i), known(t, i)), "with the same knowledge");
            same_solutions(h.to, 2, &right, "and has the same solutions");
            cetta_delay_service_free(h.to);
            memcpy(bound_to, names, sizeof(names));
        }
        cetta_delay_rollback(t, 1);
        CHECK(!t->goal_len && !t->variable_len && !t->suspended, "nothing is left after going back");
        cetta_delay_service_free(t);
    }

    in_slices(laws, count, low, high, first, &right);

    /* X becomes Y: the same as if Y had stood in its place from the start. */
    int a = (int)below(VARS), b = (int)below(VARS);
    if (a == b)
        return;
    static Solutions fewer;
    fewer.count = 0;
    for (int i = 0; i < right.count; ++i)
        if (right.x[i][a] == right.x[i][b])
            memcpy(fewer.x[fewer.count++], right.x[i], sizeof(right.x[i]));
    CettaDelayService *t = cetta_delay_service_new();
    nobody_is_bound();
    CettaSettled now = CETTA_SETTLED;
    for (int i = 0; i < VARS && !now; ++i)
        now = tell(t, 1, i, low[i], high[i]);
    for (int i = 0; i < count && !now; ++i)
        now = post(t, 1, &laws[i]);
    Atom *x_now = open_term(NULL, variable(var_id_from_base(1u + (unsigned)a)));
    Atom *y_now = open_term(NULL, variable(var_id_from_base(1u + (unsigned)b)));
    if (!now && x_now->kind == ATOM_VAR && y_now->kind == ATOM_VAR && !var_id_eq(x_now->var_id, y_now->var_id)) {
        CettaDelayGoal goal;
        ++joined;
        bound_to[x_now->var_id.base] = y_now;
        CHECK(cetta_delay_bound(t, 1, x_now->var_id, y_now) && cetta_delay_take_woken(t, 1, &goal), "join");
        now = cetta_delay_meet(t, 1, x_now->var_id, y_now);
        now = now ? now : bind_found(t, 1);
        CHECK(now != CETTA_CONTRADICTION || !fewer.count, "a join is refused only without a solution");
        if (!now)
            same_solutions(t, 2, &fewer, "after a join there are the solutions where both are equal");
    }
    cetta_delay_service_free(t);
}

/* ---- Chases ---- */

/* ---- Truth values ---- */

/* A formula as a small tree: 'r' a relation, 'b' the last variable as a truth
 * value, 'i' a variable in a range, 'k' a number, or a connective. */
typedef struct {
    char op;
    int left, right, k, low, high;
    Relation r;
} Leaf;
typedef struct {
    Leaf node[16];
    int count;
} Formula;
static int random_formula(Formula *f, int depth) {
    int at = f->count++;
    Leaf *a = &f->node[at];
    if (!depth || !below(4)) {
        *a = (Leaf){.op = "bbirrrrrk"[below(9)], .k = (int)below(VARS), .low = between(LOW, 1)};
        a->high = a->op == 'k' ? 0 : between(a->low, HIGH);
        a->r.count = 0;
        a->r.relation = below(6);
        a->r.left = random_node(&a->r, 1);
        a->r.right = random_node(&a->r, below(2));
        return at;
    }
    char op = "!|&><=^"[below(7)];
    int left = random_formula(f, depth - 1), right = op == '!' ? left : random_formula(f, depth - 1);
    f->node[at] = (Leaf){.op = op, .left = left, .right = right};
    return at;
}
static bool is_true(const Formula *f, int at, const int *x) {
    const Leaf *a = &f->node[at];
    switch (a->op) {
    case 'r': return holds(&a->r, x);
    case 'b': return x[VARS - 1] == 1;
    case 'i': return x[a->k] >= a->low && x[a->k] <= a->high;
    case 'k': return a->k % 2;
    case '!': return !is_true(f, a->left, x);
    case '|': return is_true(f, a->left, x) || is_true(f, a->right, x);
    case '&': return is_true(f, a->left, x) && is_true(f, a->right, x);
    case '>': return !is_true(f, a->left, x) || is_true(f, a->right, x);
    case '<': return is_true(f, a->left, x) || !is_true(f, a->right, x);
    case '=': return is_true(f, a->left, x) == is_true(f, a->right, x);
    default: return is_true(f, a->left, x) != is_true(f, a->right, x);
    }
}
static Atom *formula_term(const Formula *f, int at) {
    static const char *const relations[] = {"#=", "#\\=", "#=<", "#<", "#>=", "#>"};
    const Leaf *a = &f->node[at];
    if (a->op == 'r')
        return apply(NULL, relations[a->r.relation], (Atom *[]){as_term(&a->r, a->r.left), as_term(&a->r, a->r.right)}, 2);
    if (a->op == 'b' || a->op == 'k')
        return a->op == 'k' ? atom_int(&arena, a->k % 2) : below(4) ? variable(var_id_from_base(VARS))
                                                                    : apply(NULL, "#", (Atom *[]){variable(var_id_from_base(VARS))}, 1);
    if (a->op == 'i')
        return apply(NULL, "in", (Atom *[]){variable(var_id_from_base(1u + (unsigned)a->k)),
                                            apply(NULL, "..", (Atom *[]){atom_int(&arena, a->low), atom_int(&arena, a->high)}, 2)}, 2);
    Atom *both[2] = {formula_term(f, a->left), a->op == '!' ? NULL : formula_term(f, a->right)};
    const char *name = a->op == '!' || a->op == '^' ? "#\\" : a->op == '|' ? "#\\/" : a->op == '&' ? "#/\\"
                     : a->op == '>' ? "#==>" : a->op == '<' ? "#<==" : "#<==>";
    return apply(NULL, name, both, a->op == '!' ? 1 : 2);
}
static bool has_truth_value(const Formula *f) {
    for (int i = 0; i < f->count; ++i)
        if (f->node[i].op == 'b')
            return true;
    return false;
}
/* ---- Different values and tables ---- */

enum { ITEMS = 3, ROWS = 6 };
typedef struct {
    CettaLaw law;
    CettaEnd numbers[ITEMS * (ROWS + 1)];
    size_t places[ITEMS];
    int over[ITEMS];
} Listed;
static void random_listed(Listed *l) {
    *l = (Listed){.law = {.kind = below(2) ? CETTA_LAW_DISTINCT : CETTA_LAW_TABLE, .count = ITEMS, .width = ITEMS}};
    l->law.operation = l->law.kind == CETTA_LAW_DISTINCT ? below(2) : CETTA_ANY_VALUES;
    l->law.rows = l->law.kind == CETTA_LAW_TABLE ? 2 + below(ROWS - 1) : 0;
    for (size_t i = ITEMS; i < ITEMS * (l->law.rows + 1); ++i)
        l->numbers[i] = cetta_small(between(LOW, 4));
    for (size_t i = 0; i < ITEMS; ++i) {
        l->over[i] = l->law.kind == CETTA_LAW_TABLE || !below(9) ? (int)below(VARS) : (int)i;
        l->places[i] = i;
    }
    l->law.numbers = l->numbers;
    l->law.places = l->places;
}
static bool listed_holds(const Listed *l, const int *x) {
    int a[ITEMS];
    for (int i = 0; i < ITEMS; ++i)
        a[i] = 2 * x[l->over[i]];
    if (l->law.kind == CETTA_LAW_DISTINCT)
        return a[0] != a[1] && a[0] != a[2] && a[1] != a[2];
    for (const CettaEnd *row = l->numbers + ITEMS; row < l->numbers + ITEMS * (l->law.rows + 1); row += ITEMS)
        if (row[0] == a[0] && row[1] == a[1] && row[2] == a[2])
            return true;
    return false;
}
/* Some of its variables can have a value or be the same by now. */
static CettaSettled post_listed(CettaDelayService *s, CettaDelayMark mark, const Listed *l) {
    const CettaIntegerSet *known[ITEMS];
    Atom *on[ITEMS];
    size_t from[ITEMS], same[ITEMS], over[ITEMS] = {0, 1, 2};
    CettaLaw folded;
    CettaLawOver one = {.over = over};
    CettaLawVariable variables[ITEMS];
    for (int i = 0; i < ITEMS; ++i) {
        CettaEnd value;
        on[i] = open_term(NULL, variable(var_id_from_base(1u + (unsigned)l->over[i])));
        known[i] = cetta_end_read(on[i], &value) ? cetta_set_interval(&n, value, value) : cetta_all_integers;
    }
    CHECK(cetta_law_fold(&n, &l->law, known, &folded, from), "put values in");
    for (size_t i = 0; i < folded.count; ++i)
        for (same[i] = 0; !var_id_eq(on[from[same[i]]]->var_id, on[from[i]]->var_id);)
            ++same[i];
    size_t rest[ITEMS];
    CHECK(cetta_law_unite(&n, &folded, same, &one.law, rest), "unite the same variables");
    for (size_t i = 0; i < one.law.count; ++i)
        variables[i] = (CettaLawVariable){.id = on[from[rest[i]]]->var_id};
    const CettaReading reading = {.laws = &one, .count = 1, .variables = variables, .variable_count = one.law.count};
    CettaSettled said = go_on(s, mark, cetta_delay_enter(s, mark, &reading));
    return said ? said : bind_found(s, mark);
}
static long true_ones = 0, posted_formulas = 0;
static void formula_problem(void) {
    Formula f[2];
    Relation beside;
    Listed listed;
    static Solutions right;
    int count = below(3), low[VARS], high[VARS], x[VARS];
    bool truth = false, with = !below(3), third = !count || below(2);
    names_given = 100;
    right.count = 0;
    for (int i = 0; i < count; ++i) {
        f[i].count = 0;
        random_formula(&f[i], 1 + (int)below(3));
        truth = truth || has_truth_value(&f[i]);
    }
    random_relation(&beside);
    random_listed(&listed);
    for (int i = 0; i < VARS; ++i) {
        low[i] = between(LOW, 1);
        high[i] = between(low[i], low[i] + 4);
    }
    for (x[0] = low[0]; x[0] <= high[0]; ++x[0])
        for (x[1] = low[1]; x[1] <= high[1]; ++x[1])
            for (x[2] = low[2]; x[2] <= high[2]; ++x[2])
                for (x[3] = low[3]; x[3] <= high[3]; ++x[3]) {
                    bool all = (!with || holds(&beside, x)) && (!third || listed_holds(&listed, x)) &&
                               (!truth || x[VARS - 1] == 0 || x[VARS - 1] == 1);
                    for (int i = 0; i < count && all; ++i)
                        all = is_true(&f[i], 0, x);
                    if (all && right.count < MOST_SOLUTIONS)
                        memcpy(right.x[right.count], x, sizeof(x));
                    right.count += all;
                }
    if (right.count > 300)
        return;
    true_ones += right.count > 0;
    for (int way = 0; way < 2; ++way) {
        CettaDelayService *s = cetta_delay_service_new();
        CettaSettled now = CETTA_SETTLED;
        nobody_is_bound();
        for (int i = 0; i < VARS && !now && !way; ++i)
            now = tell(s, 1, i, low[i], high[i]);
        if (with && !now)
            now = post(s, 1, &beside);
        if (third && !now)
            now = post_listed(s, 1, &listed);
        for (int i = 0; i < count && !now; ++i) {
            Atom *formula = formula_term(&f[i], 0);
            if (shows) {
                atom_print(formula, stdout);
                puts("");
            }
            now = post_formula(s, 1, formula);
            posted_formulas++;
        }
        for (int i = 0; i < VARS && !now && way; ++i)
            now = tell(s, 1, i, low[i], high[i]);
        CHECK(now <= CETTA_CONTRADICTION && (!now || !right.count), "it is refused only without a solution");
        if (!now) {
            Atom *names[NAMES + 1];
            memcpy(names, bound_to, sizeof(names));
            same_solutions(s, 2, &right, "formulas have the solutions of enumeration");
            memcpy(bound_to, names, sizeof(names));
            Handing h = {cetta_delay_service_new(), s, CETTA_SETTLED};
            CHECK(cetta_delay_visit_live(s, hand_on, &h), "hand everything on");
            h.said = h.said ? h.said : bind_found(h.to, 1);
            CHECK(!h.said || !right.count, "it is refused only without a solution");
            for (int i = 0; i < VARS && !h.said; ++i)
                if (cetta_set_is_single(known(s, i)))
                    tell(h.to, 1, i, (int)(cetta_set_low(known(s, i)) / 2), (int)(cetta_set_low(known(s, i)) / 2));
            if (!h.said)
                same_solutions(h.to, 2, &right, "written and read again they have the same solutions");
            cetta_delay_service_free(h.to);
        }
        cetta_delay_service_free(s);
    }
}
static Atom *name_of(int v) {
    return variable(var_id_from_base(1u + (unsigned)v));
}
static Atom *both(const char *name, Atom *a, Atom *b) {
    return apply(NULL, name, (Atom *[]){a, b}, 2);
}
static Atom *not_so(Atom *a) {
    return apply(NULL, "#\\", &a, 1);
}
/* A formula about one unknown leaves exactly the values with which it is true,
 * whether the others have their values before or after it is stated, or the client
 * does not know them yet. WRONG: one that stands alone is neither 0 nor 1. */
static bool wrong;
static Atom *about_one(int depth, const int *x, unsigned *mask) {
    static const char *const relations[] = {"#=", "#\\=", "#=<", "#<", "#>=", "#>"},
        *const connectives[] = {"#\\/", "#/\\", "#==>", "#<==", "#<==>", "#\\"};
    unsigned full = (1u << (HIGH - LOW + 1)) - 1u, left, right;
    *mask = 0;
    if (depth && below(5)) {
        unsigned as = below(7);
        Atom *a = about_one(depth - 1, x, &left);
        if (as == 6) {
            *mask = full & ~left;
            return not_so(a);
        }
        Atom *b = below(5) ? about_one(depth - 1, x, &right) : (right = left, a);
        *mask = full & (as == 0 ? left | right : as == 1 ? left & right : as == 2 ? ~left | right : as == 3 ? left | ~right
                        : as == 4 ? ~(left ^ right) : left ^ right);
        return both(connectives[as], a, b);
    }
    if (!below(4)) {
        int low = between(LOW, HIGH), high = between(low, HIGH);
        for (int v = low; v <= high; ++v)
            *mask |= 1u << (v - LOW);
        return both("in", name_of(0), both("..", atom_int(&arena, low), atom_int(&arena, high)));
    }
    int factor = between(-2, 2), other = 1 + (int)below(VARS - 1), k = between(-8, 8);
    CettaRelation as = below(6);
    if (!below(6)) {
        wrong = wrong || (x[other] != 0 && x[other] != 1);
        *mask = x[other] ? full : 0;
        return name_of(other);
    }
    for (int v = LOW; v <= HIGH; ++v) {
        int sum = factor * v + x[other], order = (sum > k) - (sum < k);
        bool true_one = as == CETTA_EQUAL ? !order : as == CETTA_DIFFERENT ? order : as == CETTA_UP_TO ? order <= 0
                      : as == CETTA_BELOW ? order < 0 : as == CETTA_FROM ? order >= 0 : order > 0;
        *mask |= (unsigned)true_one << (v - LOW);
    }
    return both(relations[as], both("+", both("*", atom_int(&arena, factor), name_of(0)), name_of(other)), atom_int(&arena, k));
}
static void one_unknown(void) {
    int x[VARS];
    unsigned right;
    names_given = 100;
    for (int i = 0; i < VARS; ++i)
        x[i] = below(2) ? (int)below(2) : between(LOW, HIGH);
    wrong = false;
    Atom *formula = about_one(1 + (int)below(3), x, &right);
    right = wrong ? 0 : right;
    for (int way = 0; way < 3; ++way) {
        CettaDelayService *s = cetta_delay_service_new();
        nobody_is_bound();
        CettaSettled now = tell(s, 1, 0, LOW, HIGH);
        if (way == 2)
            CHECK(cetta_delay_hold(s, 1), "hold");
        for (int i = 1; i < VARS && !now && way != 1; ++i)
            now = way ? cetta_delay_tell(s, 1, name_of(i)->var_id, cetta_set_interval(&n, cetta_small(x[i]), cetta_small(x[i])))
                      : tell(s, 1, i, x[i], x[i]);
        now = now ? now : post_formula(s, 1, formula);
        if (!now && way == 2)
            now = go_on(s, 1, cetta_delay_settle(s, 1));
        now = now ? now : bind_found(s, 1);
        for (int i = 1; i < VARS && !now && way == 1; ++i)
            now = tell(s, 1, i, x[i], x[i]);
        CHECK((now == CETTA_CONTRADICTION) == !right, "it is refused if no value is left");
        for (int v = LOW; v <= HIGH && !now; ++v)
            CHECK(cetta_set_has(known(s, 0), cetta_small(v)) == (right >> (v - LOW) & 1u), "these values are left");
        cetta_delay_service_free(s);
    }
}
/* A formula that comes to one relation tells what the relation tells. */
static void as_strong_as_a_relation(void) {
    static const char *const relations[] = {"#=", "#\\=", "#=<", "#<", "#>=", "#>"}, *const contrary[] = {"#\\=", "#=", "#>", "#>=", "#<", "#=<"};
    Relation r;
    const CettaIntegerSet *first[VARS] = {0};
    int low[VARS], high[VARS];
    names_given = 100;
    /* The contrary of one that can lack a value is another matter. */
    for (bool partial = true; partial;) {
        random_relation(&r);
        partial = false;
        for (int i = 0; i < r.count; ++i)
            partial = partial || r.node[i].op == '/' || r.node[i].op == '%';
    }
    for (int i = 0; i < VARS; ++i) {
        low[i] = between(LOW, HIGH);
        high[i] = between(low[i], HIGH);
    }
    for (int way = 0; way < 9; ++way) {
        CettaDelayService *s = cetta_delay_service_new();
        CettaSettled now = CETTA_SETTLED;
        nobody_is_bound();
        for (int i = 0; i < VARS && !now; ++i)
            now = tell(s, 1, i, low[i], high[i]);
        Atom *a = as_term(&r, r.left), *b = as_term(&r, r.right), *one = atom_int(&arena, 1), *none = atom_int(&arena, 0);
        Atom *so = both(relations[r.relation], a, b);
        now = now ? now : !way ? post(s, 1, &r)
            : post_formula(s, 1, way == 1 ? both("#\\/", so, none) : way == 2 ? both("#==>", one, so) : way == 3 ? both("#<==>", so, one)
                                 : way == 4 ? not_so(both("#\\", so, one)) : way == 5 ? both("#/\\", so, so)
                                 : way == 6 ? both("#\\/", so, so) : way == 7 ? not_so(both(contrary[r.relation], a, b))
                                 : both("#==>", both("in", name_of(0), both("..", atom_int(&arena, low[0]), atom_int(&arena, high[0]))), so));
        for (int i = 0; i < VARS; ++i) {
            const CettaIntegerSet *set = now ? NULL : cetta_set_copy(&n, known(s, i));
            if (!way)
                first[i] = set;
            else
                CHECK(set ? first[i] && cetta_set_equal(set, first[i]) : !first[i], "a relation in a formula is no weaker");
        }
        cetta_delay_service_free(s);
    }
    /* Two truth values that are the same are one variable. */
    CettaDelayService *s = cetta_delay_service_new();
    nobody_is_bound();
    CHECK(!post_formula(s, 1, below(2) ? both("#<==>", name_of(0), name_of(1)) : not_so(both("#\\", name_of(0), name_of(1)))) &&
          atom_eq(open_term(NULL, name_of(0)), open_term(NULL, name_of(1))), "equal truth values are one");
    cetta_delay_service_free(s);
}
static CettaSettled say(CettaDelayService *s, const char *relation, Atom *left, Atom *right) {
    Atom *culprit;
    CettaRelation r;
    CHECK(cetta_law_relation(relation, &r), "a relation");
    return cetta_delay_post(s, 1, &terms, r, left, right, &culprit);
}
static Atom *two(const char *name, Atom *a, Atom *b) {
    return apply(NULL, name, (Atom *[]){a, b}, 2);
}
/* The memory that an arena keeps, in use or not. */
static size_t held(const Arena *a) {
    size_t bytes = 0;
    for (const ArenaBlock *b = a->head; b; b = b->next)
        bytes += b->capacity;
    for (const ArenaBlock *b = a->spare; b; b = b->next)
        bytes += b->capacity;
    return bytes;
}
static void chases(void) {
    Atom *x = variable(var_id_from_base(1)), *y = variable(var_id_from_base(2)), *two_ = atom_int(&arena, 2),
         *zero = atom_int(&arena, 0), *one = atom_int(&arena, 1);
    nobody_is_bound();
    /* A long one that ends: three million steps in the room of a few sets. */
    CettaDelayService *s = cetta_delay_service_new();
    const CettaIntegerSet *wide = cetta_set_interval(&n, 0, cetta_small(3000000));
    snprintf(where, sizeof(where), "in the long chase");
    CHECK(!cetta_delay_tell(s, 1, x->var_id, wide) && !cetta_delay_tell(s, 1, y->var_id, wide) && !say(s, "#>", x, y), "x > y");
    size_t bytes = cetta_delay_service_bytes(s);
    looks = 0;
    CHECK(say(s, "#>", y, x) == CETTA_CONTRADICTION, "x > y and y > x has no solution");
    CHECK(looks > 1000000, "it takes its steps");
    CHECK(s->run.limit == RUN_AREA && cetta_delay_service_bytes(s) - bytes < 2000, "and leaves nothing behind");
    CHECK(held(&s->run.area[0]) + held(&s->run.area[1]) + held(&s->turn) < 2000000, "in a small room");
    cetta_delay_service_free(s);
    /* Those without an end stay open, with few looks and numbers of a moderate
     * size, and a bound decides them. */
    const struct { const char *name; Atom *a[3], *b[3]; const char *r[3]; } open[] = {
        {"above each other", {x, y, x}, {y, x, zero}, {"#>", "#>", "#>"}},
        {"twice each other", {x, y, x}, {two("*", two_, y), two("*", two_, x), zero}, {"#=", "#=", "#>"}},
        {"powers", {x, x, x}, {two("^", two_, x), zero, zero}, {"#=", "#>=", "#>="}},
        {"powers of each other", {x, y, x}, {two("^", two_, y), two("^", two_, x), zero}, {"#=", "#=", "#>="}},
        {"squares", {x, y, x}, {two("*", y, y), two("+", two("*", x, x), one), one}, {"#=", "#=", "#>"}},
        {"cubes", {x, x, x}, {two("+", two("*", two("*", x, x), x), one), one, one}, {"#=", "#>", "#>"}},
    };
    for (size_t i = 0; i < sizeof(open) / sizeof(*open); ++i) {
        snprintf(where, sizeof(where), "in %s", open[i].name);
        s = cetta_delay_service_new();
        looks = 0;
        CettaSettled said = CETTA_SETTLED;
        for (int j = 0; j < 3 && !said; ++j)
            said = say(s, open[i].r[j], open[i].a[j], open[i].b[j]);
        CHECK(!said, "it stays open");
        CHECK(looks < 400, "a circle is left after a few rounds");
        CHECK(cetta_delay_service_bytes(s) < 200000, "with numbers that one can hold");
        CHECK(cetta_delay_tell(s, 2, x->var_id, cetta_set_interval(&n, cetta_small(-1000), cetta_small(1000))) ==
              CETTA_CONTRADICTION, "a bound decides it");
        cetta_delay_service_free(s);
    }
}
/* One run moves many cells to large numbers, more than its room holds at a time. A
 * law reads the set of one unknown and moves the other one, in both orders. */
static void long_chain(void) {
    enum { LINKS = 900 };
    CettaDelayService *s = cetta_delay_service_new();
    Atom *one = atom_int(&arena, 1);
    CettaEnd low = cetta_small(1);
    nobody_is_bound();
    snprintf(where, sizeof(where), "in the long chain");
    for (int i = 0; i < 1500; ++i)
        low = cetta_end_times(&n, low, cetta_small(2));
    for (unsigned i = 1; i < LINKS; ++i) {
        Atom *next = variable(var_id_from_base(i + 1u)), *sum = two("+", variable(var_id_from_base(i)), one);
        CHECK(!say(s, "#=", i % 2 ? next : sum, i % 2 ? sum : next), "a link");
    }
    CHECK(!cetta_delay_tell(s, 1, var_id_from_base(1), cetta_set_interval(&n, low, cetta_end_add(&n, low, cetta_small(7)))), "told");
    for (unsigned i = 1; i <= LINKS; ++i) {
        const CettaIntegerSet *set = cetta_delay_known(s, var_id_from_base(i));
        CHECK(set && set->count == 1 && !cetta_end_compare(cetta_set_low(set), low) &&
              !cetta_end_compare(cetta_set_high(set), cetta_end_add(&n, low, cetta_small(7))), "each is one more");
        low = cetta_end_add(&n, low, cetta_small(1));
    }
    cetta_delay_service_free(s);
}
/* What is noted is known. Laws without an unknown see it at once, the others when
 * it is announced, by name or without. */
static void later_turns(void) {
    Atom *x = variable(var_id_from_base(1)), *y = variable(var_id_from_base(2)), *z = variable(var_id_from_base(3)), *u = variable(var_id_from_base(4)),
         *three = atom_int(&arena, 3), *four = atom_int(&arena, 4);
    const CettaIntegerSet *digit = cetta_set_interval(&n, 0, cetta_small(9));
    nobody_is_bound();
    snprintf(where, sizeof(where), "in the later turns");
    for (int way = 0; way < 4; ++way) {
        CettaDelayService *s = cetta_delay_service_new();
        for (int v = 0; v < 4; ++v)
            CHECK(!cetta_delay_tell(s, 1, var_id_from_base(1u + (unsigned)v), digit), "digits");
        CHECK(!say(s, "#\\=", x, y) && !say(s, "#<", x, z), "x differs from y, and x < z");
        CHECK(!cetta_delay_note(s, 2, x->var_id, three) && cetta_set_is_single(cetta_delay_known(s, x->var_id)), "x = 3 is noted");
        CHECK(cetta_delay_known(s, y->var_id)->count == 1 && cetta_set_low(cetta_delay_known(s, z->var_id)) == cetta_small(1) &&
              cetta_delay_is_at_rest(s), "and nobody has heard of it");
        if (way == 0)
            CHECK(cetta_delay_note(s, 3, y->var_id, three) == CETTA_CONTRADICTION, "y = 3 as well, and the first law has no unknown");
        else {
            CHECK(!cetta_delay_note(s, 3, y->var_id, four) && cetta_set_low(cetta_delay_known(s, z->var_id)) == cetta_small(1), "y = 4 is all right");
            /* The next law comes meanwhile. */
            CHECK(way < 3 || !say(s, "#<", z, u), "z < u");
            CHECK(!go_on(s, 3, cetta_delay_announce(s, 3, way == 1 ? x->var_id : VAR_ID_NONE)), "x is announced");
            CHECK(cetta_set_low(cetta_delay_known(s, z->var_id)) == cetta_small(4), "and z is greater");
            CHECK(way < 3 || cetta_set_low(cetta_delay_known(s, u->var_id)) == cetta_small(5), "and u, too");
        }
        cetta_delay_service_free(s);
    }
    /* What was found and not taken yet is found in a copy as well. */
    CettaDelayService *s = cetta_delay_service_new(), *copy;
    CettaDelayFound found;
    for (int v = 0; v < 30; ++v)
        CHECK(!cetta_delay_tell(s, 1, var_id_from_base(1u + (unsigned)v), cetta_set_interval(&n, cetta_small(v), cetta_small(v))), "one value");
    CHECK((copy = cetta_delay_service_clone(s)), "a copy");
    has_room(copy);
    for (int v = 0; v < 30; ++v)
        CHECK(cetta_delay_take_found(copy, 1, &found) && found.value == cetta_small(v), "has the same");
    cetta_delay_service_free(copy);
    cetta_delay_service_free(s);
    /* A pending law is not forgotten by a note. */
    s = cetta_delay_service_new();
    for (int v = 0; v < 4; ++v)
        CHECK(!cetta_delay_tell(s, 1, var_id_from_base(1u + (unsigned)v), digit), "digits");
    CHECK(!say(s, "#<", y, z) && !say(s, "#<", z, u) && cetta_delay_hold(s, 1), "y < z < u");
    CHECK(!cetta_delay_tell(s, 1, y->var_id, cetta_set_interval(&n, cetta_small(5), cetta_small(9))) && cetta_delay_is_pending(s), "y > 4 waits");
    cetta_delay_set_slice(s, 1);
    CHECK(!cetta_delay_settle(s, 1) && cetta_delay_is_pending(s), "one look is not enough");
    CHECK(!cetta_delay_note(s, 2, x->var_id, three) && cetta_delay_is_pending(s), "x = 3 is noted meanwhile");
    CHECK(!go_on(s, 2, CETTA_SETTLED) && cetta_set_low(cetta_delay_known(s, u->var_id)) == cetta_small(7), "u > 6 in the end");
    cetta_delay_service_free(s);
}
static bool keep_all(void *context, size_t index, CettaDelayGoal *goal, uint32_t first, uint32_t last) {
    (void)context; (void)index; (void)goal; (void)first; (void)last;
    return true;
}
/* The laws are held in some of the states of a history, and a copy of these
 * states holds them in the same ones. */
static void held_while_moved(void) {
    Atom *y = variable(var_id_from_base(1)), *z = variable(var_id_from_base(2));
    const CettaIntegerSet *digit = cetta_set_interval(&n, 0, cetta_small(9)), *high = cetta_set_interval(&n, cetta_small(5), cetta_small(9));
    const CettaDelayMark marks[4] = {1, 2, 3, 4};
    nobody_is_bound();
    snprintf(where, sizeof(where), "in a held history");
    CettaDelayService *s = cetta_delay_service_new();
    CHECK(!cetta_delay_tell(s, 1, y->var_id, digit) && !cetta_delay_tell(s, 1, z->var_id, digit) && !say(s, "#<", y, z), "y < z");
    CHECK(cetta_delay_hold(s, 2) && !cetta_delay_settle(s, 3) && cetta_delay_hold(s, 4), "held, let go, and held again");
    CHECK(cetta_delay_is_idle(s) && !cetta_delay_is_at_rest(s), "nobody has a turn");
    for (uint32_t from = 0; from < 4; ++from)
        for (uint32_t back = 4 - from; back-- > 0;) {
            CettaDelayService *t = cetta_delay_service_project(s, marks + from, 4 - from, keep_all, NULL);
            CHECK(t && cetta_delay_is_held(t), "the last state is held");
            cetta_delay_rollback(t, back + 1);
            bool held = marks[from + back] % 2 == 0;
            CHECK(cetta_delay_is_held(t) == held, "and each one as before");
            CHECK(!cetta_delay_tell(t, 9, y->var_id, high) && cetta_delay_is_pending(t) == held &&
                  cetta_set_low(cetta_delay_known(t, z->var_id)) == cetta_small(held ? 1 : 6), "what is told waits or not");
            CHECK(!cetta_delay_settle(t, 9) && cetta_set_low(cetta_delay_known(t, z->var_id)) == cetta_small(6), "and has its turn");
            cetta_delay_service_free(t);
        }
    cetta_delay_service_free(s);
}
static void views(void) {
    Atom *x = variable(var_id_from_base(1)), *y = variable(var_id_from_base(2)), *z = variable(var_id_from_base(3));
    CettaDelayService *s = cetta_delay_service_new();
    const CettaIntegerSet *ten = cetta_set_interval(&n, 0, cetta_small(10));
    nobody_is_bound();
    snprintf(where, sizeof(where), "in the views");
    CHECK(!cetta_delay_tell(s, 1, x->var_id, ten) && !cetta_delay_tell(s, 1, y->var_id, ten) && !cetta_delay_tell(s, 1, z->var_id, ten) &&
          !say(s, "#=<", two("+", x, y), two("+", z, atom_int(&arena, 10))), "x + y =< z + 10");
    looks = 0;
    CHECK(!cetta_delay_tell(s, 2, x->var_id, cetta_set_without(&n, ten, cetta_small(5))) && !looks, "a gap is no news for a sum");
    CHECK(!cetta_delay_tell(s, 2, x->var_id, cetta_set_interval(&n, cetta_small(2), cetta_small(10))) && looks == 1, "an end is");
    cetta_delay_rollback(s, 1);
    CHECK(!cetta_delay_tell(s, 1, x->var_id, ten) && !cetta_delay_tell(s, 1, y->var_id, ten) && !say(s, "#\\=", x, y), "x differs from y");
    looks = 0;
    CHECK(!cetta_delay_tell(s, 2, x->var_id, cetta_set_interval(&n, cetta_small(2), cetta_small(7))) && !looks,
          "a disequation waits for the last value");
    CHECK(!cetta_delay_tell(s, 2, x->var_id, cetta_set_interval(&n, cetta_small(4), cetta_small(4))) && looks == 1 &&
          !cetta_set_has(cetta_delay_known(s, y->var_id), cetta_small(4)), "and then it is done");
    cetta_delay_service_free(s);
}

/* What brings a law another turn, and what does not. */
static void turns(void) {
    Atom *x = variable(var_id_from_base(1)), *y = variable(var_id_from_base(2)), *z = variable(var_id_from_base(3)),
         *w = variable(var_id_from_base(4)), *ten = atom_int(&arena, 10);
    const CettaIntegerSet *six = cetta_set_interval(&n, 0, cetta_small(5)), *four = cetta_set_interval(&n, 0, cetta_small(3));
    const CettaIntegerSet *wide = cetta_set_interval(&n, cetta_small(-100), cetta_small(100));
    CettaDelayGoal goal;
    snprintf(where, sizeof(where), "in the turns");
    nobody_is_bound();
    /* A turn that changes nothing wakes nobody, and neither does old news. */
    CettaDelayService *s = cetta_delay_service_new();
    CHECK(!cetta_delay_tell(s, 1, x->var_id, six) && !cetta_delay_tell(s, 1, y->var_id, six), "two sets");
    looks = 0;
    CHECK(!say(s, "#=<", two("+", x, y), atom_int(&arena, 9)) && !say(s, "#=<", two("-", x, y), atom_int(&arena, 4)) && looks == 2,
          "each law has one look");
    CHECK(!cetta_delay_tell(s, 1, x->var_id, six) && !cetta_delay_tell(s, 1, y->var_id, wide) && looks == 2, "old news");
    CHECK(!cetta_delay_tell(s, 1, x->var_id, cetta_set_interval(&n, 0, cetta_small(4))) && looks == 4 &&
          cetta_set_equal(known(s, 1), six), "an end moves: each looks once, and has nothing to add");
    /* z #= x+10 sees every change. */
    CHECK(!say(s, "#=", z, two("+", x, ten)), "a law that looks at gaps, too");
    looks = 0;
    CHECK(!cetta_delay_tell(s, 1, x->var_id, six) && !cetta_delay_tell(s, 1, z->var_id, cetta_set_interval(&n, 0, cetta_small(50))) && !looks,
          "old news is none for it either");
    cetta_delay_service_free(s);
    /* Two unknowns become one, and no set changes by it. Yet a law about both
     * is another law now. */
    s = cetta_delay_service_new();
    CHECK(!cetta_delay_tell(s, 1, x->var_id, four) && !cetta_delay_tell(s, 1, y->var_id, four) &&
          !say(s, "#\\=", x, y) && cetta_delay_bound(s, 2, x->var_id, y) && cetta_delay_take_woken(s, 2, &goal) &&
          cetta_delay_meet(s, 2, x->var_id, y) == CETTA_CONTRADICTION, "x differs from y, and is y");
    cetta_delay_rollback(s, 2);
    CHECK(!cetta_delay_known(s, z->var_id) && !say(s, "#=<", two("+", x, y), atom_int(&arena, 3)) &&
          cetta_delay_withdraw(s, 1, y->var_id), "without the first law");
    cetta_delay_service_free(s);
    s = cetta_delay_service_new();
    CHECK(!cetta_delay_tell(s, 1, x->var_id, four) && !cetta_delay_tell(s, 1, y->var_id, four) &&
          !say(s, "#=<", two("+", x, y), atom_int(&arena, 3)) && cetta_set_equal(known(s, 1), four) &&
          cetta_delay_bound(s, 2, x->var_id, y) && cetta_delay_take_woken(s, 2, &goal) &&
          !cetta_delay_meet(s, 2, x->var_id, y), "x + y =< 3, and x is y");
    CHECK(cetta_set_equal(cetta_delay_known(s, y->var_id), cetta_set_interval(&n, 0, cetta_small(1))), "so 2*y =< 3");
    cetta_delay_service_free(s);
    /* 3*x + 4*y + 4*w + 6*z = 1: x is odd. When z has its value, the others are
     * together a multiple of 4, and x is 3 modulo 4. */
    s = cetta_delay_service_new();
    Atom *sum = two("+", two("+", two("*", atom_int(&arena, 3), x), two("*", atom_int(&arena, 4), y)),
                    two("+", two("*", atom_int(&arena, 4), w), two("*", atom_int(&arena, 6), z)));
    CHECK(!cetta_delay_tell(s, 1, y->var_id, wide) && !cetta_delay_tell(s, 1, w->var_id, wide) && !cetta_delay_tell(s, 1, z->var_id, wide) &&
          !cetta_delay_tell(s, 1, x->var_id, cetta_set_interval(&n, 0, cetta_small(20))) && !say(s, "#=", sum, atom_int(&arena, 1)) &&
          cetta_set_equal(known(s, 0), cetta_set_interval(&n, cetta_small(1), cetta_small(19))), "x is odd");
    CHECK(!cetta_delay_tell(s, 1, z->var_id, cetta_set_interval(&n, 0, 0)) &&
          cetta_set_equal(known(s, 0), cetta_set_interval(&n, cetta_small(3), cetta_small(19))), "a value makes the divisor grow");
    cetta_delay_service_free(s);
}
/* A client can take goals away: with a law the cells go that only it read. */
static void withdrawn(void) {
    Atom *x = variable(var_id_from_base(1)), *y = variable(var_id_from_base(2)), *z = variable(var_id_from_base(3));
    CettaDelayService *s = cetta_delay_service_new();
    nobody_is_bound();
    snprintf(where, sizeof(where), "in the withdrawal");
    CHECK(!say(s, "#=<", two("+", x, y), z) && !cetta_delay_tell(s, 1, x->var_id, cetta_set_interval(&n, 0, 0)) &&
          !bind_found(s, 1), "x + y =< z, and x is 0");
    CHECK(cetta_delay_concerns(s, x->var_id), "the law still reads x");
    CHECK(cetta_delay_withdraw(s, 2, y->var_id) && !cetta_delay_concerns(s, x->var_id) &&
          !cetta_delay_concerns(s, y->var_id) && cetta_delay_known(s, z->var_id), "without y nobody does");
    cetta_delay_rollback(s, 2);
    CHECK(cetta_delay_concerns(s, x->var_id) && s->suspended == 4, "it can come back");
    cetta_delay_service_free(s);
}

int main(int argc, char **argv) {
    static SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    ArenaMark start = arena_mark(&arena);
    /* With a number it is this problem alone, and with 'f' before it this formula. */
    bool formula = argc > 1 && *argv[1] == 'f';
    int only = argc > 1 ? atoi(argv[1] + formula) : -1;
    shows = only >= 0;
    for (int i = only < 0 ? 0 : only; i < (only < 0 ? 5000 : only + 1) && failures < 12; ++i) {
        seed = (uint32_t)i * 7919u + 3u;
        snprintf(where, sizeof(where), "in problem %d", i);
        if (!formula)
            one_problem();
        arena_reset(&arena, start);
        seed = (uint32_t)i * 6007u + 5u;
        snprintf(where, sizeof(where), "in formula %d", i);
        if (formula || (only < 0 && i % 2))
            formula_problem();
        arena_reset(&arena, start);
        if (formula || only < 0)
            one_unknown();
        if (formula || (only < 0 && i % 4 == 0))
            as_strong_as_a_relation();
        arena_reset(&arena, start);
    }
    if (only < 0) {
        views();
        withdrawn();
        turns();
        chases();
        long_chain();
        later_turns();
        held_while_moved();
        CHECK(differing * 100 < compared, "slices seldom know something else");
        CHECK(solvable > 800 && refused_early > 2000 && compared > 800 && joined > 250, "the problems reach everything");
        printf("%ld solvable, %ld refused early, %ld compared in two orders, %ld joined, %ld moved, %ld laws with values put in\n", solvable, refused_early, compared, joined, moved, valued);
        printf("%ld formulas, %ld problems with formulas have a solution\n", posted_formulas, true_ones);
    }
    CHECK(!n.failed, "there is memory");
    arena_free(&arena);
    symbol_table_free(&symbols);
    if (failures) {
        fprintf(stderr, "%d failures\n", failures);
        return 1;
    }
    puts("PASS: problems have the solutions of enumeration in any order, copies and terms keep them, and every chase ends");
    return 0;
}
