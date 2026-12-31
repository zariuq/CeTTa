/* A missing parameter at a closed call may have a finite type. Count
 * its inhabitants from the object signature as a sum of products. A
 * product is used only after all of its factors have been covered.
 * A recursive component can remain open beside an unrelated finite one.
 * Members are constructed by rank, without materialising the product. */

typedef struct FiniteSort FiniteSort;
typedef struct FiniteHead {
    TcTerm label;
    FiniteSort **args;
    uint32_t arity;
    size_t count;
    struct FiniteHead *next;
} FiniteHead;

struct FiniteSort {
    TcArgumentCover cover;
    TcTerms *terms;
    FiniteHead *first;
    size_t height, room;
    bool open;
};

typedef struct FiniteSignature {
    TcTermMemo names;
    FiniteSort *sorts, **ports;
    FiniteHead *heads;
    size_t used, capacity;
} FiniteSignature;

static void finite_signature_close(FiniteSignature *s) {
    if (!s) return;
    free(s->names.slots);
    free(s->sorts);
    free(s->ports);
    free(s->heads);
    free(s);
}

static FiniteSort *finite_sort(FiniteSignature *s, TcTerms *terms, TcTerm sort) {
    uint32_t at = tc_memo_get(&s->names, sort);
    if (at) return &s->sorts[at-1];
    if (s->used == s->capacity || !tc_memo_put(&s->names, sort, (uint32_t)(s->used+1))) return NULL;
    FiniteSort *result = s->sorts + s->used++;
    result->terms = terms;
    return result;
}

typedef struct {
    const FiniteHead *op;
    size_t rank, first;
    uint32_t filled;
} FiniteFrame;

static tr_verdict finite_member(const TcArgumentCover *cover, tr_ctx *context, size_t rank,
                                size_t *work, tr_term *value) {
    const FiniteSort *sort = (const FiniteSort *)cover;
    TcTerms *terms = sort->terms;
    if (rank >= cover->count || sort->height > SIZE_MAX / sizeof(FiniteFrame) ||
        sort->room > SIZE_MAX / sizeof(TcTerm)) return TR_NO_VERDICT;
    FiniteFrame *stack = malloc(sort->height * sizeof(*stack));
    TcTerm *fields = malloc(sort->room * sizeof(*fields));
    tr_verdict status = TR_NO_VERDICT;
    if (!stack || !fields) goto done;
    size_t depth = 0, used = 0;
    for (;;) {
        const FiniteHead *h = sort->first;
        while (h && rank >= h->count) {
            if (!*work) { status = TR_BUDGET_EXHAUSTED; goto done; }
            --*work;
            rank -= h->count;
            h = h->next;
        }
        if (!h) goto done;
        stack[depth++] = (FiniteFrame){h, rank, used, 0};
        fields[used++] = h->label;
        for (;;) {
            if (!*work) { status = TR_BUDGET_EXHAUSTED; goto done; }
            --*work;
            FiniteFrame *frame = &stack[depth-1];
            if (frame->filled < frame->op->arity) {
                sort = frame->op->args[frame->filled++];
                rank = frame->rank % sort->cover.count;
                frame->rank /= sort->cover.count;
                break;
            }
            used = frame->first;
            TcTerm term = tc_expression(terms, fields+used, frame->op->arity+1);
            if (!term) goto done;
            if (!--depth) {
                *value = tr_term_of(context, term);
                status = *value ? TR_ADMITTED : TR_NO_VERDICT;
                goto done;
            }
            fields[used++] = term;
        }
    }
done:
    free(fields);
    free(stack);
    return status;
}

/* Return false only on exhaustion. An open or overflowing sum never
 * acquires a member function and supplies no negative information. */
static bool finite_count(FiniteSort *s, size_t *work) {
    size_t total = 0, height = 1, room = 1;
    for (FiniteHead *h = s->first; h; h = h->next) {
        size_t count = 1;
        if (*work <= h->arity) { *work = 0; return false; }
        *work -= h->arity + 1;
        for (size_t j = 0; j < h->arity; ++j) {
            const FiniteSort *part = h->args[j];
            if (!part->cover.member) return true;
            if (count && part->cover.count > SIZE_MAX / count) { s->open = true; return true; }
            count *= part->cover.count;
            if (height <= part->height) height = part->height+1;
            if (room < part->room+j+1) room = part->room+j+1;
        }
        if (total > SIZE_MAX-count) { s->open = true; return true; }
        total += count;
        h->count = count;
    }
    s->height = height;
    s->room = room;
    s->cover = (TcArgumentCover){total, finite_member};
    return true;
}

/* Only rigid quoted labels with their full, fixed formation arity.
 * Bare symbols have another spelling. Literals, open telescopes and
 * equations with special carriers need a different coverage argument. */
static FiniteSignature *finite_signature(TcTerms *terms, const ProgramView *program, size_t *work) {
    if (!program || program->proof_assumptions || !program->object_signature ||
        tc_length(terms, program->object_signature) != 1 ||
        program->collections || program->cancellation.outer || terms->digits ||
        program->ports >= UINT32_MAX || program->constructors >= UINT32_MAX - program->ports) return NULL;
    size_t n = program->constructors + program->ports;
    if (!n || n > *work) return NULL;
    *work -= n;
    if (!tc_first_order_program(terms, program)) return NULL;
    FiniteSignature *s = calloc(1, sizeof(*s));
    if (!s) return NULL;
    s->capacity = n;
    s->sorts = calloc(n, sizeof(*s->sorts));
    s->heads = calloc(program->constructors, sizeof(*s->heads));
    s->ports = calloc(program->ports+1, sizeof(*s->ports));
    if (!s->sorts || !s->heads || !s->ports) goto failed;
    size_t used = 0;
    for (size_t i = program->constructors; i--;) {
        const TcConstructor *op = program->constructor+i;
        if (op->dependent || tc_kind(terms, op->type) != TC_STRING ||
            tc_constructor(program, op->head) != op) goto failed;
        FiniteSort *sort = finite_sort(s, terms, op->type);
        if (!sort) goto failed;
        if (tc_kind(terms, op->head) != TC_STRING) { sort->open = true; continue; }
        FiniteHead *h = s->heads+i;
        *h = (FiniteHead){.label=op->head,.args=s->ports+used,.next=sort->first};
        sort->first = h;
        for (uint32_t j = tc_last_port(program, op->head); j; j = program->port_link[j-1]) {
            const TcContextPort *port = program->port+j-1;
            if (!port->equational || port->head != op->head) continue;
            if (port->port == UINT32_MAX || port->body || !port->sort ||
                tc_kind(terms, port->sort) != TC_STRING) { sort->open = true; break; }
            if (port->port >= program->ports-used || h->args[port->port]) goto failed;
            h->args[port->port] = finite_sort(s, terms, port->sort);
            if (!h->args[port->port]) goto failed;
            if (port->port >= h->arity) h->arity = port->port+1;
        }
        for (size_t k = 0; k < h->arity; ++k)
            if (!h->args[k]) sort->open = true;
        used += h->arity;
    }
    bool more;
    do {
        more = false;
        for (size_t i = 0; i < s->used; ++i) {
            FiniteSort *sort = s->sorts+i;
            if (sort->open || sort->cover.member) continue;
            if (!finite_count(sort, work)) goto failed;
            if (sort->cover.member) more = true;
        }
    } while (more);
    return s;
failed:
    finite_signature_close(s);
    return NULL;
}

static tr_verdict judgment_domain(void *, size_t, const tr_state *, const tr_term *, uint32_t, size_t *, TcTerm *);

static const TcArgumentCover *judgment_cover(void *data, size_t rule, const tr_state *world,
                                             const tr_term *locals, uint32_t before, size_t *work) {
    JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    if (!sites->formation.program || tc_free_atoms_met(terms) || sites->program->unavailable_point ||
        sites->program->every_instance || sites->program->first_answers || sites->instances_at ||
        sites->program->nlemmas || sites->program->ncomputed || sites->program->proof_question) return NULL;
    TcTerm sort = 0;
    if (judgment_domain(sites, rule, world, locals, before, work, &sort) != TR_ADMITTED ||
        !sort || tc_kind(terms, sort) != TC_STRING) return NULL;
    if (!sites->finite) sites->finite = finite_signature(terms, sites->formation.program, work);
    if (!sites->finite) return NULL;
    uint32_t at = tc_memo_get(&sites->finite->names, sort);
    if (!at || !sites->finite->sorts[at-1].cover.member) return NULL;
    return &sites->finite->sorts[at-1].cover;
}
