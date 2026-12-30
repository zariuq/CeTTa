/* Find a single value of a binding signature, or rule out every
 * constructor for the requested sort. Contexts on one branch only
 * grow. Equal counts of distinct local sorts along it therefore mean
 * the same sorts are available. Such a repeated question contributes
 * no first inhabitant. Keep every binder for the actual witness.
 *
 * Base results, simple arrows and finite collections are covered here.
 * The empty collection needs no element. An open question also supplies
 * names at their declared sorts. All other signatures use enumeration. */
#include "tcalc_lists.generated.h"

typedef struct {
    enum { DOMAIN_OPEN, DOMAIN_CHOOSE, DOMAIN_FIELDS, DOMAIN_YES, DOMAIN_NO } phase;
    TcTerm sort, head, value;
    size_t before, distinct, start, next;
    uint32_t field, arity;
} DomainFrame;

typedef struct {
    DomainFrame *stack;
    size_t depth, capacity;
    TcTerm *locals, *args;
    size_t names, name_room, length, room;
} Domain;

static bool domain_push(Domain *d, TcTerm sort) {
    if (d->depth == d->capacity) {
        DomainFrame *more = tc_memory_more(d->stack, &d->capacity, sizeof(*more));
        if (!more) return false;
        d->stack = more;
    }
    size_t distinct = d->depth ? d->stack[d->depth - 1].distinct : 0;
    d->stack[d->depth++] = (DomainFrame){.sort = sort, .before = d->names,
                                         .distinct = distinct, .start = d->length};
    return true;
}

static bool base_domain(const TcTerms *terms, TcTerm sort) {
    return sort && (tc_kind(terms, sort) == TC_STRING || tc_kind(terms, sort) == TC_SYMBOL);
}

/* READY with no example leaves the ordinary search in charge. END is
 * conclusive. A request to enumerate all values uses no example. */
static TcStoreStatus domain_attempt(TcTerms *terms, const ProgramView *program, TcTerm sort,
                                    TcOpenScope scope, TcTerm atoms, TcTerm *example, uint64_t *remaining) {
    Domain d = {0};
    if (!domain_push(&d, sort)) return TC_STORE_NO_MEMORY;
    TcStoreStatus status = TC_STORE_READY;
    while (d.depth) {
        if (!*remaining) goto interrupted;
        --*remaining;
        DomainFrame *f = &d.stack[d.depth - 1];
        switch (f->phase) {
        case DOMAIN_OPEN: {
            while (tc_form_head(terms, f->sort, "Arrow") && tc_length(terms, f->sort) == 3) {
                TcTerm binder = tc_item(terms, f->sort, 1);
                if (!base_domain(terms, binder)) goto done;
                if (*remaining <= d.names) goto interrupted;
                *remaining -= d.names + 1;
                size_t n = d.names;
                while (n && d.locals[n - 1] != binder) --n;
                if (!n) ++f->distinct;
                if (!tc_push_u32(tc_memory_bytes, &d.locals, &d.names, &d.name_room, binder)) goto failed;
                f->sort = tc_item(terms, f->sort, 2);
            }
            if (tc_length(terms, f->sort) == 2 && tc_builtin_collection_kind(terms, f->sort)) {
                if (example && !(f->value = tc_expression(terms, &f->sort, 1))) goto failed;
                f->phase = DOMAIN_YES;
                break;
            }
            if (!base_domain(terms, f->sort)) goto done;
            if (*remaining < d.names) goto interrupted;
            *remaining -= d.names;
            size_t n = d.names;
            while (n && d.locals[n - 1] != f->sort) --n;
            if (n) {
                if (example) {
                    if (d.names - n > INT64_MAX) goto done;
                    TcTerm i = tc_integer(terms, (int64_t)(d.names - n));
                    if (!i || !(f->value = tc_binding_form(terms, TC_BINDER_INDEX, &i, 1))) goto failed;
                }
                f->phase = DOMAIN_YES;
                break;
            }
            f->phase = DOMAIN_CHOOSE;
            for (size_t i = 0; i < scope.count; ++i) {
                if (!*remaining) goto interrupted;
                --*remaining;
                if (scope.name[i].sort == f->sort) {
                    f->value = scope.name[i].name;
                    f->phase = DOMAIN_YES;
                    break;
                }
            }
            if (f->phase == DOMAIN_YES) break;
            for (uint32_t i = 0; atoms && i < tc_length(terms, atoms); ++i) {
                if (!*remaining) goto interrupted;
                --*remaining;
                TcTerm value = tc_item(terms, atoms, i);
                if (tc_item(terms, tc_item(terms, value, 0), 1) == f->sort) {
                    f->value = value;
                    f->phase = DOMAIN_YES;
                    break;
                }
            }
            if (f->phase == DOMAIN_YES) break;
            for (size_t i = d.depth - 1; i && d.stack[i-1].distinct == f->distinct; --i) {
                if (!*remaining) goto interrupted;
                --*remaining;
                if (d.stack[i-1].sort == f->sort) { f->phase = DOMAIN_NO; break; }
            }
            break;
        }
        case DOMAIN_CHOOSE: {
            if (f->next == program->constructors) { f->phase = DOMAIN_NO; break; }
            const TcConstructor *op = program->constructor + f->next++;
            if (op->type != f->sort) break;
            f->head = op->head;
            if (tc_collection_law(program->collection, program->collections, f->head)) {
                if (example && !(f->value = tc_expression(terms, &f->head, 1))) goto failed;
                f->phase = DOMAIN_YES;
                break;
            }
            f->field = f->arity = 0;
            for (uint32_t j = tc_last_port(program, f->head); j; j = program->port_link[j-1]) {
                if (!*remaining) goto interrupted;
                --*remaining;
                const TcContextPort *p = &program->port[j-1];
                if (!p->equational || p->head != f->head) continue;
                if (p->port >= program->ports || p->port >= UINT32_MAX-1) goto done;
                if (p->port >= f->arity) f->arity = p->port + 1;
            }
            d.length = f->start;
            if (example && !tc_push_u32(tc_memory_bytes, &d.args, &d.length, &d.room, f->head)) goto failed;
            f->phase = DOMAIN_FIELDS;
            break;
        }
        case DOMAIN_FIELDS: {
            if (f->field < f->arity) {
                const TcContextPort *p = tc_port(program, f->head, f->field++, true);
                if (!p || !p->sort) goto done;
                if (!domain_push(&d, p->sort)) goto failed;
                break;
            }
            if (example && !(f->value = tc_expression(terms, d.args + f->start, f->arity + 1))) goto failed;
            f->phase = DOMAIN_YES;
            break;
        }
        case DOMAIN_YES:
        case DOMAIN_NO: {
            bool found = f->phase == DOMAIN_YES;
            if (example && found) for (size_t i = f->before; i < d.names; ++i) {
                if (!*remaining) goto interrupted;
                --*remaining;
                f->value = tc_binding_form(terms, TC_BINDER_LAMBDA, &f->value, 1);
                if (!f->value) goto failed;
            }
            d.names = f->before;
            d.length = f->start;
            if (!--d.depth) {
                if (!found) status = TC_STORE_END;
                else if (example) *example = f->value;
                break;
            }
            if (!found) d.stack[d.depth-1].phase = DOMAIN_CHOOSE;
            else if (example && !tc_push_u32(tc_memory_bytes, &d.args, &d.length, &d.room, f->value)) goto failed;
            break;
        }
        }
    }
    goto done;
interrupted:
    status = TC_STORE_INTERRUPTED;
    goto done;
failed:
    status = TC_STORE_NO_MEMORY;
done:
    free(d.stack);
    free(d.args);
    free(d.locals);
    return status;
}

static TcStoreStatus domain_search(TcTerms *terms, const ProgramView *program, TcTerm sort,
                                   TcOpenScope scope, TcTerm *example, uint64_t *remaining) {
    if (program->proof_assumptions || !program->object_signature ||
        tc_length(terms, program->object_signature) != 1) return TC_STORE_READY;
    for (size_t i = 0; i < scope.count; ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        if (!base_domain(terms, scope.name[i].sort)) return TC_STORE_READY;
    }
    for (size_t i = 0; i < program->constructors; ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        const TcConstructor *op = program->constructor + i;
        if (op->dependent || !base_domain(terms, op->type) || tc_kind(terms, op->head) != TC_STRING)
            return TC_STORE_READY;
    }
    for (size_t i = 0; i < program->collections; ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        const TcCollectionLaw *law = program->collection + i;
        const TcConstructor *op = tc_constructor(program, law->head);
        if (!op || op->type != law->sort || !tc_element_sort(terms, program, law->head))
            return TC_STORE_READY;
    }
    TcStoreStatus result = domain_attempt(terms, program, sort, scope, 0, example, remaining);
    if (result != TC_STORE_END) return result;
    /* A negative answer must include every typed atom of the question.
     * An unrelated name cannot inhabit a different missing sort. */
    TcTerm atoms;
    TcDecision check = tc_question_atoms(terms, program, 0, &atoms, remaining);
    if (check == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
    if (check != TC_DECIDED_ADMITTED) return TC_STORE_INTERRUPTED;
    return atoms ? domain_attempt(terms, program, sort, scope, atoms, example, remaining) : TC_STORE_END;
}

/* A literal already free under rigid constructors cannot become fresh
 * by filling in a sibling. Do not descend into an application: the
 * function may discard its argument. As for rigid clashes, bounded
 * inspection is only a way to refute a branch, never to accept it. */
static bool fixed_occurrence(const TcTerms *terms, const ProgramView *program,
                             TcTerm name, TcTerm term, unsigned *left) {
    if (!name || !*left) return false;
    --*left;
    if (tc_free_name(terms, term) == name) return true;
    uint32_t n = tc_length(terms, term);
    if (n < 2) return false;
    if (tc_binder_tag(terms, term) == TC_BINDER_LAMBDA)
        return fixed_occurrence(terms, program, name, tc_item(terms, term, 1), left);
    if (tc_binder_tag(terms, term) != TC_SYNTAX) return false;
    TcTerm head = tc_item(terms, term, 0);
    if (!tc_constructor(program, head)) return false;
    if (!tc_rigid_head(terms, program, term)) {
        const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
        if (!law || law->flatten || law->unit) return false;
    }
    for (uint32_t i = 1; i < n && *left; ++i)
        if (fixed_occurrence(terms, program, name, tc_item(terms, term, i), left)) return true;
    return false;
}

static bool rigid_freshness(const TcTerms *terms, const ProgramView *program) {
    return !program->proof_assumptions && !terms->digits && !terms->norm_count &&
           !program->norm_cancels && !program->norm_carriers;
}

/* The first member may start an unbounded search. Check every fixed
 * member for a contradiction before asking for any local witnesses.
 * The body imposes no condition at all on an empty collection. */
static TcStoreStatus each_freshness(TcTerms *terms, const ProgramView *program, TcTerm value,
                                    TcTerm body, uint64_t *remaining) {
    bool many = tc_form_head(terms, body, "when");
    uint32_t end = many ? tc_length(terms, body) : 2;
    for (uint32_t j = 1; j < end; ++j) {
        TcTerm test = many ? tc_item(terms, body, j) : body;
        if (!tc_form_head(terms, test, "fresh-literal")) continue;
        TcTerm name = tc_item(terms, test, 2), subject = tc_item(terms, test, 3);
        TcStoreStatus status = TC_STORE_READY;
        TcBinder *binder = tc_binder_new(terms);
        if (!binder) return TC_STORE_NO_MEMORY;
        for (uint32_t i = 1; i < tc_length(terms, value); ++i) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
            --*remaining;
            TcTerm member = tc_item(terms, value, i);
            if (tc_form_head(terms, member, "@rest")) continue;
            TcTerm inside = tc_binder_substitute(binder, subject, member);
            if (!inside) { status = TC_STORE_NO_MEMORY; break; }
            unsigned left = 64;
            if (fixed_occurrence(terms, program, name, inside, &left)) { status = TC_STORE_END; break; }
        }
        tc_binder_free(binder);
        if (status != TC_STORE_READY) return status;
    }
    return TC_STORE_READY;
}

static TcStoreStatus necessary_freshness(TcTerms *terms, PartStore *store, TcTerm goal,
                                         uint64_t *remaining) {
    const ProgramView *program = store->program;
    if (!rigid_freshness(terms, program)) return TC_STORE_READY;
    TcTerm body = goal;
    bool each = tc_form_head(terms, goal, "each");
    if (each) {
        body = tc_item(terms, goal, 3);
        if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_length(terms, body) != 2)
            return TC_STORE_READY;
    }
    if (tc_form_head(terms, goal, "scope")) body = tc_item(terms, goal, 2);
    while (tc_binder_tag(terms, body) == TC_BINDER_LAMBDA) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        body = tc_item(terms, body, 1);
    }
    if (!tc_form_head(terms, body, "fresh-literal")) return TC_STORE_READY;
    if (each) {
        TcTerm value = tc_item(terms, goal, 2), sort = tc_item(terms, goal, 1);
        if (!tc_ground(terms, value) || !tc_ground(terms, sort) ||
            tc_locally_closed(terms, value) != TC_DECIDED_ADMITTED ||
            tc_locally_closed(terms, sort) != TC_DECIDED_ADMITTED) return TC_STORE_READY;
        TcStoreStatus status = premise_collection(terms, store, sort, &value, store->scope, remaining);
        if (status == TC_STORE_NO_MEMORY || status == TC_STORE_INTERRUPTED) return status;
        if (status != TC_STORE_READY) return TC_STORE_READY;
        return each_freshness(terms, program, value, body, remaining);
    }
    TcTerm name = tc_item(terms, body, 2), subject = tc_item(terms, body, 3);
    if (tc_has_binding(terms, subject)) {
        TcBinder *binder = tc_binder_new(terms);
        if (!binder) return TC_STORE_NO_MEMORY;
        TcDecision status = tc_binder_compute(binder, subject, remaining, &subject);
        tc_binder_free(binder);
        if (status == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
        if (status != TC_DECIDED_ADMITTED) return TC_STORE_READY;
    }
    unsigned left = 64;
    return fixed_occurrence(terms, program, name, subject, &left) ? TC_STORE_END : TC_STORE_READY;
}

/* A later empty domain can rule out every branch of an earlier open
 * choice. Under each, the body is necessary only on a known nonempty
 * input. An unresolved input, a new object scope or a type depending
 * on a member leaves the premise in its original position. */
static TcStoreStatus necessary_domains(TcTerms *terms, PartStore *store, TcTerm later,
                                       uint64_t *remaining) {
    for (uint32_t i = 0; i < tc_length(terms, later); ++i) {
        TcTerm goal = tc_item(terms, later, i), body = goal;
        TcStoreStatus possible = necessary_freshness(terms, store, goal, remaining);
        if (possible != TC_STORE_READY) return possible;
        while (tc_form_head(terms, body, "each") && tc_length(terms, body) == 4) {
            if (!*remaining) return TC_STORE_INTERRUPTED;
            --*remaining;
            TcTerm test = tc_item(terms, body, 3);
            if (tc_binder_tag(terms, test) != TC_BINDER_LAMBDA || tc_length(terms, test) != 2) break;
            body = tc_item(terms, test, 1);
        }
        if (!tc_form_head(terms, body, "inhabited") || tc_length(terms, body) < 2) continue;
        TcTerm sort = tc_item(terms, body, 1);
        if (!base_domain(terms, sort)) continue;
        while (goal != body) {
            TcTerm value = tc_item(terms, goal, 2), type = tc_item(terms, goal, 1);
            if (!tc_ground(terms, value) || !tc_ground(terms, type) ||
                tc_locally_closed(terms, value) != TC_DECIDED_ADMITTED ||
                tc_locally_closed(terms, type) != TC_DECIDED_ADMITTED) break;
            TcStoreStatus ready = premise_collection(terms, store, type, &value, store->scope, remaining);
            if (ready == TC_STORE_NO_MEMORY) return ready;
            if (ready != TC_STORE_READY || tc_length(terms, value) <= 1) break;
            goal = tc_item(terms, tc_item(terms, goal, 3), 1);
        }
        if (goal != body) continue;
        TcStoreStatus status = domain_search(terms, store->program, sort, store->scope, NULL, remaining);
        if (status != TC_STORE_READY) return status;
    }
    return TC_STORE_READY;
}
