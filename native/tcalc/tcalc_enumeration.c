/* Enumerate the terms of a signature for the inputs of scoped calls.
 *
 * At rank k extend every operation by tuple k. A tuple is the diagonal
 * product of its fields' ranks. Each field index is at most k, and we
 * introduce index k before using it. Induction on a finite term then
 * gives a finite place for that term. Collections and application use
 * another coordinate for their arity.
 *
 * Indices are kept in the term bank. Only when a candidate is borrowed
 * by an individual call do we substitute the names of its caller.
 * A new premise-local name is never part of that substitution.
 */
#include "tcalc_derivation.h"
#include "tcalc_collection.h"
#include "tcalc_scoped.h"

#include <stdlib.h>

typedef struct {
    TcTerm head;
    uint32_t arity;
    bool variadic;
} Operation;

struct TcTermSupply {
    TcTerm *term;
    size_t count, capacity;
    Operation *operation;
    size_t operations, slots, next;
    TcTerm block;
    bool projected;
};

void tc_term_supply_free(TcTermSupply *bank) {
    if (!bank) return;
    free(bank->operation);
    free(bank->term);
    free(bank);
}

static bool append(TcTermSupply *bank, TcTerm term) {
    if (!term) return false;
    if (bank->count == bank->capacity) {
        if (bank->capacity > SIZE_MAX / 2 / sizeof(TcTerm)) return false;
        size_t size = bank->capacity ? 2 * bank->capacity : 16;
        TcTerm *p = realloc(bank->term, size * sizeof(*p));
        if (!p) return false;
        bank->term = p;
        bank->capacity = size;
    }
    bank->term[bank->count++] = term;
    return true;
}

static bool operation(TcTermSupply *bank, TcTerm head, uint32_t arity, bool variadic) {
    if (!head) return false;
    for (size_t i = 0; i < bank->operations; ++i) {
        Operation op = bank->operation[i];
        if (op.head == head && op.arity == arity && op.variadic == variadic) return true;
    }
    if (bank->operations == bank->slots) {
        if (bank->slots > SIZE_MAX / 2 / sizeof(Operation)) return false;
        size_t size = bank->slots ? 2 * bank->slots : 16;
        Operation *p = realloc(bank->operation, size * sizeof(*p));
        if (!p) return false;
        bank->operation = p;
        bank->slots = size;
    }
    bank->operation[bank->operations++] = (Operation){head,arity,variadic};
    return true;
}

/* A dependent constructor carries its own telescope. Other constructors
 * have one formation port per field. A rewrite context alone does not
 * add a field to the signature. */
static TcDecision signature(TcTerms *terms, const ProgramView *program, TcTermSupply *bank,
                             uint64_t *remaining) {
    for (size_t i = 0; i < program->constructors; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcConstructor c = program->constructor[i];
        uint32_t arity = c.fields;
        bool variadic = false;
        if (!c.dependent) {
            for (size_t j = 0; j < program->ports; ++j) {
                TcContextPort port = program->port[j];
                if (!port.equational || port.head != c.head) continue;
                if (port.port == UINT32_MAX) variadic = true;
                else if (arity <= port.port) arity = port.port + 1;
            }
        }
        if (arity || variadic) {
            if (!operation(bank, c.head, arity, variadic)) return TC_DECIDED_NO_MEMORY;
        } else {
            /* The query projection sends a symbol and the application
             * of that symbol to zero arguments to the same constant.
             * The native term algebra can still distinguish the two. */
            if (!append(bank, tc_expression(terms, &c.head, 1))) return TC_DECIDED_NO_MEMORY;
            if ((!bank->projected || tc_kind(terms, c.head) != TC_SYMBOL) && !append(bank, c.head))
                return TC_DECIDED_NO_MEMORY;
        }
    }
    for (size_t i = 0; i < program->collections; ++i) {
        TcCollectionLaw law = program->collection[i];
        if (!operation(bank, law.head, 0, true) ||
            (law.rest && !operation(bank, law.rest, 0, true))) return TC_DECIDED_NO_MEMORY;
    }
    for (size_t i = 0; i < program->ports; ++i) {
        TcTerm type = program->port[i].sort;
        if (!bank->block && tc_variadic_arrow(terms, type)) {
            bank->block = tc_symbol(terms, "@bind", 5);
            if (!bank->block) return TC_DECIDED_NO_MEMORY;
        }
        if (type && tc_builtin_collection_kind(terms, type) && !operation(bank, type, 0, true))
            return TC_DECIDED_NO_MEMORY;
    }
    if (!operation(bank, tc_binding(terms, TC_BINDER_LAMBDA), 1, false) ||
        !operation(bank, tc_binding(terms, TC_BINDER_APPLY), 2, true))
        return TC_DECIDED_NO_MEMORY;
    return TC_DECIDED_ADMITTED;
}

static TcDecision extend(TcTerms *terms, TcTermSupply *bank, uint64_t *remaining) {
    if (!*remaining || bank->next > UINT32_MAX) return TC_DECIDED_INTERRUPTED;
    --*remaining;
    TcTerm index = tc_integer(terms, (int64_t)bank->next);
    if (!index || !append(bank, tc_binding_form(terms, TC_BINDER_INDEX, &index, 1)))
        return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; i < bank->operations; ++i) {
        Operation op = bank->operation[i];
        uint64_t index_tuple = bank->next;
        uint64_t arity = op.arity;
        if (op.variadic) arity += tc_split_rank(&index_tuple);
        if (!arity && index_tuple) continue;
        if (arity >= UINT32_MAX || arity >= *remaining || arity >= SIZE_MAX / sizeof(TcTerm)) {
            *remaining = 0;
            return TC_DECIDED_INTERRUPTED;
        }
        *remaining -= arity + 1;
        TcTerm local[8];
        TcTerm *fields = arity < 8 ? local : malloc((arity + 1) * sizeof(*fields));
        if (!fields) return TC_DECIDED_NO_MEMORY;
        fields[0] = op.head;
        for (uint32_t j = 1; j <= arity; ++j) {
            uint64_t at = j == arity ? index_tuple : tc_split_rank(&index_tuple);
            fields[j] = bank->term[at];
        }
        TcTerm result = tc_expression(terms, fields, (uint32_t)arity + 1);
        if (fields != local) free(fields);
        if (!append(bank, result)) return TC_DECIDED_NO_MEMORY;
    }
    if (bank->block) {
        uint64_t at = bank->next;
        uint64_t n = tc_split_rank(&at);
        if (n >= *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
        *remaining -= n + 1;
        TcTerm fields[] = {bank->block, tc_integer(terms, (int64_t)n), bank->term[at]};
        if (!fields[1]) return TC_DECIDED_NO_MEMORY;
        for (uint64_t j = 0; j < n; ++j) {
            fields[2] = tc_binding_form(terms, TC_BINDER_LAMBDA, fields + 2, 1);
            if (!fields[2]) return TC_DECIDED_NO_MEMORY;
        }
        if (!append(bank, tc_expression(terms, fields, 3))) return TC_DECIDED_NO_MEMORY;
    }
    ++bank->next;
    return TC_DECIDED_ADMITTED;
}

static void propose(TcTerm *values, size_t *used, size_t count, TcTerm candidate) {
    if (!candidate || *used == count) return;
    for (size_t j = 0; j < *used; ++j) if (values[j] == candidate) return;
    values[(*used)++] = candidate;
}

static TcDecision function_terms(TcTerms *terms, const ProgramView *program, TcTerm abstraction,
                                 TcTerm *values, size_t count, size_t *used) {
    if (!abstraction) return TC_DECIDED_NO_MEMORY;
    propose(values, used, count, abstraction);
    for (size_t k = 0; k < program->ports && *used < count; ++k) {
        TcContextPort port = program->port[k];
        if (!port.equational || !port.body || port.port || tc_port(program, port.head, 1, true))
            continue;
        TcTerm fields[] = {port.head, abstraction};
        TcTerm wrapped = tc_expression(terms, fields, 2);
        if (!wrapped) return TC_DECIDED_NO_MEMORY;
        propose(values, used, count, wrapped);
    }
    return TC_DECIDED_ADMITTED;
}

/* A known endpoint can fill an earlier request. A function producing
 * the requested output can either abstract over an argument or ignore
 * it. Enclosing names are already open in this frame. This finite
 * supply never adds a proof or restricts the grammar enumeration. */
static TcDecision local_terms(TcTerms *terms, const ProgramView *program, TcTerm goal, TcTerm later,
                              TcTerm *values, size_t count, size_t *used, uint64_t *remaining) {
    for (uint32_t j = 0; later && j < tc_length(terms, later) && *used < count; ++j) {
        TcTerm p = tc_item(terms, later, j);
        if (!tc_transition_premise(terms, p, NULL)) continue;
        for (uint32_t k = 2; k < 4; ++k) {
            TcTerm value = tc_item(terms, p, k);
            if (tc_ground(terms, value)) propose(values, used, count, value);
        }
    }
    if (!goal || *used == count) return TC_DECIDED_ADMITTED;
    TcTerm in = tc_item(terms, goal, 2), out = tc_item(terms, goal, 3);
    if (tc_ground(terms, out)) propose(values, used, count, out);
    if (tc_kind(terms, in) != TC_EXPRESSION) return TC_DECIDED_ADMITTED;
    for (uint32_t j = 1; j < tc_length(terms, in) && *used < count; ++j) {
        TcTerm arg = tc_item(terms, in, j);
        if (!tc_ground(terms, arg)) continue;
        propose(values, used, count, arg);
        if (!tc_ground(terms, out) || *used == count) continue;
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm abstraction = tc_scoped_abstract(terms, arg, out);
        if (abstraction && function_terms(terms, program, abstraction, values, count, used)
                              != TC_DECIDED_ADMITTED) return TC_DECIDED_NO_MEMORY;
    }
    if (tc_ground(terms, out) && *used < count) {
        TcTerm constant = tc_binding_form(terms, TC_BINDER_LAMBDA, &out, 1);
        return function_terms(terms, program, constant, values, count, used);
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision supply_through(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                                 size_t rank, bool projected, uint64_t *remaining) {
    if (*supply && (*supply)->projected != projected) return TC_DECIDED_HOST_ERROR;
    if (!*supply) {
        TcTermSupply *created = calloc(1, sizeof(*created));
        if (!created) return TC_DECIDED_NO_MEMORY;
        created->projected = projected;
        TcDecision status = signature(terms, program, created, remaining);
        if (status != TC_DECIDED_ADMITTED) { tc_term_supply_free(created); return status; }
        *supply = created;
    }
    TcTermSupply *bank = *supply;
    while (bank->count <= rank) {
        size_t start = bank->count;
        TcDecision status = extend(terms, bank, remaining);
        if (status != TC_DECIDED_ADMITTED) { bank->count = start; return status; }
    }

    return TC_DECIDED_ADMITTED;
}

/* Return a closed abstraction as written. A call may instantiate the
 * leading lambdas with exactly the names visible to its caller. */
TcDecision tc_term_at(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                       size_t rank, TcTerm *value, uint64_t *remaining) {
    *value = 0;
    TcDecision status = supply_through(terms, program, supply, rank, true, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTerm x = (*supply)->term[rank];
    if (!tc_has_binding(terms, x)) { *value = x; return TC_DECIDED_ADMITTED; }
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    status = tc_binder_substitute_scope(binder, x, NULL, 0, value);
    tc_binder_free(binder);
    return status;
}

TcDecision tc_term_prefix(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                          TcOpenScope scope, TcTerm goal, TcTerm later,
                          size_t count, TcTerm **values, uint64_t *remaining) {
    *values = NULL;
    if (!count) return TC_DECIDED_ADMITTED;
    TcDecision filled = supply_through(terms, program, supply, count - 1, false, remaining);
    if (filled != TC_DECIDED_ADMITTED) return filled;
    TcTermSupply *bank = *supply;
    if (scope.count > UINT32_MAX || scope.count > SIZE_MAX / sizeof(TcBinderImage) ||
        count > SIZE_MAX / sizeof(TcTerm)) return TC_DECIDED_NO_MEMORY;
    TcTerm *opened = calloc(count, sizeof(*opened));
    TcBinderImage *image = scope.count ? malloc(scope.count * sizeof(*image)) : NULL;
    TcBinder *binder = tc_binder_new(terms);
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (opened && binder && (!scope.count || image)) {
        for (uint32_t j = 0; j < scope.count; ++j)
            image[j] = (TcBinderImage){j, scope.name[scope.count - j - 1].name};
        size_t used = 0;
        status = local_terms(terms, program, goal, later, opened, count, &used, remaining);
        for (size_t i = 0; i < scope.count && used < count; ++i)
            propose(opened, &used, count, scope.name[i].name);
        for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < count - used; ++i) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            TcTerm term = bank->term[i];
            if (!tc_has_binding(terms, term)) { opened[used+i] = term; continue; }
            TcDecision seen = tc_binder_substitute_scope(binder, term, image, (uint32_t)scope.count, &opened[used+i]);
            if (seen == TC_DECIDED_DECLINED) opened[used+i] = 0;
            else if (seen != TC_DECIDED_ADMITTED) { status = seen; break; }
        }
    }
    free(image);
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED) *values = opened;
    else free(opened);
    return status;
}
