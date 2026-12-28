#include "library_csp.h"
#include "symbol.h"
#include "../native/asp/asp_hall_v1.h"

#include <stdlib.h>
#include <string.h>

/* Groups are (KEY V ...) with ground keys and values; anything else is not
 * this library's to answer. */
static bool groups_shape(Atom *groups, uint32_t *nitems) {
    if (!groups || groups->kind != ATOM_EXPR)
        return false;
    uint64_t n = 0u;
    for (CettaExprIndex g = 0u; g < groups->expr.len; g++) {
        Atom *group = groups->expr.elems[g];
        if (group->kind != ATOM_EXPR || group->expr.len < 1u ||
            atom_has_vars(group))
            return false;
        n += group->expr.len - 1u;
    }
    if (n >= UINT32_MAX || groups->expr.len >= UINT32_MAX)
        return false;
    *nitems = (uint32_t)n;
    return true;
}

static bool closed_value(const CettaTermEquality *eq, Atom *a) {
    /* A non-reflexive value cannot identify a vertex of a matching. */
    return a && !atom_has_vars(a) && (!eq || eq->equal_atoms(a, a));
}

CettaDistinctStatus cetta_distinct_project(const CettaTermEquality *eq,
                                            const CettaDistinctRow *rows, uint32_t count,
                                            const CettaDistinctOffer *ask,
                                            CettaDistinctProjection *out) {
    out->ngroups = out->nvalues = 0u;
    if ((count && !rows) || (ask && !closed_value(eq, ask->value)))
        return CETTA_DISTINCT_OPEN;
    uint32_t item = ASP_HALL_NONE;
    uint64_t total = 0u;
    if (count == UINT32_MAX)
        return CETTA_DISTINCT_INTERRUPTED;
    for (uint32_t g = 0u; g < count; ++g) {
        if (total + rows[g].count >= UINT32_MAX)
            return CETTA_DISTINCT_INTERRUPTED;
        if (rows[g].count && !rows[g].items)
            return CETTA_DISTINCT_OPEN;
        for (uint32_t k = 0; k < rows[g].count; ++k) {
            Atom *value = rows[g].items[k];
            if (!closed_value(eq, value))
                return CETTA_DISTINCT_OPEN;
            if (ask && ask->group == g && item == ASP_HALL_NONE &&
                (eq ? eq->equal_atoms(value, ask->value) : atom_eq(value, ask->value)))
                item = (uint32_t)total + k;
        }
        total += rows[g].count;
    }
    if (ask && item == ASP_HALL_NONE)
        return CETTA_DISTINCT_ABSENT;
    if (total > SIZE_MAX / sizeof(uint32_t))
        return CETTA_DISTINCT_INTERRUPTED;
    uint32_t n = total ? (uint32_t)total : 1u;
    uint32_t *group = malloc(sizeof(*group) * n);
    uint32_t *clique = malloc(sizeof(*clique) * n);
    bool filter = !ask && out->supported;
    bool need_pool = filter && out->values;
    uint8_t *reserved = need_pool ? malloc(n) : NULL;
    CettaAtomOrdinals values = {.equality = eq};
    AspHall *h = NULL;
    bool ok = group && clique && (!need_pool || reserved);
    uint32_t i = 0u;
    for (uint32_t g = 0u; ok && g < count; ++g) {
        for (uint32_t k = 0u; ok && k < rows[g].count; ++k) {
            int64_t v = cetta_atom_intern(&values, rows[g].items[k]);
            ok = v >= 0;
            group[i] = g;
            clique[i++] = (uint32_t)v;
        }
    }
    if (ok) {
        AspHallShape shape = {i, group, count, clique, values.len};
        h = asp_hall_new(&shape);
        ok = h != NULL;
    }
    CettaDistinctStatus status = filter ? CETTA_DISTINCT_DOMAINS : CETTA_DISTINCT_WITNESS;
    if (ok) {
        AspHallWhy why;
        bool possible = filter ? asp_hall_supports(h, out->supported, reserved, &why)
                               : asp_hall_feasible(h, &why);
        if (!possible) {
            status = CETTA_DISTINCT_SHORTAGE;
            if (filter)
                memset(out->supported, 0, (size_t)total);
        } else if (ask && asp_hall_match(h, ask->group) != clique[item]) {
            /* Only this row changes. Start with the matching already found. */
            uint32_t first = item;
            while (first && group[first - 1] == group[item])
                first--;
            uint32_t end = first + rows[group[item]].count;
            for (uint32_t j = first; j < end; j++)
                if (j != item)
                    asp_hall_exclude(h, j);
            if (!asp_hall_feasible(h, NULL)) {
                for (uint32_t j = first; j < end; j++)
                    if (j != item)
                        asp_hall_include(h, j);
                ok = asp_hall_reservation(h, clique[item], &why);
                possible = false;
                status = CETTA_DISTINCT_EXCLUDED;
            }
        }
        if (!possible && ok) {
            out->ngroups = why.ngroups;
            if (out->groups)
                memcpy(out->groups, why.groups, why.ngroups * sizeof(*out->groups));
            for (uint32_t j = 0u; out->values && j < why.ncliques; ++j)
                out->values[out->nvalues++] = values.items[why.cliques[j]];
        } else if (reserved && ok) {
            for (uint32_t c = 0u; c < values.len; ++c)
                if (reserved[c])
                    out->values[out->nvalues++] = values.items[c];
        } else if (ok && out->values) {
            /* A row may offer a different spelling of the same value.
             * Return an actual offer of that row in the witness. */
            uint32_t start = 0;
            for (uint32_t g = 0u; g < count; ++g) {
                uint32_t matched = asp_hall_match(h, g);
                for (uint32_t k = 0; k < rows[g].count; ++k)
                    if (clique[start + k] == matched) {
                        out->values[out->nvalues++] = rows[g].items[k];
                        break;
                    }
                start += rows[g].count;
            }
        }
    }
    asp_hall_free(h);
    cetta_atom_ordinals_free(&values);
    free(group);
    free(clique);
    free(reserved);
    return ok ? status : CETTA_DISTINCT_INTERRUPTED;
}

/* Filtering is an endomorphism on rows. With no full assignment every
 * row is empty, including those outside the deficient subfamily. */
static Atom *filtered(Arena *a, Atom *groups, const CettaDistinctProjection *out) {
    Atom *answer = atom_expr_builder_begin(a, groups->expr.len);
    if (!answer)
        return NULL;
    uint32_t i = 0;
    for (CettaExprIndex g = 0; g < groups->expr.len; g++) {
        const Atom *row = groups->expr.elems[g];
        CettaExprIndex kept = 1;
        for (CettaExprIndex j = 1; j < row->expr.len; ++j)
            kept += out->supported[i + j - 1] != 0;
        Atom *draft = atom_expr_builder_begin(a, kept);
        if (!draft)
            return NULL;
        CettaExprIndex at = 0;
        for (CettaExprIndex j = 0; j < row->expr.len; ++j)
            if ((!j || out->supported[i++]) &&
                !(draft->expr.elems[at++] = atom_deep_copy(a, row->expr.elems[j])))
                return NULL;
        if (!(answer->expr.elems[g] = atom_expr_builder_finish(a, draft)))
            return NULL;
    }
    return atom_expr_builder_finish(a, answer);
}

static Atom *certificate(Arena *a, Atom *groups, Atom *ask, const CettaDistinctProjection *out) {
    uint32_t size = out->ngroups ? out->ngroups : (uint32_t)groups->expr.len;
    Atom *keys = atom_expr_builder_begin(a, size);
    if (!keys)
        return NULL;
    for (uint32_t j = 0; j < size; j++) {
        uint32_t g = out->ngroups ? out->groups[j] : j;
        Atom *key = atom_deep_copy(a, groups->expr.elems[g]->expr.elems[0]);
        if (!key)
            return NULL;
        if (!out->ngroups) {
            Atom *value = atom_deep_copy(a, out->values[j]);
            if (!value || !(key = atom_expr2(a, key, value)))
                return NULL;
        }
        keys->expr.elems[j] = key;
    }
    keys = atom_expr_builder_finish(a, keys);
    Atom *tag = atom_symbol(a, out->ngroups ? "hall" : "sdr");
    if (!keys || !tag)
        return NULL;
    if (!out->ngroups)
        return atom_expr2(a, tag, keys);
    Atom *pool = atom_expr_builder_begin(a, out->nvalues);
    if (!pool)
        return NULL;
    for (uint32_t j = 0; j < out->nvalues; ++j)
        if (!(pool->expr.elems[j] = atom_deep_copy(a, out->values[j])))
            return NULL;
    pool = atom_expr_builder_finish(a, pool);
    Atom *hall = pool ? atom_expr3(a, tag, keys, pool) : NULL;
    if (!hall || !ask)
        return hall;
    Atom *because = atom_symbol(a, "because"), *neq = atom_symbol(a, "/=");
    Atom *key = atom_deep_copy(a, ask->expr.elems[0]);
    Atom *value = atom_deep_copy(a, ask->expr.elems[1]);
    Atom *claim = neq && key && value ? atom_expr3(a, neq, key, value) : NULL;
    return claim && because ? atom_expr3(a, because, claim, hall) : NULL;
}

typedef enum { REPRESENTATIVES, DOMAINS, REASON } Observation;

static bool observe(const CettaTermEquality *eq, Arena *a, Atom *head, Atom **args, uint32_t nargs,
                    CettaCallOutcome *out, Observation how) {
    uint32_t nitems;
    if (nargs != (how == REASON ? 2u : 1u) || !groups_shape(args[0], &nitems))
        return false;
    Atom *groups = args[0], *ask = how == REASON ? args[1] : NULL;
    if (ask && (ask->kind != ATOM_EXPR || ask->expr.len != 2 ||
                !closed_value(eq, ask->expr.elems[0]) || atom_has_vars(ask)))
        return false;
    uint32_t n = (uint32_t)groups->expr.len;
    size_t room = n ? n : 1;
    CettaDistinctRow *rows = calloc(room, sizeof(*rows));
    CettaDistinctProjection projection = {
        .groups = how != DOMAINS ? calloc(room, sizeof(*projection.groups)) : NULL,
        .values = how != DOMAINS ? calloc(room, sizeof(*projection.values)) : NULL,
        .supported = how == DOMAINS ? malloc(nitems ? nitems : 1) : NULL,
    };
    Atom *value = NULL;
    bool accepted = true;
    if (!rows || (how == DOMAINS ? !projection.supported : !projection.groups || !projection.values))
        goto finish;
    CettaDistinctOffer offer = {n, ask ? ask->expr.elems[1] : NULL};
    CettaAtomOrdinals keys = {.equality = eq};
    for (uint32_t g = 0; g < n; ++g) {
        Atom *row = groups->expr.elems[g], *key = row->expr.elems[0];
        if (how != REPRESENTATIVES) {
            /* Keys name the constrained positions. A repeated key would
             * make a question about a particular position ambiguous. */
            int64_t id = closed_value(eq, key) ? cetta_atom_intern(&keys, key) : (int64_t)n;
            if (id != g) {
                cetta_atom_ordinals_free(&keys);
                accepted = id < 0;
                goto finish;
            }
        }
        rows[g] = (CettaDistinctRow){row->expr.elems + 1, (uint32_t)row->expr.len - 1u};
        if (ask && eq->equal_atoms(key, ask->expr.elems[0]))
            offer.group = g;
    }
    cetta_atom_ordinals_free(&keys);
    CettaDistinctStatus status = cetta_distinct_project(eq, rows, n, ask ? &offer : NULL, &projection);
    if (status == CETTA_DISTINCT_OPEN)
        accepted = false;
    else if (status == CETTA_DISTINCT_ABSENT) {
        Atom *absent = atom_symbol(a, "absent"), *pair = atom_deep_copy(a, ask);
        value = absent && pair ? atom_expr2(a, absent, pair) : NULL;
    } else if (status != CETTA_DISTINCT_INTERRUPTED)
        value = how == DOMAINS ? filtered(a, groups, &projection)
                               : certificate(a, groups, status == CETTA_DISTINCT_EXCLUDED ? ask : NULL,
                                             &projection);
finish:
    free(rows);
    free(projection.groups);
    free(projection.values);
    free(projection.supported);
    if (!accepted)
        return false;
    if (!value) {
        Atom *call = ask ? atom_expr3(a, head, groups, ask) : atom_expr2(a, head, groups);
        value = atom_error(a, call, atom_string(a, "out of memory"));
    }
    *out = (CettaCallOutcome){.kind = CETTA_CALL_VALUE, .term = value,
                              .result_form = CETTA_CALL_RESULT_EXPRESSION};
    return value != NULL;
}

bool cetta_distinct_witness(Arena *arena, Atom *head, Atom **args, uint32_t nargs,
                            CettaCallOutcome *out) {
    return observe(NULL, arena, head, args, nargs, out, REPRESENTATIVES);
}

bool cetta_csp_call(const CettaTermEquality *eq, Arena *arena, Atom *head, Atom **args, uint32_t nargs,
                    CettaCallOutcome *out) {
    if (!eq || !head || head->kind != ATOM_SYMBOL)
        return false;
    if (atom_symbol_current_id(head) == g_builtin_syms.lib_csp_distinct)
        return observe(eq, arena, head, args, nargs, out, DOMAINS);
    if (atom_symbol_current_id(head) == g_builtin_syms.lib_csp_why)
        return observe(eq, arena, head, args, nargs, out, REASON);
    return false;
}
