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
#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_lists.generated.h"
#include "tcalc_term_memo.h"

#include <float.h>
#include <stdlib.h>
#include <string.h>
#include "../../src/utf8.h"

typedef struct {
    TcTerm head;
    uint32_t arity;
    bool variadic;
} Operation;

/* A rank names a constructor and earlier ranks. Keep the description
 * even if its first use asks for a different sort. No object term is
 * interned until a caller needs it. */
typedef struct {
    uint64_t tuple;
    TcTerm head, value;
    uint32_t arity;
    enum { CONSTRUCT, INDEX, BLOCK, LITERAL } form;
} Slot;

typedef struct {
    TcTerm dfa, word;
    uint64_t *ways, before, through;
    size_t levels, capacity;
    uint32_t missing;
} TokenSupply;

struct TcTermSupply {
    TokenSupply *token;
    size_t token_count;
    Slot *slot;
    size_t count, capacity;
    Operation *operation;
    size_t operations, slots, next;
    TcTerm block;
    unsigned literals;
    TcTermMemo offered;
    TcTermMemo some;  /* by sort: a closed term of it, see tc_some_term */
    TcTermMemo finite; /* closed constructor products, by result sort */
    bool plain;
    size_t seeds;     /* so many slots stand before the first operation is applied */
    bool made, projected;
};

void tc_term_supply_free(TcTermSupply *bank) {
    if (!bank) return;
    free(bank->operation);
    free(bank->slot);
    for (size_t i = 0; i < bank->token_count; ++i) free(bank->token[i].ways);
    free(bank->token);
    free(bank->offered.slots);
    free(bank->some.slots);
    free(bank->finite.slots);
    free(bank);
}

static bool append(TcTermSupply *bank, Slot item) {
    if (bank->count == bank->capacity) {
        if (bank->capacity > SIZE_MAX / 2 / sizeof(Slot)) return false;
        size_t size = bank->capacity ? 2 * bank->capacity : 16;
        Slot *p = realloc(bank->slot, size * sizeof(*p));
        if (!p) return false;
        bank->slot = p;
        bank->capacity = size;
    }
    bank->slot[bank->count++] = item;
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

/* Enumerate signed integers around zero. Enumerate strings by scalar
 * count, then lexicographically among strings of the same length.
 * The external text format represents the nonzero Unicode scalars. */
static TcTerm text_at(TcTerms *terms, uint64_t rank) {
    const uint32_t alphabet = 0x110000u - 0x800u - 1u;
    uint32_t digits[4];
    size_t count = 0;
    while (rank) {
        uint32_t scalar = 1u + (uint32_t)(--rank % alphabet);
        digits[count++] = scalar >= 0xd800u ? scalar + 0x800u : scalar;
        rank /= alphabet;
    }
    uint8_t bytes[sizeof digits];
    size_t length = 0;
    while (count) length += cetta_utf8_encode(digits[--count], bytes + length);
    return tc_string(terms, (const char *)bytes, length);
}

static TcTerm literal_at(TcTerms *terms, TcLiteralKind kind, uint64_t rank) {
    if (kind == TC_LITERAL_STRING) return text_at(terms, rank);
    if (kind == TC_LITERAL_BOOL) return rank ? tc_symbol(terms, "true", 4) : tc_symbol(terms, "false", 5);
    int64_t number = (int64_t)(rank / 2);
    if (rank % 2) number = -1 - number;
    if (kind == TC_LITERAL_INTEGER) return tc_integer(terms, number);
    if (kind != TC_LITERAL_DOUBLE) return 0;
    /* Interleave signs. Start with zero, then visit the exponents
     * outward from one. Reverse the fraction bits to try halves before
     * finer subdivisions. Each finite binary64 pattern has one rank. */
    _Static_assert(sizeof(double) == sizeof(uint64_t) && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
                   "the Double carrier uses binary64");
    uint64_t ordinal = rank >> 1;
    uint64_t fraction = ordinal / 2047, position = ordinal % 2047;
    uint64_t exponent = !position ? 0 : (position & 1) ? 1023 - position / 2 : 1023 + position / 2;
    uint64_t bits = ((rank & 1) << 63) | (exponent << 52);
    for (unsigned i = 52; fraction; fraction >>= 1)
        bits |= (fraction & 1) << --i;
    double x;
    memcpy(&x, &bits, sizeof x);
    return tc_double_literal(terms, x);
}

static bool offer(TcTermSupply *bank, TcTerm value) {
    if (tc_memo_get(&bank->offered, value)) return true;
    if (!append(bank, (Slot){.form = LITERAL, .value = value})) return false;
    tc_memo_put(&bank->offered, value, value);
    return tc_memo_get(&bank->offered, value) != 0;
}

/* Count words of each exact length by their first transition. This
 * visits the language in length order, without testing all shorter
 * strings of the ambient alphabet. The table saturates just above
 * the largest rank used by extend. */
static uint32_t scalar_count(uint32_t end) {
    uint32_t skipped = end < 0xd800u ? 0u : end >= 0xe000u ? 0x800u : end - 0xd800u;
    return end - skipped - (end != 0);
}

static uint32_t edge_size(const TcTerms *terms, TcTerm edge) {
    uint32_t lo = (uint32_t)tc_value(terms, tc_item(terms, edge, 0));
    uint32_t hi = (uint32_t)tc_value(terms, tc_item(terms, edge, 1));
    return scalar_count(hi + 1) - scalar_count(lo);
}

static TcDecision token_word(TcTerms *terms, TokenSupply *s, uint64_t rank, uint64_t *remaining) {
    TcTerm dfa = s->dfa;
    uint32_t n = tc_length(terms, dfa) - 2;
    uint32_t state = (uint32_t)tc_value(terms, tc_item(terms, dfa, 1));
    const uint64_t limit = (uint64_t)UINT32_MAX + 2;
    s->word = 0;
    while (rank >= s->through) {
        /* After n missing lengths there is no later word. Any longer
         * accepting path could lose a cycle of length at most n. */
        if (s->missing >= n) return TC_DECIDED_ADMITTED;
        if (n > *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
        *remaining -= n;
        if (s->levels == s->capacity) {
            if (s->capacity > SIZE_MAX / 2) return TC_DECIDED_NO_MEMORY;
            size_t cap = s->capacity ? 2 * s->capacity : 2;
            if (cap > SIZE_MAX / sizeof(*s->ways) / n) return TC_DECIDED_NO_MEMORY;
            uint64_t *p = realloc(s->ways, cap * n * sizeof(*p));
            if (!p) return TC_DECIDED_NO_MEMORY;
            s->ways = p;
            s->capacity = cap;
        }
        uint64_t *counts = s->ways + s->levels * n;
        for (uint32_t i = 0; i < n; ++i) {
            TcTerm row = tc_item(terms, dfa, i + 2);
            if (!s->levels) {
                counts[i] = (uint64_t)tc_value(terms, tc_item(terms, row, 0));
                continue;
            }
            counts[i] = 0;
            for (uint32_t j = 1; j < tc_length(terms, row); ++j) {
                TcTerm edge = tc_item(terms, row, j);
                uint32_t to = (uint32_t)tc_value(terms, tc_item(terms, edge, 2));
                counts[i] += edge_size(terms, edge) * (counts - n)[to];
                if (counts[i] >= limit) { counts[i] = limit; break; }
            }
        }
        ++s->levels;
        s->missing = counts[state] ? 0 : s->missing + 1;
        s->before = s->through;
        s->through += counts[state];
    }
    rank -= s->before;
    size_t length = s->levels - 1;
    if (length > *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
    *remaining -= length;
    if (length > UINT32_MAX / 4) return TC_DECIDED_INTERRUPTED;
    uint8_t *bytes = malloc(4 * length + 1);
    if (!bytes) return TC_DECIDED_NO_MEMORY;
    size_t used = 0;
    while (length) {
        const uint64_t *suffix = s->ways + --length * n;
        TcTerm row = tc_item(terms, dfa, state + 2);
        for (uint32_t j = 1; j < tc_length(terms, row); ++j) {
            TcTerm edge = tc_item(terms, row, j);
            uint32_t to = (uint32_t)tc_value(terms, tc_item(terms, edge, 2));
            uint64_t count = edge_size(terms, edge) * suffix[to];
            if (rank >= count) { rank -= count; continue; }
            uint32_t lo = (uint32_t)tc_value(terms, tc_item(terms, edge, 0));
            uint32_t cp = 1 + scalar_count(lo) + (uint32_t)(rank / suffix[to]);
            used += cetta_utf8_encode(cp >= 0xd800u ? cp + 0x800u : cp, bytes + used);
            rank %= suffix[to];
            state = to;
            break;
        }
    }
    s->word = tc_string(terms, (const char *)bytes, used);
    free(bytes);
    return s->word ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static TcDecision words(TcTerms *terms, TcTermSupply *bank, uint64_t rank, uint64_t *remaining) {
    /* An interrupted extension may resume at this rank. Publish only
     * after all token languages have contributed their candidate. */
    for (size_t i = 0; i < bank->token_count; ++i) {
        TcDecision status = token_word(terms, &bank->token[i], rank, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    for (size_t i = 0; i < bank->token_count; ++i)
        if (bank->token[i].word && !offer(bank, bank->token[i].word)) return TC_DECIDED_NO_MEMORY;
    return TC_DECIDED_ADMITTED;
}

static bool literals(TcTerms *terms, TcTermSupply *bank, uint64_t rank) {
    for (TcLiteralKind k = TC_LITERAL_STRING; k <= TC_LITERAL_BOOL; ++k) {
        if (!(bank->literals & (1u << k)) || (k == TC_LITERAL_BOOL && rank > 1)) continue;
        if (k == TC_LITERAL_DOUBLE && rank >= (UINT64_C(2047) << 53)) continue;
        TcTerm value = literal_at(terms, k, rank);
        if (!value || !offer(bank, value)) return false;
    }
    return true;
}

/* A dependent constructor carries its own telescope. Other constructors
 * have one formation port per field. A rewrite context alone does not
 * add a field to the signature. */
static Operation constructor_shape(const ProgramView *program, TcConstructor c) {
    Operation op = {.head = c.head, .arity = c.fields};
    for (size_t j = 0; !c.dependent && j < program->ports; ++j) {
        TcContextPort port = program->port[j];
        if (!port.equational || port.head != c.head) continue;
        if (port.port == UINT32_MAX) op.variadic = true;
        else if (op.arity <= port.port) op.arity = port.port + 1;
    }
    return op;
}

static TcDecision signature(TcTerms *terms, const ProgramView *program, TcTermSupply *bank,
                             uint64_t *remaining) {
    TcTerm objects = program->object_signature;
    for (uint32_t i = 1; objects && i < tc_length(terms, objects); ++i) {
        TcTerm row = tc_item(terms, objects, i);
        TcLiteralKind kind = tc_literal_kind(terms, row);
        if (kind == TC_LITERAL_TOKEN) {
            if (!bank->token) {
                bank->token = calloc(tc_length(terms, objects) - 1, sizeof(*bank->token));
                if (!bank->token) return TC_DECIDED_NO_MEMORY;
            }
            bank->token[bank->token_count++].dfa = tc_item(terms, row, 2);
        } else bank->literals |= 1u << kind;
    }
    TcTerm constants;
    unsigned hints = bank->literals | (bank->token_count ? 1u << TC_LITERAL_STRING : 0u);
    TcDecision status = tc_question_atoms(terms, program, hints, &constants, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    for (uint32_t i = 0; constants && i < tc_length(terms, constants); ++i) {
        TcTerm value = tc_item(terms, constants, i);
        if (tc_kind(terms, value) != TC_EXPRESSION) {
            if (!offer(bank, value)) return TC_DECIDED_NO_MEMORY;
        } else if (!append(bank, (Slot){.value = value, .head = value})) return TC_DECIDED_NO_MEMORY;
    }
    status = words(terms, bank, 0, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (bank->literals && !literals(terms, bank, 0)) return TC_DECIDED_NO_MEMORY;
    size_t frontier = bank->count;
    TcTerm universe = tc_sort_universe(terms, program);
    bank->plain = objects && tc_length(terms, objects) == 1 && !frontier && !universe &&
                  !program->collections && !program->norm_carriers && !program->norm_cancels;
    for (size_t i = 0; i < program->constructors; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcConstructor c = program->constructor[i];
        Operation op = constructor_shape(program, c);
        bank->plain &= !c.dependent && !op.variadic && tc_kind(terms, c.type) == TC_STRING &&
                       tc_kind(terms, c.head) == TC_STRING;
        if (op.arity || op.variadic) {
            if (!operation(bank, c.head, op.arity, op.variadic)) return TC_DECIDED_NO_MEMORY;
        } else {
            /* A quoted head is a label. Its nullary operation is the
             * singleton application. A symbol can also be a bare
             * constant where the term algebra distinguishes the two. */
            TcTerm codomain = c.dependent ? tc_telescope_result(terms, c.type) : c.type;
            bool code = universe && universe == codomain;
            if (!append(bank, (Slot){.head = c.head, .value = code ? c.head : 0}))
                return TC_DECIDED_NO_MEMORY;
            if (!code && tc_kind(terms, c.head) != TC_STRING &&
                (!bank->projected || tc_kind(terms, c.head) != TC_SYMBOL) &&
                !append(bank, (Slot){.head = c.head, .value = c.head}))
                return TC_DECIDED_NO_MEMORY;
        }
    }
    /* Give each inhabited base sort a first candidate before a
     * second spelling or constructor of an already represented sort.
     * Each slot still occurs once, before products draw from it. */
    TcTermMemo seeded = {0};
    for (size_t i = frontier; i < bank->count; ++i) {
        const TcConstructor *op = tc_constructor(program, bank->slot[i].head);
        TcTerm sort = op ? (op->dependent ? tc_telescope_result(terms, op->type) : op->type) : 0;
        if (!sort || tc_memo_get(&seeded, sort)) continue;
        tc_memo_put(&seeded, sort, 1);
        Slot first = bank->slot[i];
        bank->slot[i] = bank->slot[frontier];
        bank->slot[frontier++] = first;
    }
    free(seeded.slots);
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
    if (!append(bank, (Slot){.form = INDEX, .tuple = bank->next})) return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; i < bank->operations; ++i) {
        Operation op = bank->operation[i];
        uint64_t tuple = bank->next;
        uint64_t arity = op.arity;
        if (op.variadic) arity += tc_split_rank(&tuple);
        if (!arity && tuple) continue;
        if (arity >= UINT32_MAX || arity >= *remaining || arity >= SIZE_MAX / sizeof(TcTerm)) {
            *remaining = 0;
            return TC_DECIDED_INTERRUPTED;
        }
        *remaining -= arity + 1;
        if (!append(bank, (Slot){.tuple = tuple, .head = op.head, .arity = (uint32_t)arity}))
            return TC_DECIDED_NO_MEMORY;
    }
    if (bank->block) {
        uint64_t at = bank->next;
        uint64_t n = tc_split_rank(&at);
        if (n >= *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
        *remaining -= n + 1;
        if (!append(bank, (Slot){.form = BLOCK, .head = bank->block, .tuple = at, .arity = (uint32_t)n}))
            return TC_DECIDED_NO_MEMORY;
    }
    TcDecision status = words(terms, bank, bank->next + 1, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (bank->literals && !literals(terms, bank, bank->next + 1)) return TC_DECIDED_NO_MEMORY;
    ++bank->next;
    return TC_DECIDED_ADMITTED;
}

enum { DEMAND_INLINE_FIELDS = 8 };
typedef struct {
    Slot *slot;
    uint64_t tuple;
    TcTerm sort, element, telescope;
    TcTerm *heap_fields;
    TcTerm inline_fields[DEMAND_INLINE_FIELDS];
    uint32_t next;
    bool started;
} Demand;

static inline TcTerm *demand_fields(Demand *d) {
    return d->heap_fields ? d->heap_fields : d->inline_fields;
}

/* A rigid head of the result cannot change under telescope
 * substitution. In particular Tagged(x) can never produce a Point. */
static TcTerm result_head(const TcTerms *terms, TcTerm sort) {
    if (!sort) return 0;
    if (tc_kind(terms, sort) == TC_EXPRESSION) {
        if (!tc_length(terms, sort)) return 0;
        sort = tc_item(terms, sort, 0);
    }
    TcKind kind = tc_kind(terms, sort);
    return kind == TC_STRING || kind == TC_SYMBOL ? sort : 0;
}

/* A rigid result can rule out the head before its children exist.
 * A dependent result is read after its fields have instantiated it.
 * A lambda can also abstract the incoming scope. In that case its
 * application may have a different type from the lambda itself. */
static TcDecision start(TcTerms *terms, const ProgramView *program, TcBinder **binder,
                        Demand *d, bool contextual, uint64_t *remaining) {
    const Slot *s = d->slot;
    if (!d->sort || s->form == INDEX) return TC_DECIDED_ADMITTED;
    if (s->form == LITERAL)
        return tc_literal_sort(terms, program, s->value, d->sort) ?
            TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    if (s->value && s->head == s->value && tc_free_name(terms, s->value))
        return tc_formation_sort(terms, program, s->value, NULL, 0, remaining) == d->sort ?
            TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    if (s->form == BLOCK)
        return tc_variadic_arrow(terms, d->sort) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    if (tc_kind(terms, s->head) == TC_BINDING) {
        if (tc_value(terms, s->head) != TC_BINDER_LAMBDA || contextual) return TC_DECIDED_ADMITTED;
        TcTerm domain;
        return tc_function_scope(terms, binder, d->sort, 0, &domain, &d->element, remaining);
    }
    const TcConstructor *op = tc_constructor(program, s->head);
    if (op && op->dependent) {
        if (s->arity != op->fields) return TC_DECIDED_DECLINED;
        TcTerm codomain = op->type, domain, body;
        while (tc_telescope_field(terms, codomain, &domain, &body))
            codomain = tc_item(terms, body, 1);
        TcTerm gives = result_head(terms, tc_telescope_result(terms, codomain));
        TcTerm needs = result_head(terms, d->sort);
        if (gives && needs && gives != needs) return TC_DECIDED_DECLINED;
        d->telescope = op->type;
        return TC_DECIDED_ADMITTED;
    }
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, s->head);
    d->element = tc_element_sort(terms, program, s->head);
    TcTerm result = law && law->sort ? law->sort : op ? op->type : 0;
    if (tc_kind(terms, s->head) == TC_EXPRESSION && tc_builtin_collection_kind(terms, s->head))
        result = s->head;
    return result && result != d->sort ?
        TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
}

static TcDecision finish(TcTerms *terms, const TcTermSupply *bank, Demand *d, TcTerm *out) {
    Slot *s = d->slot;
    if (d->telescope) {
        TcTerm given = tc_telescope_result(terms, d->telescope);
        if (!given || (tc_ground(terms, given) && given != d->sort))
            return TC_DECIDED_DECLINED;
    }
    if (!s->value) {
        if (s->form == INDEX) {
            TcTerm i = tc_integer(terms, (int64_t)s->tuple);
            if (i) s->value = tc_binding_form(terms, TC_BINDER_INDEX, &i, 1);
        } else if (s->form == BLOCK) {
            TcTerm fields[] = {s->head, tc_integer(terms, (int64_t)s->arity), demand_fields(d)[1]};
            for (uint32_t i = 0; i < s->arity && fields[2]; ++i)
                fields[2] = tc_binding_form(terms, TC_BINDER_LAMBDA, fields + 2, 1);
            if (fields[1] && fields[2]) s->value = tc_expression(terms, fields, 3);
        } else if (!s->arity && bank->projected && tc_kind(terms, s->head) == TC_SYMBOL) {
            /* The query reader sees a nullary symbol application as
             * the symbol itself, including inside dependent indices. */
            s->value = s->head;
        } else s->value = tc_expression(terms, demand_fields(d), s->arity + 1);
    }
    *out = s->value;
    return *out ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* Instantiate one diagonal tuple in telescope order. Only a completed
 * syntax term is shared. A failed demand belongs to the current use. */
static TcDecision generate(TcTerms *terms, const ProgramView *program, TcTermSupply *bank,
                           size_t rank, TcTerm sort, bool contextual, TcTerm *out, uint64_t *remaining) {
    Demand local[16], *stack = local;
    size_t depth = 1, capacity = 16;
    stack[0] = (Demand){.slot = &bank->slot[rank], .sort = sort};
    TcDecision status = TC_DECIDED_ADMITTED;
    TcBinder *binder = NULL;
    TcTerm value = 0;
    while (depth) {
        Demand *d = &stack[depth - 1];
        Slot *s = d->slot;
        uint32_t n = s->form == BLOCK ? 1 : s->arity;
        if (!d->started) {
            if (s->value && !d->sort) { value = s->value; --depth; continue; }
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            status = start(terms, program, &binder, d, depth == 1 && contextual, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            d->tuple = s->tuple;
            d->started = true;
            if ((size_t)n + 1 > DEMAND_INLINE_FIELDS) {
                d->heap_fields = malloc(((size_t)n + 1) * sizeof(*d->heap_fields));
                if (!d->heap_fields) { status = TC_DECIDED_NO_MEMORY; break; }
            }
            demand_fields(d)[0] = s->head;
        } else {
            demand_fields(d)[++d->next] = value;
            if (d->telescope) {
                TcTerm domain;
                /* A higher-order operand may still reduce in the caller's
                 * world. Only propagate indices whose value is fixed. */
                TcTerm argument = tc_has_binding(terms, value) ? tc_unknown(terms, 0) : value;
                if (!argument) { status = TC_DECIDED_NO_MEMORY; break; }
                status = tc_function_scope(terms, &binder, d->telescope, argument, &domain, &d->telescope, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
        }
        if (d->next == n) {
            status = finish(terms, bank, d, &value);
            if (status != TC_DECIDED_ADMITTED) break;
            free(d->heap_fields);
            --depth;
            continue;
        }
        TcTerm expected = d->element;
        if (d->telescope) {
            TcTerm abstraction;
            if (!tc_telescope_field(terms, d->telescope, &expected, &abstraction)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
        } else if (d->sort && !expected && s->form == CONSTRUCT) {
            const TcContextPort *port = tc_port(program, s->head, d->next, true);
            if (port) expected = port->sort;
        }
        uint64_t index = d->next + 1 == n ? d->tuple : tc_split_rank(&d->tuple);
        if (index >= bank->count || &bank->slot[index] >= s) { status = TC_DECIDED_HOST_ERROR; break; }
        if (depth == capacity) {
            if (capacity > SIZE_MAX / 2 / sizeof(*stack)) { status = TC_DECIDED_NO_MEMORY; break; }
            capacity *= 2;
            Demand *more = malloc(capacity * sizeof(*stack));
            if (!more) { status = TC_DECIDED_NO_MEMORY; break; }
            for (size_t i = 0; i < depth; ++i) more[i] = stack[i];
            if (stack != local) free(stack);
            stack = more;
        }
        if (expected && !tc_ground(terms, expected)) expected = 0;
        stack[depth++] = (Demand){.slot = &bank->slot[index], .sort = expected};
    }
    while (depth) free(stack[--depth].heap_fields);
    if (stack != local) free(stack);
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED) *out = value;
    return status;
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

/* The names of the binders around a part of a term, the innermost one
 * last. Each binder is opened with a name of its own. */
typedef struct { TcTerm name; uint32_t outer; uint32_t depth; } OpenedBinder;

/* A part below n binders can be the value of a function of k of them, if
 * no other one occurs in it. Propose it for each choice of k binders in
 * the order in which they stand. */
static TcDecision part_functions(TcTerms *terms, TcTerm part, const OpenedBinder *opened, uint32_t inner,
                                 uint32_t arguments, TcTerm *values, size_t count, size_t *used,
                                 uint64_t *remaining) {
    uint32_t n = inner ? opened[inner - 1].depth : 0;
    if (arguments > n) return TC_DECIDED_ADMITTED;
    TcTerm *name = calloc((size_t)n + 1, sizeof(*name)), *chosen = calloc((size_t)arguments + 1, sizeof(*chosen));
    bool *needed = calloc((size_t)n + 1, sizeof(*needed));
    uint32_t *pick = calloc((size_t)arguments + 1, sizeof(*pick));
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!name || !chosen || !needed || !pick) goto done;
    uint32_t required = 0;
    for (uint32_t at = inner, i = n; i; at = opened[at - 1].outer) {
        name[--i] = opened[at - 1].name;
        TcTerm function = tc_binder_abstract(terms, name[i], part);
        if (!function) goto done;
        /* The name occurs in the part if abstracting it leaves an index. */
        TcDecision absent = tc_locally_closed(terms, tc_item(terms, function, 1));
        if (absent == TC_DECIDED_NO_MEMORY) goto done;
        needed[i] = absent != TC_DECIDED_ADMITTED;
        required += needed[i];
    }
    status = TC_DECIDED_ADMITTED;
    if (required > arguments) goto done;
    for (uint32_t i = 0; i < arguments; ++i) pick[i] = i;
    while (*used < count) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        uint32_t covered = 0;
        for (uint32_t i = 0; i < arguments; ++i) {
            chosen[i] = name[pick[i]];
            covered += needed[pick[i]];
        }
        if (covered == required) {
            TcTerm value = arguments ? tc_binder_capture(terms, chosen, arguments, part) : part;
            if (!value) { status = TC_DECIDED_NO_MEMORY; break; }
            propose(values, used, count, value);
        }
        uint32_t i = arguments;
        while (i && pick[i - 1] == n - arguments + i - 1) --i;
        if (!i) break;
        ++pick[i - 1];
        for (; i < arguments; ++i) pick[i] = pick[i - 1] + 1;
    }
done:
    free(name);
    free(chosen);
    free(needed);
    free(pick);
    return status;
}

/* A value that only a result names is usually a part of the requested
 * endpoint. Propose its subterms, from the outside in. A part below
 * binders is proposed as a function of them. */
static TcDecision endpoint_terms(TcTerms *terms, const ProgramView *program, TcTerm sort, TcTerm *values,
                                 size_t count, size_t *used, uint64_t *remaining) {
    typedef struct { TcTerm term; uint32_t inner; } Part;
    Part *queue = NULL;
    OpenedBinder *opened = NULL;
    size_t size = 0, capacity = 0, room = 0;
    uint32_t binders = 0, arguments = 0;
    TcTermMemo seen = {0};
    TcTerm domain, range;
    TcBinder *binder = tc_binder_new(terms);
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!binder) return status;
    for (; sort && tc_function_scope(terms, &binder, sort, 0, &domain, &range, remaining) == TC_DECIDED_ADMITTED;
         ++arguments) sort = range;
    if (program->question_output) {
        if (!(queue = malloc(sizeof(*queue)))) goto done;
        queue[0] = (Part){program->question_output, 0};
        size = capacity = 1;
    }
    for (size_t i = 0; i < size && *used < count; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        Part part = queue[i];
        TcTerm place[] = {tc_integer(terms, part.inner), part.term};
        TcTerm key = part.inner ? tc_expression(terms, place, 2) : part.term;
        if (!key) goto done;
        if (tc_memo_get(&seen, key)) continue;
        if (!tc_memo_put(&seen, key, key)) goto done;
        TcDecision closed = tc_locally_closed(terms, part.term);
        if (closed == TC_DECIDED_NO_MEMORY) goto done;
        if (closed == TC_DECIDED_ADMITTED) {
            if (!part.inner) propose(values, used, count, part.term);
            else {
                /* The whole function, and the part as a function of the binders around it. */
                TcDecision offered = part_functions(terms, part.term, opened, part.inner, 0, values, count, used, remaining);
                if (offered == TC_DECIDED_ADMITTED && arguments)
                    offered = part_functions(terms, part.term, opened, part.inner, arguments, values, count, used, remaining);
                if (offered != TC_DECIDED_ADMITTED) { status = offered; goto done; }
            }
        }
        if (tc_kind(terms, part.term) != TC_EXPRESSION || tc_free_name(terms, part.term)) continue;
        uint32_t length = tc_length(terms, part.term), inner = part.inner;
        TcTerm body = 0;
        if (tc_binder_tag(terms, part.term) == TC_BINDER_LAMBDA && length == 2) {
            TcTerm name = tc_private_name(terms);
            if (binders == room) {
                room = room ? 2 * room : 8;
                OpenedBinder *more = room > UINT32_MAX ? NULL : realloc(opened, room * sizeof(*opened));
                if (!more) goto done;
                opened = more;
            }
            opened[binders] = (OpenedBinder){name, inner, inner ? opened[inner - 1].depth + 1 : 1};
            inner = ++binders;
            body = name ? tc_binder_substitute(binder, tc_item(terms, part.term, 1), name) : 0;
            if (!body) goto done;
        }
        for (uint32_t j = 1; j < length; ++j) {
            if (size == capacity) {
                capacity *= 2;
                Part *more = capacity > SIZE_MAX / sizeof(*queue) ? NULL : realloc(queue, capacity * sizeof(*queue));
                if (!more) goto done;
                queue = more;
            }
            queue[size++] = (Part){body ? body : tc_item(terms, part.term, j), inner};
        }
    }
    status = TC_DECIDED_ADMITTED;
done:
    tc_binder_free(binder);
    free(opened);
    free(queue);
    free(seen.slots);
    return status;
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
    /* A conversion may be looking for a redex. Try the language's
     * closed redexes first. These are suggestions for a missing operand,
     * subject to the same formation and matching as the infinite tail. */
    if (!goal) {
        for (size_t j = 0; j < program->rules && *used < count; ++j) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
            TcStoredRule rule = program->rule[j];
            if (!rule.contextual || rule.direction != TC_REWRITE || rule.takes != 1) continue;
            TcTerm head = program->term[rule.terms];
            if (tc_ground(terms, head)) propose(values, used, count, head);
        }
    }
    if (tc_form_head(terms, goal, "inhabited")) {
        TcTerm sort = tc_item(terms, goal, 1);
        /* A structural collection need not have a named constructor in
         * the signature. Offer its empty value, also for an empty element
         * sort. As with endpoint suggestions, the caller checks formation. */
        if (tc_ground(terms, sort) && tc_length(terms, sort) == 2 && tc_builtin_collection_kind(terms, sort)) {
            TcTerm empty = tc_expression(terms, &sort, 1);
            if (!empty) return TC_DECIDED_NO_MEMORY;
            propose(values, used, count, empty);
        }
        return endpoint_terms(terms, program, sort, values, count, used, remaining);
    }
    if (!goal || *used == count || !tc_transition_premise(terms, goal, NULL)) return TC_DECIDED_ADMITTED;
    TcTerm in = tc_item(terms, goal, 2), out = tc_item(terms, goal, 3);
    if (tc_ground(terms, out)) propose(values, used, count, out);
    /* A result field can supply a missing argument of an earlier call.
     * Only offer closed fields of the requested endpoint. In particular
     * an index beneath its binder cannot escape into a premise. The
     * ordinary grammar still follows this finite list of proposals. */
    TcTerm target = program->question_output;
    if (target && tc_kind(terms, target) == TC_EXPRESSION && tc_binder_tag(terms, target) == TC_SYNTAX) {
        for (uint32_t j = 1; j < tc_length(terms, target) && *used < count; ++j) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
            TcTerm field = tc_item(terms, target, j);
            TcDecision closed = tc_locally_closed(terms, field);
            if (closed == TC_DECIDED_NO_MEMORY) return closed;
            if (closed == TC_DECIDED_ADMITTED) propose(values, used, count, field);
        }
    }
    if (tc_kind(terms, in) != TC_EXPRESSION) return TC_DECIDED_ADMITTED;
    for (uint32_t j = 1; j < tc_length(terms, in) && *used < count; ++j) {
        TcTerm arg = tc_item(terms, in, j);
        if (!tc_ground(terms, arg)) continue;
        propose(values, used, count, arg);
        if (!tc_ground(terms, out) || *used == count) continue;
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm abstraction = tc_binder_abstract(terms, arg, out);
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
        created->seeds = created->count;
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

/* Build each reachable sort after its arguments. The stack contains
 * precisely the unfinished sorts on this path. A cycle leaves the
 * problem with the ordinary fair grammar stream. Only completed tables
 * enter the cache. In particular a finite prefix never proves absence. */
TcDecision tc_finite_terms(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                           TcTerm sort, TcTerm *values, uint64_t *remaining) {
    *values = 0;
    if (!sort || tc_kind(terms, sort) != TC_STRING || !program->object_signature ||
        tc_length(terms, program->object_signature) != 1) return TC_DECIDED_DECLINED;
    TcDecision status = supply_through(terms, program, supply, 0, true, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTermSupply *bank = *supply;
    if (!bank->plain) return TC_DECIDED_DECLINED;
    if ((*values = tc_memo_get(&bank->finite, sort))) return TC_DECIDED_ADMITTED;
    TcTerm *path = NULL, *items = NULL, *fields = NULL;
    size_t depth = 0, stack = 0, count = 0, room = 0, capacity = 0;
    if (!tc_push_u32(realloc, &path, &depth, &stack, sort)) goto oom;
    while (depth) {
        TcTerm target = path[depth - 1], need = 0;
        count = 0;
        for (size_t i = 0; i < program->constructors && !need; ++i) {
            if (!*remaining) goto cut;
            --*remaining;
            TcConstructor c = program->constructor[i];
            if (c.type != target) continue;
            Operation op = constructor_shape(program, c);
            if (op.arity >= *remaining || op.arity == UINT32_MAX) goto cut;
            size_t product = 1;
            for (uint32_t j = 0; j < op.arity; ++j) {
                const TcContextPort *p = tc_port(program, op.head, j, true);
                if (!p || !p->sort || tc_kind(terms, p->sort) != TC_STRING) goto unknown;
                TcTerm xs = tc_memo_get(&bank->finite, p->sort);
                if (!xs) { need = p->sort; break; }
                uint32_t n = tc_length(terms, xs);
                if (!n || product > UINT32_MAX / n) goto unknown;
                product *= n;
            }
            if (need) break;
            if (product > *remaining / (1 + op.arity)) goto cut;
            *remaining -= product * (1 + op.arity);
            if (op.arity >= capacity) {
                capacity = (size_t)op.arity + 1;
                free(fields);
                fields = calloc(capacity, sizeof *fields);
                if (!fields) goto oom;
            }
            fields[0] = op.head;
            for (size_t k = 0; k < product; ++k) {
                size_t rank = k;
                for (uint32_t j = op.arity; j; --j) {
                    TcTerm xs = tc_memo_get(&bank->finite, tc_port(program, op.head, j - 1, true)->sort);
                    fields[j] = tc_item(terms, xs, (uint32_t)(rank % tc_length(terms, xs)));
                    rank /= tc_length(terms, xs);
                }
                TcTerm term = tc_expression(terms, fields, op.arity + 1);
                if (!term || !tc_push_u32(realloc, &items, &count, &room, term)) goto oom;
            }
        }
        if (need) {
            for (size_t k = 0; k < depth; ++k) if (path[k] == need) goto unknown;
            if (!tc_push_u32(realloc, &path, &depth, &stack, need)) goto oom;
        } else {
            if (!count || count > UINT32_MAX) goto unknown;
            TcTerm all = tc_expression(terms, items, (uint32_t)count);
            if (!all || !tc_memo_put(&bank->finite, target, all)) goto oom;
            --depth;
        }
    }
    *values = tc_memo_get(&bank->finite, sort);
    goto done;
cut:
    *remaining = 0;
    status = TC_DECIDED_INTERRUPTED;
    goto done;
oom:
    status = TC_DECIDED_NO_MEMORY;
    goto done;
unknown:
    status = TC_DECIDED_DECLINED;
done:
    free(path);
    free(fields);
    free(items);
    return status;
}

/* The call's row is already ordered from the outermost name in.
 * Its names remain valid while the term table grows. */
static TcTerm scope_argument(const void *view, uint32_t position) {
    const TcSortEntry *row = view;
    return row[position].name;
}

/* Return a closed abstraction as written. A call may instantiate the
 * leading lambdas with exactly the names visible to its caller. */
TcDecision tc_term_in_scope(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                            size_t rank, TcTerm sort, bool contextual, bool projected, TcOpenScope scope,
                            TcTerm *value, uint64_t *remaining) {
    *value = 0;
    TcDecision status = supply_through(terms, program, supply, rank, projected, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTerm x;
    status = generate(terms, program, *supply, rank, sort, contextual, &x, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!tc_has_binding(terms, x)) { *value = x; return TC_DECIDED_ADMITTED; }
    if (scope.count > UINT32_MAX || scope.count > SIZE_MAX / sizeof(*scope.name))
        return TC_DECIDED_NO_MEMORY;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    status = tc_binder_substitute_projection(binder, x, (uint32_t)scope.count, scope_argument,
                                             scope.name, value);
    tc_binder_free(binder);
    return status;
}

TcDecision tc_term_at(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                       size_t rank, TcTerm sort, bool contextual, TcTerm *value, uint64_t *remaining) {
    return tc_term_in_scope(terms, program, supply, rank, sort, contextual, true, (TcOpenScope){0}, value, remaining);
}

TcDecision tc_term_prefix(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                          TcOpenScope scope, TcTerm goal, TcTerm later,
                          size_t count, TcTerm **values, uint64_t *remaining) {
    *values = NULL;
    if (!count) return TC_DECIDED_ADMITTED;
    TcDecision filled = supply_through(terms, program, supply, count - 1, false, remaining);
    if (filled != TC_DECIDED_ADMITTED) return filled;
    TcTermSupply *bank = *supply;
    if (scope.count > UINT32_MAX || scope.count > SIZE_MAX / sizeof(*scope.name) ||
        count > SIZE_MAX / sizeof(TcTerm)) return TC_DECIDED_NO_MEMORY;
    TcTerm *opened = calloc(count, sizeof(*opened));
    TcBinder *binder = tc_binder_new(terms);
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (opened && binder) {
        size_t used = 0;
        status = local_terms(terms, program, goal, later, opened, count, &used, remaining);
        for (size_t i = 0; i < scope.count && used < count; ++i)
            propose(opened, &used, count, scope.name[i].name);
        for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < count - used; ++i) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            TcTerm term;
            status = generate(terms, program, bank, i, 0, false, &term, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            if (!tc_has_binding(terms, term)) { opened[used+i] = term; continue; }
            TcDecision seen = tc_binder_substitute_projection(binder, term, (uint32_t)scope.count,
                                                              scope_argument, scope.name, &opened[used+i]);
            if (seen == TC_DECIDED_DECLINED) opened[used+i] = 0;
            else if (seen != TC_DECIDED_ADMITTED) { status = seen; break; }
        }
    }
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED) *values = opened;
    else free(opened);
    return status;
}

/* A term of this sort, if one is known: a constant or a literal, a constant function where the values have one, or what
 * a constructor has made. Zero otherwise. */
static TcTerm known_term(TcTerms *terms, const ProgramView *program, TcTermSupply *bank, TcBinder **binder, TcTerm sort,
                         uint64_t *remaining) {
    TcTerm value = tc_memo_get(&bank->some, sort), domain, range;
    for (size_t i = 0; !value && bank->literals + bank->token_count && i < bank->seeds; ++i) {
        const Slot *s = &bank->slot[i];
        if (s->form == LITERAL && tc_literal_sort(terms, program, s->value, sort)) value = s->value;
    }
    if (!value && tc_function_scope(terms, binder, sort, 0, &domain, &range, remaining) == TC_DECIDED_ADMITTED) {
        TcTerm body = known_term(terms, program, bank, binder, range, remaining);
        if (body) value = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
    }
    return value;
}

/* What the constructor makes of known terms, and the sort of it. Zero if a field has none. */
static TcTerm built_term(TcTerms *terms, const ProgramView *program, TcTermSupply *bank, TcBinder **binder, Operation op,
                         TcTerm *sort, uint64_t *remaining) {
    const TcConstructor *constructor = tc_constructor(program, op.head);
    if (!constructor || op.variadic || (!constructor->dependent && tc_memo_get(&bank->some, constructor->type))) return 0;
    TcTerm telescope = constructor->dependent ? constructor->type : 0, few[8];
    TcTerm *fields = op.arity < 8 ? few : malloc(((size_t)op.arity + 1) * sizeof(*fields));
    bool made = fields != NULL;
    for (uint32_t i = 0; made && i < op.arity; ++i) {
        const TcContextPort *port = telescope ? NULL : tc_port(program, op.head, i, true);
        TcTerm domain = port ? port->sort : 0, abstraction;
        made = (!telescope || tc_telescope_field(terms, telescope, &domain, &abstraction)) && domain && tc_ground(terms, domain) &&
               (fields[i + 1] = known_term(terms, program, bank, binder, domain, remaining)) != 0;
        if (made && telescope) {
            TcTerm argument = tc_has_binding(terms, fields[i + 1]) ? tc_unknown(terms, 0) : fields[i + 1];
            made = tc_function_scope(terms, binder, telescope, argument, &domain, &telescope, remaining) == TC_DECIDED_ADMITTED;
        }
    }
    *sort = telescope ? tc_telescope_result(terms, telescope) : constructor->type;
    made = made && *sort && tc_ground(terms, *sort) && !tc_memo_get(&bank->some, *sort);
    TcTerm value = 0;
    if (made) {
        fields[0] = op.head;
        value = tc_expression(terms, fields, op.arity + 1);
    }
    if (fields != few) free(fields);
    return value;
}

/* The declarations say how terms come about: a constructor makes one of its result as soon as each of its fields has
 * one. So the terms that are made round by round, one for each sort, are found after as many rounds as there are sorts.
 * A constructor whose sorts depend on its fields is tried with these terms only, so for its results a miss says nothing. */
TcDecision tc_some_term(TcTerms *terms, const ProgramView *program, TcTermSupply **supply, TcTerm sort, TcTerm *value,
                        uint64_t *remaining) {
    *value = 0;
    TcDecision status = supply_through(terms, program, supply, 0, true, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTermSupply *bank = *supply;
    TcBinder *binder = NULL;
    for (size_t i = bank->some.used ? bank->seeds : 0; i < bank->seeds && status == TC_DECIDED_ADMITTED; ++i) {
        const Slot *s = &bank->slot[i];
        const TcConstructor *constructor = s->form == CONSTRUCT && !s->arity ? tc_constructor(program, s->head) : NULL;
        TcTerm made = 0, of = !constructor ? 0 : constructor->dependent ? tc_telescope_result(terms, constructor->type) : constructor->type;
        if (!of || !tc_ground(terms, of) || tc_memo_get(&bank->some, of)) continue;
        TcDecision found = generate(terms, program, bank, i, of, false, &made, remaining);
        if (found == TC_DECIDED_ADMITTED) status = tc_memo_put(&bank->some, of, made) ? found : TC_DECIDED_NO_MEMORY;
        else if (found != TC_DECIDED_DECLINED) status = found;
    }
    while (status == TC_DECIDED_ADMITTED && !(*value = known_term(terms, program, bank, &binder, sort, remaining)) && !bank->made) {
        bank->made = true;
        for (size_t i = 0; i < bank->operations && status == TC_DECIDED_ADMITTED; ++i) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            TcTerm of, made = built_term(terms, program, bank, &binder, bank->operation[i], &of, remaining);
            if (!made) continue;
            if (!tc_memo_put(&bank->some, of, made)) status = TC_DECIDED_NO_MEMORY;
            bank->made = false;
        }
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) { bank->made = false; return status; }
    return *value ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}
