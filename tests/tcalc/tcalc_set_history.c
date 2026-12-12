/* Differential client of the ordinary contextual interpreter. The test
 * supplies a persistent set, a sequence of instructions and a final claim
 * as initial atoms. Only the authored rewrites compute the conclusions.
 * Each instruction names a rule, its command prefix, earlier occurrence
 * numbers (one per membership premise), and any receiver relation tables.
 * Occurrence numbers start at one and include the input in written order.
 * The receiver selects the set-local rules. This is not a locality test
 * for arbitrary programs or an authority for accepting new relations. */
#include "tcalc_collection.h"
#include "tcalc_context.h"
#include "tcalc_derivation.h"
#include "tcalc_pool.h"
#include "tcalc_syntax.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static uint32_t width(const TcTerms *t, TcTerm x) {
    return x && tc_kind(t, x) == TC_EXPRESSION ? tc_length(t, x) : 0;
}

static TcTerm component(const TcTerms *t, TcTerm term, TcTerm head) {
    if (!width(t, term)) return 0;
    if (tc_item(t, term, 0) == head) return term;
    TcTerm child = tc_item(t, term, width(t, term) - 1);
    return width(t, child) && tc_item(t, child, 0) == head ? child : 0;
}

static uint32_t position(const TcTerms *t, TcTerm set, TcTerm member) {
    for (uint32_t i = 1; i < width(t, set); ++i)
        if (tc_item(t, set, i) == member) return i;
    return 0;
}

typedef struct {
    TcTerms *t;
    ProgramView program;
    const TcCollectionLaw *law;
    TcTerm whole, *entries;
    size_t count, citations;
    uint64_t remaining;
    bool sparse;
} History;

static TcDecision fire(History *h, TcTerm step, TcTerm *emitted) {
    TcTerms *t = h->t;
    if (width(t, step) < 3 || !tc_ground(t, step)) return TC_DECIDED_DECLINED;
    TcTerm label = tc_item(t, step, 0), prefix = tc_item(t, step, 1), ports = tc_item(t, step, 2);
    if (tc_kind(t, label) != TC_STRING || tc_kind(t, prefix) != TC_EXPRESSION ||
        tc_kind(t, ports) != TC_EXPRESSION) return TC_DECIDED_DECLINED;
    uint32_t n = width(t, ports), m = width(t, prefix);
    uint32_t extra = width(t, step) - 3;
    ProgramView view = h->program;
    if (view.relations > SIZE_MAX - extra) return TC_DECIDED_NO_MEMORY;
    TcTerm *tables = calloc(view.relations + extra + 1, sizeof(*tables));
    TcTerm *fields = calloc((size_t)(m > n ? m : n) + 1, sizeof(*fields));
    TcTerm *proof = calloc((size_t)n + 1, sizeof(*proof));
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!tables || !fields || !proof) goto done;
    for (size_t j = 0; j < view.relations; ++j) tables[j] = view.relation[j];
    view.relation = tables;
    for (uint32_t j = 0; j < extra; ++j) {
        TcTerm table = tc_item(t, step, 3 + j);
        status = TC_DECIDED_DECLINED;
        if (!tc_form_head(t, table, "relation-table") || width(t, table) < 3 ||
            tc_relation_table(t, &view, tc_item(t, table, 1), tc_item(t, table, 2))) goto done;
        status = tc_check_relation_definition(t, &view, table, &h->remaining);
        if (status != TC_DECIDED_ADMITTED) goto done;
        tables[view.relations++] = table;
    }

    /* Read all addresses before allocating a result. Duplicates are
     * significant here, even when the carrier equates them. */
    status = TC_DECIDED_DECLINED;
    fields[0] = h->law->head;
    for (uint32_t i = 0; i < n; ++i) {
        TcTerm address = tc_item(t, ports, i);
        if (tc_kind(t, address) != TC_INTEGER) goto done;
        int64_t k = tc_value(t, address);
        if (k <= 0 || (uint64_t)k > h->count || !h->entries[k]) goto done;
        fields[i + 1] = h->entries[k];
    }
    TcTerm carrier = h->whole;
    if (h->sparse) {
        TcTerm slice = tc_expression(t, fields, n + 1);
        if (!slice) { status = TC_DECIDED_NO_MEMORY; goto done; }
        status = tc_normalize_value(t, slice, false, &view, &carrier, &h->remaining);
        if (status != TC_DECIDED_ADMITTED) goto done;
    }
    status = TC_DECIDED_DECLINED;
    proof[0] = tc_symbol(t, "premises", 8);
    for (uint32_t i = 1; i <= n; ++i) {
        uint32_t index = position(t, carrier, fields[i]);
        if (!index) goto done;
        TcTerm citation[] = {tc_symbol(t, "member-proof", 12), tc_integer(t, index - 1)};
        proof[i] = tc_expression(t, citation, 2);
    }
    TcTerm premises = n ? tc_expression(t, proof, n + 1) : 0;
    for (uint32_t i = 0; i < m; ++i) fields[i] = tc_item(t, prefix, i);
    fields[m] = carrier;
    TcTerm source = m ? tc_expression(t, fields, m + 1) : carrier;
    if (!source || (n && !premises)) { status = TC_DECIDED_NO_MEMORY; goto done; }

    TcInterpretation how = {.budget = h->remaining};
    uint32_t selected = UINT32_MAX;
    for (uint32_t r = 0; r < view.rules; ++r) {
        TcStoredRule schema = view.rule[r];
        const char *name = view.name + schema.name;
        if (label != tc_string(t, name, strlen(name)) || !schema.takes) continue;
        TcTerm pattern = view.term[schema.terms];
        if (!width(t, pattern) || tc_item(t, pattern, 0) != tc_item(t, source, 0)) continue;
        if (selected != UINT32_MAX) goto done;
        selected = r;
    }
    if (selected == UINT32_MAX) goto done;
    TcContextMove move;
    status = tc_contract_root(t, &view, selected, &how, source, premises, &move, &h->remaining);
    if (status != TC_DECIDED_ADMITTED) goto done;
    TcTerm instance = component(t, move.instance, h->law->head);
    TcTerm result = component(t, move.value, h->law->head);
    status = TC_DECIDED_DECLINED;
    if (!result || (width(t, instance) != 2 && width(t, instance) != 3)) goto done;
    TcTerm tail = tc_item(t, instance, width(t, instance) - 1);
    if (!tc_form_head(t, tail, "@rest") || width(t, tail) != 2) goto done;
    *emitted = width(t, instance) == 3 ? tc_item(t, instance, 1) : 0;
    if (*emitted && !position(t, result, *emitted)) goto done;
    if (!h->sparse) h->whole = result;
    h->entries[++h->count] = *emitted;
    h->citations += n;
    status = TC_DECIDED_ADMITTED;
done:
    free(proof);
    free(fields);
    free(tables);
    return t->failed ? TC_DECIDED_NO_MEMORY : status;
}

static int replay(History *h, const TcTerm *input, size_t length, size_t limit) {
    TcTerms *t = h->t;
    if (length < 3 || !width(t, input[0])) return 2;
    h->law = tc_collection_law(h->program.collection, h->program.collections, tc_item(t, input[0], 0));
    if (!h->law || h->law->kind != TC_SET || h->law->flatten || !h->law->sort) return 2;
    if (tc_formed_at(t, &h->program, input[0], h->law->sort, &h->remaining) != TC_DECIDED_ADMITTED ||
        tc_normalize_value(t, input[0], false, &h->program, &h->whole, &h->remaining) != TC_DECIDED_ADMITTED)
        return 2;
    size_t initial = width(t, input[0]) - 1;
    if (initial > SIZE_MAX - length) return 2;
    h->entries = calloc(initial + length, sizeof(*h->entries));
    if (!h->entries) return 2;
    for (uint32_t j = 1; j <= initial; ++j) h->entries[++h->count] = tc_item(t, input[0], j);
    size_t steps = length - 2, pinned = tc_terms_extent(t), live = t->items;
    TcTerm last = 0;
    for (size_t i = 1; i <= steps && i <= limit; ++i) {
        TcTerm claim = 0;
        TcDecision status = fire(h, input[i], &claim);
        if (status != TC_DECIDED_ADMITTED) {
            fprintf(stderr, "%s at %zu (decision %d)\n",
                    status == TC_DECIDED_DECLINED ? "refused" : "unfinished", i, (int)status);
            return status == TC_DECIDED_DECLINED ? 1 : 2;
        }
        if (claim) last = claim;
        if (claim) tc_print(t, claim, stdout);
        else fputs("()", stdout);
        putchar('\n');
        /* Discard intermediate set values. Keep the written program, all
         * actual conclusions, and the current full store as roots. */
        if (t->items - live > (1u << 24)) {
            TcTerm *roots = calloc(h->count + 1, sizeof(*roots));
            if (!roots) return 2;
            size_t n = 0;
            roots[n++] = h->whole;
            for (size_t j = 1; j <= h->count; ++j)
                if (h->entries[j]) roots[n++] = h->entries[j];
            bool collected = tc_terms_collect(t, pinned, roots, n);
            free(roots);
            if (!collected) return 2;
            live = t->items;
        }
    }
    fprintf(stderr, "%zu firings, %zu citations, %s\n", h->count - initial, h->citations,
            limit < steps ? "prefix" : last == input[length - 1] ? "checked" : "wrong conclusion");
    return limit < steps || last == input[length - 1] ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc != 3 || (strcmp(argv[1], "full") && strcmp(argv[1], "cited"))) return 2;
    char *text = NULL;
    size_t size = 0;
    FILE *stream = open_memstream(&text, &size);
    if (!stream) return 2;
    int c;
    while ((c = getchar()) != EOF) putc(c, stream);
    if (ferror(stdin) || fclose(stream) || !text) return 2;
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations = {0};
    TcSyntaxError error = {0};
    TcProgram *program = terms ? tc_read_program(terms, text, size, &declarations, &error) : NULL;
    free(text);
    int rc = 2;
    if (program) {
        size_t length;
        const TcTerm *input = tc_program_atoms(program, &length);
        History h = {.t = terms, .program = tc_program_view(program), .remaining = UINT64_MAX,
                     .sparse = !strcmp(argv[1], "cited")};
        rc = replay(&h, input, length, strtoull(argv[2], NULL, 10));
        free(h.entries);
        tc_program_free(program);
    } else fprintf(stderr, "%zu:%zu %s\n", error.line, error.column, error.message);
    tc_judgments_free(declarations.judgments);
    free(declarations.region);
    tc_terms_free(terms);
    return rc;
}
