#include "tcalc_compiled.h"

#include <assert.h>
#include <string.h>

extern bool staged_inventory(TcCompiled *session);

enum { WORK, LEDGER, TOKENS, OUT, SPACES };

static TcTerm atom(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

static TcTerm unary(TcTerms *terms, const char *head, TcTerm arg) {
    TcTerm items[] = {atom(terms, head), arg};
    return tc_expression(terms, items, 2);
}

static void fire(TcCompiled *s, const char *name) {
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(strcmp(tc_compiled_last_rule(s), name) == 0);
    assert(tc_compiled_write_firing(s, stdout));
}

static void finish(TcCompiled *s, bool publish) {
    tc_compiled_end(s, publish);
    assert(fputc(publish ? 'P' : 'A', stdout) != EOF);
    assert(tc_compiled_count(s, WORK) == 0);
    assert(tc_compiled_count(s, TOKENS) == 0);
    assert(tc_compiled_count(s, OUT) == 0);
}

static void prepare(TcCompiled *s, const char *certificate) {
    assert(tc_compiled_prepare(s));
    /* Request and retry share the same two residual nodes. */
    assert(tc_compiled_residual_nodes(s) == 2);
    if (certificate) {
        FILE *out = fopen(certificate, "wb");
        assert(out && tc_compiled_write_plan(s, out));
        assert(!fclose(out));
    }
}

static void audit_witness(TcCompiled *s, TcTerm item) {
    FILE *out = tmpfile();
    assert(out && tc_compiled_write_firing(s, out));
    rewind(out);
    uint64_t firing[13], take, sizes[4];
    TcOccurrence selected[2];
    TcTerm bindings[2];
    assert(fread(firing, sizeof *firing, 13, out) == 13);
    assert(firing[0] == 1 && firing[2] == TC_ASK_BEFORE_TELLS && firing[5] == 0);
    assert(firing[6] == 1 && firing[8] == 0 &&
           firing[12] == sizeof sizes + sizeof selected + sizeof bindings);
    assert(fread(&take, sizeof take, 1, out) == 1);
    assert(fread(sizes, sizeof *sizes, 4, out) == 4);
    assert(sizes[0] == 1 && sizes[1] == 1 && sizes[2] == 2 && sizes[3] == 0);
    assert(fread(selected, sizeof *selected, 2, out) == 2);
    assert(selected[0] == take && selected[1] == 1 && selected[0] != selected[1]);
    assert(fread(bindings, sizeof *bindings, 2, out) == 2);
    assert(bindings[0] == item && bindings[1] == item);
    assert(!fclose(out));
}

int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3);
    bool staged = !strcmp(argv[1], "staged");
    bool warm = !strcmp(argv[1], "warm");
    const char *certificate = argc == 3 ? argv[2] : NULL;
    TcCompiled *s = tc_compiled_new(SPACES, WORK, LEDGER);
    assert(s && staged_inventory(s));
    tc_compiled_capture_firings(s);
    if (staged) prepare(s, certificate);

    TcTerms *terms = tc_compiled_terms(s);
    TcTerm item = atom(terms, "book");
    TcTerm stock = unary(terms, "stock", item);
    TcTerm token = unary(terms, "token", item);
    assert(tc_compiled_put(s, LEDGER, stock));
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(terms, "request", item)));
    assert(tc_compiled_put(s, TOKENS, token));
    assert(tc_compiled_put(s, TOKENS, token));
    fire(s, "request");
    fire(s, "ship");
    assert(tc_compiled_count(s, TOKENS) == 0);
    assert(tc_compiled_at(s, OUT, 0) == unary(terms, "shipped", item));
    TcTerm receipt = tc_compiled_at(s, LEDGER, 1);
    assert(tc_binder_tag(terms, tc_item(terms, receipt, 2)) == TC_BINDER_NAME);
    finish(s, true);
    if (warm) prepare(s, certificate);

    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(terms, "retry", item)));
    assert(tc_compiled_put(s, TOKENS, token));
    assert(tc_compiled_put(s, TOKENS, token));
    fire(s, "retry");
    assert(tc_compiled_put(s, LEDGER, unary(terms, "hold", item)));
    fire(s, "defer");
    assert(tc_compiled_count(s, TOKENS) == 2);
    assert(tc_compiled_at(s, OUT, 0) == unary(terms, "deferred", unary(terms, "line", item)));
    finish(s, false);

    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(terms, "request", item)));
    assert(tc_compiled_put(s, TOKENS, token));
    fire(s, "request");
    finish(s, false);
    assert(tc_compiled_count(s, LEDGER) == 2);
    assert(tc_compiled_at(s, LEDGER, 0) == stock);
    assert(tc_compiled_at(s, LEDGER, 1) == receipt);

    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(terms, "retry", item)));
    assert(tc_compiled_put(s, TOKENS, token));
    fire(s, "retry");
    fire(s, "defer");
    assert(tc_compiled_count(s, TOKENS) == 1);
    finish(s, false);

    assert(tc_compiled_begin(s));
    TcTerm audit[] = {atom(terms, "audit"), item, item};
    assert(tc_compiled_put(s, WORK, tc_expression(terms, audit, 3)));
    fire(s, "audit");
    audit_witness(s, item);
    assert(tc_compiled_at(s, OUT, 0) == unary(terms, "audited", item));
    finish(s, false);

    assert(tc_compiled_begin(s));
    audit[1] = atom(terms, "not-in-stock");
    assert(tc_compiled_put(s, WORK, tc_expression(terms, audit, 3)));
    assert(tc_compiled_step(s) == TC_DECIDED_DECLINED);
    assert(tc_compiled_count(s, OUT) == 0 && tc_compiled_count(s, LEDGER) == 2);
    finish(s, false);
    tc_compiled_free(s);
    assert(!fflush(stdout));
    return 0;
}
