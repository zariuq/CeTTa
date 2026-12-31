#include "cesta.h"

bool tokenize(const CeGrammar *grammar, CeText source, CeTokens *out, CeError *error) {
    return ce_lex(grammar,source,out,error);
}

CeTokens transfer_tokens(CeTokens in) {
    return in;
}

void expect_byte(const unsigned char *p);

CeText relay_slice(const CeText *original) {
    return *original;
}

CeText first_spelling(const CeTokens *in) {
    if (in->data && in->len) {
        CeText first = in->data[0].text;
        return first;
    }
    CeText empty = {0};
    return empty;
}

int inspect_slice(const CeGrammar *grammar, int blank) {
    unsigned char space[1] = {32};
    if (!blank) space[0] = 65;
    CeText input = {space,1};
    CeError error = {{0},0};
    CeTokens rows;
    if (!ce_lex(grammar,input,&rows,&error)) {
        ce_tokens_free(&rows);
        return -1;
    }
    CeText value = first_spelling(&rows);
    if (value.data) expect_byte(value.data);
    if (value.data) {
        CeText seen = relay_slice(&value);
        expect_byte(seen.data);
    }
    int result = 0;
    if (value.len) result = value.data[0];
    ce_tokens_free(&rows);
    return result;
}

int inspect(const CeGrammar *grammar, const CeDFA *dfa, int invalid) {
    unsigned char bytes[3] = {65,32,66};
    if (invalid) bytes[2] = 63;
    CeError error = {{0},0};
    CeTokens out;
    CeText source = {bytes,3};
    bool ok = tokenize(grammar,source,&out,&error);
    if (!ok) {
        ce_tokens_free(&out);
        bytes[0] = 0;
        return -1;
    }

    CeTokens moved = transfer_tokens(out);
    int total = 0;
    if (moved.data) {
        for (size_t i = 0; i < moved.len; ++i) {
            CeText spelling = moved.data[i].text;
            if (spelling.data && spelling.len) total += spelling.data[0];
        }
    }
    ce_tokens_free(&moved);
    bytes[0] = 66;

    /* A consumed header can receive a new sequence. */
    CeText again = {bytes,3};
    if (ce_dfa_lex(grammar,dfa,again,&out,&error) && out.data && out.len) {
        CeText first = out.data[0].text;
        if (first.data && first.len) total += first.data[0];
    }
    ce_tokens_free(&out);
    return total;
}
