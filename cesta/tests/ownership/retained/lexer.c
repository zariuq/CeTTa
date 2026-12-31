#include "cesta.h"

bool tokenize(const CeGrammar *grammar, CeText source, CeTokens *out, CeError *error) {
    return ce_lex(grammar,source,out,error);
}

CeTokens transfer_tokens(CeTokens in) {
    return in;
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
