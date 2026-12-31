#include "cesta.h"
#include <assert.h>

int inspect(const CeGrammar *, const CeDFA *, int);
int inspect_slice(const CeGrammar *, int);

void expect_byte(const unsigned char *p) {
    assert(p && *p == 65);
}

int main(void) {
    CeArena source = {0};
    CeError error = {0};
    CeGrammar grammar = {0};
    CeDFA dfa = {0};
    assert(ce_grammar_read(&grammar,ce_cstr(&source,"Pair . P ::= \"A\" \"B\";"),&error));
    assert(ce_grammar_finish(&grammar,&error));
    assert(ce_dfa_prepare(&grammar,&dfa,&error));
    assert(inspect(&grammar,&dfa,0) == 197);
    assert(inspect(&grammar,&dfa,1) == -1);
    assert(inspect_slice(&grammar,1) == 0);
    assert(inspect_slice(&grammar,0) == 65);
    ce_dfa_free(&dfa);
    ce_grammar_free(&grammar);
    ce_arena_free(&source);
    return 0;
}
