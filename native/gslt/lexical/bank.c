/* Only the static table bank depends on the chosen set of grammars. */
#include "lexical.h"
#include "lexicons.h"

bool ce_lex_compiled(const CeGrammar *g, CeLexPlan *out, CeError *error) {
    return ce_lex_select(g,lexicons,sizeof lexicons/sizeof *lexicons,out,error);
}
