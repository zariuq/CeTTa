/* Link this adapter instead of the bootstrap lexer. Its input is the
 * same completed grammar, including the selected language profile. */
#include "lexical.h"

#include <errno.h>
#include <stdlib.h>

/* The driver observes the complete token array or the first error. A
 * streaming client instead supplies a budget to ce_lex_resume. */
static bool batch(const CeLexPlan *p, CeText source, CeTokens *out, CeError *error) {
    const char *request=getenv("CESTA_LEX_WORKERS");
    if (!request || !*request) return ce_lex_full(p,source,out,error);
    errno=0;
    char *end;
    unsigned long count=strtoul(request,&end,10);
    if (errno || *end || request[0]<'0' || request[0]>'9' || !count) {
        *out=(CeTokens){0};
        return ce_error(error,0,"CESTA_LEX_WORKERS expects a positive integer");
    }
    return ce_lex_parallel(p,source,count,NULL,out,error);
}

bool ce_dfa_prepare(const CeGrammar *g, CeDFA *out, CeError *error) {
    *out=(CeDFA){0};
    CeLexPlan *p=calloc(1,sizeof *p);
    if (!p) return ce_error(error,0,"cannot allocate a lexer");
    if (!ce_lex_compiled(g,p,error)) { free(p); return false; }
    if (!p->machine.kinds) {
        ce_lex_plan_free(p);
        free(p);
        return ce_error(error,0,"lexer has no terminals");
    }
    *out=(CeDFA){p,p->machine.rows-1};
    return true;
}

void ce_dfa_free(CeDFA *dfa) {
    if (dfa->plan) ce_lex_plan_free(dfa->plan);
    free(dfa->plan);
    *dfa=(CeDFA){0};
}

bool ce_dfa_lex(const CeGrammar *g, const CeDFA *dfa, CeText source, CeTokens *out, CeError *error) {
    (void)g;
    return batch(dfa->plan,source,out,error);
}

bool ce_lex(const CeGrammar *g, CeText source, CeTokens *out, CeError *error) {
    *out=(CeTokens){0};
    CeLexPlan p={0};
    if (!ce_lex_compiled(g,&p,error)) return false;
    bool ok=batch(&p,source,out,error);
    ce_lex_plan_free(&p);
    return ok;
}
