#include "parse.h"
#include "module_grammar.h"
#include "../../src/utf8.h"

#include <stdlib.h>
#include <string.h>

bool cetta_gslt_current(CeText authored) {
    return authored.data && authored.len == sizeof(module_source)-1 &&
           !memcmp(authored.data, module_source, authored.len);
}

/* [] | item list and [] | list item have the same unique sequence
 * decomposition for each choice of item boundaries. Use a growing
 * prefix. With a nullable right tail, every intermediate boundary also
 * completes every suffix of the prefix in the Earley chart. Only move
 * the recursive occurrence for an empty terminator and an empty base.
 * The ordinary Cesta tree projection preserves the order in either case. */
static void prefix_lists(CeGrammar *g) {
    for (size_t i=0;i<g->nproductions;++i) {
        CeProduction *p=g->productions+i;
        if (p->len!=2 || !ce_is(p->label,"(:)") || p->rhs[1]!=p->lhs ||
            p->rhs[0]!=g->symbols[p->lhs].list_element) continue;
        size_t rows=0;
        bool empty=false;
        for (size_t j=0;j<g->nproductions;++j) {
            const CeProduction *q=g->productions+j;
            if (q->lhs!=p->lhs) continue;
            ++rows;
            if (!q->len && ce_is(q->label,"[]")) empty=true;
        }
        if (rows==2 && empty) {
            p->rhs[1]=p->rhs[0];
            p->rhs[0]=p->lhs;
        }
    }
}

bool cetta_gslt_grammar(CeGrammar *grammar, CeArena *arena, CeError *error) {
    return cetta_gslt_extended_grammar(grammar,arena,NULL,error);
}

bool cetta_gslt_extended_grammar(CeGrammar *grammar, CeArena *arena,
                                 const char *productions, CeError *error) {
    if (!grammar || !arena) return ce_error(error, 0, "missing module grammar storage");
    CeText source;
    if (productions) {
        char *joined=ce_format(arena,"%s\n%s",module_grammar,productions);
        source=(CeText){(unsigned char *)joined,strlen(joined)};
    } else source=ce_text(arena, module_grammar, sizeof(module_grammar)-1);
    if (!ce_grammar_read(grammar, source, error)) return false;
    prefix_lists(grammar);
    if (!ce_grammar_finish(grammar, error)) return false;
    return grammar->nentries && ce_is(grammar->symbols[grammar->entries[0]].name, "ModuleFile")
        ? true : ce_error(error, 0, "expected the ModuleFile entry");
}

bool cetta_gslt_forest(const CeGrammar *grammar, const CeTokens *tokens, const int *fallback,
                       CeForest *forest, CeError *error) {
    if (forest) *forest = (CeForest){.root=-1};
    if (!grammar || !grammar->nentries || !forest || !tokens ||
        (!tokens->data && tokens->len))
        return ce_error(error, 0, "invalid module grammar or tokens");
    return ce_parse_with_fallback(grammar, tokens, grammar->entries[0], fallback, forest, error);
}

/* A literal is also a name exactly when it matches the whole Ident
 * declaration. The chart decides whether that reading is usable. */
static int *name_readings(const CeGrammar *grammar, const CeTokens *tokens) {
    const CeLexRule *name = NULL;
    for (size_t i = 0; i < grammar->nlex; ++i)
        if (ce_is(grammar->lex[i].name,"Ident")) name = &grammar->lex[i];
    if (!name || !tokens->len) return NULL;
    int *alternate = ce_resize(NULL,grammar->nsymbols,sizeof(*alternate));
    for (size_t i = 0; i < grammar->nsymbols; ++i) {
        CeSymbol s = grammar->symbols[i];
        size_t length = 0;
        alternate[i] = s.kind == CE_LITERAL &&
            ce_regex_match(grammar,name->start,name->end,s.name,0,&length) &&
            length == s.name.len ? name->symbol : -1;
    }
    int *fallback = ce_resize(NULL,tokens->len,sizeof(*fallback));
    for (size_t i = 0; i < tokens->len; ++i) fallback[i] = alternate[tokens->data[i].symbol];
    free(alternate);
    return fallback;
}

bool cetta_gslt_source_text(CeText source, CeError *error) {
    if ((!source.data && source.len) || source.len > PTRDIFF_MAX)
        return ce_error(error, 0, "invalid module input");
    /* Check even the bytes that the lexer will skip as trivia. */
    for (size_t i = 0; i < source.len;) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(source.data,source.len,i,&scalar,&width))
            return ce_error(error,i,"invalid UTF-8 in module source");
        if (!scalar) return ce_error(error,i,"embedded zero in module source");
        i += width;
    }
    return true;
}

static bool read_forest(CeGrammar *grammar, CeText source, const char *entry, bool quoted,
                        CeTokens *tokens, CeForest *forest, CeError *error) {
    if (!grammar || !grammar->nentries || !tokens || !forest)
        return ce_error(error, 0, "invalid module input");
    if (!cetta_gslt_source_text(source,error)) return false;
    int start=grammar->entries[0];
    if (entry) {
        start=-1;
        for (size_t i=0;i<grammar->nsymbols;++i)
            if (grammar->symbols[i].kind==CE_NONTERMINAL && ce_is(grammar->symbols[i].name,entry)) {
                start=(int)i;
                break;
            }
        if (start<0) return ce_error(error,0,"unknown module category %s",entry);
    }
    if (!ce_lex(grammar, source, tokens, error)) return false;
    if (quoted) {
        int ident=-1;
        for (size_t i=0;i<grammar->nlex;++i)
            if (ce_is(grammar->lex[i].name,"Ident")) ident=grammar->lex[i].symbol;
        for (size_t i=0;i<tokens->len;++i)
            if (ident>=0 && ce_is(grammar->symbols[tokens->data[i].symbol].name,"QuotedName"))
                tokens->data[i].symbol=ident;
    }
    int *fallback=name_readings(grammar,tokens);
    bool ok=ce_parse_with_fallback(grammar,tokens,start,fallback,forest,error);
    free(fallback);
    return ok;
}

bool cetta_gslt_clause_forest(CeGrammar *grammar, CeText text, const char *category,
                              CeTokens *tokens, CeForest *forest, CeError *error) {
    return read_forest(grammar,text,category,true,tokens,forest,error);
}

bool cetta_gslt_fragment(CeGrammar *grammar, CeArena *arena, CeText source, const char *entry,
                         CeTree **root, CeError *error) {
    if (root) *root=NULL;
    if (!arena || !root) return ce_error(error,0,"invalid module input");
    CeTokens tokens={0};
    CeForest forest={.root=-1};
    bool ok=read_forest(grammar,source,entry,false,&tokens,&forest,error) &&
            ce_tree_from_forest(grammar,&forest,&tokens,arena,root,error);
    ce_forest_free(&forest);
    ce_tokens_free(&tokens);
    return ok;
}

bool cetta_gslt_parse(CeGrammar *grammar, CeArena *arena, CeText source,
                      CeTree **root, CeError *error) {
    return cetta_gslt_fragment(grammar,arena,source,NULL,root,error);
}

bool cetta_gslt_application(CeGrammar *grammar, CeArena *arena, const char *selection,
                            CeTree **root, CeError *error) {
    if (!arena || !selection) return ce_error(error,0,"missing theory application");
    if (!cetta_gslt_fragment(grammar,arena,ce_cstr(arena,selection),"Expr2",root,error)) return false;
    if (ce_tree_label(grammar,*root,"MApply")) return true;
    *root=NULL;
    return ce_error(error,0,"expected an application of a named theory");
}
