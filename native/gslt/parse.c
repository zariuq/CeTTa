#include "parse.h"
#include "module_grammar.h"
#include "../../src/utf8.h"

#include <stdlib.h>
#include <string.h>

bool cetta_gslt_current(CeText authored) {
    return authored.data && authored.len == sizeof(module_source)-1 &&
           !memcmp(authored.data, module_source, authored.len);
}

bool cetta_gslt_grammar(CeGrammar *grammar, CeArena *arena, CeError *error) {
    if (!grammar || !arena) return ce_error(error, 0, "missing module grammar storage");
    CeText source = ce_text(arena, module_grammar, sizeof(module_grammar)-1);
    if (!ce_grammar_read(grammar, source, error) || !ce_grammar_finish(grammar, error))
        return false;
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

bool cetta_gslt_parse(CeGrammar *grammar, CeArena *arena, CeText source,
                      CeTree **root, CeError *error) {
    if (root) *root = NULL;
    if (!grammar || !grammar->nentries || !arena || !root ||
        (!source.data && source.len) || source.len > PTRDIFF_MAX)
        return ce_error(error, 0, "invalid module input");
    /* Check even the bytes that the lexer will skip as trivia. */
    for (size_t i = 0; i < source.len;) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(source.data,source.len,i,&scalar,&width))
            return ce_error(error,i,"invalid UTF-8 in module source");
        i += width;
    }
    CeTokens tokens = {0};
    CeForest forest = {.root=-1};
    bool scanned = ce_lex(grammar, source, &tokens, error);
    int *fallback = scanned ? name_readings(grammar,&tokens) : NULL;
    bool ok = scanned && cetta_gslt_forest(grammar, &tokens, fallback, &forest, error) &&
              ce_tree_from_forest(grammar, &forest, &tokens, arena, root, error);
    free(fallback);
    ce_forest_free(&forest);
    ce_tokens_free(&tokens);
    return ok;
}
