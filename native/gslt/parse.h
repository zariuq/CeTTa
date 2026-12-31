/* Shared .module syntax. The reader works only on supplied bytes. */
#ifndef CETTA_GSLT_PARSE_H
#define CETTA_GSLT_PARSE_H

#include "cesta.h"

/* Start with an empty grammar. The caller owns the grammar and arena
 * and releases both, including on failure. The prepared grammar can
 * read any number of sources. */
bool cetta_gslt_grammar(CeGrammar *grammar, CeArena *arena, CeError *error);
/* Also check bytes in comments and in deferred notation blocks. */
bool cetta_gslt_source_text(CeText source, CeError *error);

/* A declaration can extend the notation of subsequent clauses. Their
 * fixed productions come from exactly the same module grammar. */
bool cetta_gslt_extended_grammar(CeGrammar *grammar, CeArena *arena,
                                 const char *productions, CeError *error);
bool cetta_gslt_clause_forest(CeGrammar *grammar, CeText text, const char *category,
                              CeTokens *tokens, CeForest *forest, CeError *error);
bool cetta_gslt_fragment(CeGrammar *grammar, CeArena *arena, CeText text,
                         const char *category, CeTree **root, CeError *error);

/* Use tokens in this grammar's alphabet. Both the standalone lexer
 * and the host's Unicode scanner can supply them. The packed forest
 * retains ambiguity, coercions and token extents for either projection.
 * Optional fallback entries follow ce_parse_with_fallback.
 * Keep the token bytes alive and call ce_forest_free even on refusal. */
bool cetta_gslt_forest(const CeGrammar *grammar, const CeTokens *tokens, const int *fallback,
                       CeForest *forest, CeError *error);

/* On success the unique tree and its token spellings belong to arena.
 * On refusal *root is NULL and error carries a source byte offset. */
bool cetta_gslt_parse(CeGrammar *grammar, CeArena *arena, CeText source,
                      CeTree **root, CeError *error);
/* Parse the MApply production of the same grammar for an explicit
 * selection. Its arguments retain their original scope and positions. */
bool cetta_gslt_application(CeGrammar *grammar, CeArena *arena, const char *selection,
                            CeTree **root, CeError *error);

/* Compare with the exact authored grammar before byte-lexer adaptation. */
bool cetta_gslt_current(CeText authored);

#endif
