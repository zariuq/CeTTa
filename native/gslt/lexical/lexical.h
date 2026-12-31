/* A lexical preparation owns the tables. A run borrows that preparation
 * and its source. Expose successive prefixes of a buffer. Exposed bytes
 * remain immutable. A closed prefix may be shorter than the capacity.
 * The final token table owns its array and still borrows the source. */
#ifndef GSLT_LEXICAL_H
#define GSLT_LEXICAL_H

#include "cesta.h"
#include "regular_span_dfa_v1.h"
#if TISA_DEV_REFERENCE
#include "tisa_ref.h"
#endif

typedef struct {
    /* Row zero is the absent state. Indices of real states start at one.
       Tags in the acceptance slices are the original definition IDs. */
    const uint64_t *edges, *columns;
    const uint32_t *offsets, *tags;
    uint32_t start, rows, classes, kinds, tag_count, memo_columns;
} GsltByteMachine;

static inline uint64_t gslt_byte_edge(const GsltByteMachine *m, uint32_t q, unsigned b) {
    return m->edges[m->columns[b]+q];
}

/* A compiled shape can be reused after a change to symbol names or a
 * surrounding parser. Its key is the ordered family of recognizers. */
typedef struct {
    size_t len;
    const CeNfaState *states;
    const uint32_t (*ends)[2];
    GsltByteMachine machine;
} CeFrozenLexicon;

/* The byte dispatch table is followed by the initial row, number of
 * watched rows, bit masks for packed failures, and the comment records. */
enum { CE_LEX_MASKS=258, CE_LEX_COMMENTS=CE_LEX_MASKS+8 };
typedef struct CeLexPlan {
    CeArena storage;
    GsltByteMachine machine;
    uint32_t *starts;
    uint64_t *delimiter, *spellings;
    size_t nstarts, ndelimiter, nspellings;
    bool contextual, frozen;
} CeLexPlan;

/* Lower an ordinary byte-alphabet regular-span program. The caller selects
 * the policy. Empty tokens and EOF-sensitive acceptances need a different
 * observation and are refused by this profile. Tables live in the arena. */
bool gslt_byte_machine(CeArena *arena, const RSDFAV1Program *dfa,
                       GsltByteMachine *out, CeError *error);
/* Specialize a prepared byte machine for reuse. Observe the missing
 * transition and the ordered acceptance tags. Scratch marks are private.
 * The result belongs to arena and borrows nothing from the input. */
bool gslt_minimize_bytes(CeArena *arena, const GsltByteMachine *source,
                         GsltByteMachine *out, CeError *error);
bool gslt_ordered_lexicon(CeArena *arena, const CeGrammar *grammar,
                          CeLexicon *out, CeError *error);
/* At one cursor the caller supplies the machine of its active mode.
 * Candidates preserve definition identity, in decreasing endpoint order
 * and then tag order. Only the first new tag at an endpoint enqueues it. */
typedef struct { uint64_t tag, end, successor; } GsltCandidate;
typedef struct {
    const GsltByteMachine *machine;
    CeText source;
    uint64_t saved[7], work;
    uint64_t *links;
    GsltCandidate *pending;
    bool complete;
#if TISA_DEV_REFERENCE
    const TcIsaProgram *reference;
#endif
} GsltChoices;
bool gslt_choices_begin(GsltChoices *run, const GsltByteMachine *machine,
                        CeText source, size_t start, CeError *error);
bool gslt_choices_resume(GsltChoices *run, uint64_t work,
                         const GsltCandidate **items, size_t *len, CeError *error);
void gslt_choices_end(GsltChoices *run);
bool ce_lex_plan(const CeGrammar *grammar, CeLexPlan *out, CeError *error);
bool ce_lex_select(const CeGrammar *grammar, const CeFrozenLexicon *bank, size_t count,
                   CeLexPlan *out, CeError *error);
bool ce_lex_compiled(const CeGrammar *grammar, CeLexPlan *out, CeError *error);
void ce_lex_plan_free(CeLexPlan *plan);

typedef enum {
    CE_LEX_COMPLETE, CE_LEX_PAUSED, CE_LEX_OPEN, CE_LEX_OUTPUT,
    CE_LEX_BAD_BYTE, CE_LEX_OPEN_COMMENT, CE_LEX_FAULT
} CeLexResult;
typedef struct {
    const CeLexPlan *plan;
    CeText source;
    size_t exposed, capacity, memo_bytes;
    uint64_t saved[11], work;
    CeToken *pending;
    uint8_t *failed;
    CeLexResult status;
#if TISA_DEV_REFERENCE
    const TcIsaProgram *reference;
#endif
} CeLexRun;

bool ce_lex_begin(CeLexRun *run, const CeLexPlan *plan, CeText source, CeError *error);
/* Supply a larger backing allocation before releasing the old one.
 * The complete exposed prefix must be present in both. */
bool ce_lex_grow(CeLexRun *run, CeText buffer, CeError *error);
CeLexResult ce_lex_resume(CeLexRun *run, size_t exposed, bool closed, uint64_t work,
                          CeTokens *out, CeError *error);
void ce_lex_end(CeLexRun *run);
bool ce_lex_full(const CeLexPlan *plan, CeText source, CeTokens *out, CeError *error);
/* Only for the complete batch observation. It can use fewer workers than
 * requested, including one when there is no certified boundary. */
bool ce_lex_parallel(const CeLexPlan *plan, CeText source, size_t workers,
                     size_t *parts, CeTokens *out, CeError *error);

#endif
