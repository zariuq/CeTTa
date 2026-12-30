#ifndef CETTA_OSLF_H
#define CETTA_OSLF_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "evidence.h"
#include "../gslt/gslt.h"

#ifdef __cplusplus
extern "C" {
#endif

/* The installed presentation owns its source and derived rules. Readers
 * share an immutable installation and use independent streams. Finish all
 * calls before closing it. A failed operation emits a diagnostic to err.
 * A suspended answer is a successful query. Output is UTF-8 JSON. */
typedef struct CettaOslf CettaOslf;
/* Observe an existing immutable GSLT presentation without rereading
 * its sources. Each observer holds its own reference until closed. */
CettaOslf *cetta_oslf_from_gslt(CettaGslt *language, FILE *err);
typedef enum {
    CETTA_OSLF_ERROR, CETTA_OSLF_SUSPENDED, CETTA_OSLF_REFUTED, CETTA_OSLF_ESTABLISHED
} CettaOslfVerdict;
const char *cetta_oslf_verdict(CettaOslfVerdict result);
/* Verdicts are relative to the installed equational presentation.
 * The following premises are the full context, including ground facts.
 * A required law proved from the context does not add a premise.
 * The array and its strings are borrowed until cetta_oslf_close. */
size_t cetta_oslf_assumptions(const CettaOslf *theory, const CettaGsltLaw **out);
/* Readings are checked against the installed declarations. An absent
 * relation stays open. Substitution is syntactic unless selected here. */
typedef struct {
    const char *allocate;
    const char *reflect;
    const char *tables;
    const char *via;
    /* A copied table of guarded bodies. An operation on this
     * installation must leave its definition file argument NULL. */
    const char *definition_text;
    CettaGsltLibrary library;
    const char *strategy;
    const char *notation;
} CettaOslfReading;
typedef CettaGsltSource CettaOslfSource;
/* The first text is the entry document. Additional texts supply imports
 * under relative logical names. A null or empty theory selects the entry.
 * Files and external tables are never opened by this constructor.
 * The caller can release all source buffers as soon as the call returns. */
CettaOslf *cetta_oslf_open_sources(const CettaOslfSource *sources, size_t count, const char *theory,
                                   CettaOslfReading reading, FILE *err);
CettaOslf *cetta_oslf_open_with(const char *file, CettaOslfReading reading, FILE *err);
CettaOslf *cetta_oslf_open(const char *file, FILE *err);
bool cetta_oslf_image(const CettaOslf *theory, FILE *out);
/* The generated predicate language, as a self-contained .module. */
bool cetta_oslf_predicates(const CettaOslf *theory, FILE *out);
bool cetta_oslf_program(const CettaOslf *theory, const char *definitions, size_t work, FILE *out, FILE *err);
/* An empty term selects a closed statement such as (inhabited Side top).
 * A formula may be a closed term of the generated predicate language.
 * The declaration of its result sort determines the subject sort. */
bool cetta_oslf_query(const CettaOslf *theory, const char *formula, const char *term,
                      const size_t *rounds, size_t count, size_t work,
                      const char *definitions, FILE *out, FILE *err);
/* Return the verdict at the final budget. Passing NULL for evidence
 * avoids serializing the observations. Compare against the required
 * verdict explicitly, since a suspension leaves the question open. */
CettaOslfVerdict cetta_oslf_decide(const CettaOslf *theory, const char *formula, const char *term,
                                   const size_t *rounds, size_t count, size_t work,
                                   const char *definitions, FILE *evidence, FILE *err);
/* Check one settled answer against the installed language and an expected
 * query. The work ceiling bounds the writer's declared allowance. The caller
 * chooses the language, provider tables and definitions independently.
 * A damaged record or an unsettled claim returns CETTA_OSLF_ERROR. */
CettaOslfVerdict cetta_oslf_replay(const CettaOslf *theory, const char *query, const char *term,
                                   const char *data, size_t bytes, size_t work,
                                   const char *definitions, FILE *err);
/* A search keeps the query and the raw observations of its latest round.
 * The installation is borrowed for one advance, so an edited presentation
 * can replace it. A search has a single owner and copies both input strings.
 * Different searches may advance over the same installation concurrently.
 * Reuse includes closed derivations checked again after a program edit.
 * A selected step can supply a positive witness but never coverage.
 * An edited program requires fresh negative judgments and listings.
 * Step counters include checks in a declined attempt. In that case
 * the reused, computed and dropped counts describe ordinary search. */
typedef struct CettaOslfSearch CettaOslfSearch;
typedef struct {
    size_t reused, computed, dropped;
    bool forward_changed, inverse_changed, definitions_changed;
    size_t attempted_steps, rechecked_steps;
    bool witness_declined;
} CettaOslfReuse;
CettaOslfSearch *cetta_oslf_search(const char *query, const char *term);
CettaOslfVerdict cetta_oslf_advance(CettaOslfSearch *search, const CettaOslf *theory,
                                   size_t rounds, size_t work, const char *definitions,
                                   CettaOslfReuse *reuse, FILE *evidence, FILE *err);
void cetta_oslf_search_close(CettaOslfSearch *search);
/* Ordered queries share the language and a snapshot of definitions.
 * The strings are borrowed for this call. Each question has its own
 * round count and the same work allowance. A NULL evidence stream
 * skips serialization. On a refused question the successful prefix is
 * retained and the rest of the verdicts are CETTA_OSLF_ERROR. */
typedef struct {
    const char *formula;
    const char *term;
    size_t rounds;
} CettaOslfQuestion;
bool cetta_oslf_decide_many(const CettaOslf *theory, const CettaOslfQuestion *questions,
                            size_t count, CettaOslfVerdict *verdicts, size_t work,
                            const char *definitions, uint32_t workers, FILE *evidence, FILE *err);
/* Read FORMULA | TERM | ROUNDS records. Publish results in order through
 * the last record preceding the first refusal. Requests share a snapshot
 * of any supplied definitions. One worker also serves interactive pipes. */
bool cetta_oslf_batch(const CettaOslf *theory, FILE *input, size_t work,
                      const char *definitions, uint32_t workers, FILE *out, FILE *err);
/* Read FORMULA | TERM | ROUNDS | EVIDENCE records, one per line.
 * The receiver supplies the first three fields independently of the
 * article. As in batch queries, only the checked prefix is published. */
bool cetta_oslf_replay_batch(const CettaOslf *theory, FILE *input, size_t work,
                             const char *definitions, uint32_t workers, FILE *out, FILE *err);
void cetta_oslf_close(CettaOslf *theory);
int cetta_oslf_main(int argc, char **argv);

#ifdef __cplusplus
}
#endif
#endif
