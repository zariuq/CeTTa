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
/* Readings are checked against the installed declarations. An absent
 * relation stays open. Substitution is syntactic unless selected here. */
typedef struct {
    const char *allocate;
    const char *reflect;
    const char *tables;
    const char *via;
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
/* A formula may be a closed term of the generated predicate language.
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
void cetta_oslf_close(CettaOslf *theory);
int cetta_oslf_main(int argc, char **argv);

#ifdef __cplusplus
}
#endif
#endif
