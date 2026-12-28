#ifndef CETTA_OSLF_H
#define CETTA_OSLF_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "evidence.h"

#ifdef __cplusplus
extern "C" {
#endif

/* The installed presentation owns its source and derived rules. Readers
 * share an immutable installation and use independent streams. Finish all
 * calls before closing it. A failed operation emits a diagnostic to err.
 * A suspended answer is a successful query. Output is UTF-8 JSON. */
typedef struct CettaOslf CettaOslf;
/* Readings are checked against the installed declarations. An absent
 * relation stays open. Substitution is syntactic unless selected here. */
typedef struct {
    const char *allocate;
    const char *reflect;
    const char *tables;
    const char *via;
} CettaOslfReading;
CettaOslf *cetta_oslf_open_with(const char *file, CettaOslfReading reading, FILE *err);
CettaOslf *cetta_oslf_open(const char *file, FILE *err);
bool cetta_oslf_image(const CettaOslf *theory, FILE *out);
bool cetta_oslf_program(const CettaOslf *theory, const char *definitions, size_t work, FILE *out, FILE *err);
/* A formula may be a closed term of the generated predicate language.
 * The declaration of its result sort determines the subject sort. */
bool cetta_oslf_query(const CettaOslf *theory, const char *formula, const char *term,
                      const size_t *rounds, size_t count, size_t work,
                      const char *definitions, FILE *out, FILE *err);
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
