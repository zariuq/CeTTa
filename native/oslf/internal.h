#ifndef CETTA_OSLF_INTERNAL_H
#define CETTA_OSLF_INTERNAL_H

#include "../gslt/value.h"
#include "oslf.h"
#include <string.h>
#include <stdint.h>

typedef struct {
    CeArena arena;
    CeGrammar grammar;
    Theory logic, guest;
    struct PredicateCache *predicates;
    CeText definitions;
    const char *allocate, *reflect;
    const char *tables, *via;
    CeError error;
} Oslf;

CettaGslt *oslf_read_language(const char *file, CettaGsltReading reading, FILE *err);
bool oslf_attach(Oslf *o, const CettaGslt *language);
bool oslf_read_predicate_module(Oslf *o, Theory *predicates);
bool oslf_predicate_signature(Oslf *o, Theory *predicates);
void oslf_transform_facts(const char *text, FILE *out);
int oslf_evidence_main(int argc, char **argv);
bool oslf_program(Oslf *o, size_t work, FILE *out);
bool oslf_tables(Oslf *o);
int oslf_protocol(const char *path, int argc, char **argv, FILE *out);
void oslf_print_image(Oslf *o, FILE *out);
void oslf_print_reading(Oslf *o, FILE *out);
void oslf_print_vocabulary(Oslf *o, FILE *out);
void oslf_json(FILE *out, const char *text);
CettaOslfVerdict oslf_ask(Oslf *o, const char *formula, const char *subject,
                           const size_t *rounds, size_t count, size_t work, FILE *out);
#endif
