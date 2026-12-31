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

/* An arbitrary object domain needs a sort code. An indexed theory
 * without a common kind can still quantify over each named family. */
static inline const char *domain_kind(const Theory *t) {
    if (t->universe) return t->universe;
    const char *kind=NULL;
    for (size_t i=0;i<t->nterms;++i) {
        const Constructor *c=t->terms+i;
        if (!gslt_sort_head(c)) continue;
        if (kind && !same(kind,c->sort)) return NULL;
        kind=c->sort;
    }
    return kind;
}

CettaGslt *oslf_read_language(const char *file, CettaGsltReading reading, FILE *err);
bool oslf_check_arguments(CettaGslt *language, CeError *error);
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
void oslf_print_assumptions(const Oslf *o, FILE *out);
void oslf_print_vocabulary(Oslf *o, FILE *out);
void oslf_print_laws(Oslf *o, FILE *out);
void oslf_json(FILE *out, const char *text);
CettaOslfVerdict oslf_ask(Oslf *o, const char *formula, const char *subject,
                           const size_t *rounds, size_t count, size_t work, FILE *out);
CettaOslfVerdict oslf_replay(Oslf *o, const char *query, const char *subject,
                              const char *data, size_t bytes, size_t work, const size_t *rounds);
CettaOslfVerdict oslf_advance(CettaOslfSearch *search, Oslf *o, size_t rounds, size_t work,
                               CettaOslfReuse *reuse, FILE *out);
#endif
