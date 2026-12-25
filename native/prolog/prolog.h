#ifndef CETTA_NATIVE_PROLOG_H
#define CETTA_NATIVE_PROLOG_H

#include "lang.h"
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>

/* A session owns its operator environment, streams and dynamic predicates.
 * One cursor at a time. Budget exhaustion preserves the next transition. */
typedef struct PlSession PlSession;
typedef struct CettaTermDomain CettaTermDomain;
typedef enum { PL_PENDING, PL_ANSWER, PL_DONE, PL_EXCEPTION, PL_HALT } PlStatus;

PlSession *cetta_prolog_new(FILE *in, FILE *out, FILE *err, CettaProfileId profile);
/* An embedded session retains the domain. Its stream and database state
 * remain private. The getter lends a reference until session destruction. */
PlSession *cetta_prolog_new_in_domain(CettaTermDomain *, FILE *in, FILE *out, FILE *err,
                                      CettaProfileId profile);
CettaTermDomain *cetta_prolog_term_domain(PlSession *);
void cetta_prolog_free(PlSession *);
int cetta_prolog_load(PlSession *, const char *path, const char *source);
int cetta_prolog_query(PlSession *, const char *text);
PlStatus cetta_prolog_next(PlSession *, int64_t budget);
void cetta_prolog_close(PlSession *);
/* Inspect all reachable clauses in the current database, including cycles.
 * This property alone does not permit replacing ordered Prolog search. */
bool cetta_prolog_datalog_fragment(PlSession *, const char *predicate, unsigned arity);
/* ARGV is the whole command line. The program's own arguments begin at FIRST. */
int cetta_prolog_cli(int argc, char *const *argv, int first, const char *file, const char *source,
                     const char *query, int repl, int64_t budget, CettaProfileId profile);
#endif
