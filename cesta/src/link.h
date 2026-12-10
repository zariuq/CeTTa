#ifndef CESTA_LINK_H
#define CESTA_LINK_H

#include "cesta.h"

/* Link records, (cesta link-contracts/1 (unit ...) ...), are written by
   cesta cc --contracts for units checked for ownership. The link check reads
   the records of every object and archive that goes into one program. A call
   that a checked body makes into another unit is matched with the
   definition the program links: it composes when that definition was
   checked under the same ownership contract, C type, callback contracts and
   record layouts. A definition left unchecked, or no Cesta definition at
   all, leaves the call's obligation open; the check lists it. A difference
   from a checked definition is an error, reported at the call; a difference
   from an unchecked one is a warning, and the call rests on its own
   obligation. */
typedef struct {
    size_t units;       /* checked units in the program */
    size_t checked;     /* cross-unit calls that reach a definition checked under their contract */
    size_t native;      /* functions called under a contract with no Cesta definition in the program */
    size_t unchecked;   /* functions whose definitions in the program are left unchecked */
    size_t mismatches;  /* calls whose contract differs from a checked definition's, or other refusals */
    size_t differing;   /* calls whose contract differs from an unchecked definition's */
} CeLinkSummary;

/* With obligations, the program's open obligations are written to that path. */
bool ce_link_check(CeArena *arena, const char *program, char **records, size_t nrecords,
                   const char *obligations, CeLinkSummary *summary, CeError *error);

/* Same as ce_link_check, optionally emitting structured JSON diagnostic
   objects (comma-separated, without enclosing brackets) to json_diags instead
   of human text on stderr. */
bool ce_link_check_json(CeArena *arena, const char *program, char **records, size_t nrecords,
                        const char *obligations, FILE *json_diags, bool *diag_written,
                        CeLinkSummary *summary, CeError *error);

/* One record for an archive: its members' units, in order. With no records,
   path is removed. */
bool ce_link_merge(CeArena *arena, char **records, size_t nrecords, const char *path, CeError *error);

/* Render a human-readable or JSON trust/obligation ledger over link records
   and optional unannotated plain-C source paths. When target_object is true
   and json is true, emits a single target JSON object (for cesta audit project
   mode) and writes any link diagnostics into json_diags. */
bool ce_link_audit(CeArena *arena, const char *name, const char *kind,
                   char **records, size_t nrecords,
                   char **unannotated, size_t nunannotated,
                   bool json, bool target_object, FILE *out,
                   FILE *json_diags, bool *diag_written,
                   CeLinkSummary *summary, CeError *error);

/* cesta link-check [--json] [--obligations FILE] [--program NAME] RECORD... */
int ce_link_command(int argc, char **argv);

#endif
