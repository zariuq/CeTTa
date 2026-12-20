#ifndef CESTA_PROJECT_H
#define CESTA_PROJECT_H

/* cesta build: compile and link the targets a project declares, as one
   language, through the selected native compiler. */
int ce_build_command(int argc, char **argv);

/* cesta check: check project targets (or standalone units) for syntax,
   checked-c/1, ownership and link contracts without final linking. */
int ce_check_command(int argc, char **argv);

/* cesta audit: print a human or JSON trust and obligation ledger over a
   project's targets or explicit link contract records. */
int ce_audit_command(int argc, char **argv);

/* cesta lock: write or verify cesta.lock pinning package sources, ownership
   interfaces, elaborated ABI layouts and optional proof receipts. */
int ce_lock_command(int argc, char **argv);

#endif
