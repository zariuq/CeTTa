/*
 * tisa_print.h -- t-ISA programs as text.
 *
 * Two spellings of one syntax: HOL Light terms of the datatypes in
 * hol/tisa.ml, and S-expressions with the same constructor names for
 * MeTTa. Only the fields an instruction uses are printed: the rest are not
 * part of its meaning (SEMANTICS.txt, section 4).
 */
#pragma once
#include "tisa.h"
#include "tisa_x86.h"
#include <stdio.h>

typedef enum { TISA_TEXT_HOL, TISA_TEXT_SEXPR } TcIsaTextStyle;

/* TProg decls init root. False for a statement or instruction that has no
 * t-ISA meaning (an unknown kind or opcode). */
bool tisa_print_program(FILE *f, TcIsaTextStyle style, const TcIsaProgram *p);
bool tisa_print_stmt(FILE *f, TcIsaTextStyle style, const TcIsaStmt *s);

/* The statement each span of the image realizes, as child indices joined by
 * '.' ("" is the root): SEQ first 0, second 1; IF then 1, else 2; loop body 0,
 * a funded loop's pause 1;
 * "-" for the wrapper and handler spans. paths holds code->nspans entries.
 * Returns code->nspans, or 0 if a span's statement is not the program's or a
 * path is longer than an entry (the image record below has no such limit). */
size_t tisa_span_paths(const TcIsaProgram *p, const TcIsaX86 *code, char (*paths)[256]);

/* One record for the HOL image prover (hol/tisa_x86_image.ml):
 *   tisa_image "name" `PROGRAM` "HEX" [(offset,length,"TEMPLATE","path"); ...];;
 * with path "-" for the wrapper and handler spans. False if the program has
 * no t-ISA text or its spans do not match its statements. */
bool tisa_print_image_record(FILE *f, const char *name, const TcIsaProgram *p, const TcIsaX86 *code);
