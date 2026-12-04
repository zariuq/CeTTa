/*
 * tisa_load.h -- t-ISA programs from their text.
 *
 * The text of a t-ISA program is what tisa_print_program prints: HOL Light
 * terms of the datatypes in tcalc/tisa/hol/tisa.ml (TISA_TEXT_HOL), or
 * the S-expressions with the same constructor names (TISA_TEXT_SEXPR). The
 * loader accepts exactly that text, character for character, so that a
 * loaded program prints back to the text it was read from:
 *
 *   tisa_print_program(f, style, &loaded.prog) writes text[0..end).
 *
 * Every other input is refused with the byte offset, line and column of the
 * first character that leaves the grammar, and what was expected there.
 * Numbers must also fit the fields of tisa.h that hold them; a number the
 * printer would spell differently (a leading zero, (SOME 255), the word
 * index of a frame load past 2^28) is refused, since it could not come back.
 *
 * The loader checks the grammar, not the meaning: admission (tisa_admit)
 * decides whether a loaded program is a t-ISA program. Statements are held in
 * blocks that grow without a fixed limit; their addresses never move, so
 * the program's statement pointers stay valid until tisa_program_free.
 */
#pragma once

#include "tisa.h"
#include "tisa_print.h"

#include <stdbool.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct TisaStmtBlock TisaStmtBlock;

typedef struct {
    TcIsaProgram prog;    /* declarations and root; statements live in the blocks */
    TisaStmtBlock     *blocks;  /* statement storage, released by tisa_program_free */
    size_t       nstmts;  /* statements in the tree (TSkip is the null statement, not counted) */
    size_t       depth;   /* deepest statement nesting */
} TisaProgram;

typedef struct {
    size_t   offset;      /* byte offset of the first character outside the grammar */
    unsigned line, column;/* the same position, 1-based */
    char     message[240];
} TisaTextError;

/* Parses one program in the given style starting at text[0]. On success
 * *end is the offset just after its closing parenthesis. */
bool tisa_parse_prefix(const char *text, size_t len, TcIsaTextStyle style,
                     TisaProgram *out, size_t *end, TisaTextError *err);

/* text[0..len) must be exactly one program. */
bool tisa_parse(const char *text, size_t len, TcIsaTextStyle style, TisaProgram *out, TisaTextError *err);

/* The style of the program starting at text[0], from the character after
 * "(TProg ": '[' is HOL, '(' is S-expression. False if neither. */
bool tisa_detect_style(const char *text, size_t len, TcIsaTextStyle *style);

/* Reads a file holding exactly one program in either style, followed by at
 * most one newline (files written by line-based tools end with one).
 * The program's name is left NULL. */
bool tisa_load_file(const char *path, TisaProgram *out, TcIsaTextStyle *style, TisaTextError *err);

/* Prints the error as "PATH:LINE:COLUMN: MESSAGE" (PATH may be NULL). */
void tisa_print_text_error(FILE *f, const char *path, const TisaTextError *err);

void tisa_program_free(TisaProgram *p);

#ifdef __cplusplus
}
#endif
