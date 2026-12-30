/* A lexical scope binds a place, not its contents. Only bound places can
 * be updated. Memory is described by the region declarations on the kernel. */
#ifndef TCALC_WORDS_LOWER_H
#define TCALC_WORDS_LOWER_H

#include "tcalc_core.h"
#include "tisa.h"

typedef struct TcWordChunk TcWordChunk;
typedef struct {
    TcIsaProgram program;
    /* Each region index in a source program counts elements of this width.
       Names borrow the Transform term arena. */
    TcTerm names[TISA_MAX_REGIONS];
    unsigned widths[TISA_MAX_REGIONS];
    TcWordChunk *chunks;
} TcWordImage;

/* Lower one closed (Kernel REGIONS BODY) normal form of a Transform program.
 * The caller owns a zero-initialized image. A failed lowering frees its work. */
bool tc_words_lower(TcTerms *terms, TcTerm kernel, TcWordImage *out,
                    char *error, size_t capacity);
void tc_words_free(TcWordImage *image);

#endif
