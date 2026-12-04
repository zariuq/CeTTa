/* rc_lowered_module.h - A module's code lowered to C: the text, and the tables of the atoms it
 * names (its constants and its spans), which the lowered functions read by index.  A lowering stage
 * (a text stage, rc_text_stage.h) fills it; the native lane (rc_native_lane.h) compiles the text,
 * loads it and hands it the tables. */
#ifndef RC_LOWERED_MODULE_H
#define RC_LOWERED_MODULE_H

#include "src/atom.h"

#include <stdbool.h>
#include <stddef.h>

typedef struct {
    char *c_source;
    size_t c_len;
    Atom **consts;
    size_t consts_len;
    Atom **spans;
    size_t spans_len;
    bool ok;
    bool spans_in_object;   /* the spans' positions appended to the text (the native lane's) */
} RcLoweredModule;

#endif /* RC_LOWERED_MODULE_H */
