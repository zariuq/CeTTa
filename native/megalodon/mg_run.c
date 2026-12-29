#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "mg_run.h"

#include <string.h>

#include "mg_gslt_reader.h"
#include "src/byte_file.h"

/* What mg_elab_item's answer for an item that did not go through says of the run. */
static MgRunStatus item_status(const MgElab *e, int answer) {
    switch (answer) {
    case -1: return MG_RUN_FAILURE;
    case -2: return MG_RUN_EXCEPTION;
    case -3: return MG_RUN_REFUSED;
    case MG_ELAB_PENDING: return MG_RUN_PENDING;
    default: return mg_elab_interrupted(e) ? MG_RUN_INTERRUPTED : MG_RUN_RESOURCE;
    }
}

/* The reader's error in Megalodon's words. */
static void source_error(const MgSource *src, char *message, size_t cap) {
    const char *err = mg_source_error(src);
    int l1, c1, l2, c2, pos = 0;
    if (sscanf(err, "parse error %d:%d-%d:%d: %n", &l1, &c1, &l2, &c2, &pos) == 4 && pos > 0) {
        snprintf(message, cap, "Syntax error between line %d char %d and line %d char %d:\n%s", l1, c1,
                 l2, c2, err + pos);
        return;
    }
    int line, ch;
    mg_source_position(src, &line, &ch);
    snprintf(message, cap, "Failure at line %d char %d: %s", line, ch,
             strncmp(err, "failure: ", 9) == 0 ? err + 9 : err);
}

MgRunStatus mg_run_files(MgElab *e, const MgRunFile *files, int count, char *message, size_t cap) {
    if (cap)
        message[0] = '\0';
    MgSource *src = mg_source_new(NULL, 0);
    if (!src) {
        snprintf(message, cap, "cannot start the document reader");
        return MG_RUN_RESOURCE;
    }
    MgRunStatus status = MG_RUN_OK;
    CettaByteFile input;
    for (int f = 0; f < count && status == MG_RUN_OK; ++f) {
        const char *path = files[f].path;
        if (!cetta_byte_file_open(&input, path)) {
            snprintf(message, cap, "cannot read %s", path);
            status = MG_RUN_UNREADABLE;
            break;
        }
        mg_source_set_document(src, (CettaByteSource){.window=&input.window});
        mg_elab_begin_file(e, files[f].signature);
        for (;;) {
            const MgSourceItem *item;
            if (mg_elab_interrupted(e)) {
                snprintf(message, cap, "interrupted");
                status = MG_RUN_INTERRUPTED;
                break;
            }
            int r = mg_source_next(src, &item);
            if (r == 0 && mg_source_complete(src))
                break;
            if (r <= 0) {
                MgGsltReadStatus why = mg_source_result(src);
                if (why == MG_GSLT_READ_END) {
                    int line, ch;
                    mg_source_position(src, &line, &ch);
                    snprintf(message, cap, "Incomplete item after line %d char %d", line, ch);
                    status = MG_RUN_FAILURE;
                } else if (why == MG_GSLT_READ_IO) {
                    snprintf(message, cap, "cannot read %s", path ? path : "standard input");
                    status = MG_RUN_UNREADABLE;
                } else if (why == MG_GSLT_READ_NOMEM) {
                    snprintf(message, cap, "out of memory reading document");
                    status = MG_RUN_RESOURCE;
                } else {
                    source_error(src, message, cap);
                    status = MG_RUN_FAILURE;
                }
                break;
            }
            int v = mg_elab_item(e, item);
            if (v < 0) {
                snprintf(message, cap, "%s", mg_elab_error(e));
                status = item_status(e, v);
                break;
            }
        }
        cetta_byte_file_close(&input);
    }
    mg_source_free(src);
    return status;
}
