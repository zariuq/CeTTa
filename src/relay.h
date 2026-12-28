#ifndef CETTA_RELAY_H
#define CETTA_RELAY_H

#include "abt.h"
#include "eval_completion.h"

struct CettaLibraryContext;

/* Lower named object variables, distinct from schematic $variables. */
Atom *relay_scope(const AbtSignature *, Arena *, Atom *, Atom **error);
Atom *relay_record_view(const AbtSignature *, Arena *, Atom *);
/* Whether a stored record can require interpretation of a named binder. */
bool relay_record_needs_scope(const Atom *term);
Atom *relay_source(struct CettaLibraryContext *, Arena *, bool write, Atom *view, Atom *value);
Atom *relay_open_vault(struct CettaLibraryContext *, Arena *, const char *path, bool writable);
Atom *relay_open_document(struct CettaLibraryContext *, Arena *, const char *path, bool text);
Atom *relay_open_file(struct CettaLibraryContext *, Arena *, const char *path);
Atom *relay_file_read(struct CettaLibraryContext *, Arena *, Atom *grant, bool exists,
                      CettaEvalEpisode *);
Atom *relay_document_text(struct CettaLibraryContext *, Arena *, Atom *, CettaEvalEpisode *);
Atom *relay_document(struct CettaLibraryContext *, Arena *, Atom *handle, bool metadata);
Atom *relay_vault(struct CettaLibraryContext *, Arena *, bool put, Atom *handle, Atom *input);
Atom *relay_replay(struct CettaLibraryContext *, Arena *, CettaEvalEpisode *,
                   Atom *authority, Atom *goal, Atom *proof);
#endif
