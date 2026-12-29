#ifndef CETTA_PROLOG_STREAMS_H
#define CETTA_PROLOG_STREAMS_H

#include "activation.h"

/* What the files about streams share. */

/* So many bytes are asked for at once. */
enum { PL_BLOCK = 4096 };

/* The stream that X stands for: its handle or one of its names. DOMAIN is what
 * an unsuitable term should have been, NULL for no errors. */
Stream *pl_find_stream(Pl *, Atom *x, Name domain);
/* S, at the place where it goes on. Whoever takes a stream from the session and
 * not from a term asks for this before anything is read or written. */
Stream *pl_placed(Stream *s);
bool pl_is_terminal(const Stream *);
/* What the atom V says as a name, or NULL with an error, and the atom for one.
 * In SWI-Prolog the empty list can be a name, too. */
Name pl_word(Pl *, Atom *v);
Atom *pl_name_atom(Pl *, SymbolId);
/* What an error says of the stream X, or without X of the current one. */
Atom *pl_stream_culprit(Pl *, Atom *x, bool input);
/* A stream for output, as the first argument of format/3 can be one. */
Stream *pl_output_stream(Pl *, Atom *x);
/* WHY is an errno. */
bool pl_io_error(Pl *, Atom *source, Name operation, int why);
bool pl_stream_error(Pl *, Stream *, Name operation, int why);
/* Route a SWI operation on a qualified name through the program's hook. */
bool pl_route_iri(Pl *, const PlCall *, Name path);

/* A read begins. If it does not TAKE what it finds, it only looks at it. */
bool pl_begin_reading(Pl *, Stream *, Atom *x, bool takes);
/* It has found the end. If the system gave nothing, this is an error. */
bool pl_end_reading(Pl *, Stream *, bool takes);

bool pl_put_bytes(Pl *, Stream *, const char *, size_t);
/* The text goes out even after an error, which it precedes, and is dropped. */
bool pl_finish_text(Pl *, Stream *, PlText *, bool ok);
bool pl_flush(Pl *, Stream *);
bool pl_command_pipe(Pl *, Name command, Atom *source, Stream *);
void pl_pipe_closed(Pl *, const PlCall *, uint64_t id);

/* ISO looks at a whole list of options before any of them. */
bool pl_whole_options(Pl *, Atom *);

#endif
