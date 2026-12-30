#ifndef RECORD_CONTROL_H
#define RECORD_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
typedef struct Atom {int value;struct Atom *next;} Atom;
typedef struct Episode {unsigned identity;} Episode;
typedef struct TraceContext {Atom *source,*destination;bool copied[2];unsigned calls,fail_at;} TraceContext;
typedef struct Frame {Atom *left,*right;Atom **items;size_t len;Episode *episode;bool active;} Frame;
bool move_atom(TraceContext *,Atom **);
bool move_span(TraceContext *,Atom **,size_t);
#endif
