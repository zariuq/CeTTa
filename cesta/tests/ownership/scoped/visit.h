typedef struct { int calls, stop; } Cursor;
typedef int (*Observe)(Cursor *);
int advance(Cursor *);
int invoke(Observe, Cursor *);
int visit(Observe, Cursor *);
