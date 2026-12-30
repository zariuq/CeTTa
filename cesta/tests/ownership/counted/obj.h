#ifndef OBJ_H
#define OBJ_H
#include <stddef.h>

typedef struct Obj { size_t count; } Obj;

typedef Obj *Given;   /* the callee takes a share */
typedef Obj *Lent;    /* the caller keeps the object */
typedef Obj *Alone;   /* the holder of the one share lends it for writing */
typedef Obj *Fresh;   /* the caller receives a share */
typedef Obj *Seen;    /* lent by the one argument that is only lent */

void ref(Obj *o);
void ref_n(Obj *o, size_t n);
void unref(Obj *o);
void drop(Obj *o);                  /* the same for what is known to be an object */
Obj *small(int value);              /* a value that is no counted object */
int is_small(Obj *o);
int is_alone(Obj *o);
Fresh leaf(int value);
Fresh pair(Given first, Given second);
Seen first(Lent pair);
Seen second(Lent pair);
int value(Lent leaf);
void set_first(Alone pair, Given part);
Obj *find(Lent list, int value);    /* null if no leaf of the list has VALUE */
void keep(Lent o);                  /* may keep a share */
Obj *unstated(Obj *o);
typedef Obj *Certain;               /* a share of what is certainly an object */
typedef Obj *Number;                /* never an object */
Certain made(int value);
Number noted(void);
Obj *forever(void);                 /* an object that is never freed */
#endif
