#include "obj.h"
#include <stdint.h>
#include <stdlib.h>
typedef struct { Obj head; int value; Obj *part[2]; } Cell;
size_t live;
static Obj *kept;
static Cell *cell(Obj *o) { if (is_small(o)) abort(); return (Cell *)o; }
static Obj *make(int value, Obj *a, Obj *b) {
    Cell *c = malloc(sizeof(*c));
    if (!c) abort();
    *c = (Cell){{1},value,{a,b}}; ++live;
    return &c->head;
}
int is_small(Obj *o) { return (uintptr_t)o & 1; }
int is_alone(Obj *o) { return !is_small(o) && o->count == 1; }
Obj *small(int value) { return (Obj *)((uintptr_t)(unsigned)value << 1 | 1); }
void ref_n(Obj *o, size_t n) { if (!is_small(o)) o->count += n; }
void ref(Obj *o) { ref_n(o,1); }
void unref(Obj *o) {
    if (is_small(o) || --o->count) return;
    for (int i = 0; i < 2; ++i) if (cell(o)->part[i]) unref(cell(o)->part[i]);
    free(o); --live;
}
void drop(Obj *o) { if (!--o->count) { ++o->count; unref(o); } }
Obj *leaf(int value) { return make(value,NULL,NULL); }
Obj *pair(Obj *a, Obj *b) { return make(-1,a,b); }
Obj *first(Obj *o) { return cell(o)->part[0]; }
Obj *second(Obj *o) { return cell(o)->part[1]; }
int value(Obj *o) { return is_small(o) ? (int)((uintptr_t)o >> 1) : cell(o)->value; }
void set_first(Obj *o, Obj *a) { unref(cell(o)->part[0]); cell(o)->part[0] = a; }
Obj *find(Obj *o, int v) {
    for (; !is_small(o); o = second(o)) if (value(first(o)) == v) { ref(first(o)); return first(o); }
    return NULL;
}
Obj *made(int value) { return leaf(value); }
Obj *noted(void) { return small(0); }
static Cell permanent = {{1},7,{NULL,NULL}};
Obj *forever(void) { return &permanent.head; }
void keep(Obj *o) { if (kept) unref(kept); kept = o; if (o) ref(o); }
