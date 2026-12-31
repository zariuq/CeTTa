#include "obj.h"
#include <stdio.h>
#include <stdlib.h>
extern size_t live;
#define NUMBERS pair(leaf(1),pair(leaf(2),pair(leaf(3),small(0))))
static int same(Obj *o, int v) { int is = o && value(o) == v; unref(o); return is; }
#define SAME(o,v) same(o,v)
