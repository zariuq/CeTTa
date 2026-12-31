#include "visit.h"

int advance(Cursor *cursor) {
    ++cursor->calls;
    return cursor->calls == cursor->stop;
}

int visit(Observe step, Cursor *cursor) {
    if (!step) return 0;
    for (int i = 0; i < 3; ++i)
        if (invoke(step, cursor)) return 1;
    return 0;
}
