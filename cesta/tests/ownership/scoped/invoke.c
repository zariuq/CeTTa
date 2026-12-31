#include "visit.h"

int invoke(Observe step, Cursor *cursor) {
    return (*step)(cursor);
}
