/* A callback and its context are local to the operation. Two visitors can
 * use the same function without sharing either their state or a lock. */
#include "visit.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>

typedef struct {
    Cursor *input;
    Observe requested;
    bool busy;
    struct { Observe fn; Cursor *context; } bound;
    int calls, binds, unbinds, closes;
} CeScopedCall;

static bool ce_call_enabled(CeScopedCall *c) { return c->requested != NULL; }
static bool ce_call_bind(CeScopedCall *c) {
    assert(c->input && c->requested && !c->bound.fn);
    if (c->busy) return false;
    c->bound.fn = c->requested;
    c->bound.context = c->input;
    ++c->binds;
    return true;
}
static bool ce_call_run(CeScopedCall *c) {
    assert(c->bound.context == c->input && c->bound.fn == c->requested);
    ++c->calls;
    return !visit(c->bound.fn, c->bound.context);
}
static bool ce_call_plain(CeScopedCall *c) {
    assert(!c->requested && !c->bound.fn);
    ++c->calls;
    return !visit(NULL, c->input);
}
static void ce_call_unbind(CeScopedCall *c) {
    assert(c->bound.fn && c->bound.context);
    c->bound.fn = NULL;
    c->bound.context = NULL;
    ++c->unbinds;
}
static void ce_call_close(CeScopedCall *c) {
    assert(!c->bound.fn && !c->bound.context && c->input);
    c->input = NULL;
    ++c->closes;
}
#if ce_scoped_call_CHECKED
static bool ce_call_has_input(CeScopedCall *c) { return c->input != NULL; }
static bool ce_call_has_callback(CeScopedCall *c) { return c->requested != NULL; }
static bool ce_call_bound(CeScopedCall *c) { return c->bound.fn && c->bound.context == c->input; }
#endif
#include "scoped_call.h"

int main(void) {
    for (int stop = 0; stop <= 4; ++stop)
        for (int enabled = 0; enabled <= 1; ++enabled)
            for (int busy = 0; busy <= 1; ++busy) {
                Cursor input = {0, stop};
                CeScopedCall c = {.input=&input, .requested=enabled ? advance : NULL, .busy=busy};
                ce_scoped_call_outcome got = ce_scoped_call(&c);
                bool refused = enabled && busy;
                bool bound = enabled && !busy;
                bool cancelled = bound && stop && stop <= 3;
                assert(got == (refused ? ce_scoped_call_resource_failure :
                               cancelled ? ce_scoped_call_raised : ce_scoped_call_done));
                assert(input.calls == (bound ? (cancelled ? stop : 3) : 0));
                assert(c.binds == bound && c.unbinds == bound);
                assert(c.calls == !refused && c.closes == 1 && !c.input);
            }
    return 0;
}
