/* unboxgc.c - the driver of UnboxCollect.module: for each N given, top(N) must be res(N + 1, 2N + 2, z),
 * computed while the module's regions free their garbage and its judgments collect at their tail calls
 * (with RC_TC_FIRST small, at nearly every tail call).  Prints one line per N and the collections run;
 * the exit status is 1 when a value is wrong or no collection ran.
 *
 *   unboxgc N...
 */
#include "rc_rt.h"
#include "unboxgc_ids.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static T *nat(uint64_t v) {
    T *n = rc_construct(C_u_z, NULL);
    while (v--) { T *k[1] = {n}; n = rc_construct(C_u_s, k); }
    return n;
}
/* the natural a value is, or -1 when it is not one */
static int64_t nat_value(T *x) {
    int64_t v = 0;
    for (;;) {
        T *k[1];
        int c = rc_view(S_Nat, x, k);
        if (c == C_u_z) return v;
        if (c != C_u_s) return -1;
        v++;
        x = k[0];
    }
}

int main(int argc, char **argv) {
    rc_runtime_init(0);
    rc_components_init();
    int wrong = 0;
    for (int i = 1; i < argc; i++) {
        uint64_t n = strtoull(argv[i], NULL, 10);
        T *a[1] = {nat(n)}, *k[3];
        T *r = rc_call(C_u_top, a);
        if (!r || rc_view(S_Res, r, k) != C_u_res) { printf("top(%" PRIu64 "): no value\n", n); wrong = 1; continue; }
        int64_t x = nat_value(k[0]), y = nat_value(k[1]), z = nat_value(k[2]);
        bool ok = x == (int64_t)n + 1 && y == 2 * (int64_t)n + 2 && z == 0;
        printf("top(%" PRIu64 ") = res(%" PRId64 ", %" PRId64 ", %" PRId64 ")%s\n", n, x, y, z, ok ? "" : "  WRONG");
        if (!ok) wrong = 1;
        rc_runtime_reset();
    }
    printf("tail collections %s, regions kept %s\n", rc_stats.tail_collections ? "ran" : "none",
           rc_stats.regions_kept ? "ran" : "none");
    if (!rc_stats.tail_collections || !rc_stats.regions_kept) wrong = 1;
    return wrong;
}
