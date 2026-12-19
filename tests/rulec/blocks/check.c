/* f(y, x): g(x) where h(x) is one, x where y is c and h(x) is two, no rule elsewhere (blocks.wire) */
#include "rc_rt.h"
#include "blocks_ids.h"
#include <stdio.h>

typedef struct { RcK k; T *value; int n; } One;
static void keep(const RcK *at, T *value) { One *one = (One *)(void *)at; one->value = value; one->n++; }
static T *constant(int c) { return rc_construct(c, NULL); }

int main(void) {
    static const struct { int y, x, value; } cases[] = {
        {C_a, C_a, C_b}, {C_c, C_a, C_b}, {C_c, C_b, C_b}, {C_c, C_c, C_c}, {C_a, C_b, -1}, {C_b, C_c, -1}};
    int failed = 0;
    rc_runtime_init(0);
    for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {
        T *args[2] = {constant(cases[i].y), constant(cases[i].x)};
        One one = {{keep}, NULL, 0};
        rc_solve(C_f, args, &one.k);
        if (one.n != (cases[i].value >= 0) || (one.n && one.value != constant(cases[i].value))) {
            printf("FAIL: f(%s, %s)\n", rc_ctor_name(cases[i].y), rc_ctor_name(cases[i].x));
            failed = 1;
        }
    }
    if (!failed) puts("PASS: a call in a rule written at two places");
    return failed;
}
