/* rc_order.c - the structural order (see rc_order.h for the contract). */
#include "rc_order.h"
#include "rc_bytes.h"
#include "rc_nat.h"

int rc_order_cmp(int sort, T *a, T *b) {
    for (;;) {
        if (sort < 0 || sort >= rc_nsorts || !a || !b)
            rc_refinement_fail("invalid operands for structural order");
        if (a == b) return 0;
        switch (rc_sort_order[sort]) {
        case RC_ORDER_BYTES: {
            if (RC_IS_INODE(a) && RC_IS_INODE(b)) return rc_bytes_cmp(a, b);
            const uint8_t *pa = NULL, *pb = NULL;
            size_t la = 0, lb = 0;
            if (!rc_value_bytes(sort, a, &pa, &la) || !rc_value_bytes(sort, b, &pb, &lb))
                rc_refinement_fail("bytes order on a non-bytes value");
            size_t m = la < lb ? la : lb;
            if (m) {
                int c = memcmp(pa, pb, m);
                if (c) return c < 0 ? -1 : 1;
            }
            return la < lb ? -1 : la > lb ? 1 : 0;
        }
        case RC_ORDER_NAT: return rc_nat_cmp(a, b);
        case RC_ORDER_RANK: {
            int ca = rc_view(sort, a, NULL), cb = rc_view(sort, b, NULL);
            if (ca < 0 || cb < 0) rc_refinement_fail("rank order on an invalid constructor");
            if (ca == cb) return 0;
            return rc_ctor_rank[ca] < rc_ctor_rank[cb] ? -1 : 1;
        }
        case RC_ORDER_STRUCT: break;
        default: rc_refinement_fail("a structural order on a sort without one");
        }
        if (__builtin_expect(RC_IS_INODE(a) && RC_IS_INODE(b), 1)) {
            RcINode *x = RC_INODE(a), *y = RC_INODE(b);
            if (x->ctor >= rc_nctors || y->ctor >= rc_nctors ||
                rc_ctor_sort[x->ctor] != sort || rc_ctor_sort[y->ctor] != sort ||
                rc_ctor_judgment[x->ctor] || rc_ctor_judgment[y->ctor] ||
                x->n != rc_ctor_arity[x->ctor] || y->n != rc_ctor_arity[y->ctor])
                rc_refinement_fail("structural order on an invalid interned value");
            if (x->ctor != y->ctor) return rc_ctor_rank[x->ctor] < rc_ctor_rank[y->ctor] ? -1 : 1;
#ifdef RC_FAULT_ORDER
            /* planted fault: the children of a two-child node compared right to left */
            if (x->n == 2) { int c = rc_order_cmp(rc_ctor_asort[rc_ctor_asort_off[x->ctor] + 1], x->kid[1], y->kid[1]); if (c) return c; }
#endif
            uint32_t n = x->n;
            if (n == 0) return 0;
            const uint16_t *as = rc_ctor_asort + rc_ctor_asort_off[x->ctor];
            for (uint32_t i = 0; i + 1 < n; i++) {
                int c = rc_order_cmp(as[i], x->kid[i], y->kid[i]);
                if (c) return c;
            }
            /* the last child: a loop, so long lists do not deepen the stack */
            sort = as[n - 1];
            a = x->kid[n - 1];
            b = y->kid[n - 1];
        } else {
            int ca = rc_view(sort, a, NULL);
            int cb = rc_view(sort, b, NULL);
            if (ca < 0 || cb < 0) rc_refinement_fail("structural order on invalid host value");
            if (ca != cb) return rc_ctor_rank[ca] < rc_ctor_rank[cb] ? -1 : 1;
            uint32_t n = rc_ctor_arity[ca];
            if (n == 0) return 0;
            T *ka[n], *kb[n];
            if (rc_view(sort, a, ka) != ca || rc_view(sort, b, kb) != ca)
                rc_refinement_fail("structural order on an inconsistent host view");
            const uint16_t *as = rc_ctor_asort + rc_ctor_asort_off[ca];
            for (uint32_t i = 0; i + 1 < n; i++) {
                int c = rc_order_cmp(as[i], ka[i], kb[i]);
                if (c) return c;
            }
            sort = as[n - 1];
            a = ka[n - 1];
            b = kb[n - 1];
        }
    }
}
