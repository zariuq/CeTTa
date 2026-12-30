
#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include "ByteViews.h"
#include "Owners.h"
#include "Extra.h"

static size_t allocations, releases, attempts, fail_at;
static size_t sizes[64], freed[64];
static void *addresses[64];
void byte_views_failure(void) { _Exit(73); }
void owners_failure(void) { _Exit(73); }
void *owners_allocate(size_t size)
{
    ++attempts;
    if (fail_at && attempts == fail_at) return NULL;
    void *p = malloc(size);
    assert(p);
    memset(p, 0xa5, size);
    addresses[allocations] = p;
    sizes[allocations++] = size;
    return p;
}
void owners_release(void *p)
{
    assert(p);
    size_t i = 0;
    while (i < allocations && addresses[i] != p) ++i;
    assert(i < allocations);
    freed[releases++] = sizes[i];
    addresses[i] = NULL;
    free(p);
}
static void reset(void)
{
    allocations = releases = attempts = fail_at = 0;
    memset(addresses, 0, sizeof addresses);
}
int main(int argc, char **argv)
{
    if (argc > 1) {
        if (!strcmp(argv[1], "bounds")) return extra_bounds();
        if (!strcmp(argv[1], "overflow")) return extra_overflow();
        if (!strcmp(argv[1], "shift")) return (int)extra_bad_shift();
        if (!strcmp(argv[1], "division")) return (int)extra_zero_divisor();
        if (!strcmp(argv[1], "require")) return extra_required();
        return 2;
    }
    assert(byte_views_local_checksum() == 1040);
    assert(byte_views_reborrow() == 7);
    const uint8_t input[] = {2, 3, 5};
    cesta_read_bytes view = {input, 3};
    assert(byte_views_checksum(view) == 10);
    cesta_read_bytes prefix = byte_views_prefix(view, 2);
    assert(prefix.data == input && prefix.len == 2);
    cesta_read_bytes empty = {NULL, 0};
    prefix = byte_views_prefix(empty, 0);
    assert(prefix.data == NULL && prefix.len == 0);
    assert(extra_aliases_read() == 26);
    assert(extra_return_borrow() == 29);
    assert(extra_wrap_product() == 1);
    assert(extra_write_return() == 41);
    assert(extra_copied_parameter(view).data == input);
    assert(extra_bool_order(1, 2));
    assert(extra_bool_order(2, 4));
    assert(!extra_bool_order(4, 2));
    assert(!extra_bool_order(2, 3));
    reset();
    assert(owners_allocation_sum(8) == 7);
    assert(allocations == 1 && releases == 1);
    reset();
    assert(owners_allocation_transfer(9) == 9);
    assert(allocations == 1 && releases == 1);
    reset();
    assert(owners_allocation_transfer(0) == 0);
    assert(allocations == 0 && releases == 0);
    reset(); fail_at = 1;
    assert(owners_allocation_sum(8) == 0);
    assert(allocations == 0 && releases == 0);
    reset();
    assert(extra_allocation_first(8) == 91);
    assert(allocations == 1 && releases == 1);
    reset();
    assert(extra_nested() == 8);
    assert(allocations == 2 && releases == 2 && freed[0] == 5 && freed[1] == 3);
    reset(); fail_at = 2;
    assert(extra_nested() == 3);
    assert(allocations == 1 && releases == 1 && freed[0] == 3);
    reset();
    assert(extra_loop_cleanup(5) == 2);
    assert(allocations == 2 && releases == 2);
    reset();
    assert(extra_loop_continue(4) == 4);
    assert(allocations == 4 && releases == 4);
    reset();
    assert(extra_zeroed() == 0);
    assert(allocations == 1 && releases == 1);
    return 0;
}
