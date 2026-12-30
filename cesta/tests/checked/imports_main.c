
#include "Pipeline.h"
#include "Owned.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

static size_t live;
void pipeline_failure(void) { _Exit(71); }
void packed_words_failure(void) { _Exit(71); }
void format_bytes_failure(void) { _Exit(71); }
void byte_views_failure(void) { _Exit(71); }
void owned_client_failure(void) { _Exit(71); }
void owners_failure(void) { _Exit(71); }
void *owners_allocate(size_t length) { void *p = malloc(length); if (p) ++live; return p; }
void owners_release(void *p) { assert(live); --live; free(p); }

int main(void)
{
    const uint8_t data[] = {1, 2, 3, 4};
    uint8_t output[32] = {0};
    cesta_read_bytes packet = {data, sizeof data};
    cesta_write_bytes destination = {output, sizeof output};
    assert(client_pipeline_decimal_word(packet, destination) == 8);
    assert(!memcmp(output, "67305985", 8));
    cesta_read_bytes prefix = client_pipeline_prefix(packet, 2);
    assert(prefix.data == data && prefix.len == 2);
    cesta_owned_bytes allocated = {owners_allocate(7), 7};
    assert(allocated.data && live == 1);
    assert(owned_client_consume(allocated) == 7 && live == 0);
    allocated = (cesta_owned_bytes){owners_allocate(9), 9};
    assert(allocated.data && live == 1);
    cesta_owned_bytes returned = owned_client_forward(allocated);
    assert(returned.data == allocated.data && returned.len == 9 && live == 1);
    owners_release(returned.data);
    assert(live == 0);
    return 0;
}
