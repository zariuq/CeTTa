
#include "cesta_region.h"
#include <assert.h>
#include <string.h>

int evaluations;
void *side_effect(void) { ++evaluations;return NULL; }
int read_released_byte(volatile unsigned char *,size_t);

int main(int argc,char **argv) {
#if CESTA_REGION_DEBUG
    _Alignas(64) unsigned char storage[64];
    memset(storage,0xa5,sizeof storage);
    assert(CESTA_REGION_INITIALIZE(storage,64,16));
    for (unsigned i=0;i<64;i++)assert(__asan_address_is_poisoned(storage+i)==(i>=16));
    assert(CESTA_REGION_ACQUIRE(storage,64,16,32));
    memset(storage+16,0x5a,16);
    assert(CESTA_REGION_RESET(storage,64,32,16));
    for (unsigned i=0;i<64;i++)assert(__asan_address_is_poisoned(storage+i)==(i>=16));
    for (unsigned i=0;i<16;i++)assert(storage[i]==0xa5);
    assert(!CESTA_REGION_RESET(storage,64,16,15));
    assert(!CESTA_REGION_ACQUIRE(storage,64,16,SIZE_MAX));
    assert(!CESTA_REGION_RELEASE(NULL,64));
    assert(!CESTA_REGION_RELEASE((void *)(UINTPTR_MAX-15),64));
    assert(!CESTA_REGION_ACQUIRE(storage,64,32,16));
    assert(!CESTA_REGION_RESET(storage,64,16,32));
    for (unsigned i=0;i<64;i++)assert(__asan_address_is_poisoned(storage+i)==(i>=16));
    if (argc>1 && strcmp(argv[1],"suffix")==0) return read_released_byte(storage,16);
    assert(CESTA_REGION_RELEASE(storage,64));
    if (argc>1 && strcmp(argv[1],"released")==0) return read_released_byte(storage,0);
    assert(CESTA_REGION_INITIALIZE(storage,64,0));
    assert(CESTA_REGION_ACQUIRE(storage,64,0,16));
    memset(storage,0x33,16);
    for (unsigned i=0;i<16;i++)assert(storage[i]==0x33);
    assert(CESTA_REGION_INITIALIZE(storage,64,64));
    assert(CESTA_REGION_INITIALIZE(NULL,0,0));
    assert(CESTA_REGION_ACQUIRE(NULL,0,0,0));
    assert(CESTA_REGION_RESET(NULL,0,0,0));
    assert(CESTA_REGION_RELEASE(NULL,0));
#else
    (void)argc;(void)argv;
#if ERASE_HOOKS
    assert(true);
#else
    assert(CESTA_REGION_RELEASE(side_effect(),64));
#endif
    assert(!evaluations);
#endif
    return 0;
}
