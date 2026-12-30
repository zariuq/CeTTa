
#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include "spans.h"
static size_t allocations, releases, attempts, last_size;
static int failing;
static void *misaligned_allocation;
void spans_failure(void) { _Exit(73); }
void *spans_allocate(size_t n) { ++attempts; last_size=n; if(failing==1)return NULL; ++allocations;
    if(failing==2){misaligned_allocation=malloc(n+1);return (unsigned char *)misaligned_allocation+1;}return malloc(n); }
void spans_release(void *p) { ++releases; if(misaligned_allocation){free(misaligned_allocation);misaligned_allocation=NULL;}else free(p); }
int main(int argc,char **argv) {
    if(argc>1) {
        uint32_t values[2]={3,7};
        if(!strcmp(argv[1],"bounds")) return (int)spans_first_u32((cesta_read_u32_span){values,0});
        if(!strcmp(argv[1],"null")) return (int)spans_first_u32((cesta_read_u32_span){NULL,1});
        if(!strcmp(argv[1],"extent")) return (int)spans_first_u32((cesta_read_u32_span){values,SIZE_MAX});
        if(!strcmp(argv[1],"slice")) return (int)spans_prefix_u32((cesta_read_u32_span){values,2},3).len;
        return 2;
    }
/* Checks for each scalar element. */
    allocations = releases = attempts = 0;
    failing=2; assert(spans_heap_u64(3)==0); failing=0;
    assert(allocations==1 && releases==1 && misaligned_allocation==NULL);
    return 0;
}
