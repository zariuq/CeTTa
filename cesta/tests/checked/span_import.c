#include <assert.h>
#include <stdlib.h>
#include "relay.h"
void spans_failure(void){_Exit(73);}
void *spans_allocate(size_t n){return malloc(n);}
void spans_release(void *p){free(p);}
int main(void){uint32_t data[2]={17,23};assert(relay_forward((cesta_read_u32_span){data,2})==17);
  uint32_t *p=malloc(2*sizeof(*p));assert(p);p[0]=31;p[1]=37;
  cesta_owned_u32_span result=relay_transfer((cesta_owned_u32_span){p,2});
  assert(result.data==p && result.len==2 && result.data[1]==37);free(result.data);return 0;}
