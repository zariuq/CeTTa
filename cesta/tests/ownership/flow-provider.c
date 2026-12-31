#include <stdlib.h>
#include <assert.h>
static unsigned live, calls, fail_at;
void *reserve(unsigned long n){++calls;if(calls==fail_at)return 0;void*p=malloc(n);if(p)++live;return p;}
void dispose(void*p){if(p){assert(live);--live;}free(p);}
void reset(unsigned failure){assert(!live);calls=0;fail_at=failure;}
void released(void){assert(!live);}
