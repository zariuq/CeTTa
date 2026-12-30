#include "read.h"
#include "read_visit.h"
_Bool observe(ReadContext *c,const unsigned *p){c->seen=*p;return 1;}
int main(void){unsigned n=7;Holder h={&n};ReadContext c={0};return !(read_holder(&c,&h)&&c.seen==7);}
