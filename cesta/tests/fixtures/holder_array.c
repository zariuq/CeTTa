#include "read.h"
#include "read_visit.h"
_Bool observe(ReadContext*c,const void*p){const unsigned*v=p;c->seen=v[0];return 1;}
int main(void){ReadArray n={7,11};Holder h={&n};ReadContext c={0};return !(read_holder(&c,&h)&&c.seen==7);}
