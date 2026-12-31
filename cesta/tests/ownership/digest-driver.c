#include "digest.h"
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char **argv){
  size_t chunk=argc==2?(size_t)strtoul(argv[1],0,10):1;
  if(!chunk||chunk>4096)return 1;
  CeDigest d;ce_digest_init(&d);unsigned char b[4096];size_t n;
  while((n=fread(b,1,chunk,stdin))!=0)if(!ce_digest_update(&d,b,n))return 2;
  if(ferror(stdin))return 3;
  char hex[65];ce_digest_finish(&d,hex);puts(hex);
  ce_digest_init(&d);d.bytes=UINT64_MAX/8;
  if(ce_digest_update(&d,b,1))return 4;
  return 0;
}
