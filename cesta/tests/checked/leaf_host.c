#include "leaf_call.h"
#include <assert.h>
#include <stdlib.h>
void spans_failure(void){abort();}
int main(void){
  uint32_t fields[4]={3,7,11,7},rows[2]={0,2},guards[1]={0x01010100},makes[2]={1,256};
  uint32_t dest[3]={91,92,93},scratch[3]={81,82,83};
  cesta_read_u32_span f={fields,4},r={rows,2},g={guards,1},m={makes,2};
  cesta_write_u32_span d={dest,3},s={scratch,3};
  assert(leaf_call_run(f,r,g,m,d,s)==1);
  assert(dest[0]==11 && dest[1]==7 && dest[2]==93 && scratch[2]==83);
  fields[3]=9;
  assert(leaf_call_run(f,r,g,m,d,s)==0);
  assert(dest[0]==11 && dest[1]==7 && dest[2]==93 && scratch[0]==11 && scratch[1]==7 && scratch[2]==83);
  assert(leaf_call_run((cesta_read_u32_span){0,0},(cesta_read_u32_span){0,0},
    (cesta_read_u32_span){0,0},(cesta_read_u32_span){0,0},
    (cesta_write_u32_span){0,0},(cesta_write_u32_span){0,0})==1);
  return 0;
}
