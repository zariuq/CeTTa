#include "fields.h"
int sample(Left *left, Right *right, struct Outer *outer) {
  Left local = {.item=FIELD(left)};
  struct Cells array = {.cells[1].item=left->item};
  struct Bits bits = {.flags=3};
  return *local.item + (int)*right->item + *outer->promoted + bits.flags +
      *array.cells[1].item + __builtin_offsetof(struct Outer,promoted) +
      __builtin_offsetof(struct Cells,cells[1].item);
}
int nested(void) {
  struct Left { long item; }; struct Left local={.item=7};return (int)local.item;
}
