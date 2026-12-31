#include <stdint.h>
#include <stddef.h>
extern void *span_reserve(size_t);
extern void span_dispose(void *);
typedef struct { uint32_t *data; size_t len; } WordBuffer;
int main(void) {
  uint32_t *data = (uint32_t *)span_reserve(3 * sizeof(uint32_t));
  if (!data) { span_dispose(data); return 0; }
  WordBuffer buffer = {data, 3};
  WordBuffer moved = buffer;
  span_dispose(moved.data);
  return 0;
}
