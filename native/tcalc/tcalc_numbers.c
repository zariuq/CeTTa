#include "tcalc_numbers.h"
#include "tcalc_memory.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* A leaf has the numbers 64 * prefix + i for the bits i of `bits`. A branch has
 * two sides that are not empty: their leaves have the leading bits `prefix` in
 * common, and `bit`, the first one in which they differ, says on which side a
 * leaf is. The prefix of a branch has zeros from `bit` on. So a set has one
 * form, and the table keeps each node once. */
typedef struct {
  uint32_t prefix;
  uint32_t bit; /* zero in a leaf */
  union {
    uint64_t bits;
    TcNumberSet side[2];
  } as;
  uint32_t count;
} numbers_node;

struct TcNumbers {
  numbers_node *node; /* by value, the empty set first */
  size_t count, capacity;
  TcNumberSet *index;
  size_t slots;
  bool notes, failed;
};

/* NULL and a failed table only for notes. The old array is then as it was. */
static void *resize(TcNumbers *t, void *p, size_t count, size_t size) {
  void *q = tc_memory(p, count, size);
  if (q) return q;
  if (!t->notes) tc_out_of_memory();
  t->failed = true;
  return NULL;
}

static unsigned bit_count(uint64_t bits) {
#if defined(__GNUC__)
  return (unsigned)__builtin_popcountll(bits);
#else
  unsigned n = 0;
  for (; bits; bits &= bits - 1) ++n;
  return n;
#endif
}

/* The highest bit alone. */
static uint32_t high_bit(uint32_t bits) {
  for (unsigned i = 1; i < 32; i *= 2) bits |= bits >> i;
  return bits ^ (bits >> 1);
}

static size_t node_hash(const numbers_node *n) {
  uint64_t h = n->as.bits ^ ((uint64_t)n->prefix << 32 | n->bit) * UINT64_C(0x9e3779b97f4a7c15);
  h = (h ^ (h >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  h = (h ^ (h >> 27)) * UINT64_C(0x94d049bb133111eb);
  return (size_t)(h ^ (h >> 31));
}

static TcNumberSet *node_slot(const TcNumbers *t, const numbers_node *n) {
  size_t i = node_hash(n) & (t->slots - 1);
  for (; t->index[i]; i = (i + 1) & (t->slots - 1)) {
    const numbers_node *m = &t->node[t->index[i]];
    if (m->prefix == n->prefix && m->bit == n->bit && m->as.bits == n->as.bits) break;
  }
  return &t->index[i];
}

static TcNumberSet node_of(TcNumbers *t, numbers_node n) {
  if (t->failed) return 0;
  TcNumberSet *slot = node_slot(t, &n);
  if (*slot) return *slot;
  if (t->count == t->capacity) {
    size_t capacity = t->capacity > UINT32_MAX / 2 ? SIZE_MAX : 2 * t->capacity;
    numbers_node *node = resize(t, t->node, capacity, sizeof *node);
    if (!node) return 0;
    t->node = node;
    t->capacity = capacity;
  }
  TcNumberSet set = (TcNumberSet)t->count++;
  t->node[set] = n;
  *slot = set;
  if (t->count > t->slots / 2) {
    TcNumberSet *index = resize(t, t->index, 2 * t->slots, sizeof *index);
    if (!index) return 0;
    t->index = index;
    t->slots *= 2;
    memset(t->index, 0, t->slots * sizeof *t->index);
    for (TcNumberSet i = 1; i < t->count; ++i) *node_slot(t, &t->node[i]) = i;
  }
  return set;
}

static TcNumbers *new_table(bool notes) {
  TcNumbers start = {.count = 1, .capacity = 32, .slots = 64, .notes = notes};
  start.node = resize(&start, NULL, start.capacity, sizeof *start.node);
  start.index = resize(&start, NULL, start.slots, sizeof *start.index);
  TcNumbers *t = resize(&start, NULL, 1, sizeof *t);
  if (start.failed) {
    free(start.node);
    free(start.index);
    free(t);
    return NULL;
  }
  start.node[0] = (numbers_node){0};
  memset(start.index, 0, start.slots * sizeof *start.index);
  *t = start;
  return t;
}

TcNumbers *tc_numbers_new(void) { return new_table(false); }

TcNumbers *tc_numbers_for_notes(void) { return new_table(true); }

bool tc_numbers_failed(const TcNumbers *t) { return t->failed; }

void tc_numbers_free(TcNumbers *t) {
  if (!t) return;
  free(t->node);
  free(t->index);
  free(t);
}

static TcNumberSet leaf(TcNumbers *t, uint32_t prefix, uint64_t bits) {
  return bits ? node_of(t, (numbers_node){.prefix = prefix, .as.bits = bits, .count = bit_count(bits)}) : 0;
}

static TcNumberSet branch(TcNumbers *t, uint32_t prefix, uint32_t bit, TcNumberSet low, TcNumberSet high) {
  if (!low || !high) return low ? low : high;
  return node_of(t, (numbers_node){.prefix = prefix, .bit = bit, .as.side = {low, high},
                                   .count = t->node[low].count + t->node[high].count});
}

/* The leading bits of a leaf before this one. */
static uint32_t before_bit(uint32_t prefix, uint32_t bit) { return prefix & ~(bit | (bit - 1)); }

/* Whether the leaf, or the branch below it, belongs to this branch. */
static bool covers(const numbers_node *n, uint32_t prefix) { return before_bit(prefix, n->bit) == n->prefix; }

/* Two sets of which none has a leaf that belongs to the other. */
static TcNumberSet join(TcNumbers *t, TcNumberSet a, TcNumberSet b) {
  uint32_t p = t->node[a].prefix, q = t->node[b].prefix, bit = high_bit(p ^ q);
  return branch(t, before_bit(p, bit), bit, p & bit ? b : a, p & bit ? a : b);
}

/* An operation on two sets that goes part by part. It says what it is for a set
 * with an empty one on either side, and for the bits of two leaves. */
typedef enum { UNION, COMMON, WITHOUT } set_operation;

static TcNumberSet combined(TcNumbers *t, set_operation op, TcNumberSet a, TcNumberSet b) {
  TcNumberSet only_a = op == COMMON ? 0 : a, only_b = op == UNION ? b : 0;
  if (a == b) return op == WITHOUT ? 0 : a;
  if (!a) return only_b;
  if (!b) return only_a;
  /* copies: a new node can move the others */
  numbers_node x = t->node[a], y = t->node[b];
  if (x.bit == y.bit && x.prefix == y.prefix) {
    if (!x.bit)
      return leaf(t, x.prefix, op == UNION ? x.as.bits | y.as.bits : op == COMMON ? x.as.bits & y.as.bits : x.as.bits & ~y.as.bits);
    TcNumberSet low = combined(t, op, x.as.side[0], y.as.side[0]);
    return branch(t, x.prefix, x.bit, low, combined(t, op, x.as.side[1], y.as.side[1]));
  }
  if (x.bit > y.bit && covers(&x, y.prefix)) {
    bool high = y.prefix & x.bit;
    TcNumberSet part = combined(t, op, x.as.side[high], b), other = op == COMMON ? 0 : x.as.side[!high];
    return branch(t, x.prefix, x.bit, high ? other : part, high ? part : other);
  }
  if (y.bit > x.bit && covers(&y, x.prefix)) {
    bool high = x.prefix & y.bit;
    TcNumberSet part = combined(t, op, a, y.as.side[high]), other = op == UNION ? y.as.side[!high] : 0;
    return branch(t, y.prefix, y.bit, high ? other : part, high ? part : other);
  }
  return op == UNION ? join(t, a, b) : only_a;
}

TcNumberSet tc_numbers_union(TcNumbers *t, TcNumberSet a, TcNumberSet b) { return combined(t, UNION, a, b); }

TcNumberSet tc_numbers_common(TcNumbers *t, TcNumberSet a, TcNumberSet b) { return combined(t, COMMON, a, b); }

TcNumberSet tc_numbers_without(TcNumbers *t, TcNumberSet a, TcNumberSet b) { return combined(t, WITHOUT, a, b); }

/* The bits of the leaf with this prefix. */
static uint64_t leaf_bits(const TcNumbers *t, TcNumberSet set, uint32_t prefix) {
  const numbers_node *n = &t->node[set];
  while (n->bit && covers(n, prefix)) n = &t->node[n->as.side[(prefix & n->bit) != 0]];
  return !n->bit && n->prefix == prefix ? n->as.bits : 0;
}

TcNumberSet tc_numbers_shared(TcNumbers *t, TcNumberSet a, const TcNumbers *other, TcNumberSet b) {
  TcNumberSet shared = 0;
  for (TcNumbersWalk w = tc_numbers_walk(a); tc_numbers_step(t, &w);)
    shared = combined(t, UNION, shared, leaf(t, w.word, w.bits & leaf_bits(other, b, w.word)));
  return shared;
}

TcNumberSet tc_numbers_add(TcNumbers *t, TcNumberSet set, uint32_t number) {
  return tc_numbers_has(t, set, number) ? set : combined(t, UNION, set, leaf(t, number / 64, UINT64_C(1) << number % 64));
}

TcNumberSet tc_numbers_of(TcNumbers *t, const uint32_t *numbers, size_t count) {
  if (!count) return 0;
  uint32_t first = numbers[0] / 64, last = numbers[count - 1] / 64;
  if (first == last) {
    uint64_t bits = 0;
    for (size_t i = 0; i < count; ++i) bits |= UINT64_C(1) << numbers[i] % 64;
    return leaf(t, first, bits);
  }
  /* those with the first bit in which they differ stand behind the others */
  uint32_t bit = high_bit(first ^ last);
  size_t low = 1, high = count - 1;
  while (low < high) {
    size_t i = low + (high - low) / 2;
    if (numbers[i] / 64 & bit) high = i;
    else low = i + 1;
  }
  TcNumberSet without = tc_numbers_of(t, numbers, low);
  return branch(t, before_bit(first, bit), bit, without, tc_numbers_of(t, numbers + low, count - low));
}

TcNumberSet tc_numbers_below(TcNumbers *t, TcNumberSet set, uint32_t number) {
  numbers_node n = t->node[set];
  uint32_t end = number / 64;
  if (!set) return 0;
  if (!n.bit) {
    if (n.prefix != end) return n.prefix < end ? set : 0;
    return leaf(t, n.prefix, n.as.bits & ((UINT64_C(1) << number % 64) - 1));
  }
  if (!covers(&n, end)) return n.prefix < end ? set : 0;
  if (!(end & n.bit)) return tc_numbers_below(t, n.as.side[0], number);
  return branch(t, n.prefix, n.bit, n.as.side[0], tc_numbers_below(t, n.as.side[1], number));
}

bool tc_numbers_has(const TcNumbers *t, TcNumberSet set, uint32_t number) {
  return leaf_bits(t, set, number / 64) >> number % 64 & 1;
}

bool tc_numbers_within(const TcNumbers *t, TcNumberSet a, TcNumberSet b) {
  for (;;) {
    if (!a || a == b) return true;
    const numbers_node *x = &t->node[a], *y = &t->node[b];
    if (!b || x->count > y->count) return false;
    if (x->bit == y->bit) {
      if (x->prefix != y->prefix) return false;
      if (!x->bit) return !(x->as.bits & ~y->as.bits);
      if (!tc_numbers_within(t, x->as.side[0], y->as.side[0])) return false;
      a = x->as.side[1];
      b = y->as.side[1];
    } else {
      if (x->bit > y->bit || !covers(y, x->prefix)) return false;
      b = y->as.side[(x->prefix & y->bit) != 0];
    }
  }
}

uint32_t tc_numbers_count(const TcNumbers *t, TcNumberSet set) { return t->node[set].count; }

uint32_t tc_numbers_rank(const TcNumbers *t, TcNumberSet set, uint32_t number) {
  uint32_t rank = 0, prefix = number / 64;
  for (const numbers_node *n = &t->node[set];;) {
    if (n->bit && covers(n, prefix)) {
      bool high = prefix & n->bit;
      if (high) rank += t->node[n->as.side[0]].count;
      n = &t->node[n->as.side[high]];
      continue;
    }
    if (n->bit || n->prefix != prefix) return n->prefix < prefix ? rank + n->count : rank;
    return rank + bit_count(n->as.bits & ((UINT64_C(1) << number % 64) - 1));
  }
}

uint32_t tc_numbers_at(const TcNumbers *t, TcNumberSet set, uint32_t rank) {
  const numbers_node *n = &t->node[set];
  while (n->bit) {
    const numbers_node *low = &t->node[n->as.side[0]];
    bool high = rank >= low->count;
    if (high) rank -= low->count;
    n = high ? &t->node[n->as.side[1]] : low;
  }
  uint64_t bits = n->as.bits;
  while (rank--) bits &= bits - 1;
  return n->prefix * 64 + tc_low_bit(bits);
}

uint64_t tc_numbers_end(const TcNumbers *t, TcNumberSet set) {
  const numbers_node *n = &t->node[set];
  while (n->bit) n = &t->node[n->as.side[1]];
  uint64_t bits = n->as.bits, end = (uint64_t)n->prefix * 64;
  for (unsigned step = 32; step; step /= 2)
    if (bits >> step) {
      bits >>= step;
      end += step;
    }
  return end + bits;
}

void tc_numbers_put(const TcNumbers *t, TcNumberSet set, uint64_t *words) {
  const numbers_node *n = &t->node[set];
  for (; n->bit; n = &t->node[n->as.side[1]]) tc_numbers_put(t, n->as.side[0], words);
  if (n->as.bits) words[n->prefix] |= n->as.bits;
}

bool tc_numbers_covered(const TcNumbers *t, TcNumberSet set, const uint64_t *words, uint32_t *missing) {
  const numbers_node *n = &t->node[set];
  for (; n->bit; n = &t->node[n->as.side[1]])
    if (!tc_numbers_covered(t, n->as.side[0], words, missing)) return false;
  uint64_t bits = n->as.bits ? n->as.bits & ~words[n->prefix] : 0;
  if (bits) *missing = n->prefix * 64 + tc_low_bit(bits);
  return !bits;
}

TcNumberSet tc_numbers_from(TcNumbers *t, const uint64_t *words, size_t count) {
  TcNumberSet set = 0;
  for (size_t i = 0; i < count; ++i) set = combined(t, UNION, set, leaf(t, (uint32_t)i, words[i]));
  return set;
}

TcNumbersWalk tc_numbers_walk(TcNumberSet set) {
  TcNumbersWalk walk;
  walk.left[0] = set;
  walk.count = set != 0;
  walk.word = 0;
  walk.bits = 0;
  return walk;
}

bool tc_numbers_step(const TcNumbers *t, TcNumbersWalk *walk) {
  if (!walk->count) return false;
  const numbers_node *n = &t->node[walk->left[--walk->count]];
  /* the bits of the branches on a path become smaller, so there are at most 26 */
  for (; n->bit; n = &t->node[n->as.side[0]]) walk->left[walk->count++] = n->as.side[1];
  walk->word = n->prefix;
  walk->bits = n->as.bits;
  return true;
}

uint32_t tc_numbers_gap(const TcNumbers *t, TcNumberSet set, uint32_t from) {
  /* each turn goes to the end of a largest part without a gap */
  for (;;) {
    uint32_t prefix = from / 64;
    const numbers_node *n = &t->node[set];
    while (n->bit && covers(n, prefix) && n->count < UINT64_C(128) * n->bit) n = &t->node[n->as.side[(prefix & n->bit) != 0]];
    uint64_t end;
    if (n->bit) {
      if (!covers(n, prefix)) return from;
      end = ((uint64_t)n->prefix + 2 * (uint64_t)n->bit) * 64;
    } else {
      if (n->prefix != prefix) return from;
      uint64_t missing = ~n->as.bits >> from % 64;
      if (missing) return from + tc_low_bit(missing);
      end = ((uint64_t)prefix + 1) * 64;
    }
    if (end > UINT32_MAX) return UINT32_MAX;
    from = (uint32_t)end;
  }
}
