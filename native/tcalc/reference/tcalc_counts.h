/* tcalc_counts.h - counts and integers read from text: the value written, or refused, never
 * saturated, wrapped or cut short. Every reader of a count in tcalc/reference reads it through these.
 * The header has no other dependency, so that a tool that does not link the engine reads its numbers
 * the same way; tcalc_solver.h includes it.
 * - tr_parse_count: decimal digits and nothing else, of value at most max.
 * - tr_parse_count_prefix: the decimal digits at the start of s (at least one), of value at most max;
 *   *end (if end is not NULL) is the first character after them.
 * - tr_parse_int, tr_parse_int_prefix: the same with an optional '-' before the digits, of value in
 *   [min, max]. */
#ifndef TCALC_COUNTS_H
#define TCALC_COUNTS_H

#include <stdbool.h>
#include <stdint.h>

static inline bool tr_parse_count_prefix(const char *s, uint64_t max, uint64_t *out, const char **end) {
  const char *p = s;
  uint64_t v = 0;
  if (*p < '0' || *p > '9') return false;
  for (; *p >= '0' && *p <= '9'; p++) {
    uint64_t d = (uint64_t)(*p - '0');
    if (d > max || v > (max - d) / 10) return false; /* v * 10 + d would pass max */
    v = v * 10 + d;
  }
  *out = v;
  if (end) *end = p;
  return true;
}

static inline bool tr_parse_count(const char *s, uint64_t max, uint64_t *out) {
  const char *end;
  uint64_t v;
  if (!tr_parse_count_prefix(s, max, &v, &end) || *end != '\0') return false;
  *out = v;
  return true;
}

static inline bool tr_parse_int_prefix(const char *s, int64_t min, int64_t max, int64_t *out, const char **end) {
  uint64_t mag;
  if (min > max) return false;
  if (*s == '-') {
    if (min > 0) return false; /* every value written with '-' is at most 0 */
    if (!tr_parse_count_prefix(s + 1, (uint64_t)0 - (uint64_t)min, &mag, end)) return false;
    int64_t v = mag == 0 ? 0 : -(int64_t)(mag - 1) - 1; /* mag is at most |min|, so at most 2^63 */
    if (v > max) return false;
    *out = v;
    return true;
  }
  if (max < 0) return false;
  if (!tr_parse_count_prefix(s, (uint64_t)max, &mag, end) || (int64_t)mag < min) return false;
  *out = (int64_t)mag;
  return true;
}

static inline bool tr_parse_int(const char *s, int64_t min, int64_t max, int64_t *out) {
  const char *end;
  int64_t v;
  if (!tr_parse_int_prefix(s, min, max, &v, &end) || *end != '\0') return false;
  *out = v;
  return true;
}

#endif /* TCALC_COUNTS_H */
