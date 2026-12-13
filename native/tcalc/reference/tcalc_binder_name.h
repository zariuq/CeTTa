/* The binder head is a symbol ending in one ASCII dot. Its label has
 * exactly the spelling used at its occurrences (TCalcSpec.Notation).
 * Read Unicode scalars without depending on the process locale. */
#ifndef TCALC_BINDER_NAME_H
#define TCALC_BINDER_NAME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static inline bool tr_label_initial(uint32_t c) {
  if (c < 0x80) return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
  /* Lean.isIdFirst in Init.Meta.Defs. The Greek operators λ, Π and Σ
   * remain available to the notation grammar. */
  return (0xc0 <= c && c <= 0x17f && c != 0xd7 && c != 0xf7) ||
         (0x391 <= c && c <= 0x3a9 && c != 0x3a0 && c != 0x3a3) ||
         (0x3b1 <= c && c <= 0x3fb && c != 0x3bb) ||
         (0x1f00 <= c && c <= 0x1ffe) || (0x2100 <= c && c <= 0x214f) ||
         (0x1d49c <= c && c <= 0x1d59f);
}

static inline bool tr_label_suffix(uint32_t c) {
  return tr_label_initial(c) || (c >= '0' && c <= '9') || c == '\'' || c == '!' || c == '?' ||
         c == 0x2032 || (0x2080 <= c && c <= 0x2089) || (0x2090 <= c && c <= 0x209c) ||
         (0x1d62 <= c && c <= 0x1d6a) || c == 0x2c7c;
}

static inline bool tr_binder_head(const char *text, size_t length) {
  if (length < 2 || text[length - 1] != '.') return false;
  size_t end = length - 1;
  for (size_t i = 0; i < end;) {
    bool first = i == 0;
    uint32_t c = (unsigned char)text[i++];
    if (c >= 0x80) {
      if (c < 0xc2 || c > 0xf4) return false;
      unsigned more = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
      if (more > end - i) return false;
      c &= (1u << (6 - more)) - 1;
      for (unsigned j = 0; j < more; ++j) {
        uint32_t next = (unsigned char)text[i++];
        if ((next & 0xc0) != 0x80) return false;
        c = (c << 6) | (next & 0x3f);
      }
      if ((more == 2 && c < 0x800) || (more == 3 && c < 0x10000) ||
          (c >= 0xd800 && c <= 0xdfff) || c > 0x10ffff) return false;
    }
    if (!(first ? tr_label_initial(c) : tr_label_suffix(c))) return false;
  }
  return true;
}

#endif
