#ifndef READER_H
#define READER_H
#include <stdint.h>
typedef struct { const uint8_t *bytes; uint32_t length; uint32_t at; } Reader;
typedef struct Hidden Hidden;
static inline void fence(uint32_t value) { __asm__ volatile ("" : : "r"(value) : "memory"); }
const uint8_t *reader_peek(const Reader *r);
const uint32_t *reader_position(const Reader *r);
void reader_step(Reader *r);
void reader_reset(Reader *r);
#ifdef READER_EXTRA
typedef struct { const Reader *of; } Extra;
uint32_t reader_left(const Reader *r);
#endif
#endif
