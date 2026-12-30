#ifndef TEST_INTERFACE_H
#define TEST_INTERFACE_H
#include <stddef.h>
#include <stdint.h>
typedef struct {const uint32_t *data;size_t len;} Words;
typedef struct {uint8_t tag;uint32_t value;} Item;
uint32_t fetch(const Item *item);
#endif
