#ifndef CETTA_TCALC_MEMORY_H
#define CETTA_TCALC_MEMORY_H

#include <stdbool.h>
#include <stddef.h>

/* Memory for the proof search.
 *
 * A search sets a reserve aside before its first step. The first request that
 * the machine refuses is met from it, and from then on memory is short: every
 * search ends at its next step, without a verdict, and gives back what it
 * holds. So no step stops in the middle, and what one search leaves for the
 * next is whole. The functions that return a pointer return NULL where the
 * reserve does not suffice, either. */

/* Sets the reserve aside, if there is none. False if the machine has no memory for one: memory is short then. */
bool tc_memory_reserve(void);
bool tc_memory_short(void);

/* The machine has refused a request: gives the reserve back to it. False if there was none. */
bool tc_memory_refused(void);

/* As realloc, for so many bytes or for `count` elements of a size, and as calloc. */
void *tc_memory_bytes(void *old, size_t bytes);
void *tc_memory(void *old, size_t count, size_t size);
void *tc_memory_zero(size_t count, size_t size);

/* An array with room for more elements than its capacity: for twice as many, or for fewer where the machine has no
 * room for these. The old array stays as it is if the result is NULL. */
void *tc_memory_more(void *array, size_t *capacity, size_t size);

/* Whether an open table that is half full has to grow now. Where it could not, it is filled further, and asks again
 * at each sixteenth of its size. `room` tells what to do without a larger table: go on, or give up. */
static inline bool tc_table_grows(size_t used, size_t capacity) {
    return used >= capacity / 2 && !(capacity && used < capacity - capacity / 8 && (used & (capacity / 16 - 1)));
}
static inline bool tc_table_room(size_t used, size_t capacity) {
    return capacity && (used < capacity - capacity / 8 || (tc_memory_refused() && used + 1 < capacity));
}

/* The end of the process, where a step needs more than the reserve: the message, and the exit status that the program
 * has set for this case. Without one it is abort(), so that nobody takes the end for an answer. */
_Noreturn void tc_out_of_memory(void);
void tc_out_of_memory_status(int status);

#endif
