#ifndef CETTA_PRODUCER_SCHEDULE_H
#define CETTA_PRODUCER_SCHEDULE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Fixed-order producer passes. A reader already visited in the current pass
 * waits for the next pass; duplicate wakes coalesce. One pending reader uses
 * an inline rank. Wider frontiers use two hierarchical bitmaps, retaining
 * their allocated workspace until free. The caller owns this state.
 *
 * Wake may fail while promoting to a bitmap. Previously pending work remains
 * intact, but the caller must then use its ordinary execution route. */
typedef struct {
    union {
        uint64_t single[2];
        struct { size_t rank; bool phase; } one;
    } storage;
    uint64_t *words;
    size_t size, length, cursor;
    uint32_t offsets[6];
    unsigned char levels;
    bool phase;
    bool indexed;
    double *alarms;
} CettaProducerSchedule;

bool cetta_producer_schedule_init(CettaProducerSchedule *schedule, size_t size);
void cetta_producer_schedule_free(CettaProducerSchedule *schedule);
/* Admit more ranks without advancing a pass or changing any deadline.
 * Reserve all workspace for wakes and alarms. On refusal the previous
 * schedule is still usable. Cancel a rank before giving it a new owner. */
bool cetta_producer_schedule_reserve(CettaProducerSchedule *, size_t size);
void cetta_producer_schedule_cancel(CettaProducerSchedule *, size_t rank);
bool cetta_producer_schedule_wake(CettaProducerSchedule *schedule, size_t rank);
bool cetta_producer_schedule_next(CettaProducerSchedule *schedule,
    size_t *rank, bool *next_pass);
/* Timed notifications are optional. An alarm records the earliest positive
 * absolute tick for a rank until due() delivers it. A zero deadline means
 * no alarms. Process the entire due batch before selecting a reader.
 * Refusal leaves undelivered alarms available for another attempt. */
bool cetta_producer_schedule_alarm(CettaProducerSchedule *schedule,
    size_t rank, double at);
/* Advance an existing alarm to NOW. A notification of a reader
 * already awake requires no capacity and cannot create a later wake. */
void cetta_producer_schedule_notify(CettaProducerSchedule *schedule,
    size_t rank, double now);
double cetta_producer_schedule_deadline(const CettaProducerSchedule *schedule);
bool cetta_producer_schedule_due(CettaProducerSchedule *schedule, double now);
/* Owned bitmap payload; the enclosing owner accounts for the state header. */
size_t cetta_producer_schedule_bytes(const CettaProducerSchedule *schedule);

#endif
