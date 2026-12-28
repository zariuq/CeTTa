#include "producer_schedule.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t allocation, fail_at, allocated_bytes;
void *__real_calloc(size_t count, size_t width);
void *__wrap_calloc(size_t count, size_t width) {
    allocation++;
    if (allocation == fail_at)
        return NULL;
    void *memory = __real_calloc(count, width);
    if (memory)
        allocated_bytes += count * width;
    return memory;
}

enum { LIMIT = 262145 };
typedef struct {
    bool current[LIMIT], later[LIMIT];
    size_t cursor, size;
} Reference;

/* Independent fixed-order pass interpretation. It uses two arrays and a
 * linear search, with no bitmap, phase parity or summary metadata. */
static void wake(Reference *reference, size_t rank) {
    if (rank < reference->cursor)
        reference->later[rank] = true;
    else
        reference->current[rank] = true;
}

static bool next(Reference *reference, size_t *rank, bool *advanced) {
    *advanced = false;
    for (;;) {
        for (size_t i = reference->cursor; i < reference->size; i++) {
            if (!reference->current[i])
                continue;
            reference->current[i] = false;
            reference->cursor = i + 1u;
            *rank = i;
            return true;
        }
        bool later = false;
        for (size_t i = 0u; i < reference->size; i++)
            later |= reference->later[i];
        if (!later)
            return false;
        memcpy(reference->current, reference->later, sizeof(reference->current));
        memset(reference->later, 0, sizeof(reference->later));
        reference->cursor = 0u;
        *advanced = true;
    }
}

static bool compare_next(CettaProducerSchedule *schedule, Reference *reference) {
    size_t actual = SIZE_MAX, expected = SIZE_MAX;
    bool actual_pass = false, expected_pass = false;
    bool found = next(reference, &expected, &expected_pass);
    assert(cetta_producer_schedule_next(schedule, &actual, &actual_pass) == found);
    if (found) {
        assert(actual == expected && actual_pass == expected_pass);
        assert(schedule->cursor == reference->cursor);
    }
    assert(schedule->length <= schedule->size);
    return found;
}

static void compare_representation(const CettaProducerSchedule *schedule,
                                   const Reference *reference) {
    size_t count = 0u;
    for (size_t rank = 0u; rank < reference->size; rank++) {
        assert(!(reference->current[rank] && reference->later[rank]));
        count += reference->current[rank] + reference->later[rank];
    }
    assert(count == schedule->length);
    if (!schedule->indexed) {
        assert(count <= 1u);
        if (count) {
            size_t rank = schedule->storage.one.rank;
            assert(rank < reference->size);
            assert(schedule->storage.one.phase == schedule->phase ?
                reference->current[rank] : reference->later[rank]);
        }
        return;
    }
    /* The checker's words live in static storage: the byte account counts
     * calloc, and a compiler may turn a malloc and memset into calloc. */
    static uint64_t expected[2u * (LIMIT / 63u + 8u)];
    size_t words = (size_t)schedule->offsets[schedule->levels - 1u] + 1u;
    assert(2u * words <= sizeof(expected) / sizeof(*expected));
    memset(expected, 0, words * 2u * sizeof(*expected));
    for (size_t rank = 0u; rank < reference->size; rank++) {
        if (!reference->current[rank] && !reference->later[rank])
            continue;
        bool phase = reference->current[rank] ? schedule->phase : !schedule->phase;
        size_t span = 1u;
        for (size_t level = 0u; level < schedule->levels; level++) {
            size_t node = rank / (64u * span);
            size_t bit = rank / span % 64u;
            expected[2u * ((size_t)schedule->offsets[level] + node) + phase] |=
                UINT64_C(1) << bit;
            span *= 64u;
        }
    }
    const uint64_t *actual = schedule->levels == 1u ? schedule->storage.single : schedule->words;
    for (size_t index = 0u; index < 2u * words; index++)
        assert(actual[index] == expected[index]);
}

static void run(size_t size) {
    CettaProducerSchedule schedule;
    Reference reference = {.size = size};
    size_t payload_before = allocated_bytes;
    assert(cetta_producer_schedule_init(&schedule, size));
    assert(!cetta_producer_schedule_wake(&schedule, size));
    assert(!cetta_producer_schedule_next(&schedule, NULL, NULL));

    uint32_t random = 731u;
    for (size_t event = 0u; event < 20000u; event++) {
        if (event < 16u || event % 257u == 0u)
            compare_representation(&schedule, &reference);
        random = random * UINT32_C(1664525) + UINT32_C(1013904223);
        if (size && (event % 7u < 4u)) {
            size_t rank = (random >> 8u) % size;
            assert(cetta_producer_schedule_wake(&schedule, rank));
            wake(&reference, rank);
            assert(cetta_producer_schedule_wake(&schedule, rank));
            wake(&reference, rank);
        } else {
            compare_next(&schedule, &reference);
        }
    }
    while (compare_next(&schedule, &reference)) { }

    assert(cetta_producer_schedule_bytes(&schedule) == allocated_bytes - payload_before);
    cetta_producer_schedule_free(&schedule);
    assert(!schedule.length && !schedule.size && !schedule.cursor &&
        cetta_producer_schedule_bytes(&schedule) == 0u);
}

/* Compare every delivered rank and the next idle deadline with a
 * straight scan. Equal deadlines must be delivered in the ordinary
 * producer order, even after the cursor has crossed a rank. */
static void timed_wakes(size_t size) {
    CettaProducerSchedule schedule;
    Reference ref = {.size = size};
    double times[257] = {0};
    assert(size <= sizeof(times) / sizeof(*times));
    assert(cetta_producer_schedule_init(&schedule, size));
    assert(!cetta_producer_schedule_alarm(&schedule, size, 1));
    assert(!cetta_producer_schedule_alarm(&schedule, 0, 0));
    assert(!cetta_producer_schedule_alarm(&schedule, 0, -1));
    uint32_t seed = 76231;
    for (unsigned tick = 1; tick <= 500; ++tick) {
        for (size_t j = 0; j < 3; ++j) {
            seed = 1664525u * seed + 1013904223u;
            size_t i = seed % size;
            double at = tick + ((seed >> 8u) % 7u);
            if (!times[i] || times[i] > at)
                times[i] = at;
            assert(cetta_producer_schedule_alarm(&schedule, i, at));
        }
        size_t notice = (seed / 11) % size;
        cetta_producer_schedule_notify(&schedule, notice, tick);
        if (times[notice] > tick)
            times[notice] = tick;
        assert(cetta_producer_schedule_due(&schedule, tick));
        double earliest = 0;
        for (size_t i = 0; i < size; ++i) {
            if (times[i] && times[i] <= tick) {
                wake(&ref, i);
                times[i] = 0;
            }
            if (times[i] && (!earliest || times[i] < earliest))
                earliest = times[i];
        }
        assert(cetta_producer_schedule_deadline(&schedule) == earliest);
        while (compare_next(&schedule, &ref))
            ;
    }
    cetta_producer_schedule_free(&schedule);
}

/* Publication of a due batch may run out of memory. Retrying it can
 * neither forget the losing rank nor publish the winner twice. */
static void timed_retry(void) {
    CettaProducerSchedule schedule;
    assert(cetta_producer_schedule_init(&schedule, 1024));
    fail_at = allocation + 1;
    assert(!cetta_producer_schedule_alarm(&schedule, 700, 2));
    assert(cetta_producer_schedule_deadline(&schedule) == 0);
    fail_at = 0;
    assert(cetta_producer_schedule_alarm(&schedule, 700, 2));
    assert(cetta_producer_schedule_alarm(&schedule, 9, 3));
    fail_at = allocation + 1;
    assert(!cetta_producer_schedule_due(&schedule, 4));
    fail_at = 0;
    assert(cetta_producer_schedule_due(&schedule, 4));
    size_t i;
    assert(cetta_producer_schedule_next(&schedule, &i, NULL) && i == 9);
    assert(cetta_producer_schedule_next(&schedule, &i, NULL) && i == 700);
    assert(!cetta_producer_schedule_next(&schedule, &i, NULL));
    assert(cetta_producer_schedule_deadline(&schedule) == 0);
    cetta_producer_schedule_free(&schedule);
}

/* Growing a live directory cannot reset its cursor, transfer a timer
 * to a new owner or cause an already selected producer to run twice. */
static void growing(void) {
    CettaProducerSchedule s;
    static Reference r;
    assert(cetta_producer_schedule_init(&s, 1));
    r.size = 1;
    uint32_t seed = 814301;
    const size_t widths[] = {2, 5, 64, 65, 103, 256, 4096, 4097, 8237};
    double times[8237] = {0};
    unsigned tick = 0;
    for (size_t j = 0; j < sizeof(widths) / sizeof(*widths); ++j) {
        size_t n = widths[j];
        size_t failures = n > 64 ? 2 : 1;
        for (size_t i = 1; i <= failures; ++i) {
            fail_at = allocation + i;
            assert(!cetta_producer_schedule_reserve(&s, n));
            fail_at = 0;
        }
        assert(cetta_producer_schedule_reserve(&s, n));
        r.size = n;
        for (unsigned k = 0; k < 500; ++k) {
            seed = 1664525u * seed + 1013904223u;
            size_t rank = seed % n;
            switch ((seed >> 12) % 6) {
            case 0:
                cetta_producer_schedule_cancel(&s, rank);
                times[rank] = 0;
                r.current[rank] = r.later[rank] = false;
                break;
            case 1: {
                double at = tick + 1 + seed % 19;
                assert(cetta_producer_schedule_alarm(&s, rank, at));
                if (!times[rank] || at < times[rank])
                    times[rank] = at;
                break;
            }
            case 2:
                compare_next(&s, &r);
                break;
            case 3: {
                ++tick;
                double deadline = 0;
                for (size_t i = 0; i < n; ++i) {
                    if (times[i] && times[i] <= tick) {
                        wake(&r, i);
                        times[i] = 0;
                    }
                    if (times[i] && (!deadline || deadline > times[i]))
                        deadline = times[i];
                }
                assert(cetta_producer_schedule_due(&s, tick));
                assert(cetta_producer_schedule_deadline(&s) == deadline);
                break;
            }
            default:
                wake(&r, rank);
                assert(cetta_producer_schedule_wake(&s, rank));
            }
        }
    }
    assert(cetta_producer_schedule_due(&s, tick + 20));
    for (size_t i = 0; i < r.size; ++i)
        if (times[i]) wake(&r, i);
    while (compare_next(&s, &r)) {}
    assert(!cetta_producer_schedule_deadline(&s));
    cetta_producer_schedule_free(&s);
}

int main(void) {
    CettaProducerSchedule schedule;
    allocation = 0u;
    fail_at = 1u;
    assert(cetta_producer_schedule_init(&schedule, 4096u));
    assert(cetta_producer_schedule_wake(&schedule, 3u));
    assert(!cetta_producer_schedule_wake(&schedule, 4095u));
    assert(schedule.length == 1u && cetta_producer_schedule_bytes(&schedule) == 0u);
    fail_at = 0u;
    assert(cetta_producer_schedule_wake(&schedule, 4095u));
    Reference promoted = {.size = 4096u};
    wake(&promoted, 3u);
    wake(&promoted, 4095u);
    compare_representation(&schedule, &promoted);
    size_t kept = SIZE_MAX;
    assert(cetta_producer_schedule_next(&schedule, &kept, NULL) && kept == 3u);
    assert(cetta_producer_schedule_next(&schedule, &kept, NULL) && kept == 4095u);
    assert(schedule.cursor == 4096u);
    size_t allocations = allocation;
    assert(cetta_producer_schedule_wake(&schedule, 3u));
    assert(cetta_producer_schedule_wake(&schedule, 4095u));
    assert(allocation == allocations);
    assert(cetta_producer_schedule_next(&schedule, &kept, NULL) && kept == 3u);
    assert(cetta_producer_schedule_next(&schedule, &kept, NULL) && kept == 4095u);
    cetta_producer_schedule_free(&schedule);
    fail_at = 0u;
    CettaProducerSchedule duplicate;
    assert(cetta_producer_schedule_init(&duplicate, 17u));
    assert(cetta_producer_schedule_wake(&duplicate, 0u));
    assert(cetta_producer_schedule_wake(&duplicate, 0u));
    assert(duplicate.length == 1u);
    cetta_producer_schedule_free(&duplicate);
    CettaProducerSchedule refused;
    assert(!cetta_producer_schedule_init(&refused, UINT32_MAX));
    cetta_producer_schedule_free(&refused);
    const size_t sizes[] = {0u, 1u, 2u, 17u, 63u, 64u, 65u, 256u, 4095u, 4096u, 4097u, 262144u, LIMIT};
    for (size_t i = 0u; i < sizeof(sizes) / sizeof(*sizes); i++)
        run(sizes[i]);
    timed_wakes(1);
    timed_wakes(63);
    timed_wakes(64);
    timed_wakes(65);
    timed_wakes(257);
    timed_retry();
    growing();
    puts("PASS: live producers keep their turns and deadlines across growth, refusal and cancellation");
    puts("PASS: delayed notices match a direct scan across ties, wraparound and retries");
    puts("PASS: ordered producer queue matches independent current/next passes across 260000 mixed events");
    puts("PASS: duplicate wakes coalesce; visited readers wait; passes advance without allocation");
    puts("PASS: promotion failures, representation refusal and complete release preserve ownership");
    return 0;
}
