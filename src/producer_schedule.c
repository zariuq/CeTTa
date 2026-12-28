#include "producer_schedule.h"
#include "fallible_alloc.h"

#include <stdlib.h>

void cetta_producer_schedule_free(CettaProducerSchedule *schedule) {
    free(schedule->words);
    free(schedule->alarms);
    *schedule = (CettaProducerSchedule){0};
}

bool cetta_producer_schedule_init(CettaProducerSchedule *schedule, size_t size) {
    *schedule = (CettaProducerSchedule){0};
    if (!size)
        return true;
    if (size >= UINT32_MAX)
        return false;
    schedule->size = size;
    return true;
}

static void mark(CettaProducerSchedule *schedule, size_t rank, bool phase);

/* Each summary bit names a nonempty child word. A 32-bit rank needs at most
 * six base-64 levels. Zero words left after draining can be reused directly. */
static bool prepare_words(CettaProducerSchedule *schedule) {
    if (!schedule->levels) {
        size_t words = schedule->size / 64u + (schedule->size % 64u != 0u);
        size_t total = 0u;
        do {
            schedule->offsets[schedule->levels++] = (uint32_t)total;
            total += words;
            if (words == 1u)
                break;
            words = words / 64u + (words % 64u != 0u);
        } while (true);
    }
    if (schedule->levels > 1u && !schedule->words) {
        size_t total = (size_t)schedule->offsets[schedule->levels - 1u] + 1u;
        if (total > SIZE_MAX / (2u * sizeof(uint64_t)))
            return false;
        uint64_t *allocated = cetta_fallible_calloc(total, 2u * sizeof(uint64_t));
        if (!allocated)
            return false;
        schedule->words = allocated;
    }
    return true;
}

static bool promote(CettaProducerSchedule *schedule) {
    if (!prepare_words(schedule))
        return false;
    size_t prior = schedule->storage.one.rank;
    bool phase = schedule->storage.one.phase;
    if (schedule->levels == 1u) {
        schedule->storage.single[0] = 0u;
        schedule->storage.single[1] = 0u;
    }
    schedule->indexed = true;
    mark(schedule, prior, phase);
    return true;
}

static uint64_t *word(CettaProducerSchedule *schedule, size_t level,
                      size_t node, bool phase) {
    if (schedule->levels == 1u)
        return schedule->storage.single + phase;
    return schedule->words + 2u * ((size_t)schedule->offsets[level] + node) + phase;
}

static void mark(CettaProducerSchedule *schedule, size_t rank, bool phase) {
    for (size_t level = 0u; level < schedule->levels; level++) {
        uint64_t *bits = word(schedule, level, rank / 64u, phase);
        uint64_t old = *bits;
        *bits |= UINT64_C(1) << (rank % 64u);
        if (old)
            return;
        rank /= 64u;
    }
}

static void unmark(CettaProducerSchedule *schedule, size_t rank, bool phase) {
    for (size_t level = 0u; level < schedule->levels; level++) {
        uint64_t *bits = word(schedule, level, rank / 64u, phase);
        *bits &= ~(UINT64_C(1) << (rank % 64u));
        if (*bits)
            return;
        rank /= 64u;
    }
}

bool cetta_producer_schedule_wake(CettaProducerSchedule *schedule, size_t rank) {
    if (rank >= schedule->size)
        return false;
    bool phase = rank < schedule->cursor ? !schedule->phase : schedule->phase;
    if (!schedule->indexed) {
        if (!schedule->length) {
            schedule->storage.one.rank = rank;
            schedule->storage.one.phase = phase;
            schedule->length = 1u;
            return true;
        }
        if (schedule->storage.one.rank == rank)
            return true;
        if (!promote(schedule))
            return false;
    }
    if (*word(schedule, 0u, rank / 64u, phase) & (UINT64_C(1) << (rank % 64u)))
        return true;
    mark(schedule, rank, phase);
    schedule->length++;
    return true;
}

bool cetta_producer_schedule_next(CettaProducerSchedule *schedule,
    size_t *rank, bool *next_pass) {
    if (!schedule->length || !rank)
        return false;
    size_t first;
    bool advance;
    if (!schedule->indexed) {
        first = schedule->storage.one.rank;
        advance = schedule->storage.one.phase != schedule->phase;
        schedule->phase = schedule->storage.one.phase;
        schedule->length = 0u;
    } else {
        advance = !*word(schedule, schedule->levels - 1u, 0u, schedule->phase);
        if (advance)
            schedule->phase = !schedule->phase;
        first = 0u;
        for (size_t level = schedule->levels; level-- > 0u;) {
            uint64_t bits = *word(schedule, level, first, schedule->phase);
            first = first * 64u + (unsigned)__builtin_ctzll(bits);
        }
        unmark(schedule, first, schedule->phase);
        schedule->length--;
        if (!schedule->length)
            schedule->indexed = false;
    }
    schedule->cursor = first + 1u;
    *rank = first;
    if (next_pass)
        *next_pass = advance;
    return true;
}

/* The leaves [size,2*size) hold one deadline per rank. Each internal
 * node stores the earliest nonzero deadline below it. A rank needs no
 * handle or inverse index, and tied leaves may be visited in any order
 * because a complete batch enters the ordinary producer schedule. */
static double earlier(double a, double b) {
    return !a || (b && b < a) ? b : a;
}

static void set_deadline(CettaProducerSchedule *s, size_t i, double value) {
    double *t = s->alarms;
    t[i] = value;
    while ((i /= 2) != 0) {
        double first = earlier(t[2 * i], t[2 * i + 1]);
        if (t[i] == first)
            break;
        t[i] = first;
    }
}

static bool prepare_alarms(CettaProducerSchedule *s) {
    if (!s->alarms) {
        if (s->size > SIZE_MAX / (2 * sizeof(*s->alarms)))
            return false;
        s->alarms = cetta_fallible_calloc(s->size, 2 * sizeof(*s->alarms));
        if (!s->alarms)
            return false;
    }
    return true;
}

bool cetta_producer_schedule_alarm(CettaProducerSchedule *s, size_t rank, double at) {
    if (rank >= s->size || !(at > 0) || !prepare_alarms(s))
        return false;
    size_t i = s->size + rank;
    if (!s->alarms[i] || at < s->alarms[i])
        set_deadline(s, i, at);
    return true;
}

double cetta_producer_schedule_deadline(const CettaProducerSchedule *s) {
    return s->alarms ? s->alarms[1] : 0;
}

void cetta_producer_schedule_notify(CettaProducerSchedule *s, size_t rank, double now) {
    if (s->alarms && rank < s->size && now > 0 && s->alarms[s->size + rank] > now)
        set_deadline(s, s->size + rank, now);
}

bool cetta_producer_schedule_due(CettaProducerSchedule *s, double now) {
    double *t = s->alarms;
    while (t && t[1] && t[1] <= now) {
        size_t i = 1;
        while (i < s->size)
            i = 2 * i + (t[2 * i] != t[1]);
        if (!cetta_producer_schedule_wake(s, i - s->size))
            return false;
        set_deadline(s, i, 0);
    }
    return true;
}

/* Keep both passes and their cursor. Copy leaves, then rebuild each
 * parent once. A deadline tree need not have a power-of-two size. */
bool cetta_producer_schedule_reserve(CettaProducerSchedule *s, size_t size) {
    if (size <= s->size)
        return !s->size || (prepare_words(s) && prepare_alarms(s));
    CettaProducerSchedule next;
    if (!cetta_producer_schedule_init(&next, size))
        return false;
    if (!prepare_words(&next) || !prepare_alarms(&next)) {
        cetta_producer_schedule_free(&next);
        return false;
    }
    next.phase = s->phase;
    next.cursor = s->cursor;
    next.length = s->length;
    next.indexed = s->indexed;
    if (s->indexed) {
        for (size_t phase = 0; phase < 2; ++phase) {
            size_t n = s->size / 64u + (s->size % 64u != 0u);
            for (size_t i = 0; i < n; ++i)
                *word(&next, 0, i, phase) = *word(s, 0, i, phase);
            for (size_t level = 1; level < next.levels; ++level) {
                for (size_t i = 0; i < n; ++i)
                    if (*word(&next, level - 1, i, phase))
                        *word(&next, level, i / 64, phase) |= UINT64_C(1) << (i % 64);
                n = (n + 63u) / 64u;
            }
        }
    } else if (s->length)
        next.storage.one = s->storage.one;
    if (s->alarms) {
        for (size_t i = 0; i < s->size; ++i)
            next.alarms[size + i] = s->alarms[s->size + i];
        for (size_t i = size; --i;)
            next.alarms[i] = earlier(next.alarms[2 * i], next.alarms[2 * i + 1]);
    }
    cetta_producer_schedule_free(s);
    *s = next;
    return true;
}

void cetta_producer_schedule_cancel(CettaProducerSchedule *s, size_t rank) {
    if (rank >= s->size)
        return;
    if (s->alarms && s->alarms[s->size + rank])
        set_deadline(s, s->size + rank, 0);
    if (!s->length)
        return;
    if (s->indexed) {
        bool phase = rank < s->cursor ? !s->phase : s->phase;
        if (!(*word(s, 0, rank / 64, phase) & (UINT64_C(1) << (rank % 64))))
            return;
        unmark(s, rank, phase);
    } else if (s->storage.one.rank != rank)
        return;
    if (!--s->length)
        s->indexed = false;
}

size_t cetta_producer_schedule_bytes(const CettaProducerSchedule *schedule) {
    size_t timers = schedule->alarms ? 2 * schedule->size * sizeof(*schedule->alarms) : 0;
    if (!schedule->words)
        return timers;
    return timers + 2u * sizeof(uint64_t) * ((size_t)schedule->offsets[schedule->levels - 1u] + 1u);
}
