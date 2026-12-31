/* Occurrence numbers belong to publications. Reserve unrelated ranges
 * once per batch of numbers, without touching a shared counter on each
 * append. A replacement from a different owner cannot reuse a number.
 * There is no ordering promise between different spaces. */
static _Atomic uint64_t space_next_ticket = 1u;

static uint64_t space_ticket_block(SpaceBirths *b, uint64_t n) {
    const uint64_t span = n < UINT64_C(65536) ? UINT64_C(65536) : n;
    uint64_t first = atomic_fetch_add_explicit(&space_next_ticket, span, memory_order_relaxed);
    if (!first || span > UINT64_MAX - first) {
        fputs("CeTTa: exhausted process-local occurrence numbers\n", stderr);
        abort();
    }
    b->next = first + n;
    b->limit = first + span;
    return first;
}

static inline uint64_t space_ticket(SpaceBirths *b, uint64_t n) {
    if (n > b->limit - b->next)
        return space_ticket_block(b, n);
    uint64_t first = b->next;
    b->next += n;
    return first;
}

/* Births follow the same raw coordinates as the atom vector. The
 * append-only case is a single interval. Reserve space to scatter the
 * numbers beforehand so a commit cannot fail halfway through moving
 * occurrences. Pages remain untouched until the first gap or move. */
static inline uint64_t space_birth_at(const SpaceBirths *b, uint64_t i) {
    return b->first ? b->first + i : b->slots[i];
}

/* GROW is realloc for a caller that hears of a refusal. An atom that is
 * added has callers that do not: its number gets its memory as its id does. */
static bool space_births_reserve(SpaceBirths *b, uint64_t n,
                                 void *(*grow)(void *, size_t)) {
    if (n <= b->capacity) return true;
    if (n > SIZE_MAX / sizeof(*b->slots)) return false;
    uint64_t *p = grow(b->slots, (size_t)n * sizeof(*p));
    if (!p) return false;
    b->slots = p;
    b->capacity = n;
    return true;
}

static inline void space_births_scatter(SpaceBirths *b, uint64_t n) {
    if (!b->first) return;
    assert(n <= b->capacity);
    for (uint64_t i = 0; i < n; ++i) b->slots[i] = b->first + i;
    b->first = 0;
}

static inline void space_births_publish(SpaceBirths *b, uint64_t at,
                                        uint64_t count, uint64_t first) {
    if (!count) return;
    assert(at <= b->capacity && b->capacity - at >= count);
    if (!first) first = space_ticket(b, count);
    if (!at) {
        b->first = first;
        return;
    }
    if (b->first && first == b->first + at) return;
    space_births_scatter(b, at);
    for (uint64_t i = 0; i < count; ++i) b->slots[at + i] = first + i;
}

static void space_births_move(SpaceBirths *b, uint64_t end, uint64_t to,
                               uint64_t from, uint64_t count) {
    if (!count || to == from) return;
    if (b->first && !to && from + count == end) {
        b->first += from;
        return;
    }
    space_births_scatter(b, end);
    memmove(b->slots + to, b->slots + from, (size_t)count * sizeof(*b->slots));
}

static inline void space_births_change(SpaceNativeStorage *n, CettaIndex at) {
    space_births_scatter(&n->births, n->start + n->len);
    n->births.slots[n->start + at] = space_ticket(&n->births, 1);
}

static void space_births_release(SpaceBirths *b) {
    free(b->slots);
    *b = (SpaceBirths){0};
}

/* A bridge can project its own fresh physical view. It has no occurrence
 * transport, so retire the old numbers instead of inferring a permutation
 * from term equality. */
bool space_prepare_projected_births(Space *s, CettaIndex len) {
    return space_births_reserve(&s->native.births, len, realloc);
}

void space_publish_projected_births(Space *s, CettaIndex len) {
    space_births_publish(&s->native.births, 0, len, 0);
}
