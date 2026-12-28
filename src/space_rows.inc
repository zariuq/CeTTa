/* Publication order for a packed table. The forward map is from a
 * physical tuple to an occurrence. Its inverse is in the link. Moving the
 * last tuple over a removed one therefore changes one map entry. A live
 * tuple has a single copy of its columns in the existing store.
 *
 * A reader holds a cut in the chain, never an address in a growable
 * table. Only deletions overlapping reads retain old values. When a
 * relation settles back into the ordinary store, the last reader owns
 * its table and no copy is made for any reader. */
typedef struct SpacePackedRows {
    CettaMamChain chain;
    CettaTupleTable *table;
    uint32_t *order;
    uint32_t room;
    /* An index contains row numbers and no copies of terms. */
    CettaMamProjection columns[CETTA_TUPLE_MAX_ARITY];
    uint32_t rent[CETTA_TUPLE_MAX_ARITY];
    uint32_t projected;
    AtomId *retired;
    uint32_t allocated, stored, spare;
    CettaTupleTable snapshot;
    /* A deep relation supplies one immutable spine to all its readers.
     * It must outlive the head on settlement and space destruction. */
    CettaSkeleton spine[];
} SpacePackedRows;

static inline uint32_t space_column_index(uint32_t mask) {
    assert(mask);
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctz(mask);
#else
    uint32_t n = 0;
    while (!(mask & 1u)) { ++n; mask >>= 1; }
    return n;
#endif
}

/* Ask the shortest already paid-for projection of a bound column.
 * A cold selection pays one unit per visited row. A fully bound tuple
 * uses the table's exact index and a completely open one uses the chain. */
static CettaMamProjection *space_packed_project(SpacePackedRows *rows, uint32_t c) {
    if (!rows->table->count) return NULL;
    CettaMamProjection *p = &rows->columns[c];
    if (p->buckets && !rows->chain.oldest &&
        (uint64_t)(p->mask + 1u) * 8 < rows->table->count) {
        cetta_mam_projection_free(p);
        rows->projected &= ~(1u << c);
        rows->rent[c] = rows->table->count;
    }
    if (p->buckets) return p;
    if (rows->rent[c] < rows->table->count ||
        !cetta_mam_projection_init(p, rows->chain.capacity))
        return NULL;
    const CettaMamChain *q = &rows->chain;
    for (uint32_t i = q->first_live; i; i = cetta_mam_chain_after(q, i)) {
        if (q->link && q->link[i].death) continue;
        uint32_t at = q->link ? q->link[i].position : i - 1u;
        uint32_t key = rows->table->tuples[(size_t)at * rows->table->arity + c];
        cetta_mam_projection_append(p, i, rows->table->ids[key]);
    }
    rows->rent[c] = 0;
    rows->projected |= 1u << c;
    return p;
}

static void space_packed_forget(SpacePackedRows *rows) {
    for (uint32_t mask = rows->projected; mask; mask &= mask - 1) {
        uint32_t c = space_column_index(mask);
        cetta_mam_projection_free(&rows->columns[c]);
        rows->rent[c] = rows->table->count;
    }
    rows->projected = 0;
}

static void space_packed_unlink(SpacePackedRows *rows, uint32_t row) {
    for (uint32_t mask = rows->projected; mask; mask &= mask - 1)
        cetta_mam_projection_unlink(&rows->columns[space_column_index(mask)], row);
}

static void space_packed_free(SpacePackedRows *rows) {
    if (!rows) return;
    space_packed_forget(rows);
    cetta_mam_chain_free(&rows->chain);
    if (rows->table == &rows->snapshot)
        cetta_tuple_table_free(&rows->snapshot);
    free(rows->retired);
    free(rows->order);
    free(rows);
}

static void space_packed_end(SpacePackedRows *rows) {
    if (rows && rows->chain.oldest) {
        rows->snapshot = *rows->table;
        *rows->table = (CettaTupleTable){0};
        rows->table = &rows->snapshot;
    } else {
        space_packed_free(rows);
    }
}

static bool space_packed_reserve(SpacePackedRows **target, CettaTupleTable *table,
                                 const CettaSkeleton *spine, CettaMamOccurrence id) {
    SpacePackedRows *rows = *target;
    if (!rows) {
        assert(!table->count);
        *target = rows = calloc(1, sizeof(*rows) + (spine ? sizeof(*spine) : 0u));
        if (!rows) return false;
        rows->table = table;
        if (spine) rows->spine[0] = *spine;
    }
    assert(rows->table == table);
    if (rows->order && rows->room <= table->count) {
        uint32_t cap = rows->room ? rows->room * 2u : 16u;
        uint64_t bytes = (uint64_t)cap * sizeof(*rows->order);
        if (cap <= rows->room || bytes > SIZE_MAX) return false;
        uint32_t *p = realloc(rows->order, (size_t)bytes);
        if (!p) return false;
        rows->order = p;
        rows->room = cap;
    }
    if (!cetta_mam_chain_reserve_next(&rows->chain, id)) return false;
    for (uint32_t mask = rows->projected; mask; mask &= mask - 1)
        if (!cetta_mam_projection_reserve(&rows->columns[space_column_index(mask)],
                                          rows->chain.capacity))
            return false;
    return true;
}

static void space_packed_insert(SpacePackedRows *rows, CettaMamOccurrence id) {
    uint32_t at = rows->table->count - 1u;
    uint32_t row = cetta_mam_chain_append(&rows->chain, id, at);
    if (rows->order) rows->order[at] = row;
    for (uint32_t mask = rows->projected; mask; mask &= mask - 1) {
        uint32_t c = space_column_index(mask);
        uint32_t key = rows->table->tuples[(size_t)at * rows->table->arity + c];
        cetta_mam_projection_append(&rows->columns[c], row, rows->table->ids[key]);
    }
}

static void space_packed_value(const SpacePackedRows *rows, uint32_t row, AtomId *out) {
    const CettaMamLink *link = rows->chain.link ? &rows->chain.link[row] : NULL;
    const CettaTupleTable *t = rows->table;
    const size_t offset = (size_t)(link ? link->position : row - 1u) * t->arity;
    if (link && link->death) {
        memcpy(out, rows->retired + offset, sizeof(*out) * t->arity);
        return;
    }
    const uint32_t *columns = t->tuples + offset;
    for (uint32_t c = 0; c < t->arity; ++c)
        out[c] = t->ids[columns[c]];
}

static bool space_packed_archive(SpacePackedRows *rows, const AtomId *columns,
                                 uint32_t *index) {
    if (!cetta_mam_chain_can_remove(&rows->chain)) return false;
    if (!rows->order) {
        /* Reserve both directions before the table can swap rows. */
        const uint32_t n = rows->chain.used;
        uint64_t bytes = (uint64_t)n * sizeof(*rows->order);
        if (!n || bytes > SIZE_MAX) return false;
        uint32_t *order = malloc((size_t)bytes);
        if (!order) return false;
        if (!cetta_mam_chain_prepare_edit(&rows->chain)) {
            free(order);
            return false;
        }
        for (uint32_t i = 0; i < n; ++i) order[i] = i + 1u;
        rows->order = order;
        rows->room = n;
    }
    if (!rows->chain.oldest) return true;
    const uint32_t arity = rows->table->arity;
    if (rows->spare) {
        *index = rows->spare - 1u;
        rows->spare = (uint32_t)rows->retired[(size_t)*index * arity];
    } else {
        if (rows->stored == rows->allocated) {
            uint32_t cap = rows->allocated ? 2 * rows->allocated : 8;
            uint64_t bytes = (uint64_t)cap * arity * sizeof(*rows->retired);
            if (cap <= rows->allocated || bytes > SIZE_MAX) return false;
            AtomId *p = realloc(rows->retired, (size_t)bytes);
            if (!p) return false;
            rows->retired = p;
            rows->allocated = cap;
        }
        *index = rows->stored++;
    }
    memcpy(rows->retired + (size_t)*index * arity, columns, sizeof(*columns) * arity);
    return true;
}

static void space_packed_recycle(void *context, uint32_t row) {
    SpacePackedRows *rows = context;
    space_packed_unlink(rows, row);
    uint32_t at = rows->chain.link[row].position;
    rows->retired[(size_t)at * rows->table->arity] = rows->spare;
    rows->spare = at + 1u;
}

static void space_packed_erase(SpacePackedRows *rows, uint32_t at, uint32_t archive) {
    uint32_t row = rows->order[at], last = rows->table->count;
    if (at != last) {
        uint32_t moved = rows->order[at] = rows->order[last];
        rows->chain.link[moved].position = at;
    }
    for (uint32_t mask = rows->projected; mask; mask &= mask - 1)
        cetta_mam_projection_retire(&rows->columns[space_column_index(mask)], &rows->chain, row);
    if (!rows->chain.oldest)
        space_packed_unlink(rows, row);
    rows->chain.link[row].position = archive;
    cetta_mam_chain_remove(&rows->chain, row);
}

/* Compress holes only after a geometric drop and in the absence of
 * readers. No exposed identifier changes. Failed maintenance is safe. */
static void space_packed_trim(SpacePackedRows *rows) {
    if (!rows || !rows->chain.link || rows->chain.oldest) return;
    uint32_t count = rows->table->count;
    if (rows->chain.capacity <= 64 || count > rows->chain.capacity / 4) return;
    uint32_t cap = count < 32 ? 64 : 2 * count;
    CettaMamLink *fresh = malloc(((size_t)cap + 1) * sizeof(*fresh));
    if (!fresh) return;
    uint32_t i = 0;
    for (uint32_t p = rows->chain.first; p; p = rows->chain.link[p].next) {
        CettaMamLink a = rows->chain.link[p];
        a.prev = i;
        ++i;
        a.next = i < count ? i + 1u : 0u;
        fresh[i] = a;
        rows->order[a.position] = i;
    }
    assert(i == count);
    space_packed_forget(rows);
    free(rows->chain.link);
    uint32_t first = count ? 1u : 0u;
    rows->chain = (CettaMamChain){ .link = fresh, .capacity = cap, .used = count,
        .first = first, .last = count, .first_live = first, .last_live = count };
    if (rows->room > cap) {
        uint32_t *p = realloc(rows->order, (size_t)cap * sizeof(*p));
        if (p) {
            rows->order = p;
            rows->room = cap;
        }
    }
}

static void space_packed_close(SpacePackedRows *rows, CettaMamReadCut *cut) {
    cetta_mam_chain_close(&rows->chain, cut, space_packed_recycle, rows);
    if (rows->chain.oldest) return;
    if (rows->table == &rows->snapshot) {
        space_packed_free(rows);
        return;
    }
    if (rows->allocated) {
        free(rows->retired);
        rows->retired = NULL;
        rows->stored = rows->spare = rows->allocated = 0;
    }
    space_packed_trim(rows);
}

/* Once a released column is no longer a root of the live relation
 * it is a root of every reader that can still see the deleted tuple. */
static void space_packed_roots(const SpacePackedRows *rows, bool counting,
                               TermUniverseRootVisit visit, void *ctx) {
    const CettaTupleTable *table = rows->table;
    /* A counted sweep protects uncounted roots before it starts running
     * finalizers. A finalizer can detach this relation or remove a row
     * during that same sweep. Register the live columns ahead of time. */
    if (counting || table == &rows->snapshot)
        cetta_tuple_table_each_numbered(table, visit, ctx);
    for (uint32_t i = rows->chain.pending; i; i = rows->chain.link[i].queue) {
        size_t start = (size_t)rows->chain.link[i].position * table->arity;
        for (uint32_t c = 0; c < table->arity; ++c)
            visit(ctx, rows->retired[start + c]);
    }
}
