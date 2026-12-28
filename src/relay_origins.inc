/* A private world's rows have a birth order. Each maximal consecutive
 * run maps its last one-based position to its last birth number. Stable
 * contraction preserves the map on survivors. New rows always start
 * above the high-water mark, even after the whole bag was emptied.
 * No lookup by value and no history or pending-ticket traversal. */
typedef struct {
    CettaIndex end, last;
} RelayRun;

typedef struct RelayOrigins {
    CettaIndex issued;
    size_t len;
    RelayRun runs[];
} RelayOrigins;

static RelayOrigins *relay_origins_new(size_t capacity) {
    if (capacity > (SIZE_MAX - sizeof(RelayOrigins)) / sizeof(RelayRun)) return NULL;
    RelayOrigins *o = malloc(sizeof *o + capacity * sizeof(RelayRun));
    if (o) o->len = 0;
    return o;
}

static void relay_run(RelayOrigins *o, CettaIndex count, CettaIndex last) {
    if (!count) return;
    RelayRun prev = o->len ? o->runs[o->len-1] : (RelayRun){0};
    if (o->len && prev.last == last - count) --o->len;
    o->runs[o->len++] = (RelayRun){prev.end + count, last};
}

/* Start numbering only when the first team asks. Forked worlds have
 * their own numbering; the issuing grant fixes which world it is. */
static bool relay_track(RelayWorld *world) {
    if (world->origins) return true;
    RelayOrigins *o = relay_origins_new(1);
    if (!o) return false;
    o->issued = space_length64(world->space);
    relay_run(o, o->issued, o->issued);
    world->origins = o;
    return true;
}

/* Rank or select. A request inside a deleted gap has no image. */
static CettaIndex relay_origin(const RelayOrigins *o, CettaIndex key, bool inverse) {
    size_t lo = 0, hi = o->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        RelayRun r = o->runs[mid];
        if ((inverse ? r.last : r.end) < key) lo = mid + 1;
        else hi = mid;
    }
    if (lo == o->len) return 0;
    RelayRun r = o->runs[lo];
    if (!inverse) return r.last - (r.end - key);
    CettaIndex length = r.end - (lo ? o->runs[lo-1].end : 0);
    return r.last - key < length ? r.end - (r.last - key) : 0;
}

/* All surviving births through an earlier successful check still form
 * a prefix. Its length is a rank even if the boundary row was taken. */
static CettaCount relay_old_prefix(const RelayOrigins *o, CettaIndex through) {
    size_t i = o->len;
    while (i) {
        RelayRun r = o->runs[--i];
        if (r.last <= through) return r.end;
        CettaIndex start = i ? o->runs[i-1].end : 0;
        if (r.last - through < r.end - start) return r.end - (r.last - through);
    }
    return 0;
}

/* Allocate the successor before publication. One deletion splits at
 * most one run. A whole replacement with no occurrence evidence starts
 * an entirely new interval. */
static RelayOrigins *relay_advance_origins(const RelayOrigins *old, const RelayProposal *p) {
    CettaIndex length = space_length64(p->after);
    size_t pieces = p->stable ? old->len + p->removed_len : 0;
    if (pieces == SIZE_MAX || (p->stable && pieces < old->len)) return NULL;
    RelayOrigins *next = relay_origins_new(pieces + 1);
    if (!next) return NULL;
    CettaIndex kept = 0;
    if (p->stable) {
        size_t j = 0;
        CettaIndex begin = 0;
        for (size_t i = 0; i < old->len; ++i) {
            RelayRun r = old->runs[i];
            while (j < p->removed_len && p->removed[j] < r.end) {
                CettaIndex at = p->removed[j++];
                if (at < begin) goto invalid;
                relay_run(next, at - begin, r.last - (r.end - at));
                begin = at + 1;
            }
            relay_run(next, r.end - begin, r.last);
            begin = r.end;
        }
        if (j != p->removed_len) goto invalid;
        kept = begin - j;
    }
    if (length < kept || length - kept > UINT64_MAX - old->issued) goto invalid;
    next->issued = old->issued + (length - kept);
    relay_run(next, length - kept, next->issued);
    return next;
invalid:
    free(next);
    return NULL;
}
