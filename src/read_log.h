#ifndef CETTA_READ_LOG_H
#define CETTA_READ_LOG_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* What the answers of an observed evaluation rest on.
 *
 * An evaluation that is observed reports what it reads and what it writes
 * (CettaEvalReadScope).  Its answers are found on different paths of a
 * search, and an answer rests on the reports of its own path only: what
 * another path read is no condition of it, and what another path wrote does
 * not excuse what it read.  The log keeps the reports in the order they
 * came.  Each entry names the one before it on its path, so the paths form a
 * tree and a path is named by its last entry; 0 names none.
 *
 * Who runs alternatives marks the log where they part (cetta_read_log_mark)
 * and returns there for each further one (cetta_read_log_next), or goes to
 * the path of the answer an alternative starts from (cetta_read_log_go).
 * Who makes one thing of them all joins them (cetta_read_log_join), as a
 * collapse does, or a default taken because nothing else applied: what
 * follows rests on everything reported since the mark.  Who takes the first
 * answer and asks for no other, as a once does, goes on from the path of
 * that answer (cetta_read_log_first).  It rests on that path alone unless
 * an alternative before it had read or written something: then there might
 * have been another first answer, and it rests on everything too.  Who was
 * free to give any of several answers rests on the path of the one he gave
 * (cetta_read_log_chosen), and the others are no alternatives before it.
 *
 * A cut drops the alternatives left since the body it stands in began.  As
 * long as one is to come, what an alternative reads decides whether those
 * after it are tried at all, and an error does the same inside a catch.  The
 * evaluator says which is the outermost still to come (CUT), and every report
 * is marked with it.  The next alternative takes in the reports of those
 * before it that are marked with the one that was to come where they part
 * (cetta_read_log_part).  What they read with none to come is no condition of
 * it, and when they read and wrote nothing until then there is no trace.
 *
 * A match is reported as a read of all that its pattern can meet.  A path
 * that goes on from one atom it met rests on that atom only
 * (cetta_read_log_choose).  That is one alternative, even when no other was
 * found: only who goes on from its answer keeps it apart, and everyone else
 * rests on all that was read. */

typedef uint32_t CettaReadPath;

/* An observer's record of one thing read or written begins with this.  The
 * record can stand on several paths. */
typedef struct {
    const void *observer;
    CettaReadPath place; /* its latest entry, 0 before the first */
    bool wrote;
} CettaReadReport;

typedef struct {
    union {
        CettaReadReport *report; /* NULL when its observer left */
        uint64_t atom;           /* a choice: the atom met, by its id */
    };
    uint64_t number;         /* a choice: how many equal atoms stand before
                              * it, and in the high half one less than how
                              * many of them the path needs; a report, or a
                              * join with a cut: a number of its own, larger
                              * than those before it; another join: how many
                              * entries right before it it does not take in */
    CettaReadPath before;
    CettaReadPath jump;      /* an earlier entry of the path (find) */
    CettaReadPath from;      /* a join: the first entry it takes in;
                              * a choice: the path before the match;
                              * a report: the place it had before */
    uint32_t seen;           /* how many reports there are up to here */
    uint32_t own;            /* those of them the path up to here takes in, or
                              * was free to leave aside */
    uint32_t cut;            /* a report: the cut that was to come, 0 for none;
                              * a join: the reports it takes in are those with
                              * this one and a smaller number, all for 0 */
    uint32_t depth : 29, join : 1, together : 1, choice : 1;
} CettaReadEntry;

/* COUNT atoms equal to ATOM were met so far by the match whose reading is
 * the entry at PLACE, numbered READING. */
typedef struct {
    uint64_t reading, atom;
    CettaReadPath place;
    uint32_t count;
} CettaReadMet;

typedef struct {
    CettaReadEntry *entries; /* entries[1] is the empty path */
    uint32_t len, cap;
    CettaReadMet *met;       /* a hash table; COUNT is 0 where it is empty */
    uint32_t met_len, met_cap;
    CettaReadPath path;      /* where the evaluation is */
    uint32_t cut;            /* the outermost cut still to come there, or 0 */
    uint32_t cuts;           /* how many were numbered so far */
    uint32_t parted;         /* the length when it last went elsewhere */
    uint32_t kept;           /* answers given name the entries before this */
    uint64_t appended;       /* how many entries there ever were: together
                              * with it PATH names one path for good */
    bool failed;             /* an entry found no room: the log says nothing */
} CettaReadLog;

typedef struct {
    CettaReadPath path;      /* where the alternatives part */
    uint32_t first;          /* the first entry after that; 0: not marked */
    uint32_t packed;         /* the end of what finished alternatives left */
    uint32_t parted;         /* when the log had last gone elsewhere */
    uint32_t cut;            /* the outermost cut to come where they part */
    uint32_t brought;        /* when that is 0: the cut of the alternatives
                              * themselves, the equations of a call; or 0 */
    uint32_t given;          /* how many reports their answers come from, when
                              * those were found before the first went on */
    uint32_t left;           /* how many reports that count for the next one
                              * the finished alternatives left */
} CettaReadMark;

/* Begin again with the empty path.  A log that grew large is let go. */
static inline bool cetta_read_log_open(CettaReadLog *log) {
    if (log->cap > 1u << 16) {
        free(log->entries);
        log->entries = NULL;
    }
    if (log->met_len) {
        free(log->met);
        log->met = NULL;
        log->met_len = log->met_cap = 0u;
    }
    if (!log->entries) {
        log->cap = 0u;
        log->entries = calloc(64u, sizeof(*log->entries));
        if (!log->entries) return false;
        log->cap = 64u;
    }
    log->len = log->parted = log->kept = 2u;
    log->path = 1u;
    log->cut = log->cuts = 0u;
    log->failed = false;
    return true;
}

static inline void cetta_read_log_append(CettaReadLog *log, CettaReadPath before,
                                         CettaReadEntry entry) {
    if (log->len == log->cap) {
        uint32_t cap = log->cap * 2u;
        CettaReadEntry *grown = log->cap < 1u << 29
            ? realloc(log->entries, cap * sizeof(*grown)) : NULL;
        if (!grown) {
            log->failed = true;
            return;
        }
        log->entries = grown;
        log->cap = cap;
    }
    /* Jumps are those of a skew-binary list: a path of n entries is searched
     * in O(log n) steps. */
    const CettaReadEntry *all = log->entries, *last = &all[before];
    const CettaReadEntry *leap = &all[last->jump];
    uint32_t seen = all[log->len - 1u].seen;
    uint32_t report = !entry.choice && !entry.join && entry.report ? 1u : 0u;
    entry.seen = seen + report;
    /* A join that takes in some reports only says how many. */
    entry.own = last->own + (!entry.join ? report : entry.cut
        ? entry.own : all[log->len - 1u - entry.number].seen -
                          all[entry.from - 1u].seen);
    if (entry.join && entry.cut) entry.number = log->appended + 1u;
    entry.before = before;
    entry.depth = last->depth + 1u;
    entry.jump = last->depth - leap->depth == leap->depth - all[leap->jump].depth
        ? leap->jump : before;
    log->entries[log->len] = entry;
    log->path = log->len++;
    log->appended++;
}

/* The first entry of the present path at PLACE, which is not 0, or after;
 * 0 for none. */
static inline CettaReadPath cetta_read_log_find(const CettaReadLog *log, CettaReadPath place) {
    CettaReadPath at = log->path;
    if (at < place) return 0u;
    for (;;) {
        const CettaReadEntry *entry = &log->entries[at];
        CettaReadPath down = entry->jump >= place ? entry->jump : entry->before;
        if (down < place) return at;
        at = down;
    }
}

/* Whether JOIN takes in ENTRY, a report between its first entry and itself. */
static inline bool cetta_read_log_takes(const CettaReadEntry *join,
                                        const CettaReadEntry *entry) {
    return join->cut ? entry->cut == join->cut && entry->number < join->number
                     : (uint64_t)(join - entry) > join->number;
}

/* Whether the present path takes in the entry at PLACE. */
static inline bool cetta_read_log_covers(const CettaReadLog *log, CettaReadPath place) {
    if (!place) return true;
    CettaReadPath at = cetta_read_log_find(log, place);
    const CettaReadEntry *entry = &log->entries[at];
    return at == place || (at && entry->join && entry->from <= place &&
                           cetta_read_log_takes(entry, &log->entries[place]));
}

/* Whether REPORT stands on the present path already. */
static inline bool cetta_read_log_holds(const CettaReadLog *log,
                                        const CettaReadReport *report) {
    return report->place && cetta_read_log_covers(log, report->place);
}

/* Whether the present path itself made REPORT, and no alternative that was
 * joined to it. */
static inline bool cetta_read_log_made(const CettaReadLog *log,
                                       const CettaReadReport *report) {
    return report->place && cetta_read_log_find(log, report->place) == report->place;
}

/* The path of an answer that was found on PATH and is handed on here.  Right
 * after the join of the alternatives it is one of, it still has its own;
 * later it rests on what was read since as well. */
static inline CettaReadPath cetta_read_log_hand_on(const CettaReadLog *log,
                                                   CettaReadPath path) {
    if (path >= log->len) return log->path;
    const CettaReadEntry *last = &log->entries[log->path];
    if (last->join && !last->cut && last->from <= path) return path;
    return cetta_read_log_covers(log, path) ? log->path : path;
}

static inline void cetta_read_log_report(CettaReadLog *log, CettaReadReport *report) {
    cetta_read_log_append(log, log->path, (CettaReadEntry){
        .report = report, .number = log->appended + 1u, .from = report->place,
        .cut = log->cut});
    if (!log->failed) report->place = log->path;
}

/* The mark, in place of the number of the cut to come, of a report that was
 * refused (cetta_read_log_refuse). */
#define CETTA_READ_LOG_REFUSED UINT32_MAX

/* A cut, or the end of a catch, is to come, and none after it: its number.
 * What the code at hand still holds of the outermost keeps the number it has. */
static inline uint32_t cetta_read_log_expect(CettaReadLog *log) {
    if (log->cut) return log->cut;
    if (log->cuts == CETTA_READ_LOG_REFUSED - 1u) {
        log->failed = true;
        return 1u;
    }
    return ++log->cuts;
}

static inline CettaReadMet *cetta_read_log_met_slot(CettaReadMet *met, uint32_t cap,
                                                    uint64_t reading, uint64_t atom) {
    uint64_t key = (reading * UINT64_C(0x9e3779b97f4a7c15) ^ atom) *
        UINT64_C(0xff51afd7ed558ccd);
    uint32_t at = (uint32_t)(key >> 32) & (cap - 1u);
    while (met[at].count && (met[at].reading != reading || met[at].atom != atom))
        at = (at + 1u) & (cap - 1u);
    return &met[at];
}

/* How many atoms equal to ATOM the match whose reading ends the present path
 * has met before; it meets one more.  Matches that are over are forgotten
 * when the table is full. */
static inline uint32_t cetta_read_log_meet(CettaReadLog *log, uint64_t atom) {
    if (2u * log->met_len >= log->met_cap) {
        uint32_t live = 0u;
        for (uint32_t i = 0u; i < log->met_cap; ++i) {
            CettaReadMet *m = &log->met[i];
            const CettaReadEntry *entry = &log->entries[m->place];
            if (m->count && (m->place >= log->len || entry->choice || entry->join ||
                             entry->number != m->reading)) m->count = 0u;
            live += m->count != 0u;
        }
        uint32_t cap = 16u;
        while (cap <= 4u * live && cap < 1u << 31) cap *= 2u;
        CettaReadMet *met = calloc(cap, sizeof(*met));
        if (!met) {
            log->failed = true;
            return 0u;
        }
        for (uint32_t i = 0u; i < log->met_cap; ++i)
            if (log->met[i].count)
                *cetta_read_log_met_slot(met, cap, log->met[i].reading, log->met[i].atom) =
                    log->met[i];
        free(log->met);
        log->met = met;
        log->met_len = live;
        log->met_cap = cap;
    }
    uint64_t reading = log->entries[log->path].number;
    CettaReadMet *m = cetta_read_log_met_slot(log->met, log->met_cap, reading, atom);
    if (!m->count) {
        *m = (CettaReadMet){.reading = reading, .atom = atom, .place = log->path};
        log->met_len++;
    }
    return m->count++;
}

/* Of what was reported since the path FROM, the present path needs NEEDED
 * copies of ATOM and nothing more; BEFORE more were there. */
static inline void cetta_read_log_choose_copies(CettaReadLog *log, CettaReadPath from,
                                                uint64_t atom, uint32_t before,
                                                uint32_t needed) {
    if (log->path == from) return;
    cetta_read_log_append(log, log->path, (CettaReadEntry){
        .atom = atom, .number = (uint64_t)(needed - 1u) << 32 | before,
        .from = from, .choice = 1u});
    log->parted = log->len;
}

/* The present path goes on from the one atom ATOM that a match met.  The
 * match was asked on the path FROM, and what was reported since is its
 * reading.  Equal atoms are told apart by the order they are met in.  After
 * other alternatives that count for it, it rests on the whole reading. */
static inline void cetta_read_log_choose(CettaReadLog *log, CettaReadPath from,
                                         uint64_t atom) {
    if (log->path != from && !log->entries[log->path].join)
        cetta_read_log_choose_copies(log, from, atom, cetta_read_log_meet(log, atom), 1u);
}

/* Go on from PATH; from where it is when PATH names none. */
static inline void cetta_read_log_go(CettaReadLog *log, CettaReadPath path) {
    if (!path || log->path == path) return;
    log->path = path;
    log->parted = log->len;
}

/* Whether the entry PLACE itself is on the present path. */
static inline bool cetta_read_log_stands(const CettaReadLog *log, CettaReadPath place) {
    return place && place < log->len && cetta_read_log_find(log, place) == place;
}

/* The present path goes on with what PATH has behind its entry AFTER. */
static inline void cetta_read_log_graft(CettaReadLog *log, CettaReadPath after,
                                        CettaReadPath path) {
    const uint32_t len = log->entries[path].depth - log->entries[after].depth;
    if (!len) return;
    CettaReadPath *was = malloc(2u * (size_t)len * sizeof(*was)), *is = was + len;
    if (!was) {
        log->failed = true;
        return;
    }
    for (uint32_t i = len; i-- > 0u; path = log->entries[path].before) was[i] = path;
    const CettaReadPath begun = log->path;
    for (uint32_t i = 0u; i < len && !log->failed; ++i) {
        CettaReadEntry entry = log->entries[was[i]];
        const uint64_t number = entry.number;
        if (entry.choice) {
            uint32_t at = i;
            while (at > 0u && was[at - 1u] >= entry.from) --at;
            entry.from = at < i && was[at] == entry.from ? is[at] : begun;
        } else if (entry.join) {
            if (entry.cut) entry.own -= log->entries[entry.before].own;
            else entry.number += log->len - was[i];
        } else if (entry.report) {
            entry.from = entry.report->place;
            entry.number = log->appended + 1u;
        }
        cetta_read_log_append(log, log->path, entry);
        if (log->failed) break;
        is[i] = log->path;
        if (entry.join && entry.cut) log->entries[is[i]].number = number;
        if (!entry.join && !entry.choice && entry.report) entry.report->place = is[i];
    }
    free(was);
    log->parted = log->len;
}

static inline CettaReadMark cetta_read_log_mark(const CettaReadLog *log) {
    return (CettaReadMark){.path = log->path, .first = log->len, .packed = log->len,
                           .parted = log->parted, .cut = log->cut};
}

/* Whether ENTRY is a report made with CUT, which is not 0, to come. */
static inline bool cetta_read_log_awaited(const CettaReadEntry *entry, uint32_t cut) {
    return entry->cut == cut && !entry->join && !entry->choice && entry->report;
}

/* No alternative goes on from the entries at START and after, reported since
 * FIRST.  Whoever joins them later needs each report once, in order, and whoever
 * goes on with CUT to come needs those marked with it: returns how many.  Those
 * refused can count again (cetta_read_log_exhaust). */
static inline uint32_t cetta_read_log_pack(CettaReadLog *log, uint32_t first,
                                           uint32_t start, uint32_t cut) {
    uint32_t end = log->len, out = start, seen = log->entries[start - 1u].seen, count = 0u;
    for (uint32_t i = end; i-- > start;)
        if (!log->entries[i].choice && log->entries[i].report)
            log->entries[i].report->place = log->entries[i].from;
    for (uint32_t i = start; i < end; ++i) {
        CettaReadReport *report = log->entries[i].choice ? NULL : log->entries[i].report;
        if (!report) continue;
        uint32_t mark = log->entries[i].cut;
        if (!cut || (mark != cut && mark != CETTA_READ_LOG_REFUSED)) mark = 0u;
        if (report->place >= first) {
            uint32_t there = log->entries[report->place].cut;
            if (!mark || there == mark || there == cut) continue;
        }
        log->entries[out] = (CettaReadEntry){
            .report = report, .from = report->place, .seen = ++seen, .cut = mark};
        report->place = out++;
        count += mark && mark == cut;
    }
    if (out < end) log->len = out;
    if (log->parted > log->len) log->parted = log->len;
    return count;
}

/* The cut that an alternative since MARK could have come to and that would
 * have dropped those after it, or 0. */
static inline uint32_t cetta_read_log_drops(const CettaReadMark *mark) {
    return mark->cut ? mark->cut : mark->brought;
}

/* The alternatives since MARK left what stands before END, and it stays as it
 * is: answers given name it. */
static inline void cetta_read_log_leave(const CettaReadLog *log, CettaReadMark *mark,
                                        uint32_t end) {
    uint32_t cut = cetta_read_log_drops(mark);
    for (uint32_t i = mark->packed; cut && i < end; ++i)
        mark->left += cetta_read_log_awaited(&log->entries[i], cut);
    mark->packed = end;
}

/* The answers that the alternatives since MARK go on with were found by what
 * stands here. */
static inline void cetta_read_log_give(const CettaReadLog *log, CettaReadMark *mark) {
    mark->given = log->entries[log->len - 1u].seen - log->entries[mark->first - 1u].seen;
    mark->packed = log->len;
}

/* The last report on the way to the answers since MARK, which were found
 * before the first of them went on. */
static inline uint32_t cetta_read_log_given(const CettaReadLog *log,
                                            const CettaReadMark *mark) {
    uint32_t wanted = log->entries[mark->first - 1u].seen + mark->given;
    uint32_t low = mark->first, high = mark->packed - 1u;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (log->entries[middle].seen < wanted) low = middle + 1u;
        else high = middle;
    }
    return low;
}

/* The next alternative since MARK begins, from the answer found on the path
 * ANSWER, or where they part when that is 0.  When those before it left
 * something that counts for it, or what was reported before it was found is
 * not all on its way, it rests on all of this: then it does not go on from one
 * atom of a match only, as in cetta_read_log_choose. */
static inline void cetta_read_log_part(CettaReadLog *log, const CettaReadMark *mark,
                                       CettaReadPath answer) {
    const CettaReadEntry *all = log->entries;
    uint32_t cut = cetta_read_log_drops(mark), others = cut ? mark->given : 0u;
    if (others && answer)
        others = all[answer].seen - all[mark->first - 1u].seen -
            (all[answer].own - all[mark->path].own);
    if (!mark->left && !others) {
        cetta_read_log_go(log, answer ? answer : mark->path);
        return;
    }
    uint32_t from = mark->first;
    if (mark->given && answer) {
        from = cetta_read_log_given(log, mark) + 1u;
        if (others || mark->left)
            cetta_read_log_append(log, mark->path, (CettaReadEntry){
                .from = mark->first, .number = log->len - 1u - answer,
                .join = 1u, .together = 1u});
        else cetta_read_log_go(log, answer);
    } else {
        cetta_read_log_go(log, mark->path);
    }
    uint32_t own = mark->left + (from == mark->first ? mark->given : 0u);
    if (own)
        cetta_read_log_append(log, log->path, (CettaReadEntry){
            .from = from, .own = own, .cut = cut, .join = 1u, .together = 1u});
    log->parted = log->len;
}

/* Return to MARK for its next alternative, which begins as ANSWER says
 * (cetta_read_log_part). */
static inline void cetta_read_log_next(CettaReadLog *log, CettaReadMark *mark,
                                       CettaReadPath answer) {
    if (!mark->first) return;
    if (log->kept > mark->packed) cetta_read_log_leave(log, mark, log->kept);
    if (mark->packed < log->len)
        mark->left += cetta_read_log_pack(log, mark->first, mark->packed,
                                          cetta_read_log_drops(mark));
    mark->packed = log->len;
    cetta_read_log_part(log, mark, answer);
    log->cut = mark->cut;
}

/* What was reported since MARK last went on belongs to an alternative that was
 * refused by one who is free to choose among them: the next is tried as if it
 * had not been. */
static inline void cetta_read_log_refuse(CettaReadLog *log, CettaReadMark *mark) {
    if (!mark->first) return;
    for (uint32_t i = mark->packed; mark->cut && i < log->len; ++i)
        if (cetta_read_log_awaited(&log->entries[i], mark->cut))
            log->entries[i].cut = CETTA_READ_LOG_REFUSED;
    cetta_read_log_next(log, mark, 0u);
}

/* No alternative since MARK is left to choose.  Who goes on for that reason
 * rests on what was refused too: it counts again, where it stands, for those
 * who join it from now on. */
static inline void cetta_read_log_exhaust(CettaReadLog *log, const CettaReadMark *mark) {
    if (!mark->first || !mark->cut) return;
    bool any = false;
    for (uint32_t i = mark->first; i < log->len; ++i) {
        CettaReadEntry *entry = &log->entries[i];
        if (!cetta_read_log_awaited(entry, CETTA_READ_LOG_REFUSED)) continue;
        entry->cut = mark->cut;
        entry->number = log->appended + 1u;
        any = true;
    }
    log->appended += any;
}

/* An answer is given that names the present path. */
static inline void cetta_read_log_keep(CettaReadLog *log) {
    log->kept = log->len;
}

/* Whether what was reported since MARK is more than one path. */
static inline bool cetta_read_log_split(const CettaReadLog *log, const CettaReadMark *mark) {
    return log->len > mark->first &&
        (log->parted > mark->first ||
         log->entries[mark->first].before != mark->path);
}

/* A path of its own from BEFORE on that read nothing. */
static inline CettaReadPath cetta_read_log_nothing(CettaReadLog *log, CettaReadPath before) {
    cetta_read_log_append(log, before, (CettaReadEntry){0});
    log->parted = log->len;
    return log->path;
}

/* An answer found on PATH waits while others are sought.  The entry that names
 * its path from now on also says when it was found: all behind it was reported
 * later. */
static inline CettaReadPath cetta_read_log_wait(CettaReadLog *log, CettaReadPath path) {
    path = cetta_read_log_nothing(log, path);
    cetta_read_log_keep(log);
    return path;
}

/* Of the answers since MARK, found before the first went on, those after
 * ANSWER are never asked for.  What was reported on the way to them alone is
 * on nobody's path. */
static inline void cetta_read_log_drop(CettaReadLog *log, const CettaReadMark *mark,
                                       CettaReadPath answer) {
    if (!mark->first || !mark->given || !answer) return;
    for (uint32_t i = cetta_read_log_given(log, mark); i > answer; --i) {
        CettaReadEntry *entry = &log->entries[i];
        if (entry->choice || entry->join || !entry->report) continue;
        CettaReadPath *place = &entry->report->place;
        while (*place > i) place = &log->entries[*place].from;
        if (*place == i) *place = entry->from;
        entry->report = NULL;
    }
}

/* Make one path of everything reported since MARK.  TOGETHER: its
 * alternatives are taken as one, in the order they ran, so one of them may
 * have written what another had read.  Otherwise what they read stays a
 * condition whatever was written since. */
static inline void cetta_read_log_join(CettaReadLog *log, const CettaReadMark *mark,
                                       bool together) {
    if (!mark->first) return;
    if (log->len == mark->first) {
        cetta_read_log_go(log, mark->path);
        return;
    }
    CettaReadEntry *last = &log->entries[log->len - 1u];
    if (last->join && !last->cut && !last->number && last->from <= mark->first &&
        last->before == mark->path) {
        /* They are joined already, perhaps by one who did not know that they
         * would be taken together. */
        if (together) last->together = 1u;
        cetta_read_log_go(log, log->len - 1u);
    } else if (cetta_read_log_split(log, mark)) {
        cetta_read_log_append(log, mark->path,
            (CettaReadEntry){.from = mark->first, .join = 1u, .together = together});
        log->parted = log->len;
    }
}

/* How many reports there are from *SINCE to LAST that the present path does
 * not take in.  FROM is where it was then.  A join that began earlier takes in
 * what stands before it: all of that, and *SINCE moves on to its end, or what
 * is marked with its cut. */
static inline uint32_t cetta_read_log_aside(const CettaReadLog *log, uint32_t *since,
                                            uint32_t last, CettaReadPath *from) {
    const CettaReadEntry *all = log->entries;
    if (*since >= log->len) return 0u;
    CettaReadPath at = cetta_read_log_find(log, *since);
    bool spans = at && all[at].join && all[at].from < *since;
    uint32_t taken = 0u;
    if (spans && !all[at].cut) *since = at + 1u;
    for (uint32_t i = *since; spans && all[at].cut && i < at; ++i)
        taken += cetta_read_log_awaited(&all[i], all[at].cut) &&
            cetta_read_log_takes(&all[at], &all[i]);
    *from = spans ? at : at ? all[at].before : log->path;
    if (last < *since) return 0u;
    return all[last].seen - all[*since - 1u].seen - taken -
        (all[log->path].own - all[*from].own);
}

/* The present path is that of the first answer found since the log had SINCE
 * entries, and no other is asked for.  What stands behind it was found later. */
static inline void cetta_read_log_first(CettaReadLog *log, uint32_t since) {
    CettaReadPath from;
    if (!since) return;
    const uint32_t last = log->path >= since ? log->path : log->len - 1u;
    if (!cetta_read_log_aside(log, &since, last, &from)) return;
    if (from >= since) { /* a join that began earlier took in some of it */
        since = log->entries[from].from;
        from = log->entries[from].before;
    }
    cetta_read_log_append(log, from, (CettaReadEntry){
        .from = since, .number = log->len - 1u - last, .join = 1u, .together = 1u});
    log->parted = log->len;
}

/* The present path is that of the answer that one gives who was free to give
 * any of those found since the log had SINCE entries. */
static inline void cetta_read_log_chosen(CettaReadLog *log, uint32_t since) {
    CettaReadPath from;
    uint32_t aside = since
        ? cetta_read_log_aside(log, &since, log->len - 1u, &from) : 0u;
    if (!aside) return;
    cetta_read_log_append(log, log->path, (CettaReadEntry){0});
    if (!log->failed) log->entries[log->path].own += aside;
}

/* What was read since MARK went into an answer that is kept from now on and
 * rests on it no longer.  What was written there was written all the same. */
static inline void cetta_read_log_remember(CettaReadLog *log, const CettaReadMark *mark) {
    if (!mark->first) return;
    for (uint32_t i = log->len; i-- > mark->first;) {
        CettaReadEntry *entry = &log->entries[i];
        if (entry->choice || !entry->report || entry->report->wrote) continue;
        entry->report->place = entry->from;
        entry->report = NULL;
    }
    cetta_read_log_join(log, mark, true);
}

/* OBSERVER needs nothing of what was reported since MARK.  Where answers name
 * it for another observer (NAMED), its paths stay as they are; else it is one
 * path for the others. */
static inline void cetta_read_log_forget(CettaReadLog *log, const CettaReadMark *mark,
                                         const void *observer, bool named) {
    for (uint32_t i = log->len; i-- > mark->first;) {
        CettaReadEntry *entry = &log->entries[i];
        if (entry->choice || !entry->report || entry->report->observer != observer) continue;
        entry->report->place = entry->from;
        entry->report = NULL;
    }
    log->cut = mark->cut;
    if (named) {
        cetta_read_log_go(log, mark->path);
        return;
    }
    if (log->kept > mark->first) log->kept = mark->first;
    cetta_read_log_pack(log, mark->first, mark->first, mark->cut);
    log->path = mark->path;
    log->parted = log->len > mark->first ? log->len : mark->parted;
    cetta_read_log_join(log, mark, true);
}

/* A path read from its end.  PART is 0 for what the path itself reported.
 * What was joined to it by one who did not say whether its alternatives are
 * taken together has parts of its own, and a write can stand for an earlier
 * read only where PART is the same for both. */
typedef struct {
    CettaReadPath at;
    CettaReadPath entry;     /* where the report given last stands */
    uint32_t part;
    /* The occurrence the path chose of what the report given last read, a
     * match; NULL when the path rests on the whole reading. */
    const CettaReadEntry *choice;
    uint32_t parts;
    /* Within a join, or else 0: where it stands, and the first entry of those
     * now taken together. */
    CettaReadPath join;
    uint32_t together;
    bool apart;
} CettaReadWalk;

static inline CettaReadReport *cetta_read_log_back(const CettaReadLog *log,
                                                   CettaReadWalk *walk,
                                                   const void *observer) {
    while (walk->at) {
        const CettaReadEntry *entry = &log->entries[walk->at];
        uint32_t at = walk->at, part = 0u;
        if (!walk->join) {
            if (walk->choice && at <= walk->choice->from) walk->choice = NULL;
            if (entry->join) {
                walk->join = at;
                walk->apart = !entry->together;
                walk->together = walk->apart ? UINT32_MAX : entry->from;
                walk->choice = NULL;
                walk->at = at - 1u;
                continue;
            }
            walk->at = entry->before;
            if (entry->choice) {
                walk->choice = entry;
                continue;
            }
        } else {
            const CettaReadEntry *join = &log->entries[walk->join];
            if (at < walk->together) {
                walk->parts++;
                if (entry->together && !entry->cut) walk->together = entry->from;
            }
            part = walk->apart ? walk->parts : 0u;
            walk->at = at - 1u;
            if (at == join->from) {
                walk->at = join->before;
                walk->join = 0u;
            }
            if (entry->choice || !cetta_read_log_takes(join, entry)) continue;
        }
        if (entry->report && entry->report->observer == observer) {
            walk->entry = at;
            walk->part = part;
            return entry->report;
        }
    }
    return NULL;
}

#endif /* CETTA_READ_LOG_H */
