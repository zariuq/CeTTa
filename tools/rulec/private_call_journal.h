#ifndef PC_PRIVATE_CALL_JOURNAL_H
#define PC_PRIVATE_CALL_JOURNAL_H

#include "native/rule_components/rc_tcalc_binder.h"

#ifdef PC_ROOT_JOURNAL
typedef struct {
    TbTerm subject;
    TbTerm answer;
} PcJournalEntry;

typedef struct {
    TbCallTable *table;
    uint32_t mode;
    PcJournalEntry *entries;
    size_t size, capacity;
    bool failed;
} PcRootJournal;

extern _Thread_local PcRootJournal *pc_root_journal;

static inline void pc_record_root(TbCallTable *table, const TbCallEntry *entry, TbTerm answer) {
    PcRootJournal *journal = pc_root_journal;
    if (!journal || journal->failed) return;
    if (!journal->table) {
        journal->table = table;
        journal->mode = entry->mode;
    }
    if (journal->table != table || journal->mode != entry->mode || entry->arity != 1 || entry->context != TB_NONE) {
        journal->failed = true;
        return;
    }
    if (journal->size == journal->capacity) {
        if (journal->capacity > SIZE_MAX / 2u / sizeof(*journal->entries)) {
            journal->failed = true;
            return;
        }
        size_t capacity = journal->capacity ? 2 * journal->capacity : 32;
        PcJournalEntry *larger = realloc(journal->entries, capacity * sizeof(*larger));
        if (!larger) {
            journal->failed = true;
            return;
        }
        journal->entries = larger;
        journal->capacity = capacity;
    }
    journal->entries[journal->size++] = (PcJournalEntry){entry->inputs[0], answer};
}

static inline TbCallEntry *pc_record_request(TbCallTable *table, uint32_t mode, uint32_t arity,
                                           const TbTerm *inputs, TbTerm context) {
    size_t count = table->count;
    TbCallEntry *entry = tb_call_request(table, mode, arity, inputs, context);
    if (count != table->count) pc_record_root(table, entry, TB_NONE);
    return entry;
}

static inline void pc_record_yield(TbCallTable *table, TbCallEntry *entry, TbTerm answer) {
    uint32_t length = entry->answers.len;
    tb_call_yield(table, entry, answer);
    if (length != entry->answers.len) pc_record_root(table, entry, answer);
}
#endif

#ifdef PC_SCHEDULE_JOURNAL
typedef enum {
    PC_TABLE_OPEN, PC_CALL_NEW, PC_CALL_READ, PC_CALL_POLL, PC_CALL_DRAIN,
    PC_CALL_YIELD, PC_TABLE_FINISH, PC_WORK_TICK
} PcScheduleEventKind;

typedef struct {
    PcScheduleEventKind kind;
    size_t slot;
    uint32_t mode;
    TbTerm term;
    uint32_t count;
    TbTerm *terms;
} PcScheduleEvent;

typedef struct {
    PcScheduleEvent *events;
    size_t length, capacity;
    const TbCallTable **tables;
    size_t depth, table_capacity;
    bool failed;
} PcScheduleJournal;

extern _Thread_local PcScheduleJournal *pc_schedule_journal;

static inline void *pc_extend_array(void *old, size_t *capacity, size_t width) {
    if (*capacity > SIZE_MAX / 2u / width || 16u > SIZE_MAX / width) return NULL;
    size_t next = *capacity ? 2 * *capacity : 16;
    void *array = realloc(old, next * width);
    if (array) *capacity = next;
    return array;
}

static inline void pc_schedule_event(PcScheduleJournal *journal, PcScheduleEvent event, const TbTerm *terms) {
    if (journal->failed) return;
    if (journal->length == journal->capacity) {
        PcScheduleEvent *events = pc_extend_array(journal->events, &journal->capacity, sizeof(*events));
        if (!events) { journal->failed = true; return; }
        journal->events = events;
    }
    if (terms && event.count) {
        if (SIZE_MAX / event.count < sizeof(*terms)) { journal->failed = true; return; }
        event.terms = malloc((size_t)event.count * sizeof(*terms));
        if (!event.terms) { journal->failed = true; return; }
        memcpy(event.terms, terms, (size_t)event.count * sizeof(*terms));
    }
    journal->events[journal->length++] = event;
}

static inline bool pc_schedule_top(const PcScheduleJournal *journal, const TbCallTable *table) {
    return journal->depth && journal->tables[journal->depth - 1] == table;
}

static inline void pc_schedule_open(PcScheduleJournal *journal, const TbCallTable *table) {
    if (journal->failed || pc_schedule_top(journal, table)) return;
    for (size_t i = 0; i < journal->depth; ++i) {
        if (journal->tables[i] == table) { journal->failed = true; return; }
    }
    if (journal->depth == journal->table_capacity) {
        const TbCallTable **tables = pc_extend_array(journal->tables, &journal->table_capacity, sizeof(*tables));
        if (!tables) { journal->failed = true; return; }
        journal->tables = tables;
    }
    journal->tables[journal->depth++] = table;
    pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_TABLE_OPEN}, NULL);
}

static inline size_t pc_call_slot(PcScheduleJournal *journal, const TbCallTable *table, const TbCallEntry *entry) {
    if (pc_schedule_top(journal, table)) {
        for (size_t i = 0; i < table->count; ++i)
            if (table->entries[i] == entry) return i;
    }
    journal->failed = true;
    return 0;
}

static inline TbCallEntry *pc_schedule_request(TbCallTable *table, uint32_t mode, uint32_t arity,
                                             const TbTerm *inputs, TbTerm context) {
    size_t count = table->count;
#ifdef PC_ROOT_JOURNAL
    TbCallEntry *entry = pc_record_request(table, mode, arity, inputs, context);
#else
    TbCallEntry *entry = tb_call_request(table, mode, arity, inputs, context);
#endif
    PcScheduleJournal *journal = pc_schedule_journal;
    if (!journal || journal->failed) return entry;
    pc_schedule_open(journal, table);
    size_t slot = pc_call_slot(journal, table, entry);
    if (count != table->count) {
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_CALL_NEW, .slot = slot,
            .mode = mode, .term = context, .count = arity}, inputs);
    } else {
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_CALL_READ, .slot = slot,
            .count = entry->answers.len}, NULL);
    }
    return entry;
}

static inline TbCallEntry *pc_schedule_poll(TbCallTable *table) {
    TbCallEntry *entry = tb_call_poll(table);
    PcScheduleJournal *journal = pc_schedule_journal;
    if (!journal || journal->failed) return entry;
    if (!pc_schedule_top(journal, table)) { journal->failed = true; return entry; }
    if (entry) {
        size_t slot = pc_call_slot(journal, table, entry);
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_CALL_POLL, .slot = slot}, NULL);
    } else {
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_CALL_DRAIN}, NULL);
    }
    return entry;
}

static inline void pc_schedule_yield(TbCallTable *table, TbCallEntry *entry, TbTerm answer) {
    uint32_t length = entry->answers.len;
#ifdef PC_ROOT_JOURNAL
    pc_record_yield(table, entry, answer);
#else
    tb_call_yield(table, entry, answer);
#endif
    PcScheduleJournal *journal = pc_schedule_journal;
    if (journal && !journal->failed && length != entry->answers.len) {
        size_t slot = pc_call_slot(journal, table, entry);
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_CALL_YIELD, .slot = slot,
            .mode = entry->mode, .term = answer}, NULL);
    }
}

static inline TbList pc_schedule_finish(TbCallTable *table, TbCallEntry *root) {
    PcScheduleJournal *journal = pc_schedule_journal;
    if (journal && !journal->failed) {
        size_t slot = pc_call_slot(journal, table, root);
        pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_TABLE_FINISH, .slot = slot,
            .count = root->answers.len}, root->answers.items);
        if (!journal->failed) --journal->depth;
    }
    return tb_call_finish(table, root);
}

static inline bool pc_schedule_tick(TbStore *store) {
    bool allowed = tb_work_tick(store);
    PcScheduleJournal *journal = pc_schedule_journal;
    if (journal) pc_schedule_event(journal, (PcScheduleEvent){.kind = PC_WORK_TICK, .term = allowed}, NULL);
    return allowed;
}

#define tb_call_request pc_schedule_request
#define tb_call_poll pc_schedule_poll
#define tb_call_yield pc_schedule_yield
#define tb_call_finish pc_schedule_finish
#define tb_work_tick pc_schedule_tick

#elif defined(PC_ROOT_JOURNAL)
#define tb_call_request pc_record_request
#define tb_call_yield pc_record_yield
#endif

#endif
