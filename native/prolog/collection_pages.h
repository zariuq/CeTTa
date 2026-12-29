#ifndef CETTA_PROLOG_COLLECTION_PAGES_H
#define CETTA_PROLOG_COLLECTION_PAGES_H

#include "internal.h"
#include "var_index.h"

/* A collection keeps variable positions and graph forwarding entries
 * in separate directories. Nearby coordinates in one frame share an
 * index entry. A page with a single value needs no array. The list
 * of pages belongs to the collection's recovery scope, expanded pages
 * to its scratch arena and the lookup index to the directory. */
enum { PL_PAGE_SLOTS = 64, PL_PAGE_HINTS = 8 };
typedef struct {
    VarId block;
    unsigned first;
    union {
        uintptr_t single;
        uintptr_t *many;
    };
} PlCollectionPage;
typedef struct {
    CettaVarIndex index;
    PlCollectionPage *pages;
    size_t count, room;
    uint32_t hints[PL_PAGE_HINTS];
} PlCollectionPages;

/* A slot is borrowed only until the next insertion. The shared index
 * and the recent positions both require the complete page key. The
 * extra one reserves the all-zero key, even outside a frame. */
static inline uintptr_t *pl_page_slot(Pl *p, PlCollectionPages *table, VarId id, bool create) {
    unsigned lane = id.base % PL_PAGE_SLOTS;
    id.base = 1u + id.base / PL_PAGE_SLOTS;
    uint32_t *hint = &table->hints[id.base % PL_PAGE_HINTS];
    size_t at = *hint;
    if (at >= table->count || !var_id_eq(table->pages[at].block, id)) {
        at = cetta_var_index_find_records(&table->index, table->pages, sizeof(*table->pages),
                                          table->count, id);
        if (at == SIZE_MAX) {
            if (!create)
                return NULL;
            if (table->count == UINT32_MAX)
                pl_exhausted();
            at = table->count;
            PUSH_TEMP(table->pages, table->count, table->room,
                      ((PlCollectionPage){.block = id, .first = lane, .single = 0}));
            if (!cetta_var_index_note_records(&table->index, table->pages, sizeof(*table->pages),
                                              table->count))
                pl_exhausted();
        }
        *hint = (uint32_t)at;
    }
    PlCollectionPage *page = &table->pages[at];
    if (page->first == lane)
        return &page->single;
    if (page->first != PL_PAGE_SLOTS) {
        if (!create)
            return NULL;
        uintptr_t *many = pl_alloc(&p->scratch, PL_PAGE_SLOTS * sizeof(*many));
        many[page->first] = page->single;
        page->first = PL_PAGE_SLOTS;
        page->many = many;
    }
    return page->many + lane;
}

static inline uintptr_t pl_page_read(Pl *p, PlCollectionPages *table, VarId id) {
    const uintptr_t *slot = pl_page_slot(p, table, id, false);
    return slot ? *slot : 0;
}

static inline void pl_release_pages(PlCollectionPages *table) {
    cetta_var_index_free(&table->index);
}

#endif
