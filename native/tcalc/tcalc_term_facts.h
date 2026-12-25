#ifndef CETTA_TCALC_TERM_FACTS_H
#define CETTA_TCALC_TERM_FACTS_H

#include "tcalc_records.h"
#include <stdlib.h>
#include <string.h>

/* What a program has found out about the terms of its table (TcTermFact).
 * Each fact holds wherever the term occurs and whatever is asked, so all
 * questions about the program share it. A term without a fact is looked at,
 * and so is every term once memory is refused.
 *
 * A question pays for a known term what looking at it costs. How much work
 * it takes, and so where a budget ends, does not depend on earlier ones. */
enum { TC_NORMAL_BY_LAWS = 1, TC_NORMAL_WITH_CANCELLATION = 2 };
enum { TC_PLAIN_SYNTAX = 1, TC_OTHER_SYNTAX = 2 };

/* The facts that still hold, to be read and added to. What a question finds
 * out does not change the program, so a view of it keeps them as constant.
 * Declarations are only ever added. */
static inline TcTermFacts *tc_term_facts(const TcTerms *terms, const ProgramView *program) {
    TcTermFacts *facts = (TcTermFacts *)program->facts;
    if (!facts) return NULL;
    size_t declarations = program->ports + program->collections + program->constructors +
                          (program->object_signature != 0);
    if (facts->collection != terms->collections || facts->declarations != declarations ||
        facts->walk == UINT32_MAX) {
        facts->pages = 0;
        facts->collection = terms->collections;
        facts->declarations = declarations;
        facts->walk = 0;
    }
    return facts;
}

/* A page of an earlier time is not among those in use, or serves other terms. */
static inline TcTermFact *tc_term_fact(const TcTermFacts *facts, TcTerm term) {
    uint32_t number = term / TC_FACTS_PAGE;
    if (!facts || number >= facts->places) return NULL;
    uint32_t place = facts->place[number];
    return place < facts->pages && facts->page[place].number == number ?
        facts->page[place].fact + term % TC_FACTS_PAGE : NULL;
}

/* A place to write to, or null when memory is refused. It can move the
 * facts found so far. */
static inline TcTermFact *tc_new_term_fact(TcTermFacts *facts, TcTerm term) {
    TcTermFact *known = tc_term_fact(facts, term);
    if (known || !facts) return known;
    uint32_t number = term / TC_FACTS_PAGE;
    if (number >= facts->places) {
        size_t places = 2 * facts->places > number ? 2 * facts->places : (size_t)number + 1;
        uint32_t *place = realloc(facts->place, places * sizeof(*place));
        if (!place) return NULL;
        memset(place + facts->places, 0, (places - facts->places) * sizeof(*place));
        facts->place = place;
        facts->places = places;
    }
    if (facts->pages == facts->page_cap) {
        size_t capacity = facts->page_cap ? 2 * facts->page_cap : 1;
        TcFactsPage *page = realloc(facts->page, capacity * sizeof(*page));
        if (!page) return NULL;
        facts->page = page;
        facts->page_cap = capacity;
    }
    facts->place[number] = (uint32_t)facts->pages;
    TcFactsPage *page = facts->page + facts->pages++;
    memset(page, 0, sizeof(*page));
    page->number = number;
    return page->fact + term % TC_FACTS_PAGE;
}

#endif
