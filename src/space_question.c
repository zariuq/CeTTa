#include "space_question.h"

#include "shared_transition.h"
#include "space_look.h"
#include "space_path_index.h"

#include <stdlib.h>
#include <string.h>

/* How many atoms of one head are read in turn before an index is asked. */
enum { QUESTION_READS = 8u };

typedef struct {
    const TermUniverse *universe;
    const SpaceQuestion *question;
    SpaceQuestionFit fit;
    void *context;
    bool any;
    AtomId *found;
    SpaceAnswer answer;
} Asking;

bool space_question_reads(const Space *space) {
    return space && space->native.universe && !space->source && !space->overlay_base &&
        space->match_backend.kind == SPACE_ENGINE_NATIVE && !space->native.decorations &&
        space_plan_plain_bag(space) && !space_has_dependencies(space) &&
        !atomic_load_explicit(&space->native.has_proof_image, memory_order_acquire) &&
        !cetta_look && !CETTA_COORDINATION_ACTIVE();
}

static bool question_number(const CettaTermHdr *header) {
    return header && header->tag == ATOM_GROUNDED &&
        (header->subtag == GV_INT || header->subtag == GV_FLOAT ||
         header->subtag == GV_BIGINT || header->subtag == GV_RATIONAL);
}

SpaceFit space_question_same(const TermUniverse *universe, AtomId a, AtomId b) {
    if (a == b)
        return SPACE_FIT_YES;
    const CettaTermHdr *x = tu_hdr(universe, a), *y = tu_hdr(universe, b);
    if (!x || !y || ((x->aux32 | y->aux32) & CETTA_TERM_HDR_HAS_VARS && x->tag == ATOM_EXPR))
        return SPACE_FIT_UNDECIDED;
    if (question_number(x) && question_number(y))
        return x->subtag == y->subtag && x->subtag != GV_FLOAT
            ? SPACE_FIT_NO : SPACE_FIT_UNDECIDED;
    if (x->tag != ATOM_EXPR || y->tag != ATOM_EXPR)
        return SPACE_FIT_NO;
    const uint32_t length = x->aux32 & CETTA_TERM_HDR_DATA_MASK;
    if (tu_hdr_is_carrier(universe, x) || tu_hdr_is_carrier(universe, y))
        return SPACE_FIT_UNDECIDED;
    if (length != (y->aux32 & CETTA_TERM_HDR_DATA_MASK))
        return SPACE_FIT_NO;
    SpaceFit same = SPACE_FIT_YES;
    for (uint32_t i = 0u; i < length; ++i) {
        SpaceFit part = space_question_same(universe, tu_child_from_header(universe, x, i),
                                            tu_child_from_header(universe, y, i));
        if (part == SPACE_FIT_NO)
            return SPACE_FIT_NO;
        if (part == SPACE_FIT_UNDECIDED)
            same = SPACE_FIT_UNDECIDED;
    }
    return same;
}

/* An integer or a symbol against a stored element. */
static inline SpaceFit question_plain(const TermUniverse *universe, const SpaceElement *element,
                                      AtomId stored) {
    const CettaTermHdr *header = tu_hdr(universe, stored);
    if (!header || header->tag == ATOM_VAR)
        return SPACE_FIT_UNDECIDED;
    if (element->state == SPACE_ELEMENT_INTEGER) {
        if (header->tag == ATOM_GROUNDED && header->subtag == GV_INT)
            return tu_int_from_header(header) == element->integer ? SPACE_FIT_YES : SPACE_FIT_NO;
        return question_number(header) ? SPACE_FIT_UNDECIDED : SPACE_FIT_NO;
    }
    return header->tag == ATOM_SYMBOL && header->sym_or_head == element->symbol
        ? SPACE_FIT_YES : SPACE_FIT_NO;
}

static inline bool question_is_plain(const SpaceElement *element) {
    return element->state == SPACE_ELEMENT_INTEGER || element->state == SPACE_ELEMENT_SYMBOL;
}

/* A known element against the stored one that has another id. */
static SpaceFit question_other(const TermUniverse *universe, const SpaceElement *element,
                               AtomId stored) {
    if (question_is_plain(element))
        return question_plain(universe, element, stored);
    const CettaTermHdr *header = tu_hdr(universe, stored);
    if (!header || header->tag == ATOM_VAR)
        return SPACE_FIT_UNDECIDED;
    if (element->state == SPACE_ELEMENT_KNOWN)
        return space_question_same(universe, element->id, stored);
    /* The value is nowhere in the universe, so it is equal to nothing here;
     * a number can still have an equal of another kind, alone or in a part. */
    const Atom *value = element->value;
    if (!value)
        return SPACE_FIT_UNDECIDED;
    if (value->kind == ATOM_EXPR && header->tag == ATOM_EXPR)
        return tu_hdr_is_carrier(universe, header) ||
                value->expr.len == (header->aux32 & CETTA_TERM_HDR_DATA_MASK)
            ? SPACE_FIT_UNDECIDED : SPACE_FIT_NO;
    if (value->kind != ATOM_GROUNDED || !question_number(header))
        return SPACE_FIT_NO;
    const bool number = value->ground.gkind == GV_INT || value->ground.gkind == GV_FLOAT ||
        value->ground.gkind == GV_BIGINT || value->ground.gkind == GV_RATIONAL;
    return number && ((GroundedKind)header->subtag != value->ground.gkind ||
                      header->subtag == GV_FLOAT)
        ? SPACE_FIT_UNDECIDED : SPACE_FIT_NO;
}

SpaceElement space_question_element(const TermUniverse *universe, Atom *value) {
    if (value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT)
        return (SpaceElement){.state = SPACE_ELEMENT_INTEGER, .integer = value->ground.ival};
    if (value->kind == ATOM_SYMBOL && atom_symbol_current_id(value) != SYMBOL_ID_NONE)
        return (SpaceElement){
            .state = SPACE_ELEMENT_SYMBOL, .symbol = atom_symbol_current_id(value)};
    AtomId id = term_universe_lookup_atom_id(universe, value);
    return (SpaceElement){
        .state = id != CETTA_ATOM_ID_NONE ? SPACE_ELEMENT_KNOWN : SPACE_ELEMENT_NOWHERE,
        .id = id,
        .value = value,
    };
}

SpaceFit space_question_is(const TermUniverse *universe, const SpaceElement *element,
                           AtomId id) {
    return element->state == SPACE_ELEMENT_KNOWN && element->id == id
        ? SPACE_FIT_YES : question_other(universe, element, id);
}

/* One more atom that has every known element.  True: read on. */
static bool question_take(Asking *asking, const AtomId *elements) {
    SpaceFit fit = asking->fit
        ? asking->fit(asking->context, asking->universe, elements) : SPACE_FIT_YES;
    if (fit == SPACE_FIT_NO)
        return true;
    if (fit == SPACE_FIT_UNDECIDED) {
        asking->answer = SPACE_ANSWER_UNDECIDED;
        return false;
    }
    if (asking->answer == SPACE_ANSWER_ONE) {
        asking->answer = SPACE_ANSWER_SEVERAL;
        return false;
    }
    asking->answer = SPACE_ANSWER_ONE;
    for (uint32_t i = 1u; i < asking->question->length; ++i)
        asking->found[i] = elements[i];
    return !asking->any;
}

static bool question_undecided(Asking *asking) {
    asking->answer = SPACE_ANSWER_UNDECIDED;
    return false;
}

/* The stored atom ID.  True: read on. */
static bool question_read(Asking *asking, AtomId id) {
    const TermUniverse *universe = asking->universe;
    const SpaceQuestion *question = asking->question;
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (!header) {
        /* The universe keeps the atom itself: a part of it is a space or the
         * like.  Its head can still say that it is not asked for. */
        const SymbolId head = tu_head_sym(universe, id);
        return tu_kind(universe, id) == ATOM_EXPR && head != SYMBOL_ID_NONE &&
                (head != question->head || tu_arity(universe, id) != question->length)
            ? true : question_undecided(asking);
    }
    if (header->tag == ATOM_VAR)
        return question_undecided(asking);
    if (header->tag != ATOM_EXPR)
        return true;
    const uint32_t length = header->aux32 & CETTA_TERM_HDR_DATA_MASK;
    if (header->sym_or_head != question->head) {
        if (header->sym_or_head != SYMBOL_ID_NONE || length == 0u)
            return true;
        /* No symbol heads it.  A variable there may be the head asked for, and
         * a carrier is not the expression that its record spells. */
        const CettaTermHdr *head = tu_hdr(universe, tu_child_from_header(universe, header, 0u));
        if (!head || tu_hdr_is_carrier(universe, header) ||
            (head->tag == ATOM_VAR && length == question->length))
            return question_undecided(asking);
        return true;
    }
    if (length != question->length)
        return true;
    AtomId elements[SPACE_QUESTION_LENGTH];
    SpaceFit fit = SPACE_FIT_YES;
    for (uint32_t i = 1u; i < length; ++i) {
        elements[i] = tu_child_from_header(universe, header, i);
        const SpaceElement *element = &question->elements[i];
        if (element->state == SPACE_ELEMENT_OPEN ||
            (element->state == SPACE_ELEMENT_KNOWN && element->id == elements[i]))
            continue;
        SpaceFit part = question_is_plain(element)
            ? question_plain(universe, element, elements[i])
            : question_other(universe, element, elements[i]);
        if (part == SPACE_FIT_NO)
            return true;
        if (part == SPACE_FIT_UNDECIDED)
            fit = SPACE_FIT_UNDECIDED;
    }
    if (fit == SPACE_FIT_UNDECIDED || (header->aux32 & CETTA_TERM_HDR_HAS_VARS))
        return question_undecided(asking);
    return question_take(asking, elements);
}

/* A fact of the relation, which has the known elements. */
static bool question_fact(void *context, const CettaDenseId *columns) {
    Asking *asking = context;
    AtomId elements[SPACE_QUESTION_LENGTH];
    for (uint32_t i = 1u; i < asking->question->length; ++i)
        elements[i] = (AtomId)columns[i - 1u];
    return question_take(asking, elements);
}

/* The relation keeps ground atoms that are equal only to themselves, so a
 * value that the universe does not hold is in none of its facts. */
static bool question_relation(Asking *asking, SpaceDenseForm form) {
    const SpaceQuestion *question = asking->question;
    CettaDenseId fixed[CETTA_TUPLE_MAX_ARITY];
    for (uint32_t i = 1u; i < question->length; ++i) {
        const SpaceElement *element = &question->elements[i];
        const AtomId id = element->state == SPACE_ELEMENT_INTEGER
            ? tu_lookup_int(asking->universe, element->integer)
            : element->state == SPACE_ELEMENT_SYMBOL
            ? term_universe_lookup_atom_id(asking->universe,
                                           atom_symbol_canonical(element->symbol))
            : element->id;
        if (element->state != SPACE_ELEMENT_OPEN && id == CETTA_ATOM_ID_NONE)
            return true;
        fixed[i - 1u] = element->state != SPACE_ELEMENT_OPEN ? id : CETTA_DENSE_ANY;
    }
    return space_dense_form_each(form, fixed, question_fact, asking);
}

static bool question_marked(const Space *space, CettaIndex slot) {
    return space->native.marked != 0u && slot < space->native.mark_occurrences &&
        ((space->native.marks[slot >> 6u] >> (slot & 63u)) & 1u) != 0u;
}

static AtomId question_occurrence(const Space *space, CettaIndex slot) {
    const uint32_t bits = space->native.atom_id_width_bits;
    return cetta_atom_id_storage_load_bits(space->native.atom_ids +
        (size_t)(space->native.start + slot) * (bits / 8u), bits);
}

/* What an index is asked about column I. */
static inline CettaSpacePostingRead question_key(const Space *space, const SpaceQuestion *question,
                                                 uint32_t i) {
    const SpaceElement *element = &question->elements[i];
    CettaSpacePostingRead read = {
        .head = question->head, .length = question->length, .column = i,
        .ceiling = space->native.len,
    };
    if (element->state == SPACE_ELEMENT_INTEGER) {
        read.form = CETTA_SPACE_POSTING_INTEGER;
        read.word = (uint64_t)element->integer;
    } else if (element->state == SPACE_ELEMENT_SYMBOL) {
        read.form = CETTA_SPACE_POSTING_SYMBOL;
        read.word = element->symbol;
    } else {
        read.key = element->value;
    }
    return read;
}

/* The few occurrences that column I's posting names, if it does.  False: not read. */
static inline bool question_few(Asking *asking, Space *space, uint32_t i) {
    const CettaSpacePostingRead read = question_key(space, asking->question, i);
    CettaIndex slots[QUESTION_READS];
    const uint32_t few = space_path_index_posting_few(space, &read, slots, QUESTION_READS);
    if (few == UINT32_MAX)
        return false;
    for (uint32_t k = 0u; k < few; ++k)
        if (!question_read(asking, question_occurrence(space, slots[k])))
            break;
    return true;
}

/* The occurrences that a known element's posting names: the shortest of them.
 * False where no element has one now. */
static bool question_postings(Asking *asking, Space *space) {
    const SpaceQuestion *question = asking->question;
    CettaSpacePostingCursor best = {0};
    bool found = false;
    for (uint32_t i = 1u; i < question->length; ++i) {
        CettaSpacePostingCursor posting;
        if (question->elements[i].state == SPACE_ELEMENT_OPEN)
            continue;
        if (question_few(asking, space, i))
            return true;
        const CettaSpacePostingRead read = question_key(space, question, i);
        if (space_path_index_posting_open(space, &read, &posting) &&
            (!found || posting.upper < best.upper)) {
            best = posting;
            found = true;
        }
    }
    if (!found)
        return false;
    while (best.lower != best.upper)
        if (!space_path_index_posting_clip(space, &best))
            return false;
    for (;;) {
        CettaIndex slot;
        switch (space_path_index_posting_next(space, &best, &slot)) {
        case CETTA_SPACE_POSTING_END:
            return true;
        case CETTA_SPACE_POSTING_ITEM:
            if (!question_read(asking, question_occurrence(space, slot)))
                return true;
            break;
        default:
            asking->answer = SPACE_ANSWER_NONE;
            return false;
        }
    }
}

static SpaceAnswer question_ask(Space *space, const SpaceQuestion *question,
                                bool any, SpaceQuestionFit fit, void *context,
                                AtomId *found);

SpaceAnswer space_question_ask(Space *space, const SpaceQuestion *question,
                               bool any, SpaceQuestionFit fit, void *context,
                               AtomId *found) {
    return space_question_reads(space)
        ? question_ask(space, question, any, fit, context, found) : SPACE_ANSWER_UNREAD;
}

SpaceQuestionWay space_question_way(const Space *space, const SpaceQuestion *question) {
    SpaceQuestionWay way = {.reads = space_question_reads(space)};
    if (!way.reads || space->native.dense_facts != 0u ||
        space->native.len <= MATCH_TRIE_THRESHOLD || question->length > SPACE_QUESTION_LENGTH)
        return way;
    for (uint32_t i = 1u; !way.column && i < question->length; ++i)
        if (question->elements[i].state != SPACE_ELEMENT_OPEN)
            way.column = i;
    return way;
}

SpaceAnswer space_question_ask_by(Space *space, SpaceQuestionWay way,
                                  const SpaceQuestion *question, bool any,
                                  SpaceQuestionFit fit, void *context, AtomId *found) {
    if (way.column) {
        Asking asking = {
            .universe = space->native.universe, .question = question, .fit = fit,
            .context = context, .any = any, .found = found, .answer = SPACE_ANSWER_NONE,
        };
        if (question_few(&asking, space, way.column))
            return asking.answer;
    }
    return way.reads ? question_ask(space, question, any, fit, context, found)
                     : SPACE_ANSWER_UNREAD;
}

static SpaceAnswer question_ask(Space *space, const SpaceQuestion *question,
                                bool any, SpaceQuestionFit fit, void *context,
                                AtomId *found) {
    if (question->length < 2u || question->length > SPACE_QUESTION_LENGTH)
        return SPACE_ANSWER_UNREAD;
    Asking asking = {
        .universe = space->native.universe, .question = question, .fit = fit,
        .context = context, .any = any, .found = found, .answer = SPACE_ANSWER_NONE,
    };
    if (space->native.dense_facts != 0u) {
        SpaceDenseForm form;
        if (space_dense_form(space, question->head, &form)) {
            if (form.arity + 1u == question->length && !question_relation(&asking, form))
                return asking.answer;
            if (space_dense_head_occurrences_absent(space, question->head))
                return asking.answer;
        } else if (space_dense_flat_reads(space, NULL) || space_dense_facts(space) != 0u) {
            /* Another head's facts, or facts of this one in a form that only a
             * cursor reads. */
            CettaSkeleton spine;
            if (space_dense_deep_spine(space, question->head, &spine))
                return SPACE_ANSWER_UNREAD;
        }
    }
    const CettaIndex length = space->native.len;
    if (length <= MATCH_TRIE_THRESHOLD) {
        for (CettaIndex slot = 0u; slot < length; ++slot)
            if (!question_marked(space, slot) &&
                !question_read(&asking, question_occurrence(space, slot)))
                break;
        return asking.answer;
    }
    const SpaceAnswer before = asking.answer;
    if (question_postings(&asking, space))
        return asking.answer;
    asking.answer = before;
    CettaSpaceHeadCursor heads;
    if (!space_head_index_open_key(space, question->head, question->length, &heads))
        return SPACE_ANSWER_UNREAD;
    CettaIndex slot;
    for (uint32_t reads = 0u; space_head_index_next(&heads, length,
             space->native.marked ? space->native.marks : NULL,
             space->native.mark_occurrences, &slot); ++reads) {
        if (reads == QUESTION_READS)
            return SPACE_ANSWER_UNREAD;
        if (!question_read(&asking, question_occurrence(space, slot)))
            break;
    }
    return asking.answer;
}

SpaceAnswer space_question_scan(Space *space, const SpaceQuestion *question,
                                Atom *pattern, Arena *arena,
                                SpaceMatchScanOrder order, bool any,
                                SpaceQuestionFit fit, void *context,
                                AtomId *found) {
    if (!space || question->length < 2u || question->length > SPACE_QUESTION_LENGTH)
        return SPACE_ANSWER_UNREAD;
    SpaceMatchScan scan;
    if (space_match_scan_open(&scan, space, arena, pattern, order, NULL) !=
            SPACE_MATCH_CURSOR_READY)
        return SPACE_ANSWER_UNREAD;
    Asking asking = {
        .universe = space_match_scan_universe(&scan), .question = question, .fit = fit,
        .context = context, .any = any, .found = found, .answer = SPACE_ANSWER_NONE,
    };
    bool read = !scan.reads_evidence && asking.universe == space->native.universe;
    while (read) {
        SpaceMatchScanOccurrence occurrence;
        SpaceMatchScanStep step = space_match_scan_next_occurrence(&scan, &occurrence);
        if (step == SPACE_MATCH_SCAN_END)
            break;
        read = step == SPACE_MATCH_SCAN_OCCURRENCE;
        if (read && !question_read(&asking, occurrence.id))
            break;
    }
    space_match_scan_release(&scan);
    return read ? asking.answer : SPACE_ANSWER_UNREAD;
}

void space_question_prepare(Space *space, Atom *pattern) {
    CettaIndex *slots = NULL, count = 0u;
    if (space_question_reads(space) && !space->native.marked &&
        space_path_index_lead_candidates(space, pattern, true, &slots, &count))
        free(slots);
}
