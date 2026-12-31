/* The table of terms remembers which terms were found to be formed, with
 * which sorts for the names of opened binders in them, and below binders of
 * which sorts.
 * Every question here is asked with the remembered answers and from scratch,
 * and both answers have to agree whatever was asked before. The terms are
 * made at random, mostly well-formed. The same body stands below binders of
 * different sorts. The terms are asked at several sorts, with
 * opened names at different sorts, under questions with different free
 * atoms, on two pages that give the same operations other sorts, with too
 * little work, and across collections that give the number of a dropped term
 * to another one.
 * The work of a check follows the number of different terms, also for terms
 * that stand in each other many times.
 * A text with more bytes than the table can count is no term. */
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_pool.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The other page has Nat and Bool exchanged. */
static const char *const declarations =
    "(native-binder lam)\n"
    "(telescope Zero (result \"Nat\"))\n"
    "(telescope True (result \"Bool\"))\n"
    "(telescope Suc (Pi \"Nat\" (n. (result \"Nat\"))))\n"
    "(telescope Not (Pi \"Bool\" (b. (result \"Bool\"))))\n"
    "(telescope Both (Pi \"Nat\" (n. (Pi \"Bool\" (b. (result \"Nat\"))))))\n"
    "(telescope Tag (Pi \"Nat\" (n. (result (Tagged n)))))\n"
    "(telescope Read (Pi \"Nat\" (n. (Pi (Tagged n) (t. (result \"Nat\"))))))\n"
    "(telescope Sum (Pi (Arrow \"Nat\" \"Nat\") (f. (result \"Nat\"))))\n"
    "(result-sort \"Nat\" \"Sort\")\n"
    "(telescope Tagged (Pi \"Nat\" (n. (result \"Sort\"))))\n"
    "(telescope At (Pi (Arrow \"Nat\" \"Sort\") (P. (Pi \"Nat\" (n. (Pi (@apply P n) (p. (result \"Nat\"))))))))\n"
    "(telescope Count (Pi (Arrow \"Bool\" \"Nat\") (f. (result \"Nat\"))))\n"
    "(telescope Block (Pi (Arrow (Multi \"Nat\") \"Nat\") (f. (result \"Nat\"))))\n"
    "(telescope Size (Pi (HashBag \"Nat\") (b. (result \"Nat\"))))\n"
    "(telescope next (result (Arrow \"Nat\" \"Nat\")))\n"
    "(result-sort Unit \"Nat\")\n"
    "(result-sort Twice \"Nat\")\n"
    "(congruence Twice 0 \"Nat\")\n"
    "(congruence Twice 1 \"Nat\")\n";
static const char *const literals = "(object-signature (Integer \"Nat\"))\n";

enum { PAGES = 2, NAMES = 4, SCOPES = 6, QUESTIONS = 4, DEEPEST = 6, BODIES = 8 };
enum { NAT, BOOL, STEP, TEST, BLOCK, BAG, TAGGED, UNKNOWN_STEP, SORTS };

typedef struct {
    TcTerms *terms;
    uint64_t random;
    TcTerm sort[SORTS];
    TcTerm family;         /* the sort of a function that gives a bag for a number */
    TcTerm bound[DEEPEST]; /* the sorts of the binders around, innermost last */
    uint32_t depth;
    bool literals;
    TcTerm name[NAMES];
    TcSortEntry scope[SCOPES][NAMES];
    size_t names[SCOPES];
    TcTerm question[QUESTIONS];
    TcTerm parameters;
    TcTerm body[BODIES]; /* those made last, for other binders to take */
    uint32_t bodies;
} Making;

static uint32_t choose(Making *m, uint32_t count) {
    m->random ^= m->random << 13;
    m->random ^= m->random >> 7;
    m->random ^= m->random << 17;
    return (uint32_t)((m->random >> 11) % count);
}

static TcTerm word(TcTerms *terms, const char *text) { return tc_symbol(terms, text, strlen(text)); }

static TcTerm form(TcTerms *terms, uint32_t count, TcTerm a, TcTerm b, TcTerm c) {
    const TcTerm items[] = {a, b, c};
    TcTerm made = tc_expression(terms, items, count);
    assert(made);
    return made;
}

static TcTerm applied(Making *m, const char *head, uint32_t count, TcTerm a, TcTerm b) {
    return form(m->terms, count + 1, word(m->terms, head), a, b);
}

/* With integer marks an integer head means the same binding. */
static TcTerm binding(Making *m, TcBinderTag tag, TcTerm a, TcTerm b) {
    const TcTerm items[] = {a, b};
    TcTerm made = choose(m, 2) ? tc_binding_form(m->terms, tag, items, b ? 2 : 1) :
                                 tc_binder_term(m->terms, tag, items, b ? 2 : 1);
    assert(made);
    return made;
}

static TcTerm free_atom(TcTerms *terms, TcTerm sort, const char *name) {
    return form(terms, 2, form(terms, 2, word(terms, "Free"), sort, 0), word(terms, name), 0);
}

static TcTerm make(Making *m, uint32_t sort, uint32_t fuel);

static TcTerm under(Making *m, uint32_t domain, uint32_t range, uint32_t fuel) {
    if (m->depth == DEEPEST) return word(m->terms, "next");
    if (m->bodies && !choose(m, 4)) /* its indices then mean the binders that are here */
        return binding(m, TC_BINDER_LAMBDA, m->body[choose(m, m->bodies < BODIES ? m->bodies : BODIES)], 0);
    m->bound[m->depth++] = m->sort[domain];
    TcTerm body = make(m, range, fuel);
    --m->depth;
    m->body[m->bodies++ % BODIES] = body;
    return binding(m, TC_BINDER_LAMBDA, body, 0);
}

static TcTerm leaf(Making *m, uint32_t sort) {
    TcTerms *terms = m->terms;
    if (m->depth && choose(m, 2))
        return binding(m, TC_BINDER_INDEX, tc_integer(terms, choose(m, m->depth + (choose(m, 8) ? 0u : 1u))), 0);
    if (m->literals && !choose(m, 4)) return tc_integer(terms, choose(m, 4));
    switch (choose(m, 6)) {
    case 0: return m->name[choose(m, NAMES)];
    case 1: return free_atom(terms, m->sort[choose(m, 8) ? sort : NAT], choose(m, 2) ? "w" : "v");
    case 2: if (!choose(m, 8)) return tc_unknown(terms, choose(m, 2)); /* fall through */
    default: return word(terms, sort == BOOL ? "True" : sort == STEP ? "next" : choose(m, 4) ? "Zero" : "Unit");
    }
}

/* A term at the sort, except that one part in twelve has another sort. */
static TcTerm make(Making *m, uint32_t sort, uint32_t fuel) {
    TcTerms *terms = m->terms;
    if (!choose(m, 12)) sort = choose(m, SORTS);
    if (sort == TAGGED) return applied(m, "Tag", 1, make(m, NAT, fuel ? fuel - 1 : 0), 0);
    if (!fuel) return leaf(m, sort);
    --fuel;
    switch (sort) {
    case BOOL: return choose(m, 2) ? applied(m, "Not", 1, make(m, BOOL, fuel), 0) : leaf(m, sort);
    case UNKNOWN_STEP:
    case STEP: return choose(m, 4) ? under(m, NAT, NAT, fuel) : leaf(m, sort);
    case TEST: return under(m, BOOL, NAT, fuel);
    case BLOCK: {
        TcTerm two = m->depth + 1 < DEEPEST ? 0 : word(terms, "next");
        if (!two) {
            m->bound[m->depth++] = m->sort[NAT];
            two = under(m, NAT, NAT, fuel);
            --m->depth;
            two = binding(m, TC_BINDER_LAMBDA, two, 0);
        }
        return applied(m, "@bind", 2, tc_integer(terms, choose(m, 8) ? 2 : 1), two);
    }
    case BAG: { /* the rest can be a bag that is not known. What a function gives is one if it is a parameter */
        if (choose(m, 3)) return form(terms, 3, m->sort[BAG], make(m, NAT, fuel), make(m, NAT, fuel));
        const char *name = choose(m, 2) ? "w" : "v";
        TcTerm rest = choose(m, 2) ? free_atom(terms, m->sort[BAG], name) :
            binding(m, TC_BINDER_APPLY, free_atom(terms, m->family, name), make(m, NAT, fuel));
        return form(terms, 3, m->sort[BAG], make(m, NAT, fuel), applied(m, "@rest", 1, rest, 0));
    }
    default: break;
    }
    switch (choose(m, 15)) {
    case 0: return leaf(m, sort);
    case 1: return applied(m, "Both", 2, make(m, NAT, fuel), make(m, BOOL, fuel));
    case 2: {
        TcTerm index = make(m, NAT, fuel);
        return applied(m, "Read", 2, index, choose(m, 6) ? applied(m, "Tag", 1, index, 0) : make(m, TAGGED, fuel));
    }
    case 3: return applied(m, "Sum", 1, make(m, STEP, fuel), 0);
    case 4: return applied(m, "Count", 1, make(m, TEST, fuel), 0);
    case 5: return applied(m, "Block", 1, make(m, BLOCK, fuel), 0);
    case 6: return applied(m, "Size", 1, make(m, BAG, fuel), 0);
    case 7: return applied(m, "Twice", 2, make(m, NAT, fuel), make(m, NAT, fuel));
    case 8: return binding(m, TC_BINDER_APPLY, make(m, STEP, fuel), make(m, NAT, fuel));
    case 9: /* the operand can be dropped, and still has to be formed */
        return binding(m, TC_BINDER_APPLY, under(m, BOOL, NAT, fuel), make(m, BOOL, fuel));
    case 10: {
        if (m->depth + 1 >= DEEPEST) return leaf(m, sort);
        m->bound[m->depth++] = m->sort[BOOL];
        TcTerm inner = under(m, NAT, NAT, fuel);
        --m->depth;
        TcTerm once = binding(m, TC_BINDER_APPLY, binding(m, TC_BINDER_LAMBDA, inner, 0), make(m, BOOL, fuel));
        return binding(m, TC_BINDER_APPLY, once, make(m, NAT, fuel));
    }
    case 11: { /* the first field at the second one is the sort of the last */
        bool tagged = choose(m, 2);
        TcTerm index = make(m, NAT, fuel);
        TcTerm family = tagged ? applied(m, "Tagged", 1, binding(m, TC_BINDER_INDEX, tc_integer(terms, 0), 0), 0) : m->sort[NAT];
        const TcTerm items[] = {word(terms, "At"), binding(m, TC_BINDER_LAMBDA, family, 0), index,
                                tagged == (choose(m, 6) != 0) ? applied(m, "Tag", 1, index, 0) : make(m, NAT, fuel)};
        TcTerm made = tc_expression(terms, items, 4);
        assert(made);
        return made;
    }
    default: return applied(m, "Suc", 1, make(m, NAT, fuel), 0);
    }
}

/* Everything here can be dropped by a collection and is made again. */
static void prepare(Making *m) {
    TcTerms *t = m->terms;
    m->bodies = 0;
    TcTerm nat = tc_string(t, "Nat", 3), boolean = tc_string(t, "Bool", 4), arrow = word(t, "Arrow");
    m->sort[NAT] = nat;
    m->sort[BOOL] = boolean;
    m->sort[STEP] = form(t, 3, arrow, nat, nat);
    m->sort[TEST] = form(t, 3, arrow, boolean, nat);
    m->sort[BLOCK] = form(t, 3, arrow, form(t, 2, word(t, "Multi"), nat, 0), nat);
    m->sort[BAG] = form(t, 2, word(t, "HashBag"), nat, 0);
    m->family = form(t, 3, word(t, "Pi"), nat, binding(m, TC_BINDER_LAMBDA, m->sort[BAG], 0));
    m->sort[TAGGED] = form(t, 2, word(t, "Tagged"), word(t, "Zero"), 0);
    m->sort[UNKNOWN_STEP] = form(t, 3, arrow, tc_unknown(t, 0), tc_unknown(t, 0));
    /* An opened binder is a name form or a private symbol. The last name
     * hides an operation of the pages wherever it is in scope. */
    TcTerm zero = tc_integer(t, 0), one = tc_integer(t, 1);
    m->name[0] = tc_binding_form(t, TC_BINDER_NAME, &zero, 1);
    m->name[1] = tc_binding_form(t, TC_BINDER_NAME, &one, 1);
    m->name[2] = tc_private_name(t);
    m->name[3] = word(t, "Unit");
    const TcTerm opened[SCOPES][NAMES] = {{0, 0, 0, 0}, {nat, boolean, nat, 0}, {boolean, nat, boolean, 0},
        {nat, nat, nat, 0}, {m->sort[STEP], boolean, m->sort[STEP], 0}, {nat, boolean, nat, boolean}};
    for (size_t i = 0; i < SCOPES; ++i) {
        m->names[i] = 0;
        for (size_t j = 0; j < NAMES; ++j)
            if (opened[i][j]) m->scope[i][m->names[i]++] = (TcSortEntry){m->name[j], opened[i][j]};
    }
    TcTerm w = free_atom(t, nat, "w"), v = free_atom(t, nat, "v"), truth = free_atom(t, boolean, "w");
    m->question[0] = word(t, "Zero");
    m->question[1] = w;
    m->question[2] = applied(m, "Both", 2, v, truth);
    m->question[3] = applied(m, "Twice", 2, w, v);
    m->parameters = applied(m, "parameters", 2, word(t, "w"), word(t, "u"));
}

typedef enum { FORMED_IN, INHABITANT, ENDPOINT, INFERRED, BOUND, FRESH, SCHEMATIC, WAYS } Way;
typedef struct {
    TcDecision answer;
    bool reduces;
    TcInferredScope names;
} Reply;

static Reply ask(Making *m, ProgramView view, bool remembered, Way way, TcTerm value, TcTerm sort,
                 TcOpenScope scope, TcTerm absent, uint64_t work) {
    Reply reply = {0};
    TcTerms *t = m->terms;
    if (!remembered) view.declarations = 0; /* declarations without a number leave nothing behind */
    switch (way) {
    case FORMED_IN: reply.answer = tc_formed_in(t, &view, value, sort, scope, &work); break;
    case INHABITANT: reply.answer = tc_inhabitant_formed(t, &view, value, sort, scope, &work); break;
    case ENDPOINT: reply.answer = tc_endpoint_formation(t, &view, value, sort, scope, &reply.reduces, &work); break;
    case INFERRED: reply.answer = tc_infer_formation(t, &view, value, sort, &reply.names, &work); break;
    case BOUND: /* a sequent gives its names their sorts, and then its terms are asked */
        reply.answer = TC_DECIDED_ADMITTED;
        for (size_t i = 0; i < scope.count && reply.answer == TC_DECIDED_ADMITTED; ++i)
            if (tc_binder_tag(t, scope.name[i].name) == TC_BINDER_NAME)
                reply.answer = tc_infer_formation(t, &view, scope.name[i].name, scope.name[i].sort, &reply.names, &work);
        if (reply.answer == TC_DECIDED_ADMITTED)
            reply.answer = tc_infer_formation(t, &view, value, sort, &reply.names, &work);
        break;
    case FRESH: reply.answer = tc_fresh_in(t, &view, absent, false, value, sort, scope, &work); break;
    default:
        view.proof_assumptions = form(t, 1, m->parameters, 0, 0);
        reply.answer = tc_endpoint_formation(t, &view, value, sort, scope, &reply.reduces, &work);
        break;
    }
    return reply;
}

static bool agree(const Reply *a, const Reply *b) {
    if (a->answer != b->answer || (a->answer == TC_DECIDED_ADMITTED && a->reduces != b->reduces)) return false;
    if (a->answer != TC_DECIDED_ADMITTED) return true;
    if (a->names.count != b->names.count) return false;
    for (size_t i = 0; i < a->names.count; ++i)
        if (a->names.entry[i].name != b->names.entry[i].name ||
            a->names.entry[i].sort != b->names.entry[i].sort) return false;
    return true;
}

static TcProgram *page(TcTerms *terms, bool exchanged, bool with_literals, TcDeclarations *read) {
    char text[4096];
    int length = snprintf(text, sizeof text, "%s%s", declarations, with_literals ? literals : "");
    assert(length > 0 && (size_t)length < sizeof text);
    char other[2 * sizeof text];
    size_t n = 0;
    for (const char *at = text; *at;) {
        bool nat = !strncmp(at, "\"Nat\"", 5), boolean = !strncmp(at, "\"Bool\"", 6);
        const char *put = exchanged && nat ? "\"Bool\"" : exchanged && boolean ? "\"Nat\"" : NULL;
        if (put) {
            memcpy(other + n, put, strlen(put));
            n += strlen(put);
            at += nat ? 5 : 6;
        } else other[n++] = *at++;
    }
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, other, n, read, &error);
    if (!program) fprintf(stderr, "FAIL: %zu:%zu: %s\n", error.line, error.column, error.message);
    assert(program);
    return program;
}

static bool random_terms(uint64_t seed, bool with_literals, bool integer_marks) {
    TcTerms *terms = tc_terms_new();
    TcDeclarations read[PAGES];
    TcProgram *program[PAGES];
    for (size_t i = 0; i < PAGES; ++i) program[i] = page(terms, i == 1, with_literals, &read[i]);
    terms->integer_marks = integer_marks;
    Making making = {.terms = terms, .literals = with_literals,
                     .random = seed * UINT64_C(0x9e3779b97f4a7c15) | 1}, *m = &making;
    size_t declared = terms->nodes;
    const uint64_t enough = UINT64_C(1) << 40;
    size_t admitted[WAYS] = {0}, refused[WAYS] = {0}, reducible = 0, unfinished = 0;
    bool agreed = true;
    for (unsigned generation = 0; agreed && generation < 60; ++generation) {
        prepare(m);
        TcTerm value = 0;
        uint32_t meant = 0;
        for (unsigned question = 0; agreed && question < 6000; ++question) {
            if (!(question & 3)) {
                meant = choose(m, 4) ? choose(m, SORTS) : BAG;
                value = make(m, meant, choose(m, 5));
            }
            TcTerm sort = m->sort[question & 2 ? choose(m, SORTS) : meant];
            size_t s = choose(m, SCOPES);
            TcOpenScope scope = {m->scope[s], m->names[s]};
            Way way = (Way)choose(m, WAYS);
            TcTerm absent = choose(m, 2) && scope.count ? m->name[choose(m, 3)] :
                                                          free_atom(terms, m->sort[NAT], "w");
            ProgramView view = tc_program_view(program[!choose(m, 4)]);
            view.question_input = m->question[choose(m, QUESTIONS)];
            view.reading_witness = choose(m, 2);
            Reply scratch = ask(m, view, false, way, value, sort, scope, absent, enough);
            if (!choose(m, 4)) {
                Reply hurried = ask(m, view, true, way, value, sort, scope, absent, choose(m, 12));
                agreed = hurried.answer == TC_DECIDED_INTERRUPTED || agree(&hurried, &scratch);
                unfinished += hurried.answer != scratch.answer;
                free(hurried.names.entry);
            }
            Reply remembered = ask(m, view, true, way, value, sort, scope, absent, enough);
            if (!agreed || !agree(&remembered, &scratch)) {
                agreed = false;
                fprintf(stderr, "FAIL: a remembered term changes an answer (way %d, scope %zu, from scratch %d, "
                                "remembered %d)\n", (int)way, s, (int)scratch.answer, (int)remembered.answer);
                tc_print(terms, value, stderr);
                fputs("\nat ", stderr);
                tc_print(terms, sort, stderr);
                fputc('\n', stderr);
            }
            admitted[way] += scratch.answer == TC_DECIDED_ADMITTED;
            refused[way] += scratch.answer == TC_DECIDED_DECLINED;
            reducible += scratch.answer == TC_DECIDED_ADMITTED && scratch.reduces;
            free(scratch.names.entry);
            free(remembered.names.entry);
        }
        /* The next terms get the numbers of these. */
        assert(tc_terms_collect(terms, declared, NULL, 0));
    }
    if (agreed) {
        for (size_t way = 0; way < WAYS; ++way) assert(admitted[way] > 200 && refused[way] > 200);
        assert(reducible > 200 && unfinished > 200);
    }
    for (size_t i = 0; i < PAGES; ++i) {
        tc_judgments_free(read[i].judgments);
        tc_program_free(program[i]);
    }
    tc_terms_free(terms);
    return agreed;
}

static TcDecision formed(TcTerms *terms, const TcProgram *program, TcTerm value, TcTerm sort, bool remembered) {
    ProgramView view = tc_program_view(program);
    uint64_t work = UINT64_C(1) << 40;
    if (!remembered) view.declarations = 0;
    return tc_formed_at(terms, &view, value, sort, &work);
}

static void check_collection_permissions(void) {
    TcTerms *terms = tc_terms_new();
    TcProgram *program = tc_program_new(terms);
    assert(program);
    TcTerm head = word(terms, "Together");
    TcContextPort once = {.head = head, .port = UINT32_MAX, .once = true};
    TcContextPort changed = once;
    changed.port = 0;
    assert(tc_program_add_context_port(program, changed) == TC_DECIDED_DECLINED);
    changed = once;
    changed.body = true;
    assert(tc_program_add_context_port(program, changed) == TC_DECIDED_DECLINED);
    changed = once;
    changed.equational = true;
    assert(tc_program_add_context_port(program, changed) == TC_DECIDED_DECLINED);
    assert(tc_program_add_context_port(program, once) == TC_DECIDED_ADMITTED);
    assert(tc_program_add_context_port(program, once) == TC_DECIDED_ADMITTED);
    changed = once;
    changed.once = false;
    assert(tc_program_add_context_port(program, changed) == TC_DECIDED_DECLINED);
    tc_program_free(program);
    tc_terms_free(terms);
}

/* Each of these declarations takes the sort away from a term that had it. */
static bool added_declarations(void) {
    enum { PORT, LAW, CONSTRUCTOR, LITERALS, KINDS };
    static const char *const text =
        "(native-binder lam)\n(telescope Zero (result \"Nat\"))\n(result-sort true \"Nat\")\n"
        "(result-sort Pair \"Nat\")\n(congruence Pair 0 \"Nat\")\n";
    for (int kind = 0; kind < KINDS; ++kind) {
        TcTerms *t = tc_terms_new();
        TcDeclarations read;
        TcSyntaxError error = {0};
        TcProgram *program = tc_read_program(t, text, strlen(text), &read, &error);
        assert(program);
        TcTerm nat = tc_string(t, "Nat", 3), boolean = tc_string(t, "Bool", 4), zero = word(t, "Zero");
        TcTerm pair = word(t, "Pair"), bag = form(t, 2, word(t, "HashBag"), nat, 0);
        TcTerm value = kind == CONSTRUCTOR ? form(t, 3, bag, zero, zero) :
                       kind == LITERALS ? word(t, "true") : form(t, 2, pair, zero, 0);
        TcTerm sort = kind == CONSTRUCTOR ? bag : nat;
        assert(formed(t, program, value, sort, false) == TC_DECIDED_ADMITTED);
        assert(formed(t, program, value, sort, true) == TC_DECIDED_ADMITTED);
        switch (kind) {
        case PORT:
            assert(tc_program_add_context_port(program, (TcContextPort){.head = pair, .port = 1, .equational = true,
                                                                        .sort = nat}) == TC_DECIDED_ADMITTED);
            break;
        case LAW:
            assert(tc_program_add_collection_law(program, (TcCollectionLaw){.head = pair, .rest = bag, .sort = boolean,
                                                                            .kind = TC_BAG}) == TC_DECIDED_ADMITTED);
            break;
        case CONSTRUCTOR:
            assert(tc_program_add_constructor(program, (TcConstructor){.head = bag, .dependent = true,
                       .type = form(t, 2, word(t, "result"), nat, 0)}) == TC_DECIDED_ADMITTED);
            break;
        default:
            assert(tc_program_declare_objects(program, form(t, 2, word(t, "object-signature"),
                                                            form(t, 2, word(t, "Bool"), boolean, 0), 0)));
            break;
        }
        TcDecision scratch = formed(t, program, value, sort, false);
        assert(scratch != TC_DECIDED_ADMITTED);
        bool agreed = formed(t, program, value, sort, true) == scratch;
        if (!agreed) fprintf(stderr, "FAIL: a term keeps the sort that added declarations took away (%d)\n", kind);
        tc_judgments_free(read.judgments);
        tc_program_free(program);
        tc_terms_free(t);
        if (!agreed) return false;
    }
    return true;
}

/* A page read after the last number has none. It has one declaration more
 * than the first page, so if the numbers started again it would have the
 * number of that page. The third page has no number either. */
static bool numbers_run_out(void) {
    TcTerms *t = tc_terms_new();
    TcDeclarations read[3];
    TcProgram *program[3];
    for (size_t i = 0; i < 3; ++i) {
        program[i] = page(t, i == 1, i == 1, &read[i]);
        t->declarations = UINT32_MAX;
    }
    TcTerm nat = tc_string(t, "Nat", 3), value = form(t, 2, word(t, "Suc"), word(t, "Zero"), 0);
    bool agreed = true;
    static const size_t asked[] = {0, 1, 2, 1};
    for (size_t i = 0; i < sizeof asked / sizeof *asked; ++i)
        agreed &= formed(t, program[asked[i]], value, nat, true) ==
                  (asked[i] == 1 ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED);
    if (!agreed) fputs("FAIL: a page without a number answers for another one\n", stderr);
    for (size_t i = 0; i < 3; ++i) {
        tc_judgments_free(read[i].judgments);
        tc_program_free(program[i]);
    }
    tc_terms_free(t);
    return agreed;
}

#if SIZE_MAX > UINT32_MAX
/* Four gigabytes and two bytes are not two bytes. Nothing reads what is not there. */
static bool long_texts(void) {
    static TcTerm (*const make[])(TcTerms *, const char *, size_t) = {tc_string, tc_symbol};
    bool agreed = true;
    for (size_t i = 0; i < sizeof make / sizeof *make; ++i) {
        TcTerms *t = tc_terms_new();
        agreed &= make[i](t, "ab", 2) && !make[i](t, "ab", (size_t)UINT32_MAX + 3);
        tc_terms_free(t);
    }
    if (!agreed) fputs("FAIL: a text that is too long is taken for a shorter one\n", stderr);
    return agreed;
}
#else
static bool long_texts(void) { return true; }
#endif

/* So many terms that a table of bounded size cannot keep all of them: first
 * terms with a sort, then as many without it. */
static bool many_terms(void) {
    enum { COUNT = 1 << 19 };
    TcTerms *t = tc_terms_new();
    TcDeclarations read;
    TcProgram *program = page(t, false, false, &read);
    TcTerm nat = tc_string(t, "Nat", 3), suc = word(t, "Suc"), both = word(t, "Both"), truth = word(t, "True");
    TcTerm *numeral = malloc((COUNT + 1) * sizeof *numeral);
    assert(numeral);
    numeral[0] = word(t, "Zero");
    bool agreed = true;
    for (size_t i = 0; agreed && i < COUNT; ++i) {
        numeral[i + 1] = form(t, 2, suc, numeral[i], 0);
        agreed = formed(t, program, numeral[i + 1], nat, true) == TC_DECIDED_ADMITTED;
    }
    for (size_t i = 0; agreed && i < COUNT; ++i)
        agreed = formed(t, program, form(t, 3, both, truth, numeral[i]), nat, true) == TC_DECIDED_DECLINED;
    if (!agreed) fputs("FAIL: a term answers for another one\n", stderr);
    free(numeral);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(t);
    return agreed;
}

/* A term with many names of opened binders, asked with each of them in turn
 * at another sort. */
static bool many_names(void) {
    enum { MOST = 200 };
    static const size_t counts[] = {3, 63, 64, 65, 66, 129, MOST};
    TcTerms *t = tc_terms_new();
    TcDeclarations read;
    TcProgram *program = page(t, false, false, &read);
    ProgramView view = tc_program_view(program);
    TcTerm nat = tc_string(t, "Nat", 3), boolean = tc_string(t, "Bool", 4), twice = word(t, "Twice");
    TcSortEntry scope[MOST];
    for (size_t i = 0; i < MOST; ++i) {
        TcTerm number = tc_integer(t, (int64_t)i);
        scope[i] = (TcSortEntry){tc_binding_form(t, TC_BINDER_NAME, &number, 1), nat};
    }
    bool agreed = true;
    for (size_t c = 0; c < sizeof counts / sizeof *counts; ++c) {
        TcTerm value = scope[0].name;
        for (size_t i = 1; i < counts[c]; ++i) value = form(t, 3, twice, value, scope[i].name);
        TcOpenScope open = {scope, counts[c]};
        for (size_t i = 0; agreed && i <= counts[c]; ++i) {
            uint64_t work = UINT64_C(1) << 40;
            agreed = tc_formed_in(t, &view, value, nat, open, &work) == TC_DECIDED_ADMITTED;
            if (i == counts[c]) break;
            scope[i].sort = boolean;
            agreed = agreed && tc_formed_in(t, &view, value, nat, open, &work) == TC_DECIDED_DECLINED;
            scope[i].sort = nat;
        }
    }
    if (!agreed) fputs("FAIL: a term with many names answers for other sorts of them\n", stderr);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(t);
    return agreed;
}

static TcTerm index_term(TcTerms *t, uint32_t rank) {
    TcTerm number = tc_integer(t, rank);
    return tc_binding_form(t, TC_BINDER_INDEX, &number, 1);
}

/* The body below one binder more, over numbers or over truth values. */
static TcTerm summed(TcTerms *t, bool numbers, TcTerm body) {
    return form(t, 2, word(t, numbers ? "Sum" : "Count"), tc_binding_form(t, TC_BINDER_LAMBDA, &body, 1), 0);
}

/* A body that needs a number at the binder of one rank, asked first below
 * binders over numbers alone, then with one of them over truth values, which
 * is refused exactly at that rank, and then below too few binders. */
static bool binders_around(void) {
    enum { DEEPEST_CHAIN = 70 };
    static const uint32_t ranks[] = {0, 1, 5, 31, 32, 33, 63, 64, 69};
    TcTerms *t = tc_terms_new();
    TcDeclarations read;
    TcProgram *program = page(t, false, false, &read);
    TcTerm nat = tc_string(t, "Nat", 3);
    bool agreed = true;
    for (size_t r = 0; agreed && r < sizeof ranks / sizeof *ranks; ++r) {
        TcTerm body = form(t, 2, word(t, "Suc"), index_term(t, ranks[r]), 0);
        for (uint32_t other = 0; agreed && other <= DEEPEST_CHAIN; ++other) {
            TcTerm value = body; /* no binder is another one when `other` is the largest */
            for (uint32_t i = 0; i < DEEPEST_CHAIN; ++i) value = summed(t, i != other, value);
            agreed = formed(t, program, value, nat, true) ==
                     (other == ranks[r] ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED);
        }
        TcTerm value = body;
        for (uint32_t i = 0; i < ranks[r]; ++i) value = summed(t, true, value);
        agreed = agreed && formed(t, program, value, nat, true) == TC_DECIDED_DECLINED;
    }
    if (!agreed) fputs("FAIL: a body answers below binders of other sorts\n", stderr);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(t);
    return agreed;
}

/* Graphs of n terms of which each contains the one before it twice. */
typedef enum { BELOW_A_BINDER, BELOW_TWO_BINDERS, WITH_NAMES, AN_OPERAND, IN_A_SPINE, AT_TWO_SORTS, GRAPHS } Graph;
enum { GRAPH_NAMES = 90 };

static TcTerm graph_term(TcTerms *t, Graph kind, uint32_t depth, const TcSortEntry *names) {
    TcTerm twice = word(t, "Twice"), zero = word(t, "Zero"), value;
    TcTerm index = index_term(t, 0);
    /* formed at any sort of the index: the operand is dropped */
    TcTerm dropped = tc_binding_form(t, TC_BINDER_LAMBDA, &zero, 1);
    dropped = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){dropped, index}, 2);
    TcTerm square = form(t, 3, twice, index, index), pair = form(t, 3, twice, index_term(t, 1), index);
    square = tc_binding_form(t, TC_BINDER_LAMBDA, &square, 1);
    pair = tc_binding_form(t, TC_BINDER_LAMBDA, &pair, 1);
    pair = tc_binding_form(t, TC_BINDER_LAMBDA, &pair, 1);
    switch (kind) {
    case BELOW_A_BINDER:
        value = index;
        for (uint32_t i = 0; i < depth; ++i) value = form(t, 3, twice, value, value);
        return summed(t, true, value);
    case BELOW_TWO_BINDERS:
        value = dropped;
        for (uint32_t i = 0; i < depth; ++i)
            value = form(t, 3, twice, dropped, form(t, 3, twice, summed(t, true, value), summed(t, false, value)));
        return summed(t, true, value);
    case WITH_NAMES:
        value = names[0].name;
        for (uint32_t i = 1; i < GRAPH_NAMES; ++i) value = form(t, 3, twice, value, names[i].name);
        for (uint32_t i = 0; i < depth; ++i) value = form(t, 3, twice, value, value);
        return value;
    case AN_OPERAND:
        value = zero;
        for (uint32_t i = 0; i < depth; ++i) value = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){square, value}, 2);
        return value;
    case IN_A_SPINE:
        value = zero;
        for (uint32_t i = 0; i < depth; ++i) {
            TcTerm once = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){pair, value}, 2);
            value = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){once, value}, 2);
        }
        return value;
    default: /* the same functions over numbers and over truth values */
        value = zero;
        for (uint32_t i = 0; i < depth; ++i)
            value = form(t, 3, twice, summed(t, true, value), summed(t, false, value));
        return value;
    }
}

/* The decision about a graph with so much work, in a table without notes. */
static TcDecision graph_formed(Graph kind, uint32_t depth, uint64_t work) {
    TcTerms *t = tc_terms_new();
    TcDeclarations read;
    TcProgram *program = page(t, false, false, &read);
    ProgramView view = tc_program_view(program);
    TcTerm nat = tc_string(t, "Nat", 3);
    TcSortEntry names[GRAPH_NAMES];
    for (size_t i = 0; i < GRAPH_NAMES; ++i) {
        TcTerm number = tc_integer(t, (int64_t)i);
        names[i] = (TcSortEntry){tc_binding_form(t, TC_BINDER_NAME, &number, 1), nat};
    }
    TcTerm value = graph_term(t, kind, depth, names);
    TcDecision answer = tc_formed_in(t, &view, value, nat, (TcOpenScope){names, GRAPH_NAMES}, &work);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(t);
    return answer;
}

static bool work_follows_the_terms(void) {
    enum { SMALL = 100, TIMES = 4 };
    for (Graph kind = 0; kind < GRAPHS; ++kind) {
        uint64_t work = 1;
        while (work < UINT64_C(1) << 20 && graph_formed(kind, SMALL, work) == TC_DECIDED_INTERRUPTED) work *= 2;
        if (graph_formed(kind, SMALL, work) != TC_DECIDED_ADMITTED ||
            graph_formed(kind, TIMES * SMALL, 2 * TIMES * work) != TC_DECIDED_ADMITTED) {
            fprintf(stderr, "FAIL: a check goes again through terms that stand in each other (graph %d)\n", (int)kind);
            return false;
        }
    }
    return true;
}

/* An argument chooses other random terms. */
int main(int argc, char **argv) {
    check_collection_permissions();
    uint64_t seed = argc > 1 ? strtoull(argv[1], NULL, 10) : 1;
    if (!added_declarations() || !numbers_run_out() || !long_texts() || !many_terms() || !many_names() ||
        !binders_around() || !work_follows_the_terms()) return 1;
    for (unsigned variant = 0; variant < 4; ++variant)
        if (!random_terms(seed + variant, variant & 1, variant & 2)) return 1;
    puts("PASS: a term that was found to be formed answers as it does from scratch");
    return 0;
}
