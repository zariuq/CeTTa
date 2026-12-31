#include "kernel_value.h"

#include "eval.h"
#include "lower.h"
#include "seal.h"
#include "tcalc_syntax.h"
#include "tisa_x86.h"
#include "prepared_pure_native.h"

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

enum { FRAME, HEAP, STACK, END, PLACES };
static const char *const place_names[PLACES] = {"frame", "heap", "stack", "end"};

/* An expression is a record in the heap: the number of its parts, and then their words. In
 * front of it stands the term that it was made of, so whatever part of an argument an
 * answer is, it goes back as the term that it was. Zero stands there as long as there is
 * no such term, for a record that the program has made. */
typedef struct {
    uint64_t *words;
    size_t length, capacity;
    const Atom **others;            /* terms that have no word of their own, by their number */
    size_t other_count, other_capacity;
} Terms;

/* The memory of a call. A kernel keeps one for the next call, unless it has become large. */
typedef struct {
    uint64_t *frame, *stack;
    size_t stack_words;
    Terms terms;
    uint64_t end;             /* of the records, for a program that makes some */
} Memory;

/* What somebody has said of the program for which a kernel was made. */
typedef struct Look {
    SpaceTheoryVersion program;
    SymbolId function;
    bool holds;
    struct Look *before;
} Look;

typedef struct {
    atomic_size_t references;
    _Atomic(Memory *) spare;
    _Atomic(Look *) look;     /* the last one, or none */
    atomic_ulong looks, used, missed;   /* in a short time; and since the last one the calls that ran, and those that did not */
    TcIsaProgram entry;       /* what it asks of its regions */
    int region[PLACES];       /* which of them has this name, or -1 */
    uint32_t count;           /* of its arguments */
    bool by_turns;            /* what it stops with are its arguments for another turn */
    bool *terms;              /* whether each is a term */
    bool answers_term;
    TcIsaX86 native;
} Kernel;

static CettaSealBrandCell brand_cell = CETTA_SEAL_BRAND_CELL_INIT("word-kernel");
static const char kernel_kind;

static void memory_free(Memory *m) {
    if (!m) return;
    free(m->frame);
    free(m->stack);
    free(m->terms.words);
    free(m->terms.others);
    free(m);
}

static void kernel_retain(void *p) {
    if (atomic_fetch_add(&((Kernel *)p)->references, 1) == SIZE_MAX) abort();
}

static void kernel_release(void *p) {
    Kernel *kernel = p;
    if (atomic_fetch_sub(&kernel->references, 1) != 1) return;
    memory_free(atomic_load(&kernel->spare));
    for (Look *look = atomic_load(&kernel->look); look;) {
        Look *before = look->before;
        free(look);
        look = before;
    }
    tisa_x86_free(&kernel->native);
    free(kernel->terms);
    free(kernel);
}

/* The one closed atom that the program comes to. */
static bool closed_atom(TcProgram *program, const TcDeclarations *d, TcOutcomes **result, TcTerm *atom) {
    TcInterpretation how = {.step = TC_STEP_UNIQUE, .budget = d->has_budget ? d->budget : UINT64_MAX};
    TcOutcomes *r = *result = tc_explore(program, &how);
    size_t count = 0;
    const TcTerm *atoms = r && tc_outcomes_finished(r) && tc_outcomes_complete_memory(r) && !tc_outcomes_ambiguous(r) &&
        !tc_outcomes_cyclic(r) && !tc_outcomes_decider_failed(r) && !tc_outcomes_shortcuts_disagreed(r) &&
        tc_outcomes_count(r) == 1 ? tc_outcome_atoms(r, 0, &count) : NULL;
    if (count == 1) *atom = atoms[0];
    return count == 1;
}

static bool load(const char *text, size_t length, Kernel *kernel, char *error, size_t capacity) {
    TcTerms *terms = tc_terms_new();
    TcDeclarations d = {0};
    TcSyntaxError where = {0};
    TcProgram *program = terms ? tc_read_program(terms, text, length, &d, &where) : NULL;
    TcOutcomes *result = NULL;
    TcWordImage words = {0};
    TcTerm atom;
    bool ok = false;
    if (!terms || (!program && !where.line)) snprintf(error, capacity, "out of memory");
    else if (!program) snprintf(error, capacity, "%zu:%zu: %s", where.line, where.column, where.message);
    else if (!closed_atom(program, &d, &result, &atom)) snprintf(error, capacity, "a kernel is one closed term");
    else if (tc_words_lower(terms, atom, &words, error, capacity)) {
        ok = tisa_x86_compile(&words.program, &kernel->native, error, capacity);
        kernel->entry = words.program;
        kernel->entry.root = NULL;
        unsigned known = 0;
        for (int k = 0; k < PLACES; ++k) {
            kernel->region[k] = -1;
            for (unsigned j = 0; j < words.program.nregions; ++j) {
                size_t n;
                const char *name = tc_bytes(terms, words.names[j], &n);
                if (n == strlen(place_names[k]) && !memcmp(name, place_names[k], n)) kernel->region[k] = (int)j, ++known;
            }
        }
        if (ok && (known != words.program.nregions || kernel->region[FRAME] < 0)) {
            snprintf(error, capacity, "a kernel has a frame, and may have a heap with its end, and a stack");
            ok = false;
        }
        tc_words_free(&words);
    }
    tc_outcomes_free(result);
    tc_judgments_free(d.judgments);
    free(d.region);
    tc_program_free(program);
    tc_terms_free(terms);
    return ok;
}

static bool kinds_of(const Atom *kinds, Kernel *kernel) {
    if (kinds->kind != ATOM_EXPR || kinds->expr.len < 2u) return false;
    kernel->count = (uint32_t)kinds->expr.len - 2u;
    kernel->by_turns = atom_is_symbol(kinds->expr.elems[0], "Turns");
    if (!kernel->by_turns && !atom_is_symbol(kinds->expr.elems[0], "Whole")) return false;
    kernel->terms = calloc(kinds->expr.len, sizeof *kernel->terms);
    for (uint32_t i = 0; kernel->terms && i <= kernel->count; ++i) {
        const bool term = atom_is_symbol(kinds->expr.elems[i + 1u], "Term");
        if (!term && !atom_is_symbol(kinds->expr.elems[i + 1u], "Whole")) return false;
        if (i) kernel->terms[i - 1u] = term; else kernel->answers_term = term;
    }
    return kernel->terms != NULL;
}

Atom *cetta_word_kernel(Arena *a, const char *text, size_t length, const Atom *kinds, char *error, size_t capacity) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell, NULL), *capsule = NULL;
    Kernel *kernel = brand ? calloc(1, sizeof *kernel) : NULL;
    if (!kernel) {
        snprintf(error, capacity, "out of memory");
        return NULL;
    }
    atomic_init(&kernel->references, 1);
    Atom *out = NULL;
    if (!kinds_of(kinds, kernel)) snprintf(error, capacity, "a kernel needs to know how it stops, and the kind of its answer and of each argument");
    else if (load(text, length, kernel, error, capacity)) {
        CettaSealNativePayload payload = {&kernel_kind, kernel, kernel_retain, kernel_release};
        if (cetta_seal_native(brand, &payload, &capsule) == CETTA_SEAL_OK) {
            out = cetta_seal_object_atom(a, capsule);
            cetta_seal_release(capsule);
        }
        if (!out) snprintf(error, capacity, "out of memory");
    }
    kernel_release(kernel);
    return out;
}

/* ---- terms and their words ---- */

static bool grow(void **items, size_t *capacity, size_t wanted, size_t size) {
    if (wanted <= *capacity) return true;
    const size_t more = wanted > SIZE_MAX / size / 2u ? 0u : wanted < 64u ? 128u : 2u * wanted;
    void *moved = more ? realloc(*items, more * size) : NULL;
    if (!moved) return false;
    *items = moved;
    *capacity = more;
    return true;
}

static bool plain_word(const Atom *x, uint64_t *word) {
    if (x->kind == ATOM_SYMBOL) {
        const SymbolId id = atom_symbol_current_id(x);
        *word = ppn_word_from_symbol(id != SYMBOL_ID_NONE ? id : atom_symbol_register_id(x));
    }
    else if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_BOOL) *word = ppn_word_from_bool(x->ground.bval);
    else return atom_is_plain_integer(x) && ppn_word_from_int(x->ground.ival, word);
    return true;
}

Atom *cetta_term_word(Arena *a, const Atom *term) {
    uint64_t word;
    if (!plain_word(term, &word)) return NULL;
    return term->kind == ATOM_GROUNDED && term->ground.gkind != GV_BOOL ? atom_int(a, (int64_t)word)
        : word <= INT64_MAX ? atom_int(a, (int64_t)word) : NULL;
}

/* The word of a term that is no expression. A program looks at none of the others: they are
 * no name, no number and no expression. */
static bool single_word(Terms *t, const Atom *x, uint64_t *word) {
    if (plain_word(x, word)) return true;
    if (!grow((void **)&t->others, &t->other_capacity, t->other_count + 1u, sizeof *t->others)) return false;
    t->others[t->other_count] = x;
    *word = (uint64_t)t->other_count++ << 3 | 7u;
    return true;
}

/* The word of X, with its expressions at the end of the heap, wholes before parts. */
static bool term_word(Terms *t, const Atom *x, uint64_t *out) {
    typedef struct { const Atom *whole; size_t at; } Open;
    if (x->kind != ATOM_EXPR) return single_word(t, x, out);
    Open *open = NULL;
    size_t depth = 0, room = 0, at = 0;             /* where the word of X goes: 0 is OUT */
    bool ok = true;
    for (;;) {
        const size_t place = t->length + 1u, count = x->expr.len;
        ok = count < SIZE_MAX / 16u && grow((void **)&t->words, &t->capacity, place + 1u + count, 8u);
        if (!ok) break;
        uint64_t *record = t->words + place;
        const uint64_t word = (uint64_t)place << 3 | 3u;
        record[-1] = (uint64_t)(uintptr_t)x;
        record[0] = count;
        t->length = place + 1u + count;
        if (at) t->words[at] = word; else *out = word;
        const Atom *next = NULL;
        for (size_t i = 0; ok && i < count; ++i) {
            const Atom *part = x->expr.elems[i];
            if (part->kind != ATOM_EXPR) { ok = single_word(t, part, &record[1u + i]); continue; }
            if (next && (ok = grow((void **)&open, &room, depth + 1u, sizeof *open))) open[depth++] = (Open){next, at};
            next = part;
            at = place + 1u + i;
        }
        if (!ok || (!next && !depth)) break;
        if (!next) { next = open[--depth].whole; at = open[depth].at; }
        x = next;
    }
    free(open);
    return ok;
}

/* The term of a word, if it has one already. */
static Atom *known_atom(Arena *a, const Terms *t, uint64_t word) {
    if (ppn_word_is_int(word)) return atom_int(a, ppn_word_int(word));
    if (ppn_word_is_symbol(word)) return atom_symbol_canonical(ppn_word_symbol(word));
    if (ppn_word_is_bool(word)) return atom_bool(a, ppn_word_bool(word));
    return ppn_word_is_expression(word) ? (Atom *)(uintptr_t)t->words[(word >> 3) - 1u] : (Atom *)t->others[word >> 3];
}

/* The term of a word, or NULL without memory. A record that the program made becomes a term
 * after its parts, and keeps it in front, so what is shared stays shared. */
static Atom *term_atom(Arena *a, Terms *t, uint64_t word) {
    typedef struct { size_t place; uint64_t next; } Open;
    Atom *known = known_atom(a, t, word);
    if (known) return known;
    Open *open = NULL;
    size_t depth = 0, room = 0;
    for (size_t place = word >> 3;;) {
        if (!grow((void **)&open, &room, depth + 1u, sizeof *open)) break;
        open[depth++] = (Open){place, 0u};
        while (depth) {
            Open *top = &open[depth - 1u];
            uint64_t *record = t->words + top->place;
            const uint64_t count = record[0];
            for (; top->next < count; ++top->next) {
                const uint64_t part = record[1u + top->next];
                if (ppn_word_is_expression(part) && !t->words[(part >> 3) - 1u]) { place = part >> 3; break; }
            }
            if (top->next < count) break;
            Atom **items = arena_alloc(a, sizeof(Atom *) * (count ? count : 1u));
            for (uint64_t i = 0; i < count; ++i) items[i] = known_atom(a, t, record[1u + i]);
            record[-1] = (uint64_t)(uintptr_t)atom_expr(a, items, (CettaExprLen)count);
            --depth;
        }
        if (!depth) break;
    }
    free(open);
    return known_atom(a, t, word);
}

/* ---- calls ---- */

/* A run between two looks at whether the program is still wanted; the words of a stack at
 * first, and the room for new records; how many words a kernel keeps between two calls; and
 * how many words of records it makes at most, before the language does all of it, which
 * throws away what nobody needs. */
enum { TURNS = 1u << 24, STACK_WORDS = 1u << 12, KEPT_WORDS = 1u << 15, MOST_WORDS = 1u << 27 };

/* A call costs about as much as this many turns, and more for each word of its terms. A
 * program that stops earlier is not called again for the rest: the language goes on. So a
 * call that has to be given up now and then costs at most twice what it had to. */
enum { WORTH_A_CALL = 1000 };

typedef struct {
    const Kernel *kernel;
    Memory *memory;
    size_t frame_words;       /* behind them stand the arguments, for a call that begins anew */
    TcIsaRuntimeFrame entry;
    TcIsaLayout known;
} Activation;

static Memory *memory_for(Kernel *kernel, size_t frame_words) {
    Memory *m = atomic_exchange(&kernel->spare, NULL);
    if (m) {
        m->terms.length = m->terms.other_count = 0u;
        return m;
    }
    const bool stacked = kernel->region[STACK] >= 0;
    m = calloc(1, sizeof *m);
    if (!m) return NULL;
    m->frame = calloc(frame_words + kernel->count, 8u);
    m->stack = stacked ? malloc(8u * STACK_WORDS) : NULL;
    m->stack_words = stacked ? STACK_WORDS : 0u;
    if (m->frame && (m->stack || !stacked)) return m;
    memory_free(m);
    return NULL;
}

static void memory_return(Kernel *kernel, Memory *m) {
    if (m && m->stack_words + m->terms.capacity + m->terms.other_capacity <= KEPT_WORDS)
        m = atomic_exchange(&kernel->spare, m);
    memory_free(m);
}

static void region(TcIsaRuntimeFrame *entry, int number, uint64_t *words, size_t length) {
    if (number < 0) return;
    (&entry->s0_ptr)[2 * number] = (uint64_t)(uintptr_t)words;
    (&entry->s0_ptr)[2 * number + 1] = 8u * length;
}

static TcIsaOutcome run(Activation *on, uint64_t turns) {
    const Kernel *kernel = on->kernel;
    Memory *m = on->memory;
    uint64_t regs[TISA_NUM_VREGS] = {0};
    region(&on->entry, kernel->region[FRAME], m->frame, on->frame_words);
    region(&on->entry, kernel->region[HEAP], m->terms.words, kernel->region[END] < 0 ? m->terms.length : m->terms.capacity);
    region(&on->entry, kernel->region[STACK], m->stack, m->stack_words);
    region(&on->entry, kernel->region[END], &m->end, 1u);
    on->entry.fuel_budget = turns;
    on->entry.fuel_used = on->entry.ret_val = 0u;
    regs[0] = (uint64_t)(uintptr_t)&on->entry;
    return tisa_x86_run_again(&kernel->entry, &kernel->native, &on->entry, regs, &on->known);
}

static void begins(Activation *on) {
    const uint32_t count = on->kernel->count;
    uint64_t *frame = on->memory->frame;
    on->memory->end = on->memory->terms.length;
    memcpy(frame, frame + on->frame_words, 8u * count);
    memset(frame + count, 0, 8u * (on->frame_words - count));
}

static Atom *value_atom(Arena *a, const Activation *on, uint64_t word, bool term) {
    return term ? term_atom(a, &on->memory->terms, word) : atom_int(a, (int64_t)word);
}

/* The arguments as words. What is no whole number for a parameter that is one, or no
 * closed term, is the language's: then HERE becomes false. */
static bool arguments_in(Activation *on, const Atom *arguments, bool *here) {
    uint64_t *given = on->memory->frame + on->frame_words;
    for (uint32_t i = 0; *here && i < on->kernel->count; ++i) {
        const Atom *x = arguments->expr.elems[i];
        if (on->kernel->terms[i]) { if (!term_word(&on->memory->terms, x, &given[i])) return false; }
        else if (atom_is_plain_integer(x)) given[i] = (uint64_t)x->ground.ival;
        else *here = false;
    }
    Terms *t = &on->memory->terms;
    return on->kernel->region[END] < 0 || grow((void **)&t->words, &t->capacity, t->length + STACK_WORDS, 8u);
}

/* What the language is to go on with: the function with these arguments. */
static Atom *turn_atom(Arena *a, const Activation *on, bool worth) {
    const uint32_t count = on->kernel->count;
    Atom **items = arena_alloc(a, sizeof(Atom *) * (count ? count : 1u));
    for (uint32_t i = 0; i < count; ++i)
        if (!(items[i] = value_atom(a, on, on->memory->frame[i], on->kernel->terms[i]))) return NULL;
    return atom_expr2(a, atom_symbol(a, worth ? "Turn" : "Rest"), atom_expr(a, items, count));
}

static Kernel *kernel_of(const Atom *value, char *error, size_t capacity) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell, NULL);
    void *opened = NULL;
    if (brand && cetta_seal_unseal_native(brand, cetta_seal_atom_object(value), &kernel_kind, &opened) == CETTA_SEAL_OK) return opened;
    snprintf(error, capacity, "this is no kernel");
    return NULL;
}

/* A number that is another one after every change of the program: both only grow. */
static uint64_t stamp(SpaceTheoryVersion program) { return program.theory_revision + program.base_dependency_epoch; }

bool cetta_word_kernel_holds(Space *space, const Atom *value, const Atom *function, bool holds, const Atom *since,
                             char *error, size_t capacity) {
    Kernel *kernel = kernel_of(value, error, capacity);
    if (kernel && function->kind != ATOM_SYMBOL) {
        snprintf(error, capacity, "a function has a name");
        return false;
    }
    if (!kernel) return false;
    const SpaceTheoryVersion program = space_theory_version(space);
    if (atom_is_plain_integer(since) && (uint64_t)since->ground.ival != stamp(program)) return true;
    Look *look = malloc(sizeof *look);
    if (!look) {
        snprintf(error, capacity, "out of memory");
        return false;
    }
    *look = (Look){.program = program, .function = atom_symbol_register_id(function), .holds = holds};
    const bool often = atomic_exchange(&kernel->used, 0u) < WORTH_A_CALL;
    if (!atomic_load(&kernel->look)) {}
    else if (often) atomic_fetch_add(&kernel->looks, 1u); else atomic_store(&kernel->looks, 0u);
    atomic_store(&kernel->missed, 0u);
    look->before = atomic_load(&kernel->look);
    while (!atomic_compare_exchange_weak(&kernel->look, &look->before, look)) {}
    return true;
}

/* What a call is answered without a run, or NULL. A program that changes all the time is not
 * looked at all the time: the calls that go by before the next look double. */
static const char *not_now(Kernel *kernel, Space *space) {
    const Look *look = atomic_load(&kernel->look);
    if (!look) return NULL;
    if (look->program.space == space && space_theory_version_is_current(look->program)) {
        if (look->holds) {
            atomic_fetch_add(&kernel->used, 1u);
            return NULL;
        }
    } else {
        const unsigned long looks = atomic_load(&kernel->looks), missed = atomic_fetch_add(&kernel->missed, 1u);
        if (missed + 1u >= 1ul << (looks < 24u ? looks : 24u)) return "Stale";
    }
    return space_head_has_single_equation(space, look->function) ? "Rest" : "Turn";
}

bool cetta_word_kernel_call(Arena *a, Space *space, const Atom *value, const Atom *arguments, CettaCallOutcome *out,
                            char *error, size_t capacity) {
    Kernel *kernel = kernel_of(value, error, capacity);
    if (!kernel) return false;
    Activation on = {.kernel = kernel, .frame_words = kernel->entry.regions[kernel->region[FRAME]].min_byte_len / 8u};
    if (arguments->kind != ATOM_EXPR || arguments->expr.len != kernel->count || kernel->count > on.frame_words) {
        snprintf(error, capacity, "the kernel takes %u arguments", kernel->count);
        return false;
    }
    const uint64_t before = stamp(space_theory_version(space));
    const char *instead = not_now(kernel, space);
    if (instead) {
        Atom *name = atom_symbol(a, instead);
        *out = cetta_call_completed_value(strcmp(instead, "Stale") ? atom_expr2(a, name, (Atom *)arguments)
                                          : atom_expr3(a, name, (Atom *)arguments, atom_int(a, (int64_t)before)));
        return true;
    }
    Atom *answer = NULL;
    bool stopped = false, here = eval_current_effective_fuel_limit() < 0 && !atom_has_vars(arguments);
    on.memory = memory_for(kernel, on.frame_words);
    bool ready = on.memory && arguments_in(&on, arguments, &here);
    uint64_t turns = 0u, brought = ready ? on.memory->terms.length : 0u;
    if (ready && here) begins(&on);
    while (ready && here && !answer && !stopped) {
        /* What the frame has now is where a turn that is handed back is looked for. */
        const TcIsaOutcome outcome = run(&on, TURNS);
        const uint64_t used = on.entry.fuel_used;
        turns += used;
        const bool fired = outcome == TISA_OUTCOME_FIRED;
        Memory *m = on.memory;
        if (fired && on.entry.ret_val == 0u) {
            Atom *known = value_atom(a, &on, m->frame[0], kernel->answers_term);
            if (!(ready = known != NULL)) break;
            answer = atom_expr2(a, atom_symbol(a, "Answer"), known);
        } else if (fired && on.entry.ret_val == 1u)
            stopped = eval_native_interrupted();
        else if (m->stack && outcome == TISA_OUTCOME_INVALID_INPUT) {
            /* The stack is full. Nothing has happened outside of it, so the call begins anew. */
            uint64_t *more = m->stack_words <= SIZE_MAX / 32u ? realloc(m->stack, 32u * m->stack_words) : NULL;
            if (!(ready = more != NULL)) break;
            m->stack = more;
            m->stack_words *= 4u;
            on.known = (TcIsaLayout){0};
            begins(&on);
        } else if (fired && on.entry.ret_val == 3u) {
            /* The heap is full. Its records are found by their places, so it can move. */
            if (m->terms.capacity > MOST_WORDS / 4u) here = false;
            else if (!(ready = grow((void **)&m->terms.words, &m->terms.capacity, 2u * m->terms.capacity, 8u))) break;
            else {
                on.known = (TcIsaLayout){0};
                begins(&on);
            }
        } else if ((fired && on.entry.ret_val == 2u) || outcome == TISA_OUTCOME_OVERFLOW) {
            if (!kernel->by_turns) here = false;
            else if (used > 1u && (run(&on, used - 1u) != TISA_OUTCOME_FIRED || on.entry.ret_val != 1u)) {
                snprintf(error, capacity, "a run that was handed back does not come to the same turn again");
                break;
            } else if (!(ready = (answer = turn_atom(a, &on, turns > WORTH_A_CALL + brought)) != NULL)) break;
        } else {
            snprintf(error, capacity, "the kernel ended with outcome %d", (int)outcome);
            break;
        }
    }
    if (!ready) snprintf(error, capacity, "out of memory");
    else if (!here) answer = atom_expr2(a, atom_symbol(a, "Rest"), (Atom *)arguments);
    memory_return(kernel, on.memory);
    if (answer) *out = cetta_call_completed_value(answer);
    else if (stopped) *out = cetta_call_interrupted();
    return answer || stopped;
}
