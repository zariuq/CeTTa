#ifndef CETTA_LEAN_RECORD_H
#define CETTA_LEAN_RECORD_H

/* An export is a sequence of records: a header, then entries and
 * declarations. An entry makes a name, a level or an expression from
 * earlier entries, and a declaration mentions entries. Exports are written
 * in two forms, as lines of JSON (lean_ndjson.c) and as compact binary
 * records (lean_qdag.c). The reader of a form checks a record completely,
 * its references included, and only then hands it to a receiver. The
 * receiver decides what an entry is worth to it, and later records mention
 * the entry by that value. So the checker and the writer of the compact
 * form receive the same records, and a malformed one reaches neither. */
#include "lean_history.h"
#include "lean_kernel.h"
#include "native_sha256.h"

typedef uint32_t LeanRef; /* what an entry is worth, never 0 */

typedef struct {
    LeanTag tag;             /* L_VAR to L_BYTES, L_SUCC to L_NUMBER */
    LeanRef name;            /* of a parameter, a constant, a binder or a structure */
    LeanRef left, right;     /* a prefix, the operands, a function and its argument, a type and a body */
    LeanRef value;           /* of a let */
    uint8_t binder;          /* default, implicit, strict implicit, instance */
    bool nondep;             /* of a let */
    bool alias;              /* erases metadata by repeating the earlier expression in left */
    uint32_t index;          /* of a variable or a field */
    const char *text;        /* a component of a name, digits, characters or bytes; a number is its digits */
    size_t length;
    const LeanRef *levels;   /* of a constant */
    uint32_t count;
} LeanEntry;

/* Consecutive values in the list that comes with a block. */
typedef struct { uint32_t at, count; } LeanSpan;

typedef enum { LEAN_SAFE, LEAN_UNSAFE, LEAN_PARTIAL } LeanSafety;

typedef struct {
    LeanDeclKind kind;
    LeanSafety safety;
    LeanRef name, type, value, family;
    LeanSpan params, members, ctors;
    LeanSpan rules;          /* three for each: constructor, number of fields, value */
    uint32_t num_params, indices, fields, ordinal, nested, motives, minors;
    uint64_t height;
    unsigned features;
    bool regular;            /* a definition with this height, not an opaque one */
    bool declares;           /* the family says what its values may be used for */
    bool recursive, reflexive, singleton;
    bool mentioned;          /* a constant may name this theorem */
    /* Its source takes it to be on record: accepted before with exactly this
     * meaning. The kernel looks it up. If it is there, it is not checked
     * again, so a theorem can come without its proof. No file can say this,
     * only a source for a kernel that keeps a record. */
    bool on_record;
} LeanDeclForm;

/* One declaration, or the families, constructors and recursors of one
 * inductive definition in this order. */
typedef struct {
    const LeanDeclForm *decls;
    uint32_t families, constructors, recursors, size;
    const LeanRef *refs;
} LeanBlockForm;

/* Each function returns nothing (false, 0) if the reading has to stop, and
 * says why with lean_fail. */
typedef struct {
    void *to;
    LeanRef anonymous, zero; /* the name and the level that no record makes */
    bool (*header)(void *to, const char *format, const char *release, const LeanVersion *);
    LeanRef (*entry)(void *to, const LeanEntry *);
    bool (*block)(void *to, const LeanBlockForm *);
} LeanReceiver;

/* What an entry is worth to the checker: the term in the kernel's store. */
LeanRef lean_entry_term(LeanKernel *, const LeanEntry *);

typedef struct LeanSource LeanSource;
struct LeanSource {
    LeanKernel *kernel;      /* it keeps the number of the record and the reason to stop */
    FILE *input;
    LeanReceiver receiver;
    CettaNativeSha256 *digest; /* of all bytes that were read, if it is wanted */
    LeanRef attempted;       /* the name that the record at hand declares, once it is known */
    LeanDeclForm *decls;
    LeanRef *refs;
    size_t size, capacity, used, room;
    bool (*read)(LeanSource *);
    /* The values that later records can mention. After `kept` the source
     * need not show the same ones again. */
    bool (*retain)(const LeanSource *, TcRetainer *);
    void (*kept)(LeanSource *);
    void (*close)(LeanSource *);
};

/* FORGET: the receiver has no use for an expression that no later record
 * mentions. A source of lines finds these if its input can be read twice. */
LeanSource *lean_ndjson_open(LeanKernel *, FILE *, const LeanReceiver *, bool forget);
/* The first byte tells the two forms apart. */
LeanSource *lean_source_open(LeanKernel *, FILE *, const LeanReceiver *, bool forget);
void lean_source_close(LeanSource *);
/* A history can read any source. The input is what OPEN takes. */
typedef LeanSource *LeanOpenSource(LeanKernel *, void *input, const LeanReceiver *);
LeanVerdict lean_history_take(LeanHistory *, LeanOpenSource *open, void *input, const CettaLeanCliOpts *);
/* The waiting thread may lend its poll function for this visit. A null
 * poll waits for completion without periodic wakeups. */
LeanVerdict lean_history_take_with_poll(LeanHistory *, LeanOpenSource *, void *,
                                        const CettaLeanCliOpts *, bool (*poll)(void));

static inline bool lean_malformed(LeanKernel *k) {
    return lean_fail(k, LEAN_REFUSE, "malformed export");
}

/* The name with one more component behind PREFIX. Any string can be one,
 * also with a zero character in it, and any natural number. */
static inline LeanTerm lean_longer_name(LeanKernel *k, LeanTerm prefix, const LeanEntry *e) {
    LeanTerm component = e->tag == L_NAME ? tc_string(k->terms, e->text, e->length) :
        tc_number(k->terms, e->text, e->length);
    return LEAN_NODE(k, e->tag, prefix, component);
}

static inline bool lean_next_record(LeanSource *s, size_t number) {
    s->attempted = 0;
    s->size = s->used = 0;
    s->kernel->line = number;
    return lean_tick(s->kernel);
}

/* The record after the last one cannot even be begun. */
static inline void lean_record_fails(LeanSource *s) {
    ++s->kernel->line;
    s->attempted = 0;
}

/* Both lists grow with what was read, whatever length a record claims. */
static inline LeanDeclForm *lean_add_form(LeanSource *s, LeanDeclKind kind) {
    if (!lean_reserve(s->kernel, (void **)&s->decls, &s->capacity, s->size + 1, sizeof *s->decls)) return NULL;
    LeanDeclForm *form = &s->decls[s->size++];
    *form = (LeanDeclForm){.kind=kind};
    return form;
}

static inline bool lean_add_ref(LeanSource *s, LeanRef x) {
    if (s->used == UINT32_MAX) return lean_fail(s->kernel, LEAN_RESOURCE, "export record");
    if (__builtin_expect(s->used == s->room, 0) &&
        !lean_reserve(s->kernel, (void **)&s->refs, &s->room, s->used + 1, sizeof *s->refs)) return false;
    s->refs[s->used++] = x;
    return true;
}

static inline void lean_attempt(LeanSource *s, LeanRef name) {
    if (!s->attempted) s->attempted = name;
}

#endif
