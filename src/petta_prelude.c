#include "petta_prelude.h"

#include "match.h"
#include "petta_numeric.h"
#include "petta_semantics.h"

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if CETTA_BUILD_WITH_GMP
#include <gmp.h>
#endif

/* ── Errors ─────────────────────────────────────────────────────────── */

/* A Prolog compound Name(A) or Name(A, B), as PeTTa reads SWI's terms: an
 * expression in a compound carrier, never a list (car-atom of an error's
 * formal term answers as for any non-list). */
static Atom *prelude_term(Arena *arena, const char *name, Atom *a, Atom *b) {
    Atom *head = atom_symbol(arena, name);
    Atom *body = b ? atom_expr3(arena, head, a, b) : atom_expr2(arena, head, a);
    return body ? atom_petta_prolog_compound(arena, body) : NULL;
}


/* error(Formal, context([system:]Name/Arity, _)). */
static Atom *prelude_error(Arena *arena, Atom *formal, bool system,
                           const char *name, int64_t arity) {
    Atom *indicator = prelude_term(arena, "/",
                                   atom_symbol(arena, name),
                                   atom_int(arena, arity));
    if (system)
        indicator = prelude_term(arena, ":",
                                 atom_symbol(arena, "system"), indicator);
    Atom *context = prelude_term(arena, "context",
                                 indicator,
                                 atom_var_with_id(arena, "_", fresh_var_id()));
    return atom_error(arena, formal, context);
}

static Atom *prelude_type_error(Arena *arena, const char *type, Atom *culprit,
                                bool system, const char *name,
                                int64_t arity) {
    Atom *formal = prelude_term(arena, "type_error",
                                atom_symbol(arena, type), culprit);
    return prelude_error(arena, formal, system, name, arity);
}

static Atom *prelude_domain_error(Arena *arena, const char *domain,
                                  Atom *culprit, bool system, const char *name,
                                  int64_t arity) {
    Atom *formal = prelude_term(arena, "domain_error",
                                atom_symbol(arena, domain), culprit);
    return prelude_error(arena, formal, system, name, arity);
}

static Atom *prelude_representation_error(Arena *arena, const char *limit,
                                          bool system, const char *name,
                                          int64_t arity) {
    Atom *formal = prelude_term(arena, "representation_error",
                                atom_symbol(arena, limit), NULL);
    return prelude_error(arena, formal, system, name, arity);
}

static Atom *prelude_instantiation_error(Arena *arena, const char *name,
                                         int64_t arity) {
    return prelude_error(arena, atom_symbol(arena, "instantiation_error"),
                         true, name, arity);
}

static bool prelude_grow(void **items, size_t *cap, size_t len, size_t size) {
    if (len < *cap)
        return true;
    size_t next = *cap ? *cap * 2u : 16u;
    void *grown = cetta_realloc(*items, next * size);
    if (!grown)
        return false;
    *items = grown;
    *cap = next;
    return true;
}

/* ── Text of an atomic term ─────────────────────────────────────────── */

/* A copy of a spelled name of `written` bytes in the arena. */
static const char *prelude_spelled(Arena *arena, const char *name,
                                   size_t written, size_t *length) {
    char *text = written ? arena_alloc(arena, written + 1u) : NULL;
    if (!text)
        return NULL;
    memcpy(text, name, written + 1u);
    *length = written;
    return text;
}

/* The text SWI's text predicates read from an atomic MeTTa value: a
 * symbol's name, a string's characters, a number's written form, the name
 * of a generated space or of a function written in place.  NULL for a
 * variable or a compound. */
static const char *prelude_atomic_text(Arena *arena, Atom *atom,
                                       size_t *length) {
    char name[CETTA_GENERATED_NAME_SPELLING_MAX];
    PettaCallableIdentity callable;
    if (atom->kind == ATOM_SYMBOL) {
        *length = symbol_len(g_symbols, atom_symbol_current_id(atom));
        return symbol_bytes(g_symbols, atom_symbol_current_id(atom));
    }
    if (atom_petta_callable_identity(atom, &callable))
        return prelude_spelled(
            arena, name,
            petta_callable_identity_spell(callable, name, sizeof(name)),
            length);
    if (atom->kind != ATOM_GROUNDED)
        return NULL;
    switch (atom->ground.gkind) {
    case GV_STRING:
        *length = atom->ground.slen;
        return atom->ground.slen ? atom->ground.sval : "";
    case GV_BOOL:
        *length = atom->ground.bval ? 4u : 5u;
        return atom->ground.bval ? "true" : "false";
    case GV_INT:
    case GV_BIGINT:
    case GV_FLOAT:
    case GV_RATIONAL: {
        char *text = cetta_petta_number_to_string(arena, atom);
        if (text)
            *length = strlen(text);
        return text;
    }
    case GV_SPACE: {
        CettaGeneratedName generated = {0};
        if (!space_generated_name ||
            !space_generated_name(atom->ground.ptr, &generated))
            return NULL;
        return prelude_spelled(
            arena, name,
            cetta_generated_name_spell(CETTA_NAME_KIND_SPACE, generated, name,
                                       sizeof(name)),
            length);
    }
    default:
        return NULL;
    }
}

static Atom *prelude_symbol_of(Arena *arena, const char *bytes,
                               size_t length) {
    if (length > UINT32_MAX)
        return NULL;
    SymbolId id = symbol_intern_bytes(g_symbols, (const uint8_t *)bytes,
                                      (uint32_t)length);
    return id == SYMBOL_ID_NONE ? NULL : atom_symbol_id(arena, id);
}

/* atom_concat(+A, +B, -R). */
static Atom *prelude_atom_concat(Arena *arena, Atom *a, Atom *b,
                                 bool *raised) {
    Atom *parts[2] = {a, b};
    const char *text[2];
    size_t length[2];
    for (int k = 0; k < 2; k++) {
        if (parts[k]->kind == ATOM_VAR) {
            *raised = true;
            return prelude_instantiation_error(arena, "atom_concat", 3);
        }
        text[k] = prelude_atomic_text(arena, parts[k], &length[k]);
        if (!text[k]) {
            *raised = true;
            bool empty = parts[k]->kind == ATOM_EXPR && parts[k]->expr.len == 0u;
            return prelude_type_error(arena, empty ? "atom" : "atomic",
                                      parts[k], true, "atom_concat", 3);
        }
    }
    char *joined = arena_alloc(arena, length[0] + length[1] + 1u);
    if (!joined)
        return NULL;
    memcpy(joined, text[0], length[0]);
    memcpy(joined + length[0], text[1], length[1]);
    joined[length[0] + length[1]] = '\0';
    return prelude_symbol_of(arena, joined, length[0] + length[1]);
}

/* The length of the UTF-8 sequence at `at`; a byte that begins none stands
 * for itself. */
static size_t prelude_utf8_width(const char *text, size_t at, size_t length) {
    unsigned char lead = (unsigned char)text[at];
    size_t width = (lead & 0xe0u) == 0xc0u ? 2u
        : (lead & 0xf0u) == 0xe0u ? 3u
        : (lead & 0xf8u) == 0xf0u ? 4u : 1u;
    if (width > length - at)
        return 1u;
    for (size_t k = 1u; k < width; k++)
        if (((unsigned char)text[at + k] & 0xc0u) != 0x80u)
            return 1u;
    return width;
}

/* atom_chars(+A, -Chars). */
static Atom *prelude_atom_chars(Arena *arena, Atom *a, bool *raised) {
    if (a->kind == ATOM_VAR) {
        *raised = true;
        return prelude_instantiation_error(arena, "atom_chars", 2);
    }
    size_t length = 0u;
    const char *text = prelude_atomic_text(arena, a, &length);
    if (!text) {
        *raised = true;
        return prelude_type_error(arena, "atom", a, false, "atom_chars", 2);
    }
    Atom **chars = length
        ? arena_alloc(arena, sizeof(*chars) * length) : NULL;
    if (length && !chars)
        return NULL;
    CettaExprLen count = 0u;
    for (size_t at = 0u; at < length;) {
        size_t width = prelude_utf8_width(text, at, length);
        chars[count] = prelude_symbol_of(arena, text + at, width);
        if (!chars[count])
            return NULL;
        count++;
        at += width;
    }
    return atom_expr(arena, chars, count);
}

/* ── term_hash/2 and term_hash/4 ────────────────────────────────────────
 * SWI's hashes of a term as metta.pl passes it, an expression being the
 * list of its elements.  Both run MurmurHashAligned2 from SWI's seed over
 * each constant's representation; term_hash/2 (pl-termhash.c) hashes every
 * compound on its own and folds that hash into the one around it, and
 * term_hash/4 (pl-prims.c) folds the whole term, in order, into one hash. */

#define PRELUDE_MURMUR_SEED 0x1a3be34au

static uint32_t prelude_murmur(const void *key, size_t len, uint32_t seed) {
    const uint32_t m = 0x5bd1e995u;
    const unsigned char *data = key;
    uint32_t h = seed ^ (uint32_t)len;
    while (len >= 4u) {
        uint32_t k = (uint32_t)data[0] | (uint32_t)data[1] << 8 |
                     (uint32_t)data[2] << 16 | (uint32_t)data[3] << 24;
        k *= m;
        k ^= k >> 24;
        k *= m;
        h *= m;
        h ^= k;
        data += 4;
        len -= 4u;
    }
    switch (len) {
    case 3: h ^= (uint32_t)data[2] << 16; /* fall through */
    case 2: h ^= (uint32_t)data[1] << 8;  /* fall through */
    case 1: h ^= data[0]; h *= m;
    default: break;
    }
    h ^= h >> 13;
    h *= m;
    h ^= h >> 15;
    return h;
}

/* The COUNT low bytes of WORD, the lowest first. */
static void prelude_little_endian(uint64_t word, unsigned char *bytes,
                                  size_t count) {
    for (size_t k = 0u; k < count; k++)
        bytes[k] = (unsigned char)(word >> (8u * k));
}

/* SWI keeps text whose characters all fit a byte as ISO Latin-1 and other
 * text wide.  `wide_utf8` gives wide text as UTF-8 (strings) rather than as
 * 32-bit characters (atoms). */
static bool prelude_text_hash(const char *text, size_t length, bool wide_utf8,
                              uint32_t seed, uint32_t *hash) {
    size_t ascii = 0u;
    while (ascii < length && (unsigned char)text[ascii] < 0x80u)
        ascii++;
    if (ascii == length) {
        *hash = prelude_murmur(text, length, seed);
        return true;
    }
    uint32_t *points = length <= SIZE_MAX / sizeof(*points)
        ? malloc(length * sizeof(*points)) : NULL;
    if (!points)
        return false;
    size_t count = 0u;
    bool narrow = true;
    for (size_t at = 0u; at < length;) {
        size_t width = prelude_utf8_width(text, at, length);
        unsigned char lead = (unsigned char)text[at];
        uint32_t point = width == 1u ? lead
            : width == 2u ? lead & 0x1fu
            : width == 3u ? lead & 0x0fu : lead & 0x07u;
        for (size_t k = 1u; k < width; k++)
            point = point << 6 | ((unsigned char)text[at + k] & 0x3fu);
        narrow = narrow && point <= 0xffu;
        points[count++] = point;
        at += width;
    }
    if (!narrow && wide_utf8) {
        *hash = prelude_murmur(text, length, seed);
    } else {
        /* Each character is written over its own code point or before it. */
        unsigned char *bytes = (unsigned char *)points;
        size_t size = narrow ? 1u : 4u;
        for (size_t k = 0u; k < count; k++) {
            uint32_t point = points[k];
            prelude_little_endian(point, bytes + k * size, size);
        }
        *hash = prelude_murmur(bytes, count * size, seed);
    }
    free(points);
    return true;
}

static void prelude_fold_hash(uint32_t child, uint32_t *h) {
    unsigned char bytes[4];
    prelude_little_endian(child, bytes, sizeof(bytes));
    *h = prelude_murmur(bytes, sizeof(bytes), *h);
}

static void prelude_fold_word(uint64_t word, uint32_t *h) {
    unsigned char bytes[8];
    prelude_little_endian(word, bytes, sizeof(bytes));
    *h = prelude_murmur(bytes, sizeof(bytes), *h);
}

/* An atom counts by the hash of its text. */
static bool prelude_fold_atom(const char *text, size_t length, uint32_t *h) {
    uint32_t atom_hash = 0u;
    if (!prelude_text_hash(text, length, false, PRELUDE_MURMUR_SEED,
                           &atom_hash))
        return false;
    prelude_fold_hash(atom_hash, h);
    return true;
}

typedef enum { PRELUDE_HASHED, PRELUDE_NONGROUND, PRELUDE_UNHASHABLE }
    PreludeHashStatus;

/* A term as Prolog has it.  A compound has a name and arguments.  A list is
 * '[|]'(Element, Rest) for each of its elements and ends in [], or in `rest`
 * when that is given.  Every other term is a constant or a variable, the
 * empty list among them, and holds nothing. */
typedef struct {
    bool compound;
    const char *name;     /* NULL for a list */
    size_t name_length;
    Atom *const *items;   /* the arguments or the elements */
    CettaExprLen count;
    Atom *rest;
} PreludeCells;

static PreludeCells prelude_cells(Atom *atom) {
    PreludeCells cells = {0};
    PettaCallableIdentity callable;
    Atom *body = NULL;
    if (atom->kind != ATOM_EXPR ||
        atom_petta_callable_identity(atom, &callable))
        return cells;
    if (atom_petta_prolog_compound_body(atom, &body)) {
        SymbolId name = atom_symbol_current_id(body->expr.elems[0]);
        cells.name = symbol_bytes(g_symbols, name);
        cells.name_length = symbol_len(g_symbols, name);
        cells.items = body->expr.elems + 1u;
        cells.count = body->expr.len - 1u;
    } else if (atom_is_petta_partial(atom)) {
        cells.name = "partial";
        cells.name_length = strlen(cells.name);
        cells.items = atom->expr.elems + 1u;
        cells.count = atom->expr.len - 1u;
    } else if (atom_is_list_rest(atom) ||
               (atom->expr.len == 3u &&
                atom_is_internal_tag(atom->expr.elems[0],
                                     CETTA_INTERNAL_TAG_PETTA_OPEN_CONS))) {
        cells.items = atom->expr.elems + 1u;
        cells.count = atom->expr.len - 2u;
        cells.rest = atom->expr.elems[atom->expr.len - 1u];
    } else if (!atom_sequence_view(atom, &cells.items, &cells.count)) {
        cells.items = atom->expr.elems;
        cells.count = atom->expr.len;
    }
    cells.compound = cells.name || cells.count > 0u;
    return cells;
}

/* Fold a term that is no compound into *h. */
static PreludeHashStatus prelude_fold_constant(Arena *arena, Atom *atom,
                                               uint32_t *h) {
    if (atom->kind == ATOM_VAR)
        return PRELUDE_NONGROUND;
    size_t length = 2u;
    const char *text = "[]";
    PettaCallableIdentity callable;
    if (atom->kind != ATOM_EXPR ||
        atom_petta_callable_identity(atom, &callable))
        text = prelude_atomic_text(arena, atom, &length);
    if (atom->kind == ATOM_GROUNDED) {
        switch (atom->ground.gkind) {
        case GV_INT:
            /* term_hash/4 of SWI folds an integer of 2^55 or more as its
             * stack keeps it; here both forms fold the 64-bit value. */
            prelude_fold_word((uint64_t)atom->ground.ival, h);
            return PRELUDE_HASHED;
        case GV_FLOAT: {
            uint64_t word = 0u;
            memcpy(&word, &atom->ground.fval, sizeof(word));
            prelude_fold_word(word, h);
            return PRELUDE_HASHED;
        }
        case GV_STRING:
        case GV_BIGINT:
        case GV_RATIONAL:
            /* Of a number that no 64-bit word holds SWI hashes the way it
             * is kept, which changes with SWI's version.  Its digits do
             * not. */
            return text && prelude_text_hash(text, length, true, *h, h)
                ? PRELUDE_HASHED : PRELUDE_UNHASHABLE;
        case GV_SEAL:
            prelude_fold_word(atom_seal_identity(atom), h);
            return PRELUDE_HASHED;
        default:
            if (atom_has_vars(atom))
                return PRELUDE_NONGROUND;
            if (!text) {
                /* A handle that has no name counts by its kind. */
                prelude_fold_word((uint64_t)atom->ground.gkind, h);
                return PRELUDE_HASHED;
            }
            break;
        }
    }
    return text && prelude_fold_atom(text, length, h)
        ? PRELUDE_HASHED : PRELUDE_UNHASHABLE;
}

/* A compound whose hash is being made.  A compound's arguments are folded
 * from the first; a list's cells are hashed from the last, whose rest is what
 * the list ends in. */
typedef struct {
    PreludeCells cells;
    CettaExprLen left;    /* how many items, a list's own end included, remain */
    uint32_t hash;        /* of the arguments so far, or of the cells behind */
    bool behind;          /* whether a compound stands behind a list's cell */
} PreludeHashFrame;

/* SWI's term_hash/2 of `term`. */
static PreludeHashStatus prelude_hash_each(Arena *arena, Atom *term,
                                           uint32_t *out) {
    uint32_t hash = PRELUDE_MURMUR_SEED;
    if (!prelude_cells(term).compound) {
        PreludeHashStatus status = prelude_fold_constant(arena, term, &hash);
        *out = hash;
        return status;
    }
    uint32_t cell = PRELUDE_MURMUR_SEED;
    PreludeHashFrame *stack = NULL;
    size_t len = 0u, cap = 0u;
    PreludeHashStatus status = prelude_fold_atom("[|]", 3u, &cell)
        ? PRELUDE_HASHED : PRELUDE_UNHASHABLE;
    Atom *begin = term;     /* a compound to hash next */
    bool finished = false;  /* `hash` is of the item the top frame waits for */
    while (status == PRELUDE_HASHED) {
        if (begin) {
            PreludeHashFrame frame = {.cells = prelude_cells(begin),
                                      .hash = PRELUDE_MURMUR_SEED};
            frame.left = frame.cells.count + (frame.cells.rest ? 1u : 0u);
            if (!prelude_grow((void **)&stack, &cap, len, sizeof(*stack)) ||
                (frame.cells.name &&
                 !prelude_fold_atom(frame.cells.name, frame.cells.name_length,
                                    &frame.hash))) {
                status = PRELUDE_UNHASHABLE;
                break;
            }
            stack[len++] = frame;
            begin = NULL;
        }
        PreludeHashFrame *top = &stack[len - 1u];
        const PreludeCells *cells = &top->cells;
        if (top->left == 0u) {
            hash = top->hash;
            finished = true;
            if (--len == 0u)
                break;
            continue;
        }
        bool end = !cells->name && top->left > cells->count;
        Atom *item = end ? cells->rest
            : cells->items[cells->name ? cells->count - top->left
                                       : top->left - 1u];
        bool compound = prelude_cells(item).compound;
        if (compound && !finished) {
            begin = item;
            continue;
        }
        finished = false;
        top->left--;
        if (end) {
            top->behind = compound;
            top->hash = hash;
            continue;
        }
        uint32_t h = cells->name ? top->hash : cell;
        if (compound)
            prelude_fold_hash(hash, &h);
        else
            status = prelude_fold_constant(arena, item, &h);
        if (!cells->name && status == PRELUDE_HASHED) {
            if (top->behind)
                prelude_fold_hash(top->hash, &h);
            else if (cells->rest)
                status = prelude_fold_constant(arena, cells->rest, &h);
            else if (!prelude_fold_atom("[]", 2u, &h))
                status = PRELUDE_UNHASHABLE;
            top->behind = true;
        }
        top->hash = h;
    }
    free(stack);
    *out = hash;
    return status;
}

/* A term still to fold, or a list from its element `index` on, and how many
 * levels of it count (-1 for all of them). */
typedef struct {
    Atom *term;
    PreludeCells cells;
    CettaExprIndex index;
    int64_t depth;
} PreludeDepthFrame;

static bool prelude_depth_push(PreludeDepthFrame **stack, size_t *len,
                               size_t *cap, PreludeDepthFrame frame) {
    if (!prelude_grow((void **)stack, cap, *len, sizeof(**stack)))
        return false;
    (*stack)[(*len)++] = frame;
    return true;
}

/* SWI's term_hash/4 of `term`, before the range is applied.  A compound
 * counts by its name's hash plus its arity, and its arguments are one level
 * further down; so is the rest of a list behind each element. */
static PreludeHashStatus prelude_hash_to_depth(Arena *arena, Atom *term,
                                               int64_t depth, uint32_t *out) {
    uint32_t h = PRELUDE_MURMUR_SEED;
    PreludeDepthFrame *stack = NULL;
    size_t len = 0u, cap = 0u;
    PreludeHashStatus status = PRELUDE_HASHED;
    if (depth != 0 &&
        !prelude_depth_push(&stack, &len, &cap, (PreludeDepthFrame){
            .term = term, .cells = prelude_cells(term), .depth = depth}))
        status = PRELUDE_UNHASHABLE;
    while (status == PRELUDE_HASHED && len > 0u) {
        PreludeDepthFrame at = stack[--len];
        const PreludeCells *cells = &at.cells;
        if (!cells->compound) {
            status = prelude_fold_constant(arena, at.term, &h);
            continue;
        }
        bool ok = true;
        if (!cells->name && at.index == cells->count) {
            ok = cells->rest
                ? prelude_depth_push(&stack, &len, &cap, (PreludeDepthFrame){
                      .term = cells->rest, .cells = prelude_cells(cells->rest),
                      .depth = at.depth})
                : prelude_fold_atom("[]", 2u, &h);
        } else {
            uint32_t name = 0u;
            ok = prelude_text_hash(cells->name ? cells->name : "[|]",
                                   cells->name ? cells->name_length : 3u,
                                   false, PRELUDE_MURMUR_SEED, &name);
            prelude_fold_word(
                (uint64_t)name + (cells->name ? cells->count : 2u), &h);
            int64_t below = at.depth > 0 ? at.depth - 1 : -1;
            CettaExprIndex first = cells->name ? 0u : at.index;
            CettaExprIndex past = cells->name ? cells->count : at.index + 1u;
            if (ok && below != 0 && !cells->name)
                ok = prelude_depth_push(&stack, &len, &cap,
                    (PreludeDepthFrame){.term = at.term, .cells = *cells,
                                        .index = past, .depth = below});
            for (CettaExprIndex k = past; ok && below != 0 && k > first; k--)
                ok = prelude_depth_push(&stack, &len, &cap,
                    (PreludeDepthFrame){.term = cells->items[k - 1u],
                        .cells = prelude_cells(cells->items[k - 1u]),
                        .depth = below});
        }
        if (!ok)
            status = PRELUDE_UNHASHABLE;
    }
    free(stack);
    *out = h;
    return status;
}

/* The hash as a number below `range` (0 for any), a fresh variable when a
 * variable was reached, or NULL. */
static Atom *prelude_hash_value(Arena *arena, PreludeHashStatus status,
                                uint32_t hash, uint32_t range) {
    if (status == PRELUDE_NONGROUND)
        return atom_var_with_id(arena, "_", fresh_var_id());
    if (status != PRELUDE_HASHED)
        return NULL;
    return atom_int(arena, (int64_t)(range ? hash % range : hash));
}

static Atom *prelude_term_hash(Arena *arena, Atom *term) {
    uint32_t hash = 0u;
    PreludeHashStatus status = prelude_hash_each(arena, term, &hash);
    return prelude_hash_value(arena, status, hash, 0u);
}

/* Read an integer operand of term_hash/4, preserving SWI's error taxonomy
 * (instantiation_error, type_error(integer, _), representation_error(_)). */
static bool prelude_hash4_read_int64(Arena *arena, Atom *atom, bool as_int32,
                                     int64_t *value_out, Atom **error_out) {
    if (atom->kind == ATOM_VAR) {
        *error_out = prelude_instantiation_error(arena, "term_hash", 4);
        return false;
    }
    if (atom->kind != ATOM_GROUNDED) {
        *error_out = prelude_type_error(arena, "integer", atom, true,
                                        "term_hash", 4);
        return false;
    }
    if (atom->ground.gkind == GV_INT) {
        int64_t v = atom->ground.ival;
        if (as_int32 && (v < INT_MIN || v > INT_MAX)) {
            *error_out = prelude_representation_error(arena, "int", true,
                                                      "term_hash", 4);
            return false;
        }
        *value_out = v;
        return true;
    }
    if (atom->ground.gkind == GV_BIGINT) {
#if CETTA_BUILD_WITH_GMP
        mpz_t value;
        mpz_init(value);
        bool ok = atom_bigint_get_mpz(atom, value);
        if (ok) {
            if (as_int32) {
                if (mpz_fits_sint_p(value)) {
                    *value_out = (int64_t)mpz_get_si(value);
                    mpz_clear(value);
                    return true;
                }
                mpz_clear(value);
                *error_out = prelude_representation_error(arena, "int", true,
                                                          "term_hash", 4);
                return false;
            }
            if (mpz_fits_slong_p(value)) {
                *value_out = (int64_t)mpz_get_si(value);
                mpz_clear(value);
                return true;
            }
            mpz_clear(value);
            *error_out = prelude_representation_error(arena, "int64_t", true,
                                                      "term_hash", 4);
            return false;
        }
        mpz_clear(value);
#endif
        const char *text = atom_bigint_cstr(atom);
        if (text) {
            errno = 0;
            char *end = NULL;
            long long parsed = strtoll(text, &end, 10);
            if (errno == 0 && end && *end == '\0') {
                if (as_int32 && (parsed < INT_MIN || parsed > INT_MAX)) {
                    *error_out = prelude_representation_error(arena, "int", true,
                                                              "term_hash", 4);
                    return false;
                }
                *value_out = (int64_t)parsed;
                return true;
            }
        }
        *error_out = prelude_representation_error(
            arena, as_int32 ? "int" : "int64_t", true, "term_hash", 4);
        return false;
    }
    *error_out = prelude_type_error(arena, "integer", atom, true,
                                    "term_hash", 4);
    return false;
}

/* SWI's term_hash/4 with its checks of the depth and the range. */
static Atom *prelude_term_hash_bounded(Arena *arena, Atom *term,
                                       Atom *depth_atom, Atom *range_atom,
                                       bool *raised) {
    int64_t depth = 0;
    Atom *err = NULL;
    if (!prelude_hash4_read_int64(arena, depth_atom, false, &depth, &err)) {
        *raised = true;
        return err;
    }
    if (depth < -1) {
        *raised = true;
        return prelude_domain_error(arena, "not_less_than_zero", depth_atom,
                                    true, "term_hash", 4);
    }
    int64_t range = 0;
    if (!prelude_hash4_read_int64(arena, range_atom, true, &range, &err)) {
        *raised = true;
        return err;
    }
    if (range < 1) {
        *raised = true;
        return prelude_domain_error(arena, "not_less_than_one", range_atom,
                                    true, "term_hash", 4);
    }

    uint32_t hash = 0u;
    PreludeHashStatus status = prelude_hash_to_depth(arena, term, depth, &hash);
    return prelude_hash_value(arena, status, hash, (uint32_t)range);
}

/* ── =?/2 ───────────────────────────────────────────────────────────────
 * \+ \+ A = B: whether A and B unify, with SWI's unification, which has
 * no occurs check, so a variable may meet a term containing it (a rational
 * tree).  Each pair of compound terms is unified once: a pair met again
 * through a cycle is already being made equal. */

typedef struct {
    VarId var;
    Atom *value;
} PreludeBinding;

typedef struct {
    Atom *left;
    Atom *right;
} PreludePair;

typedef struct {
    PreludeBinding *bindings;
    size_t binding_len, binding_cap;
    PreludePair *stack;
    size_t stack_len, stack_cap;
    PreludePair *seen;
    size_t seen_len, seen_cap;
} PreludeUnifier;

static Atom *prelude_deref(PreludeUnifier *u, Atom *atom) {
    while (atom && atom->kind == ATOM_VAR) {
        Atom *value = NULL;
        for (size_t k = u->binding_len; k > 0u && !value; k--)
            if (var_id_eq(u->bindings[k - 1u].var, atom->var_id))
                value = u->bindings[k - 1u].value;
        if (!value)
            return atom;
        atom = value;
    }
    return atom;
}

static bool prelude_push_pair(PreludeUnifier *u, Atom *left, Atom *right) {
    if (!prelude_grow((void **)&u->stack, &u->stack_cap, u->stack_len,
                      sizeof(*u->stack)))
        return false;
    u->stack[u->stack_len++] = (PreludePair){left, right};
    return true;
}

/* 1 when A and B unify, 0 when they do not, -1 when memory runs out. */
static int prelude_unifiable(Arena *arena, Atom *a, Atom *b) {
    PreludeUnifier u = {0};
    int verdict = prelude_push_pair(&u, a, b) ? 1 : -1;
    while (verdict == 1 && u.stack_len > 0u) {
        PreludePair pair = u.stack[--u.stack_len];
        Atom *left = prelude_deref(&u, pair.left);
        Atom *right = prelude_deref(&u, pair.right);
        if (left == right)
            continue;
        if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
            if (left->kind == ATOM_VAR && right->kind == ATOM_VAR &&
                var_id_eq(left->var_id, right->var_id))
                continue;
            Atom *var = left->kind == ATOM_VAR ? left : right;
            Atom *value = var == left ? right : left;
            if (!prelude_grow((void **)&u.bindings, &u.binding_cap,
                              u.binding_len, sizeof(*u.bindings))) {
                verdict = -1;
                break;
            }
            u.bindings[u.binding_len++] = (PreludeBinding){var->var_id, value};
            continue;
        }
        /* A cell meets a list spelled otherwise as its first element and
         * its rest. */
        bool left_cell = petta_semantics_is_open_cons_value(left);
        if (left_cell != petta_semantics_is_open_cons_value(right)) {
            Atom *cell = left_cell ? left : right;
            Atom *list = left_cell ? right : left;
            Atom *const *elements;
            CettaExprLen length;
            if (!petta_semantics_sequence_view(list, &elements, &length) ||
                length == 0u) {
                verdict = 0;
                break;
            }
            Atom *rest = atom_is_list(list)
                ? atom_list_tail(arena, list, 1u)
                : atom_expr_suffix(arena, list, 1u);
            if (!rest || !prelude_push_pair(&u, cell->expr.elems[2], rest) ||
                !prelude_push_pair(&u, cell->expr.elems[1], elements[0]))
                verdict = -1;
            continue;
        }
        if (left->kind == ATOM_EXPR && right->kind == ATOM_EXPR) {
            if (left->expr.len != right->expr.len) {
                verdict = 0;
                break;
            }
            bool met = false;
            for (size_t k = 0u; k < u.seen_len && !met; k++)
                met = u.seen[k].left == left && u.seen[k].right == right;
            if (met)
                continue;
            if (!prelude_grow((void **)&u.seen, &u.seen_cap, u.seen_len,
                              sizeof(*u.seen))) {
                verdict = -1;
                break;
            }
            u.seen[u.seen_len++] = (PreludePair){left, right};
            for (CettaExprIndex k = left->expr.len; k > 0u; k--) {
                if (!prelude_push_pair(&u, left->expr.elems[k - 1u],
                                       right->expr.elems[k - 1u])) {
                    verdict = -1;
                    break;
                }
            }
            continue;
        }
        if (!atom_eq(left, right))
            verdict = 0;
    }
    free(u.bindings);
    free(u.stack);
    free(u.seen);
    return verdict;
}

/* ── Dispatch ───────────────────────────────────────────────────────── */

uint16_t petta_prelude_native_arities(SymbolId head) {
    if (head == SYMBOL_ID_NONE)
        return 0u;
    if (head == g_builtin_syms.petta_unifiable ||
        head == g_builtin_syms.petta_atom_concat)
        return 1u << 2;
    if (head == g_builtin_syms.petta_atom_chars ||
        head == g_builtin_syms.petta_copy_term)
        return 1u << 1;
    if (head == g_builtin_syms.petta_term_hash)
        return (1u << 1) | (1u << 3);
    return 0u;
}

bool petta_prelude_function(SymbolId head, uint32_t nargs) {
    return nargs < 16u &&
           (petta_prelude_native_arities(head) & (1u << nargs)) != 0u;
}

Atom *petta_prelude_apply(Arena *arena, SymbolId head, Atom **args,
                          uint32_t nargs, bool *raised) {
    if (raised)
        *raised = false;
    if (!arena || !raised || !petta_prelude_function(head, nargs))
        return NULL;
    for (uint32_t k = 0u; k < nargs; k++)
        if (!args[k])
            return NULL;
    if (head == g_builtin_syms.petta_unifiable) {
        int verdict = prelude_unifiable(arena, args[0], args[1]);
        return verdict < 0 ? NULL
                           : atom_symbol(arena, verdict ? "true" : "false");
    }
    if (head == g_builtin_syms.petta_atom_concat)
        return prelude_atom_concat(arena, args[0], args[1], raised);
    if (head == g_builtin_syms.petta_atom_chars)
        return prelude_atom_chars(arena, args[0], raised);
    if (head == g_builtin_syms.petta_copy_term) {
        if (!atom_has_vars(args[0]))
            return args[0];
        Atom *none = atom_expr(arena, NULL, 0u);
        return none ? rename_vars_except(arena, args[0], none) : NULL;
    }
    if (nargs == 3u)
        return prelude_term_hash_bounded(arena, args[0], args[1], args[2],
                                         raised);
    return prelude_term_hash(arena, args[0]);
}
