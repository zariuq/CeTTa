#define _GNU_SOURCE
#include "grounded.h"
#include "ai_failure.h"
#include "tensor_dense_v1.h"
#include "effect_policy.h"
#include "integer_payload.h"
#include "host_services.h"
#include "abt.h"
#include "eval.h"
#include "he_typing.h"
#include "petta_semantics.h"
#include "prime_regular_pattern.h"
#include "prime_semantics.h"
#include "match.h"
#include "native_sha256.h"
#include "parser.h"
#include "petta_arithmetic.h"
#include "petta_numeric.h"
#include "petta_prelude.h"
#include "space.h"
#include "term_graph.h"
#if CETTA_BUILD_WITH_GMP
#include <gmp.h>
#endif
#include "exact_integer.h"
#include "decimal_integer.h"
#include "generated/cetta_execution_contracts.generated.h"
#include <float.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

/* Standalone primitive clients have no enclosing evaluation episode. */
#if defined(__APPLE__)
void eval_native_interrupt(CettaEvalCompletion) __attribute__((weak_import));
#elif defined(__GNUC__)
void eval_native_interrupt(CettaEvalCompletion) __attribute__((weak));
#endif

#if defined(__GNUC__)
__attribute__((weak))
#endif
bool eval_current_prefer_rationals(void) {
    return false;
}

#if defined(__GNUC__)
__attribute__((weak))
#endif
bool eval_current_uses_rust_he_compat_semantics(void) {
    return false;
}

typedef struct {
    char *buf;
    size_t len;
    size_t cap;
} StringBuf;

typedef struct {
    VarId var_id;
    Atom *mapped;
} FoldVarMapEntry;

typedef struct {
    FoldVarMapEntry *items;
    uint32_t len;
    uint32_t cap;
} FoldVarMap;

static void sb_init(StringBuf *sb) {
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
}

static void sb_ensure(StringBuf *sb, size_t extra) {
    size_t need = sb->len + extra + 1;
    if (need <= sb->cap) return;
    size_t next = sb->cap ? sb->cap * 2 : 64;
    while (next < need) next *= 2;
    sb->buf = cetta_realloc(sb->buf, next);
    sb->cap = next;
}

static void sb_append_n(StringBuf *sb, const char *s, size_t n) {
    sb_ensure(sb, n);
    memcpy(sb->buf + sb->len, s, n);
    sb->len += n;
    sb->buf[sb->len] = '\0';
}

static void sb_append(StringBuf *sb, const char *s) {
    sb_append_n(sb, s, strlen(s));
}

static void sb_append_char(StringBuf *sb, char value) {
    sb_append_n(sb, &value, 1u);
}

static void sb_free(StringBuf *sb) {
    free(sb->buf);
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
}

typedef enum {
    PETTA_REPRA_ATOM = 0,
    PETTA_REPRA_CHAR,
} PettaRepraActionKind;

typedef struct {
    PettaRepraActionKind kind;
    Atom *atom;
    char character;
} PettaRepraAction;

typedef struct {
    PettaRepraAction *items;
    size_t length;
    size_t capacity;
} PettaRepraStack;

static bool petta_repra_push(
    PettaRepraStack *stack, PettaRepraAction action) {
    if (stack->length == stack->capacity) {
        size_t next = stack->capacity ? stack->capacity * 2u : 64u;
        if (next <= stack->capacity ||
            next > SIZE_MAX / sizeof(*stack->items)) {
            return false;
        }
        stack->items = cetta_realloc(
            stack->items, sizeof(*stack->items) * next);
        stack->capacity = next;
    }
    stack->items[stack->length++] = action;
    return true;
}

static bool petta_repra_push_atom(
    PettaRepraStack *stack, Atom *atom) {
    return petta_repra_push(
        stack,
        (PettaRepraAction){
            .kind = PETTA_REPRA_ATOM,
            .atom = atom,
        });
}

static bool petta_repra_push_char(
    PettaRepraStack *stack, char character) {
    return petta_repra_push(
        stack,
        (PettaRepraAction){
            .kind = PETTA_REPRA_CHAR,
            .character = character,
        });
}

/* A cell whose tail is not a list, an unbound tail included, is Prolog's
 * partial list: term_to_atom writes [H1,...,Hn|T].  Pushes the elements, the
 * bar and the tail; the opening bracket is the caller's. */
static bool petta_repra_push_partial_list(
    PettaRepraStack *stack, Atom *cell) {
    PeTTaLogicalListCursor cursor;
    petta_semantics_logical_list_cursor_init(&cursor, cell);
    Atom **items = NULL;
    size_t count = 0u, capacity = 0u;
    Atom *item = NULL;
    PeTTaLogicalListStep step;
    while ((step = petta_semantics_logical_list_cursor_next(&cursor, &item)) ==
           PETTA_LOGICAL_LIST_ITEM) {
        if (count == capacity) {
            capacity = capacity ? capacity * 2u : 8u;
            items = cetta_realloc(items, sizeof(*items) * capacity);
        }
        items[count++] = item;
    }
    /* A list end would have closed the cell into a list value. */
    bool ok = step == PETTA_LOGICAL_LIST_INVALID && cursor.rest && count > 0u &&
              petta_repra_push(stack, (PettaRepraAction){
                  .kind = PETTA_REPRA_CHAR, .character = ']'}) &&
              petta_repra_push(stack, (PettaRepraAction){
                  .kind = PETTA_REPRA_ATOM, .atom = cursor.rest}) &&
              petta_repra_push(stack, (PettaRepraAction){
                  .kind = PETTA_REPRA_CHAR, .character = '|'});
    for (size_t index = count; ok && index > 0u; index--) {
        ok = petta_repra_push(stack, (PettaRepraAction){
                 .kind = PETTA_REPRA_ATOM, .atom = items[index - 1u]}) &&
             (index == 1u ||
              petta_repra_push(stack, (PettaRepraAction){
                  .kind = PETTA_REPRA_CHAR, .character = ','}));
    }
    free(items);
    return ok;
}

static bool petta_repra_plain_identifier(const char *text) {
    if (!text || text[0] < 'a' || text[0] > 'z')
        return false;
    for (const unsigned char *cursor =
             (const unsigned char *)text + 1u;
         *cursor; cursor++) {
        if (!((*cursor >= 'a' && *cursor <= 'z') ||
              (*cursor >= 'A' && *cursor <= 'Z') ||
              (*cursor >= '0' && *cursor <= '9') ||
              *cursor == '_')) {
            return false;
        }
    }
    return true;
}

/* Prolog's symbol characters: #$&*+-./:<=>?@^~\ and the backquote. */
static bool petta_repra_graphic_char(unsigned char character) {
    switch (character) {
    case '#': case '$': case '&': case '*': case '+': case '-': case '.':
    case '/': case ':': case '<': case '=': case '>': case '?': case '@':
    case '^': case '~': case '\\': case '`':
        return true;
    default:
        return false;
    }
}

static bool petta_repra_plain_graphic(const char *text) {
    if (!text || !text[0] || strcmp(text, ".") == 0 ||
        strcmp(text, ",") == 0) {
        return false;
    }
    for (const unsigned char *cursor = (const unsigned char *)text;
         *cursor; cursor++) {
        if (!petta_repra_graphic_char(*cursor))
            return false;
    }
    return true;
}

static bool petta_repra_plain_symbol(const char *text) {
    return text &&
           (petta_repra_plain_identifier(text) ||
           petta_repra_plain_graphic(text) ||
           strcmp(text, "{}") == 0 ||
           strcmp(text, "!") == 0 ||
           strcmp(text, ";") == 0);
}

static void petta_repra_append_symbol(
    StringBuf *output, const char *text) {
    if (petta_repra_plain_symbol(text)) {
        sb_append(output, text);
        return;
    }
    sb_append_char(output, '\'');
    for (const unsigned char *cursor =
             (const unsigned char *)(text ? text : "");
         *cursor; cursor++) {
        switch (*cursor) {
        case '\'': sb_append(output, "\\\'"); break;
        case '\\': sb_append(output, "\\\\"); break;
        case '\n': sb_append(output, "\\n"); break;
        case '\r': sb_append(output, "\\r"); break;
        case '\t': sb_append(output, "\\t"); break;
        default: sb_append_char(output, (char)*cursor); break;
        }
    }
    sb_append_char(output, '\'');
}

static void petta_repra_append_string(
    StringBuf *output, const char *text, size_t len) {
    sb_append_char(output, '"');
    const unsigned char *bytes = (const unsigned char *)(text ? text : "");
    for (size_t i = 0u; i < len; i++) {
        switch (bytes[i]) {
        case '"': sb_append(output, "\\\""); break;
        case '\\': sb_append(output, "\\\\"); break;
        case '\n': sb_append(output, "\\n"); break;
        case '\r': sb_append(output, "\\r"); break;
        case '\t': sb_append(output, "\\t"); break;
        /* The key is a symbol, which cannot hold NUL: SWI's escape. */
        case '\0': sb_append(output, "\\000\\"); break;
        default: sb_append_char(output, (char)bytes[i]); break;
        }
    }
    sb_append_char(output, '"');
}

/* A machine integer in decimal, as "%" PRId64 writes it. */
static void petta_repra_append_int(StringBuf *output, int64_t value) {
    char digits[24];
    size_t at = sizeof(digits);
    uint64_t magnitude = value < 0 ? (uint64_t)0 - (uint64_t)value
                                   : (uint64_t)value;
    do {
        digits[--at] = (char)('0' + magnitude % 10u);
        magnitude /= 10u;
    } while (magnitude != 0u);
    if (value < 0)
        digits[--at] = '-';
    sb_append_n(output, digits + at, sizeof(digits) - at);
}

/*
 * PeTTa's repra/1 is SWI term_to_atom/2: expressions are Prolog lists and
 * atoms use quoted(true) syntax.  Render directly instead of entering SWI on
 * every key; tile-style programs deliberately use the resulting Symbol as a
 * hashed set key.  The explicit stack keeps this safe for deep MeTTa data.
 */
static bool petta_repra_render(
    Arena *arena, Atom *root, StringBuf *output) {
    PettaRepraStack stack = {0};
    bool ok = root && output;
    if (ok)
        ok = petta_repra_push_atom(&stack, root);

    while (ok && stack.length > 0u) {
        PettaRepraAction action = stack.items[--stack.length];
        if (action.kind == PETTA_REPRA_CHAR) {
            sb_append_char(output, action.character);
            continue;
        }

        Atom *atom = action.atom;
        if (!atom) {
            ok = false;
            break;
        }
        switch (atom->kind) {
        case ATOM_SYMBOL:
            petta_repra_append_symbol(
                output, atom_symbol_bytes(atom));
            break;
        case ATOM_VAR: {
            char variable[64];
            int length = cetta_frame_identity_is_none(
                             var_epoch_suffix(atom->var_id))
                ? snprintf(variable, sizeof(variable), "_V%" PRIu64,
                           atom->var_id.base)
                : snprintf(variable, sizeof(variable),
                           "_V%" PRIu64 "_%" PRIu64, atom->var_id.base,
                           atom->var_id.epoch.word);
            if (length <= 0 || (size_t)length >= sizeof(variable)) {
                ok = false;
                break;
            }
            sb_append_n(output, variable, (size_t)length);
            break;
        }
        case ATOM_GROUNDED:
            switch (atom->ground.gkind) {
            case GV_INT:
                petta_repra_append_int(output, atom->ground.ival);
                break;
            case GV_FLOAT:
            case GV_BIGINT:
            case GV_RATIONAL: {
                char *rendered = cetta_petta_number_to_string(arena, atom);
                if (!rendered) {
                    ok = false;
                    break;
                }
                sb_append(output, rendered);
                break;
            }
            case GV_BOOL:
                sb_append(output, atom->ground.bval ? "true" : "false");
                break;
            case GV_STRING:
                petta_repra_append_string(output, atom->ground.sval,
                                          atom->ground.slen);
                break;
            case GV_STRUCTURAL: {
                char text[256];
                size_t length = atom_structural_display(atom, text, sizeof(text));
                if (length < sizeof(text)) sb_append(output, text);
                else {
                    char *long_text = cetta_malloc(length + 1u);
                    atom_structural_display(atom, long_text, length + 1u);
                    sb_append(output, long_text);
                    free(long_text);
                }
                break;
            }
            case GV_SEAL: {
                /* The public observer, (Sealed NICK): never authority. */
                char text[256];
                size_t length = atom_seal_display_text(atom, text,
                                                       sizeof(text));
                if (length < sizeof(text)) {
                    sb_append(output, text);
                } else {
                    char *long_text = cetta_malloc(length + 1u);
                    atom_seal_display_text(atom, long_text, length + 1u);
                    sb_append(output, long_text);
                    free(long_text);
                }
                break;
            }
            case GV_SPACE:
            case GV_STATE:
            case GV_CAPTURE:
            case GV_BINDINGS:
            case GV_TENSOR:
            case GV_FOREIGN:
            case GV_TERM_GRAPH:
            case GV_PRIME_NEED_CAPABILITY:
            case GV_PRIME_CONTEXT:
            case GV_INTERNAL_TAG:
                ok = false;
                break;
            }
            break;
        case ATOM_EXPR: {
            PettaCallableIdentity identity;
            if (atom_petta_callable_identity(atom, &identity)) {
                char spelling[CETTA_GENERATED_NAME_SPELLING_MAX];
                size_t length = petta_callable_identity_spell(
                    identity, spelling, sizeof(spelling));
                if (length == 0u) {
                    ok = false;
                    break;
                }
                sb_append_n(output, spelling, length);
                break;
            }
            if (atom_is_petta_partial(atom)) {
                sb_append(output, "partial(");
                ok = petta_repra_push_char(&stack, ')') &&
                     petta_repra_push_atom(&stack, atom->expr.elems[2]) &&
                     petta_repra_push_char(&stack, ',') &&
                     petta_repra_push_atom(&stack, atom->expr.elems[1]);
                break;
            }
            Atom *compound = NULL;
            /* A list value is written as the translator's encoding of it,
             * (__tr_list_cons x ... __tr_list_nil), the term upstream PeTTa
             * holds for it; its elements are written as they are reached. */
            if (atom_is_list_form(atom)) {
                bool open = atom_is_list_rest(atom);
                CettaExprLen elems = atom->expr.len - 1u - (open ? 1u : 0u);
                Atom *cons = atom_symbol(arena, "__tr_list_cons");
                Atom *tail = open ? atom->expr.elems[atom->expr.len - 1u]
                                  : atom_symbol(arena, "__tr_list_nil");
                for (CettaExprIndex index = elems; index > 0u && tail; index--)
                    tail = atom_expr3(arena, cons, atom->expr.elems[index], tail);
                if (!cons || !tail) {
                    ok = false;
                    break;
                }
                if (tail->kind != ATOM_EXPR) {
                    petta_repra_append_symbol(
                        output, atom_symbol_bytes(tail));
                    break;
                }
                atom = tail;
            }
            if (atom_petta_prolog_compound_body(atom, &compound)) {
                CettaExprLen length = compound->expr.len;
                petta_repra_append_symbol(
                    output,
                    atom_symbol_bytes(compound->expr.elems[0]));
                if (length == 1u)
                    break;
                sb_append_char(output, '(');
                if (!petta_repra_push_char(&stack, ')')) {
                    ok = false;
                    break;
                }
                for (CettaExprIndex index = length;
                     index > 1u; index--) {
                    if (!petta_repra_push_atom(
                            &stack,
                            compound->expr.elems[index - 1u]) ||
                        (index > 2u &&
                         !petta_repra_push_char(&stack, ','))) {
                        ok = false;
                        break;
                    }
                }
                break;
            }
            if (petta_semantics_is_open_cons_value(atom)) {
                Atom *materialized =
                    petta_semantics_materialize_closed_logical_list(
                        arena, atom);
                if (!materialized) {
                    sb_append_char(output, '[');
                    ok = petta_repra_push_partial_list(&stack, atom);
                    break;
                }
                /* Cells ending in a list close to a list value, which is
                 * written as one. */
                if (atom_is_list_form(materialized)) {
                    if (!petta_repra_push_atom(&stack, materialized))
                        ok = false;
                    break;
                }
                atom = materialized;
            }
            sb_append_char(output, '[');
            if (!petta_repra_push_char(&stack, ']')) {
                ok = false;
                break;
            }
            for (CettaExprIndex index = atom->expr.len;
                 index > 0u; index--) {
                if (!petta_repra_push_atom(
                        &stack, atom->expr.elems[index - 1u]) ||
                    (index > 1u &&
                     !petta_repra_push_char(&stack, ','))) {
                    ok = false;
                    break;
                }
            }
            break;
        }
        }
    }
    free(stack.items);
    return ok;
}

static uint32_t next_pow2_u32(uint32_t n) {
    uint32_t cap = 1;
    while (cap < n && cap < (UINT32_MAX >> 1))
        cap <<= 1;
    return cap;
}

static void fold_var_map_init(FoldVarMap *map) {
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static void fold_var_map_free(FoldVarMap *map) {
    free(map->items);
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static Atom *fold_var_map_lookup(FoldVarMap *map, VarId var_id) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (var_id_eq(map->items[i].var_id, var_id))
            return map->items[i].mapped;
    }
    return NULL;
}

static Atom *fold_var_map_add_fresh(FoldVarMap *map, Arena *a,
                                    Atom *source_var) {
    Atom *fresh = atom_var_like(a, source_var, fresh_var_id());
    if (!fresh) return NULL;
    if (map->len >= map->cap) {
        map->cap = map->cap ? map->cap * 2 : 8;
        map->items = cetta_realloc(map->items, sizeof(FoldVarMapEntry) * map->cap);
    }
    map->items[map->len].var_id = source_var->var_id;
    map->items[map->len].mapped = fresh;
    map->len++;
    return fresh;
}

static Atom *grounded_call_expr(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    Atom **elems = arena_alloc(a, sizeof(Atom *) * (nargs + 1));
    elems[0] = head;
    for (uint32_t i = 0; i < nargs; i++)
        elems[i + 1] = args[i];
    return atom_expr(a, elems, nargs + 1);
}

static Atom *foldl_bind_step_atom_impl(Arena *a, Atom *atom,
                                       Atom *acc_var, Atom *acc_val,
                                       Atom *item_var, Atom *item_val,
                                       FoldVarMap *fresh_vars) {
    /* A closed subterm binds nothing and has nothing to freshen: a value the
     * step captured is shared, not walked once per element. */
    if (!atom_has_vars(atom))
        return atom;
    switch (atom->kind) {
    case ATOM_VAR:
        if (acc_var && var_id_eq(atom->var_id, acc_var->var_id))
            return acc_val;
        if (item_var && var_id_eq(atom->var_id, item_var->var_id))
            return item_val;
        {
            Atom *mapped = fold_var_map_lookup(fresh_vars, atom->var_id);
            if (mapped)
                return mapped;
            return fold_var_map_add_fresh(fresh_vars, a, atom);
        }
    case ATOM_EXPR: {
        /* The children array is made at the first child that changes. */
        Atom **elems = NULL;
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            Atom *child = foldl_bind_step_atom_impl(a, atom->expr.elems[i],
                                                    acc_var, acc_val,
                                                    item_var, item_val,
                                                    fresh_vars);
            if (!elems && child != atom->expr.elems[i]) {
                elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
                memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
            }
            if (elems)
                elems[i] = child;
        }
        return elems ? atom_expr(a, elems, atom->expr.len) : atom;
    }
    default:
        return atom;
    }
}

Atom *cetta_fold_bind_step_atom(Arena *a, Atom *atom,
                                Atom *acc_var, Atom *acc_val,
                                Atom *item_var, Atom *item_val) {
    FoldVarMap fresh_vars;
    fold_var_map_init(&fresh_vars);
    Atom *bound = foldl_bind_step_atom_impl(a, atom,
                                            acc_var, acc_val,
                                            item_var, item_val,
                                            &fresh_vars);
    fold_var_map_free(&fresh_vars);
    return bound;
}

/* Whether the operation now dispatching raised its result: set where an
 * operation constructs its own error, never by an Error it returns as data
 * (grounded_call). */
static __thread bool g_grounded_raised;
static __thread bool g_grounded_interrupted;

/* These observers read authored syntax. Private held-data carriers are
 * transparent at every position, while opaque resources remain leaves.
 * Projection refusal is an interrupted observation, never inequality. */
static bool grounded_observe_syntax_pair(
    Arena *arena, Atom **args, Atom **left, Atom **right) {
    *left = args[0];
    *right = args[1];
    if (!eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_PRIME)
        return true;
    *left = atom_prime_held_strip(arena, *left);
    *right = *left ? atom_prime_held_strip(arena, *right) : NULL;
    if (*left && *right)
        return true;
    if (eval_native_interrupt)
        eval_native_interrupt(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
    g_grounded_interrupted = true;
    return false;
}

/* The operation's own error: (Error call reason), raised. */
static Atom *grounded_raise(Arena *a, Atom *head, Atom **args,
                            uint32_t nargs, Atom *reason) {
    g_grounded_raised = true;
    return atom_error(a, grounded_call_expr(a, head, args, nargs), reason);
}

static Atom *grounded_bad_arg_type(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                                   int bad_idx, Atom *expected_type, Atom *actual_atom) {
    Atom *actual_type = (actual_atom && actual_atom->kind == ATOM_GROUNDED)
        ? get_grounded_type(a, actual_atom)
        : get_meta_type(a, actual_atom);
    Atom *reason = atom_expr(a, (Atom*[]){
        atom_symbol(a, "BadArgType"),
        atom_int(a, bad_idx),
        expected_type,
        actual_type
    }, 4);
    return grounded_raise(a, head, args, nargs, reason);
}

static Atom *grounded_string_error(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                                   const char *message) {
    return grounded_raise(a, head, args, nargs, atom_symbol(a, message));
}

static Atom *grounded_incorrect_arity(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    return grounded_raise(a, head, args, nargs,
                          atom_symbol(a, "IncorrectNumberOfArguments"));
}

static Atom *grounded_expr_message_error(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                                         const char *prefix, Atom *expr) {
    char buf[1024];
    int pos = snprintf(buf, sizeof(buf), "%s", prefix);
    if (pos < 0) pos = 0;
    if ((size_t)pos < sizeof(buf)) {
        FILE *tmp = fmemopen(buf + pos, sizeof(buf) - (size_t)pos, "w");
        if (tmp) {
            atom_print(expr, tmp);
            fclose(tmp);
        }
    }
    buf[sizeof(buf) - 1] = '\0';
    return grounded_raise(a, head, args, nargs, atom_symbol(a, buf));
}

static bool find_unused_alpha_equal_atom(Atom **elems, bool *used,
                                         CettaExprLen len, Atom *candidate,
                                         CettaExprIndex *out_index) {
    for (CettaExprIndex i = 0; i < len; i++) {
        if (!used[i] && atom_alpha_eq(elems[i], candidate)) {
            if (out_index)
                *out_index = i;
            return true;
        }
    }
    return false;
}

#define GROUNDED_OP_CACHE_CAP 64u

enum {
    GROUNDED_OP_CACHE_COMMON = 1u << 0,
    GROUNDED_OP_CACHE_PRIME = 1u << 1,
    GROUNDED_OP_CACHE_PETTA = 1u << 2,
    GROUNDED_OP_CACHE_DEPENDENT_TYPING = 1u << 3,
    /* Operators only CeTTa's own dialects define: neither PeTTa's reference
       nor Hyperon, which he-compat follows, has them, so there they stay
       data. */
    GROUNDED_OP_CACHE_CETTA_ONLY = 1u << 4,
    GROUNDED_OP_CACHE_NON_PETTA = 1u << 5,
};

typedef struct {
    const SymbolTable *table;
    uint64_t table_instance_id;
    SymbolId ids[GROUNDED_OP_CACHE_CAP];
    uint8_t capabilities[GROUNDED_OP_CACHE_CAP];
} GroundedOpCache;

static _Thread_local GroundedOpCache g_grounded_op_cache;

static bool grounded_op_capabilities_apply(uint8_t capabilities) {
    if ((capabilities & GROUNDED_OP_CACHE_COMMON) != 0u)
        return true;
    if (capabilities == 0u)
        return false;

    const CettaLanguageId language_id = eval_current_language_id
        ? eval_current_language_id() : CETTA_LANGUAGE_HE;
    if ((capabilities & GROUNDED_OP_CACHE_NON_PETTA) != 0u)
        return language_id != CETTA_LANGUAGE_PETTA;
    if ((capabilities & GROUNDED_OP_CACHE_CETTA_ONLY) != 0u)
        return language_id != CETTA_LANGUAGE_PETTA &&
            !(language_id == CETTA_LANGUAGE_HE &&
              eval_current_uses_rust_he_compat_semantics());
    if (language_id == CETTA_LANGUAGE_PRIME &&
        (capabilities & GROUNDED_OP_CACHE_PRIME) != 0u) {
        return true;
    }
    if (language_id == CETTA_LANGUAGE_PETTA &&
        (capabilities & GROUNDED_OP_CACHE_PETTA) != 0u) {
        return true;
    }
    return (capabilities & GROUNDED_OP_CACHE_DEPENDENT_TYPING) != 0u &&
        language_id != CETTA_LANGUAGE_HE &&
        eval_current_profile_enables_dependent_telescope &&
        eval_current_profile_enables_dependent_telescope();
}

bool grounded_op_is_library_native(SymbolId head) {
    uint32_t flags = symbol_flags(g_symbols, head);
    if (flags & CETTA_SYMBOL_FLAG_LIBRARY_NATIVE_OP)
        return true;
    if (flags & CETTA_SYMBOL_FLAG_STATIC_GROUNDED_OP)
        return false;
    const char *name = symbol_bytes(g_symbols, head);
    return name && strncmp(name, "__cetta_lib_", 12u) == 0;
}

bool is_grounded_op(SymbolId id) {
    if (id == SYMBOL_ID_NONE)
        return false;
    extern uint32_t cetta_foreign_objects_any_enabled __attribute__((weak));
    if (!(&cetta_foreign_objects_any_enabled) ||
        __builtin_expect(
            __atomic_load_n(&cetta_foreign_objects_any_enabled, __ATOMIC_ACQUIRE) != 0u,
            0)) {
        extern bool eval_current_python_object_head(SymbolId) __attribute__((weak));
        if (eval_current_python_object_head && eval_current_python_object_head(id))
            return true;
    }
    /* Standalone PeTTa implements its standard inequality in C. With SWI,
     * its library owns the operation, including permitted redefinitions.
     * Other dialects retain their own interpretation of this spelling. */
    if (id == g_builtin_syms.op_neq) {
#if CETTA_BUILD_WITH_LIB_PROLOG
        return false;
#else
        return eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA;
#endif
    }
    if (grounded_op_is_pattern(id))
        return eval_current_pattern_head && eval_current_pattern_head(id) != SYMBOL_ID_NONE;
    /* These appended opcodes have a language-specific policy. Keep
     * the decision outside the symbol cache so a session/profile handoff
     * cannot reuse another profile's permission. */
    if (grounded_op_is_term_order(id))
        return eval_current_builtin_allowed &&
            eval_current_builtin_allowed(symbol_bytes(g_symbols, id));

    const uint64_t table_instance_id =
        symbol_table_instance_id(g_symbols);
    GroundedOpCache *cache = &g_grounded_op_cache;
    if (cache->table != g_symbols ||
        cache->table_instance_id != table_instance_id) {
        memset(cache, 0, sizeof(*cache));
        cache->table = g_symbols;
        cache->table_instance_id = table_instance_id;
    }
    size_t cache_slot =
        ((size_t)id * UINT32_C(2654435761)) &
        (GROUNDED_OP_CACHE_CAP - 1u);
    if (cache->ids[cache_slot] == id)
        return grounded_op_capabilities_apply(
            cache->capabilities[cache_slot]);

    uint8_t capabilities = 0u;
    if (grounded_op_is_cetta_only(id)) {
        capabilities = GROUNDED_OP_CACHE_CETTA_ONLY;
        goto classified;
    }
    /* PeTTa owns trace! as a written sequencing form, rather than a
     * function over completed arguments. Other dialects retain their
     * grounded operation, including HE-compatible profiles. */
    if (id == g_builtin_syms.trace_bang) {
        capabilities = GROUNDED_OP_CACHE_NON_PETTA;
        goto classified;
    }
    /* Compiled operators are opcodes: dispatch their interned IDs before
       consulting any extensible name-based registry. */
    if ((symbol_flags(g_symbols, id) &
         CETTA_SYMBOL_FLAG_STATIC_GROUNDED_OP) != 0u) {
        capabilities = GROUNDED_OP_CACHE_COMMON;
        goto classified;
    }

    /* Check __cetta_lib_ prefix via string lookup only for non-static IDs. */
    const char *name = symbol_bytes(g_symbols, id);
    if (name && strncmp(name, "__cetta_lib_", 12) == 0) {
        capabilities = GROUNDED_OP_CACHE_COMMON;
        goto classified;
    }

    /* Cache dialect membership rather than a result for the currently active
       profile.  Most symbols have no capability bits and stay on the universal
       false path; profile changes remain exact for the few dialect operators. */
    if (name) {
        bool prime_op = prime_semantics_is_op_id
            ? prime_semantics_is_op_id(id)
            : prime_semantics_is_op && prime_semantics_is_op(name);
        if (prime_op)
            capabilities |= GROUNDED_OP_CACHE_PRIME;

        bool typing_op = he_typing_is_op_id
            ? he_typing_is_op_id(id)
            : he_typing_is_op && he_typing_is_op(name);
        if (typing_op)
            capabilities |= GROUNDED_OP_CACHE_DEPENDENT_TYPING;
    }
    /* PeTTa's prelude defines repra, exp and the functions over SWI's
     * predicates in petta_prelude.h; other dialects do not. */
    if (petta_semantics_table_form(id) == PETTA_FORM_REPRA ||
        id == g_builtin_syms.petta_exp ||
        id == g_builtin_syms.petta_unifiable ||
        id == g_builtin_syms.petta_atom_concat ||
        id == g_builtin_syms.petta_atom_chars ||
        id == g_builtin_syms.petta_copy_term ||
        id == g_builtin_syms.petta_term_hash)
        capabilities |= GROUNDED_OP_CACHE_PETTA;

classified:
    cache->ids[cache_slot] = id;
    cache->capabilities[cache_slot] = capabilities;
    return grounded_op_capabilities_apply(capabilities);
}

/* ── Numeric arg extraction (int or float, promote to double) ──────────── */

typedef struct {
    double val;
    int64_t ival;
    Atom *bigint;
    Atom *rational;
    bool is_float;
    bool is_bigint;
    bool is_rational;
} NumArg;

static bool get_numeric_arg(Atom *a, NumArg *out) {
    if (!a || !out)
        return false;
    /*
     * The atoms `inf`, `-inf`, `nan`, `pi`, `e` and `epsilon` are numeric
     * constants at PeTTa's numeric-operation boundary.  `-inf` is the dual
     * of `inf` (the identity of max, as `inf` is of min); SWI's reader
     * leaves it an atom its evaluator rejects, an accident no program
     * relies on.  Keep the authored atom intact for quotation, equality,
     * and metatype observation; coerce it only here.
     */
    if (a->kind == ATOM_SYMBOL &&
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA) {
        double constant = 0.0;
        bool known = true;
        if (atom_symbol_equals_cstr(a, "inf"))
            constant = INFINITY;
        else if (atom_symbol_equals_cstr(a, "-inf"))
            constant = -INFINITY;
        else if (atom_symbol_equals_cstr(a, "nan"))
            constant = NAN;
        else if (atom_symbol_equals_cstr(a, "pi"))
            constant = acos(-1.0);
        else if (atom_symbol_equals_cstr(a, "e"))
            constant = exp(1.0);
        else if (atom_symbol_equals_cstr(a, "epsilon"))
            constant = DBL_EPSILON;
        else
            known = false;
        if (known) {
            out->val = constant;
            out->ival = 0;
            out->bigint = NULL;
            out->rational = NULL;
            out->is_float = true;
            out->is_bigint = false;
            out->is_rational = false;
            return true;
        }
    }
    if (a->kind != ATOM_GROUNDED) return false;
    if (a->ground.gkind == GV_INT) {
        out->val = (double)a->ground.ival;
        out->ival = a->ground.ival;
        out->bigint = NULL;
        out->rational = NULL;
        out->is_float = false;
        out->is_bigint = false;
        out->is_rational = false;
        return true;
    }
    if (a->ground.gkind == GV_BIGINT) {
        out->val = strtod(atom_bigint_cstr(a), NULL);
        out->ival = 0;
        out->bigint = a;
        out->rational = NULL;
        out->is_float = false;
        out->is_bigint = true;
        out->is_rational = false;
        return true;
    }
    if (a->ground.gkind == GV_RATIONAL) {
#if CETTA_BUILD_WITH_GMP
        mpq_t q;
        mpq_init(q);
        bool ok = atom_rational_get_mpq(a, q);
        out->val = ok ? mpq_get_d(q) : 0.0;
        mpq_clear(q);
#else
        CettaDecRat q;
        cetta_decrat_init(&q);
        out->val = cetta_decrat_set_atom(&q, a) ? cetta_decrat_get_d(&q) : 0.0;
        cetta_decrat_free(&q);
#endif
        out->ival = 0;
        out->bigint = NULL;
        out->rational = a;
        out->is_float = false;
        out->is_bigint = false;
        out->is_rational = true;
        return true;
    }
    if (a->ground.gkind == GV_FLOAT) {
        out->val = a->ground.fval;
        out->ival = 0;
        out->bigint = NULL;
        out->rational = NULL;
        out->is_float = true;
        out->is_bigint = false;
        out->is_rational = false;
        return true;
    }
    return false;
}

/* An integer pair takes the exact operation below. Constructing a
 * double first would print every large integer to decimal and parse
 * it again, even for an equality test. Mixed operands and the math
 * functions still request the original floating representation. */
static bool get_binary_arg(Atom *a, Atom *other, NumArg *out) {
    if (a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_BIGINT &&
        other && other->kind == ATOM_GROUNDED &&
        (other->ground.gkind == GV_INT || other->ground.gkind == GV_BIGINT)) {
        *out = (NumArg){.is_bigint = true, .bigint = a};
        return true;
    }
    return get_numeric_arg(a, out);
}

static bool get_numeric_arg_for_math(Atom *a, NumArg *out) {
    if (!get_numeric_arg(a, out))
        return false;
    if (eval_current_uses_rust_he_compat_semantics() && out->is_rational)
        return false;
    return true;
}

#if CETTA_BUILD_WITH_GMP
static bool num_arg_to_mpz(const NumArg *arg, mpz_t out) {
    if (!arg || arg->is_float || arg->is_rational)
        return false;
    if (arg->is_bigint)
        return atom_bigint_get_mpz(arg->bigint, out);
    uint64_t magnitude = arg->ival < 0
        ? (uint64_t)(-(arg->ival + 1)) + 1u
        : (uint64_t)arg->ival;
    mpz_import(out, 1, -1, sizeof(magnitude), 0, 0, &magnitude);
    if (arg->ival < 0)
        mpz_neg(out, out);
    return true;
}

static Atom *atom_from_mpz(Arena *a, const mpz_t value) {
    return atom_bigint_from_mpz(a, value);
}

typedef struct {
    mpz_t storage;
    mpz_srcptr value;
    bool owns_storage;
} IntegerMpzView;

static bool integer_mpz_view_init(const NumArg *arg, IntegerMpzView *view) {
    if (!arg || !view || arg->is_float || arg->is_rational)
        return false;
    view->value = NULL;
    view->owns_storage = false;
    if (arg->is_bigint) {
#if CETTA_PACK_NUMERALS
        /* A temporary operand needs no retained dense copy. */
        if (atom_bigint_is_compact(arg->bigint)) {
            mpz_init(view->storage);
            if (!atom_bigint_get_mpz(arg->bigint, view->storage)) {
                mpz_clear(view->storage);
                return false;
            }
            view->owns_storage = true;
            view->value = view->storage;
            return true;
        }
#endif
        view->value = atom_bigint_mpz_view(arg->bigint);
        return view->value != NULL;
    }
    mpz_init(view->storage);
    view->owns_storage = true;
    uint64_t magnitude = arg->ival < 0
        ? (uint64_t)(-(arg->ival + 1)) + 1u
        : (uint64_t)arg->ival;
    mpz_import(view->storage, 1, -1, sizeof(magnitude), 0, 0, &magnitude);
    if (arg->ival < 0)
        mpz_neg(view->storage, view->storage);
    view->value = view->storage;
    return true;
}

static void integer_mpz_view_clear(IntegerMpzView *view) {
    if (view && view->owns_storage)
        mpz_clear(view->storage);
}

static Atom *atom_from_integral_double(Arena *a, double value) {
    if (!isfinite(value))
        return NULL;
    mpz_t integer;
    mpz_init(integer);
    mpz_set_d(integer, value);
    Atom *result = atom_from_mpz(a, integer);
    mpz_clear(integer);
    return result;
}

static bool num_arg_to_mpq(const NumArg *arg, mpq_t out) {
    if (!arg || arg->is_float)
        return false;
    if (arg->is_rational)
        return atom_rational_get_mpq(arg->rational, out);
    mpz_t z;
    mpz_init(z);
    bool ok = num_arg_to_mpz(arg, z);
    if (ok)
        mpq_set_z(out, z);
    mpz_clear(z);
    return ok;
}

static bool num_arg_compare_value(
    const NumArg *left, const NumArg *right, int *ordering) {
    if (!left || !right || !ordering)
        return false;
    if (left->is_float && right->is_float) {
        if (isnan(left->val) || isnan(right->val))
            return false;
        *ordering = left->val < right->val
            ? -1
            : left->val > right->val ? 1 : 0;
        return true;
    }
    if (left->is_float || right->is_float) {
        const NumArg *exact = left->is_float ? right : left;
        double floating = left->is_float ? left->val : right->val;
        if (isnan(floating))
            return false;
        if (isinf(floating)) {
            int exact_against_float = signbit(floating) ? 1 : -1;
            *ordering = left->is_float
                ? -exact_against_float
                : exact_against_float;
            return true;
        }
        mpq_t exact_value;
        mpq_t float_value;
        mpq_inits(exact_value, float_value, NULL);
        bool converted = num_arg_to_mpq(exact, exact_value);
        if (converted)
            mpq_set_d(float_value, floating);
        int exact_against_float = converted
            ? mpq_cmp(exact_value, float_value)
            : 0;
        mpq_clears(exact_value, float_value, NULL);
        if (!converted)
            return false;
        exact_against_float =
            exact_against_float < 0
                ? -1
                : exact_against_float > 0 ? 1 : 0;
        *ordering = left->is_float
            ? -exact_against_float
            : exact_against_float;
        return true;
    }

    mpq_t left_value;
    mpq_t right_value;
    mpq_inits(left_value, right_value, NULL);
    bool converted =
        num_arg_to_mpq(left, left_value) &&
        num_arg_to_mpq(right, right_value);
    int result = converted ? mpq_cmp(left_value, right_value) : 0;
    mpq_clears(left_value, right_value, NULL);
    if (!converted)
        return false;
    *ordering = result < 0 ? -1 : result > 0 ? 1 : 0;
    return true;
}

static Atom *atom_from_mpq(Arena *a, const mpq_t value) {
    return atom_rational_from_mpq(a, value);
}

static Atom *grounded_atom_from_mpq(Arena *a, Atom *head, Atom **args,
                                    uint32_t nargs, const mpq_t value) {
    (void)head;
    (void)args;
    (void)nargs;
    return atom_from_mpq(a, value);
}

static Atom *atom_from_floor_div_mpq(Arena *a, const mpq_t lhs,
                                     const mpq_t rhs) {
    if (mpq_sgn(rhs) == 0)
        return NULL;
    mpq_t q;
    mpz_t z;
    mpq_init(q);
    mpz_init(z);
    mpq_div(q, lhs, rhs);
    mpz_fdiv_q(z, mpq_numref(q), mpq_denref(q));
    Atom *out = atom_from_mpz(a, z);
    mpz_clear(z);
    mpq_clear(q);
    return out;
}

static Atom *atom_from_rational_abs(Arena *a, Atom *head, Atom **args,
                                    uint32_t nargs, const NumArg *arg) {
    mpq_t q;
    mpq_init(q);
    bool ok = num_arg_to_mpq(arg, q);
    if (ok && mpq_sgn(q) < 0)
        mpq_neg(q, q);
    Atom *out = ok ? grounded_atom_from_mpq(a, head, args, nargs, q) : NULL;
    mpq_clear(q);
    return out;
}

static Atom *atom_from_rational_integer_part(Arena *a, const NumArg *arg,
                                             SymbolId op) {
    mpq_t q;
    mpz_t z;
    mpq_init(q);
    mpz_init(z);
    bool ok = num_arg_to_mpq(arg, q);
    if (ok) {
        if (op == g_builtin_syms.trunc_math)
            mpz_tdiv_q(z, mpq_numref(q), mpq_denref(q));
        else if (op == g_builtin_syms.floor_math)
            mpz_fdiv_q(z, mpq_numref(q), mpq_denref(q));
        else
            mpz_cdiv_q(z, mpq_numref(q), mpq_denref(q));
    }
    Atom *out = ok ? atom_from_mpz(a, z) : NULL;
    mpz_clear(z);
    mpq_clear(q);
    return out;
}

static Atom *atom_from_rational_round(Arena *a, const NumArg *arg) {
    mpq_t q;
    mpz_t abs_num, quotient, remainder, twice_remainder;
    mpq_init(q);
    mpz_inits(abs_num, quotient, remainder, twice_remainder, NULL);
    bool ok = num_arg_to_mpq(arg, q);
    if (ok) {
        int sign = mpq_sgn(q);
        mpz_abs(abs_num, mpq_numref(q));
        mpz_tdiv_qr(quotient, remainder, abs_num, mpq_denref(q));
        mpz_mul_ui(twice_remainder, remainder, 2u);
        if (mpz_cmp(twice_remainder, mpq_denref(q)) >= 0)
            mpz_add_ui(quotient, quotient, 1u);
        if (sign < 0)
            mpz_neg(quotient, quotient);
    }
    Atom *out = ok ? atom_from_mpz(a, quotient) : NULL;
    mpz_clears(abs_num, quotient, remainder, twice_remainder, NULL);
    mpq_clear(q);
    return out;
}

static Atom *atom_from_rational_square_root(Arena *a, Atom *head, Atom **args,
                                            uint32_t nargs, const NumArg *arg,
                                            bool *was_exact) {
    mpq_t q;
    mpz_t num_root, den_root;
    mpq_init(q);
    mpz_inits(num_root, den_root, NULL);
    *was_exact = false;
    bool ok = num_arg_to_mpq(arg, q);
    Atom *out = NULL;
    if (ok && mpq_sgn(q) >= 0 &&
        mpz_perfect_square_p(mpq_numref(q)) &&
        mpz_perfect_square_p(mpq_denref(q))) {
        mpq_t root;
        mpq_init(root);
        mpz_sqrt(num_root, mpq_numref(q));
        mpz_sqrt(den_root, mpq_denref(q));
        mpq_set_num(root, num_root);
        mpq_set_den(root, den_root);
        mpq_canonicalize(root);
        out = grounded_atom_from_mpq(a, head, args, nargs, root);
        *was_exact = true;
        mpq_clear(root);
    }
    mpz_clears(num_root, den_root, NULL);
    mpq_clear(q);
    return out;
}
#else
/* Without GMP the same helpers compute on decimal integers and rationals
 * (decimal_integer.h): every value and every answer is the one above. */
static bool num_arg_to_decint(const NumArg *arg, CettaDecInt *out) {
    if (!arg || arg->is_float || arg->is_rational)
        return false;
    if (arg->is_bigint)
        return cetta_decint_set_atom(out, arg->bigint);
    return cetta_decint_set_i64(out, arg->ival);
}

static bool num_arg_to_decrat(const NumArg *arg, CettaDecRat *out) {
    if (!arg || arg->is_float)
        return false;
    if (arg->is_rational)
        return cetta_decrat_set_atom(out, arg->rational);
    CettaDecInt z;
    cetta_decint_init(&z);
    bool ok = num_arg_to_decint(arg, &z) && cetta_decrat_set_int(out, &z);
    cetta_decint_free(&z);
    return ok;
}

static Atom *atom_from_integral_double(Arena *a, double value) {
    if (!isfinite(value))
        return NULL;
    CettaDecInt z;
    cetta_decint_init(&z);
    Atom *result = cetta_decint_set_d(&z, value) ? cetta_decint_atom(a, &z) : NULL;
    cetta_decint_free(&z);
    return result;
}

static bool num_arg_compare_value(
    const NumArg *left, const NumArg *right, int *ordering) {
    if (!left || !right || !ordering)
        return false;
    if (left->is_float && right->is_float) {
        if (isnan(left->val) || isnan(right->val))
            return false;
        *ordering = left->val < right->val
            ? -1
            : left->val > right->val ? 1 : 0;
        return true;
    }
    CettaDecRat lv, rv;
    cetta_decrat_init(&lv);
    cetta_decrat_init(&rv);
    bool converted;
    if (left->is_float || right->is_float) {
        const NumArg *exact = left->is_float ? right : left;
        double floating = left->is_float ? left->val : right->val;
        if (isnan(floating)) {
            cetta_decrat_free(&lv);
            cetta_decrat_free(&rv);
            return false;
        }
        if (isinf(floating)) {
            cetta_decrat_free(&lv);
            cetta_decrat_free(&rv);
            int exact_against_float = signbit(floating) ? 1 : -1;
            *ordering = left->is_float
                ? -exact_against_float
                : exact_against_float;
            return true;
        }
        converted = num_arg_to_decrat(exact, &lv) && cetta_decrat_set_d(&rv, floating);
        int exact_against_float = converted ? cetta_decrat_cmp(&lv, &rv) : 0;
        *ordering = left->is_float ? -exact_against_float : exact_against_float;
    } else {
        converted = num_arg_to_decrat(left, &lv) && num_arg_to_decrat(right, &rv);
        *ordering = converted ? cetta_decrat_cmp(&lv, &rv) : 0;
    }
    cetta_decrat_free(&lv);
    cetta_decrat_free(&rv);
    return converted;
}

static Atom *atom_from_rational_abs(Arena *a, Atom *head, Atom **args,
                                    uint32_t nargs, const NumArg *arg) {
    (void)head;
    (void)args;
    (void)nargs;
    CettaDecRat q;
    cetta_decrat_init(&q);
    bool ok = num_arg_to_decrat(arg, &q);
    q.num.neg = false;
    Atom *out = ok ? cetta_decrat_atom(a, &q) : NULL;
    cetta_decrat_free(&q);
    return out;
}

static Atom *atom_from_rational_integer_part(Arena *a, const NumArg *arg,
                                             SymbolId op) {
    CettaDecRat q;
    CettaDecInt z;
    cetta_decrat_init(&q);
    cetta_decint_init(&z);
    bool ok = num_arg_to_decrat(arg, &q) &&
              (op == g_builtin_syms.trunc_math ? cetta_decrat_trunc(&z, &q)
               : op == g_builtin_syms.floor_math ? cetta_decrat_floor(&z, &q)
                                                 : cetta_decrat_ceil(&z, &q));
    Atom *out = ok ? cetta_decint_atom(a, &z) : NULL;
    cetta_decint_free(&z);
    cetta_decrat_free(&q);
    return out;
}

static Atom *atom_from_rational_round(Arena *a, const NumArg *arg) {
    /* Half away from zero: |n| = q d + r, one more when 2r >= d. */
    CettaDecRat q;
    CettaDecInt mag, quotient, remainder, twice, two, one;
    cetta_decrat_init(&q);
    cetta_decint_init(&mag);
    cetta_decint_init(&quotient);
    cetta_decint_init(&remainder);
    cetta_decint_init(&twice);
    cetta_decint_init(&two);
    cetta_decint_init(&one);
    bool ok = num_arg_to_decrat(arg, &q) &&
              cetta_decint_abs(&mag, &q.num) &&
              cetta_decint_tdivmod(&quotient, &remainder, &mag, &q.den) &&
              cetta_decint_set_i64(&two, 2) && cetta_decint_set_i64(&one, 1) &&
              cetta_decint_mul(&twice, &remainder, &two);
    if (ok && cetta_decint_cmp(&twice, &q.den) >= 0)
        ok = cetta_decint_add(&quotient, &quotient, &one);
    if (ok && q.num.neg)
        ok = cetta_decint_neg(&quotient, &quotient);
    Atom *out = ok ? cetta_decint_atom(a, &quotient) : NULL;
    cetta_decint_free(&mag);
    cetta_decint_free(&quotient);
    cetta_decint_free(&remainder);
    cetta_decint_free(&twice);
    cetta_decint_free(&two);
    cetta_decint_free(&one);
    cetta_decrat_free(&q);
    return out;
}

static Atom *atom_from_rational_square_root(Arena *a, Atom *head, Atom **args,
                                            uint32_t nargs, const NumArg *arg,
                                            bool *was_exact) {
    (void)head;
    (void)args;
    (void)nargs;
    CettaDecRat q, root;
    cetta_decrat_init(&q);
    cetta_decrat_init(&root);
    *was_exact = false;
    bool num_exact = false, den_exact = false;
    bool ok = num_arg_to_decrat(arg, &q) && cetta_decrat_sign(&q) >= 0 &&
              cetta_decint_sqrt(&root.num, &q.num, &num_exact) &&
              cetta_decint_sqrt(&root.den, &q.den, &den_exact);
    Atom *out = NULL;
    if (ok && num_exact && den_exact && cetta_decrat_canonicalize(&root)) {
        out = cetta_decrat_atom(a, &root);
        *was_exact = out != NULL;
    }
    cetta_decrat_free(&q);
    cetta_decrat_free(&root);
    return out;
}
#endif

static Atom *grounded_division_by_zero(Arena *a, Atom *head, Atom **args,
                                       uint32_t nargs);

/* HE's numbers follow Hyperon in every HE profile but extended: integer
 * division truncates, the remainder takes the dividend's sign, and a
 * function outside its domain answers NaN or an infinity. he keeps CeTTa's
 * exact integers and rationals. */
static bool grounded_language_is_he(void) {
    return eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE;
}

/* Hyperon raises a float to an integer power with Rust's powi, which is
 * compiler-rt's __powidf2: the result multiplied by successive squares of
 * the base, then inverted for a negative power. */
static double grounded_rust_powi(double base, int32_t power) {
    bool reciprocal = power < 0;
    double result = 1.0;
    for (;;) {
        if (power & 1)
            result *= base;
        power /= 2;
        if (power == 0)
            break;
        base *= base;
    }
    return reciprocal ? 1.0 / result : result;
}

static bool grounded_uses_rust_numbers(void) {
    return eval_current_uses_rust_he_compat_semantics() ||
        (eval_current_language_id &&
         eval_current_language_id() == CETTA_LANGUAGE_HE &&
         !(eval_current_profile_enables_cetta_extensions &&
           eval_current_profile_enables_cetta_extensions()));
}

/* In extended, % pairs with // as Python pairs them, so that
 * a == (a // b) * b + a % b: the quotient is floored and the remainder takes
 * the divisor's sign.  PeTTa's mod floors integers too; the other HE
 * profiles keep Hyperon's truncating remainder, and other dialects theirs. */
static bool grounded_uses_python_division(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_HE &&
           !grounded_uses_rust_numbers();
}

bool grounded_remainder_floors(void) {
    return grounded_uses_python_division() ||
        (eval_current_language_id &&
         eval_current_language_id() == CETTA_LANGUAGE_PETTA);
}

bool grounded_quotient_rounds(void) {
    return grounded_uses_rust_numbers();
}

/* Floor division of floats and its remainder, computed as CPython's divmod
 * does: the quotient is the floor of the exact quotient, so (// 1 0.1) is
 * 9.0 although 1 / 0.1 rounds to 10.0.  A zero divisor gives what IEEE
 * arithmetic gives: an infinite or NaN quotient and a NaN remainder. */
static void grounded_float_floor_divmod(double dividend, double divisor,
                                        double *quotient,
                                        double *remainder) {
    if (divisor == 0.0) {
        *quotient = floor(dividend / divisor);
        *remainder = fmod(dividend, divisor);
        return;
    }
    double mod = fmod(dividend, divisor);
    double div = (dividend - mod) / divisor;
    if (mod != 0.0) {
        if ((divisor < 0.0) != (mod < 0.0)) {
            mod += divisor;
            div -= 1.0;
        }
    } else {
        mod = copysign(0.0, divisor);
    }
    double floordiv;
    if (div != 0.0) {
        floordiv = floor(div);
        if (div - floordiv > 0.5)
            floordiv += 1.0;
    } else {
        floordiv = copysign(0.0, dividend / divisor);
    }
    *quotient = floordiv;
    *remainder = mod;
}

static bool grounded_current_language_is_petta(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_PETTA;
}

/* A scope record belongs to code already formed, including open binder
 * bodies. Projection keeps that syntax held; it does not activate its body.
 * This is the same role propagated from an explicitly held operand. */
static bool grounded_projection_holds_syntax(Arena *arena, const Atom *value) {
    if(atom_prime_held_is(value))return true;
    if(!eval_current_language_id || eval_current_language_id()!=CETTA_LANGUAGE_PRIME ||
       !atom_prime_template_own_hidden(value))return false;
    CettaPrimeLambdaTelescopeV1 telescope;
    return cetta_prime_lambda_telescope_v1(arena,(Atom *)value,&telescope);
}

/* The exact-integer operation an integer spelling names in this dialect.
 * `%` floors where division floors and truncates elsewhere; `/` is the
 * truncating quotient in he-compat.  Elsewhere `/` names no integer
 * operation: an inexact division answers a rational or a float. */
static bool grounded_integer_operation(SymbolId head_id, bool rust_compat,
                                       CettaExactIntegerV1Operation *out) {
    if (head_id == g_builtin_syms.op_plus)
        *out = CETTA_EXACT_INTEGER_V1_ADD;
    else if (head_id == g_builtin_syms.op_minus)
        *out = CETTA_EXACT_INTEGER_V1_SUB;
    else if (head_id == g_builtin_syms.op_mul)
        *out = CETTA_EXACT_INTEGER_V1_MUL;
    else if (head_id == g_builtin_syms.op_floor_div)
        *out = CETTA_EXACT_INTEGER_V1_FQUOT;
    else if (head_id == g_builtin_syms.op_mod)
        *out = grounded_remainder_floors()
            ? CETTA_EXACT_INTEGER_V1_FREM : CETTA_EXACT_INTEGER_V1_TREM;
    else if (head_id == g_builtin_syms.op_div && rust_compat)
        *out = CETTA_EXACT_INTEGER_V1_TQUOT;
    else
        return false;
    return true;
}

#if CETTA_BUILD_WITH_GMP
static Atom *eval_integer_binary_exact(Arena *a, Atom *head, SymbolId head_id,
                                     Atom **args, uint32_t nargs,
                                     const NumArg *na, const NumArg *nb,
                                     bool prefer_rationals,
                                     bool rust_compat) {
    bool wants_rational = na->is_rational || nb->is_rational ||
                          (prefer_rationals && head_id == g_builtin_syms.op_div);
    if (wants_rational) {
        mpq_t ai, bi, ri;
        mpq_inits(ai, bi, ri, NULL);
        bool ok = num_arg_to_mpq(na, ai) && num_arg_to_mpq(nb, bi);
        if (!ok) {
            mpq_clears(ai, bi, ri, NULL);
            return NULL;
        }
        Atom *result = NULL;
        if (head_id == g_builtin_syms.op_plus) {
            mpq_add(ri, ai, bi);
            result = grounded_atom_from_mpq(a, head, args, nargs, ri);
        } else if (head_id == g_builtin_syms.op_minus) {
            mpq_sub(ri, ai, bi);
            result = grounded_atom_from_mpq(a, head, args, nargs, ri);
        } else if (head_id == g_builtin_syms.op_mul) {
            mpq_mul(ri, ai, bi);
            result = grounded_atom_from_mpq(a, head, args, nargs, ri);
        } else if (head_id == g_builtin_syms.op_div) {
            if (mpq_sgn(bi) == 0)
                result = grounded_division_by_zero(a, head, args, nargs);
            else {
                mpq_div(ri, ai, bi);
                result = grounded_atom_from_mpq(a, head, args, nargs, ri);
            }
        } else if (head_id == g_builtin_syms.op_floor_div) {
            if (mpq_sgn(bi) == 0)
                result = grounded_division_by_zero(a, head, args, nargs);
            else
                result = atom_from_floor_div_mpq(a, ai, bi);
        } else if (head_id == g_builtin_syms.op_mod) {
            if (mpq_sgn(bi) == 0) {
                result = grounded_division_by_zero(a, head, args, nargs);
            } else if (grounded_uses_python_division()) {
                /* a - b * floor(a / b), the remainder // leaves. */
                mpz_t floored;
                mpz_init(floored);
                mpq_div(ri, ai, bi);
                mpz_fdiv_q(floored, mpq_numref(ri), mpq_denref(ri));
                mpq_set_z(ri, floored);
                mpq_mul(ri, ri, bi);
                mpq_sub(ri, ai, ri);
                mpz_clear(floored);
                result = grounded_atom_from_mpq(a, head, args, nargs, ri);
            } else {
                int bad_idx = na->is_rational ? 1 : 2;
                result = grounded_bad_arg_type(a, head, args, nargs,
                                               bad_idx, atom_symbol(a, "Number"),
                                               args[bad_idx - 1]);
            }
        } else {
            int cmp = mpq_cmp(ai, bi);
            if (head_id == g_builtin_syms.op_lt)
                result = cmp < 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_gt)
                result = cmp > 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_le)
                result = cmp <= 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_ge)
                result = cmp >= 0 ? atom_true(a) : atom_false(a);
        }
        mpq_clears(ai, bi, ri, NULL);
        return result;
    }

    IntegerMpzView ai = {0};
    IntegerMpzView bi = {0};
    mpz_t ri;
    mpz_init(ri);
    bool ok = integer_mpz_view_init(na, &ai) &&
              integer_mpz_view_init(nb, &bi);
    if (!ok) {
        integer_mpz_view_clear(&ai);
        integer_mpz_view_clear(&bi);
        mpz_clear(ri);
        return NULL;
    }

    Atom *result = NULL;
    CettaExactIntegerV1Operation operation;
    if (grounded_integer_operation(head_id, rust_compat, &operation)) {
        result = cetta_exact_integer_big(operation, ai.value, bi.value, ri)
            ? atom_bigint_take_mpz(a, ri)
            : grounded_division_by_zero(a, head, args, nargs);
    } else if (head_id == g_builtin_syms.op_div) {
        if (mpz_sgn(bi.value) == 0) {
            result = grounded_division_by_zero(a, head, args, nargs);
        } else if (mpz_divisible_p(ai.value, bi.value)) {
            (void)cetta_exact_integer_big(CETTA_EXACT_INTEGER_V1_TQUOT,
                                          ai.value, bi.value, ri);
            result = atom_bigint_take_mpz(a, ri);
        } else {
            result = atom_float(
                a, mpz_get_d(ai.value) / mpz_get_d(bi.value));
        }
    } else {
        int cmp = mpz_cmp(ai.value, bi.value);
        if (head_id == g_builtin_syms.op_lt)
            result = cmp < 0 ? atom_true(a) : atom_false(a);
        else if (head_id == g_builtin_syms.op_gt)
            result = cmp > 0 ? atom_true(a) : atom_false(a);
        else if (head_id == g_builtin_syms.op_le)
            result = cmp <= 0 ? atom_true(a) : atom_false(a);
        else if (head_id == g_builtin_syms.op_ge)
            result = cmp >= 0 ? atom_true(a) : atom_false(a);
    }
    integer_mpz_view_clear(&ai);
    integer_mpz_view_clear(&bi);
    mpz_clear(ri);
    return result;
}
#else
static Atom *eval_integer_binary_exact(Arena *a, Atom *head, SymbolId head_id,
                                     Atom **args, uint32_t nargs,
                                     const NumArg *na, const NumArg *nb,
                                     bool prefer_rationals,
                                     bool rust_compat) {
    bool wants_rational = na->is_rational || nb->is_rational ||
                          (prefer_rationals && head_id == g_builtin_syms.op_div);
    if (wants_rational) {
        CettaDecRat ai, bi, ri;
        cetta_decrat_init(&ai);
        cetta_decrat_init(&bi);
        cetta_decrat_init(&ri);
        Atom *result = NULL;
        if (num_arg_to_decrat(na, &ai) && num_arg_to_decrat(nb, &bi)) {
            bool zero = cetta_decrat_sign(&bi) == 0;
            if (head_id == g_builtin_syms.op_plus) {
                if (cetta_decrat_add(&ri, &ai, &bi))
                    result = cetta_decrat_atom(a, &ri);
            } else if (head_id == g_builtin_syms.op_minus) {
                if (cetta_decrat_sub(&ri, &ai, &bi))
                    result = cetta_decrat_atom(a, &ri);
            } else if (head_id == g_builtin_syms.op_mul) {
                if (cetta_decrat_mul(&ri, &ai, &bi))
                    result = cetta_decrat_atom(a, &ri);
            } else if (head_id == g_builtin_syms.op_div) {
                if (zero)
                    result = grounded_division_by_zero(a, head, args, nargs);
                else if (cetta_decrat_div(&ri, &ai, &bi))
                    result = cetta_decrat_atom(a, &ri);
            } else if (head_id == g_builtin_syms.op_floor_div) {
                CettaDecInt floored;
                cetta_decint_init(&floored);
                if (zero)
                    result = grounded_division_by_zero(a, head, args, nargs);
                else if (cetta_decrat_div(&ri, &ai, &bi) &&
                         cetta_decrat_floor(&floored, &ri))
                    result = cetta_decint_atom(a, &floored);
                cetta_decint_free(&floored);
            } else if (head_id == g_builtin_syms.op_mod) {
                if (zero) {
                    result = grounded_division_by_zero(a, head, args, nargs);
                } else if (grounded_uses_python_division()) {
                    /* a - b * floor(a / b), the remainder // leaves. */
                    CettaDecInt floored;
                    cetta_decint_init(&floored);
                    if (cetta_decrat_div(&ri, &ai, &bi) &&
                        cetta_decrat_floor(&floored, &ri) &&
                        cetta_decrat_set_int(&ri, &floored) &&
                        cetta_decrat_mul(&ri, &ri, &bi) &&
                        cetta_decrat_sub(&ri, &ai, &ri))
                        result = cetta_decrat_atom(a, &ri);
                    cetta_decint_free(&floored);
                } else {
                    int bad_idx = na->is_rational ? 1 : 2;
                    result = grounded_bad_arg_type(a, head, args, nargs,
                                                   bad_idx, atom_symbol(a, "Number"),
                                                   args[bad_idx - 1]);
                }
            } else {
                int cmp = cetta_decrat_cmp(&ai, &bi);
                if (head_id == g_builtin_syms.op_lt)
                    result = cmp < 0 ? atom_true(a) : atom_false(a);
                else if (head_id == g_builtin_syms.op_gt)
                    result = cmp > 0 ? atom_true(a) : atom_false(a);
                else if (head_id == g_builtin_syms.op_le)
                    result = cmp <= 0 ? atom_true(a) : atom_false(a);
                else if (head_id == g_builtin_syms.op_ge)
                    result = cmp >= 0 ? atom_true(a) : atom_false(a);
            }
        }
        cetta_decrat_free(&ai);
        cetta_decrat_free(&bi);
        cetta_decrat_free(&ri);
        return result;
    }

    CettaDecInt ai, bi, ri;
    cetta_decint_init(&ai);
    cetta_decint_init(&bi);
    cetta_decint_init(&ri);
    Atom *result = NULL;
    if (num_arg_to_decint(na, &ai) && num_arg_to_decint(nb, &bi)) {
        CettaExactIntegerV1Operation operation;
        if (grounded_integer_operation(head_id, rust_compat, &operation)) {
            if (cetta_decint_sign(&bi) == 0 &&
                operation != CETTA_EXACT_INTEGER_V1_ADD &&
                operation != CETTA_EXACT_INTEGER_V1_SUB &&
                operation != CETTA_EXACT_INTEGER_V1_MUL)
                result = grounded_division_by_zero(a, head, args, nargs);
            else if (cetta_exact_integer_decimal(operation, &ai, &bi, &ri))
                result = cetta_decint_atom(a, &ri);
        } else if (head_id == g_builtin_syms.op_div) {
            CettaDecInt rem;
            cetta_decint_init(&rem);
            if (cetta_decint_sign(&bi) == 0) {
                result = grounded_division_by_zero(a, head, args, nargs);
            } else if (cetta_decint_tdivmod(&ri, &rem, &ai, &bi)) {
                result = cetta_decint_sign(&rem) == 0
                    ? cetta_decint_atom(a, &ri)
                    : atom_float(a, cetta_decint_get_d(&ai) / cetta_decint_get_d(&bi));
            }
            cetta_decint_free(&rem);
        } else {
            int cmp = cetta_decint_cmp(&ai, &bi);
            if (head_id == g_builtin_syms.op_lt)
                result = cmp < 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_gt)
                result = cmp > 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_le)
                result = cmp <= 0 ? atom_true(a) : atom_false(a);
            else if (head_id == g_builtin_syms.op_ge)
                result = cmp >= 0 ? atom_true(a) : atom_false(a);
        }
    }
    cetta_decint_free(&ai);
    cetta_decint_free(&bi);
    cetta_decint_free(&ri);
    return result;
}
#endif

/* Return int if both inputs were int and result is exact, otherwise float */
static Atom *make_numeric(Arena *a, double val, bool any_float) {
    if (any_float)
        return atom_float(a, val);
    if (!isfinite(val))
        return atom_float(a, val);
    if (val < (double)INT64_MIN || val > (double)INT64_MAX)
        return atom_float(a, val);
    int64_t lv = (int64_t)val;
    if ((double)lv == val)
        return atom_int(a, lv);
    return atom_float(a, val);
}

/* The SWI function PeTTa's metta.pl evaluates a MeTTa arithmetic head
 * with (`R is A op B`, `Out is sqrt(A)`, ...). */
static const char *grounded_petta_function(SymbolId head_id) {
    if (head_id == g_builtin_syms.op_plus) return "+";
    if (head_id == g_builtin_syms.op_minus) return "-";
    if (head_id == g_builtin_syms.op_mul) return "*";
    if (head_id == g_builtin_syms.op_div) return "/";
    if (head_id == g_builtin_syms.op_mod) return "mod";
    if (head_id == g_builtin_syms.pow_math) return "**";
    if (head_id == g_builtin_syms.sqrt_math) return "sqrt";
    if (head_id == g_builtin_syms.abs_math) return "abs";
    if (head_id == g_builtin_syms.trunc_math) return "truncate";
    if (head_id == g_builtin_syms.ceil_math) return "ceil";
    if (head_id == g_builtin_syms.floor_math) return "floor";
    if (head_id == g_builtin_syms.round_math) return "round";
    if (head_id == g_builtin_syms.sin_math) return "sin";
    if (head_id == g_builtin_syms.asin_math) return "asin";
    if (head_id == g_builtin_syms.cos_math) return "cos";
    if (head_id == g_builtin_syms.acos_math) return "acos";
    if (head_id == g_builtin_syms.tan_math) return "tan";
    if (head_id == g_builtin_syms.atan_math) return "atan";
    if (head_id == g_builtin_syms.petta_exp) return "exp";
    return NULL;
}

/* The clause PeTTa's arithmetic runs in (petta_arithmetic.h): SWI-PeTTa
 * compiles each operation's is/2 inline, so an error is/2 raises there names
 * the operation dispatching, Op/(N+1), which each evaluation is given, or
 * the operation that dispatched it to compute its own result, set here
 * (grounded_petta_clause_enter). */
static __thread SymbolId g_grounded_petta_enclosing_head = SYMBOL_ID_NONE;
static __thread uint32_t g_grounded_petta_enclosing_nargs = 0u;

uint64_t grounded_petta_clause_enter(SymbolId head, uint32_t nargs) {
    uint64_t previous = ((uint64_t)g_grounded_petta_enclosing_head << 32) |
        g_grounded_petta_enclosing_nargs;
    g_grounded_petta_enclosing_head = head;
    g_grounded_petta_enclosing_nargs = nargs;
    return previous;
}

void grounded_petta_clause_leave(uint64_t previous) {
    g_grounded_petta_enclosing_head = (SymbolId)(previous >> 32);
    g_grounded_petta_enclosing_nargs = (uint32_t)previous;
}

/* PeTTa arithmetic off the native fast path is SWI's is/2, evaluated by
 * petta_arithmetic.c: with a function the whole operation, without one a
 * single operand, so its value, the float flags in force and any error are
 * SWI-PeTTa's.  An error is/2 raises is raised here too, in the clause of
 * the operation dispatching. */
static PettaArithmeticClause grounded_petta_clause(SymbolId op,
                                                   uint32_t op_args) {
    if (g_grounded_petta_enclosing_head != SYMBOL_ID_NONE) {
        op = g_grounded_petta_enclosing_head;
        op_args = g_grounded_petta_enclosing_nargs;
    }
    return (PettaArithmeticClause){
        .op = op,
        .arity = (int64_t)op_args + 1,
    };
}

/* OP of OP_ARGS arguments is the operation whose clause evaluates. */
static Atom *grounded_petta_is(Arena *a, SymbolId op, uint32_t op_args,
                               const char *function,
                               Atom **args, uint32_t nargs) {
    CettaCallOutcome out = cetta_call_failure();
    PettaArithmeticClause clause = grounded_petta_clause(op, op_args);
    if (!petta_arithmetic_evaluate(a, &clause, function, args, nargs, &out))
        return NULL;
    if (out.kind == CETTA_CALL_RAISED)
        g_grounded_raised = true;
    return out.kind == CETTA_CALL_VALUE || out.kind == CETTA_CALL_RAISED
        ? out.term : NULL;
}

static Atom *grounded_petta_operation(Arena *a, SymbolId head_id,
                                      Atom **args, uint32_t nargs) {
    const char *function = grounded_petta_function(head_id);
    return function && grounded_current_language_is_petta()
        ? grounded_petta_is(a, head_id, nargs, function, args, nargs) : NULL;
}

/* SWI checks each float result against its float flags: an infinite,
 * undefined or subnormal one may raise, depending on them. */
static bool grounded_float_result_is_exceptional(double value) {
    return !isnormal(value) && value != 0.0;
}

static bool grounded_petta_prefers_rationals(void) {
    return grounded_current_language_is_petta() &&
           petta_arithmetic_flags().prefer_rationals;
}

bool grounded_inexact_quotient_is_float(void) {
    return !grounded_uses_rust_numbers() && !eval_current_prefer_rationals() &&
           !grounded_petta_prefers_rationals();
}

static Atom *grounded_division_by_zero(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (head && head->kind == ATOM_SYMBOL) {
        Atom *petta = grounded_petta_operation(
            a, atom_symbol_current_id(head), args, nargs);
        if (petta)
            return petta;
    }
    return grounded_raise(a, head, args, nargs,
                          atom_symbol(a, "DivisionByZero"));
}

static Atom *grounded_math_domain_error(Arena *a, Atom *head, Atom **args,
                                        uint32_t nargs, int bad_idx,
                                        const char *constraint) {
    Atom *reason = atom_expr(a, (Atom *[]){
        atom_symbol(a, "MathDomainError"),
        atom_int(a, bad_idx),
        atom_symbol(a, constraint)
    }, 3);
    return grounded_raise(a, head, args, nargs, reason);
}

static bool numeric_arg_is_integral(const NumArg *arg) {
    if (!arg->is_float) return true;
    if (!isfinite(arg->val)) return false;
    double whole = 0.0;
    return modf(arg->val, &whole) == 0.0;
}

/* ── Number order ─────────────────────────────────────────────────────── */

/* HE orders integers and floats exactly, except he-compat, which keeps
 * Hyperon 0.2.10's rounding; he-dtt follows HE-fixed's exact order.
 * PeTTa's arithmetic ordering promotes mixed numbers to floats, as SWI
 * does; its separate value equality remains exact. */
/* HE-fixed answers an integer result outside 64 bits with IntegerOverflow,
 * where upstream wraps it; he-dtt follows HE-fixed. */
static bool grounded_compares_numbers_exactly(void) {
    CettaLanguageId language = eval_current_language_id
        ? eval_current_language_id() : CETTA_LANGUAGE_HE;
    return language == CETTA_LANGUAGE_HE &&
        (!eval_current_uses_rust_he_compat_semantics() ||
         (space_session_he_dtt && space_session_he_dtt()));
}

/* The exact order of an integer and a float.  False for a NaN, which is
 * unordered. */
static bool grounded_int_float_order(
        int64_t integer, double value, int *ordering) {
    if (isnan(value))
        return false;
    if (value >= 0x1p63 || value < -0x1p63) {
        *ordering = value > 0 ? -1 : 1;
        return true;
    }
    double whole = trunc(value);
    int64_t truncated = (int64_t)whole;
    if (integer != truncated)
        *ordering = integer < truncated ? -1 : 1;
    else
        *ordering = value > whole ? -1 : value < whole ? 1 : 0;
    return true;
}

static bool grounded_double_order(double left, double right, int *ordering) {
    if (isnan(left) || isnan(right))
        return false;
    *ordering = (left > right) - (left < right);
    return true;
}

/* The order of two numbers when either is a float, as <, <=, >, >= and
 * numeric-eq read it.  False when either is a NaN. */
static bool grounded_number_order(
        const NumArg *left, const NumArg *right, int *ordering) {
    if (!grounded_compares_numbers_exactly() ||
        (left->is_float && right->is_float))
        return grounded_double_order(left->val, right->val, ordering);
    if (left->is_float && !right->is_bigint && !right->is_rational) {
        if (!grounded_int_float_order(right->ival, left->val, ordering))
            return false;
        *ordering = -*ordering;
        return true;
    }
    if (right->is_float && !left->is_bigint && !left->is_rational)
        return grounded_int_float_order(left->ival, right->val, ordering);
    return num_arg_compare_value(left, right, ordering);
}

bool petta_numeric_min_max(Arena *a, bool minimum, Atom *x, Atom *y,
                           Atom **out) {
    NumArg nx, ny;
    if (!a || !x || !y || !out || !get_numeric_arg(x, &nx) ||
        !get_numeric_arg(y, &ny))
        return false;
    /* A NaN operand propagates. */
    if (nx.is_float && isnan(nx.val)) {
        *out = x;
        return true;
    }
    if (ny.is_float && isnan(ny.val)) {
        *out = y;
        return true;
    }
    /* The exact order of the values the operands stand for, whatever
     * their kinds, a constant by its double. */
    bool x_int = !nx.is_float && !nx.is_bigint && !nx.is_rational;
    bool y_int = !ny.is_float && !ny.is_bigint && !ny.is_rational;
    int cmp = 0;
    if (x_int && y_int) {
        cmp = nx.ival < ny.ival ? -1 : nx.ival > ny.ival ? 1 : 0;
    } else if (nx.is_float && ny.is_float) {
        if (!grounded_double_order(nx.val, ny.val, &cmp))
            return false;
    } else if (x_int && ny.is_float) {
        if (!grounded_int_float_order(nx.ival, ny.val, &cmp))
            return false;
    } else if (nx.is_float && y_int) {
        if (!grounded_int_float_order(ny.ival, nx.val, &cmp))
            return false;
        cmp = -cmp;
    } else {
        if (!num_arg_compare_value(&nx, &ny, &cmp))
            return false;
    }
    /* A tie, -0.0 against 0 or 0.0 among them: min answers its first
     * operand, max its second, so that (min a b) and (max a b) are a
     * stable sort of a and b by value (not by the standard order of terms,
     * which separates 1.0 from 1 and -0.0 from 0.0). */
    if (cmp == 0)
        *out = minimum ? x : y;
    else
        *out = (minimum ? cmp < 0 : cmp > 0) ? x : y;
    return true;
}

static bool grounded_order_truth(SymbolId head_id, int ordering) {
    if (head_id == g_builtin_syms.op_lt)
        return ordering < 0;
    if (head_id == g_builtin_syms.op_gt)
        return ordering > 0;
    if (head_id == g_builtin_syms.op_le)
        return ordering <= 0;
    if (head_id == g_builtin_syms.op_ge)
        return ordering >= 0;
    return ordering == 0;
}

/* ── Boolean arg extraction (True/False symbols) ──────────────────────── */

static bool get_bool_arg(Atom *a, bool *out) {
    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        petta_semantics_truth_value(a, out)) {
        return true;
    }
    if (atom_is_symbol_id(a, g_builtin_syms.true_text))  { *out = true;  return true; }
    if (atom_is_symbol_id(a, g_builtin_syms.false_text)) { *out = false; return true; }
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_BOOL) {
        *out = a->ground.bval; return true;
    }
    return false;
}

static bool grounded_is_plain_scalar(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
           (atom->ground.gkind == GV_INT ||
            atom->ground.gkind == GV_FLOAT ||
            atom->ground.gkind == GV_BOOL);
}

static bool grounded_is_plain_number(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
           (atom->ground.gkind == GV_INT ||
            atom->ground.gkind == GV_FLOAT);
}

bool grounded_plain_scalar_from_atom(
        const Atom *atom, CettaPlainScalar *value_out) {
    if (!atom || !value_out || atom->kind != ATOM_GROUNDED)
        return false;
    switch (atom->ground.gkind) {
    case GV_INT:
        value_out->kind = CETTA_PLAIN_SCALAR_INT;
        value_out->as.integer = atom->ground.ival;
        return true;
    case GV_FLOAT:
        value_out->kind = CETTA_PLAIN_SCALAR_FLOAT;
        value_out->as.floating = atom->ground.fval;
        return true;
    case GV_BOOL:
        value_out->kind = CETTA_PLAIN_SCALAR_BOOL;
        value_out->as.boolean = atom->ground.bval;
        return true;
    default:
        return false;
    }
}

Atom *grounded_plain_scalar_materialize(
        Arena *arena, const CettaPlainScalar *value) {
    if (!arena || !value)
        return NULL;
    switch (value->kind) {
    case CETTA_PLAIN_SCALAR_INT:
        return atom_int(arena, value->as.integer);
    case CETTA_PLAIN_SCALAR_FLOAT:
        return atom_float(arena, value->as.floating);
    case CETTA_PLAIN_SCALAR_BOOL:
        return atom_bool(arena, value->as.boolean);
    }
    return NULL;
}

static bool grounded_plain_scalar_is_number(
        const CettaPlainScalar *value) {
    return value &&
        (value->kind == CETTA_PLAIN_SCALAR_INT ||
         value->kind == CETTA_PLAIN_SCALAR_FLOAT);
}

static void grounded_plain_scalar_leaf(
        const CettaPlainScalar *value, Atom *leaf) {
    switch (value->kind) {
    case CETTA_PLAIN_SCALAR_INT:
        atom_scalar_leaf_int(leaf, value->as.integer);
        break;
    case CETTA_PLAIN_SCALAR_FLOAT:
        atom_scalar_leaf_float(leaf, value->as.floating);
        break;
    case CETTA_PLAIN_SCALAR_BOOL:
        atom_scalar_leaf_bool(leaf, value->as.boolean);
        break;
    }
}

/* Unboxed scalars compare exactly as their atoms do. */
static bool grounded_plain_scalar_equal(
        const CettaPlainScalar *left,
        const CettaPlainScalar *right) {
    if (!left || !right)
        return false;
    Atom left_leaf;
    Atom right_leaf;
    grounded_plain_scalar_leaf(left, &left_leaf);
    grounded_plain_scalar_leaf(right, &right_leaf);
    return atom_value_eq(&left_leaf, &right_leaf);
}

static double grounded_plain_scalar_as_double(
        const CettaPlainScalar *value) {
    return value->kind == CETTA_PLAIN_SCALAR_FLOAT
        ? value->as.floating
        : (double)value->as.integer;
}

/* The order of two unboxed numbers, as grounded_number_order reads theirs. */
static bool grounded_plain_scalar_order(
        const CettaPlainScalar *left, const CettaPlainScalar *right,
        int *ordering) {
    if (left->kind == CETTA_PLAIN_SCALAR_INT &&
        right->kind == CETTA_PLAIN_SCALAR_INT) {
        *ordering = (left->as.integer > right->as.integer) -
                    (left->as.integer < right->as.integer);
        return true;
    }
    if (!grounded_compares_numbers_exactly() ||
        (left->kind == CETTA_PLAIN_SCALAR_FLOAT &&
         right->kind == CETTA_PLAIN_SCALAR_FLOAT))
        return grounded_double_order(
            grounded_plain_scalar_as_double(left),
            grounded_plain_scalar_as_double(right), ordering);
    if (left->kind == CETTA_PLAIN_SCALAR_INT)
        return grounded_int_float_order(
            left->as.integer, right->as.floating, ordering);
    if (!grounded_int_float_order(
            right->as.integer, left->as.floating, ordering))
        return false;
    *ordering = -*ordering;
    return true;
}

static bool grounded_spelling_has_guest_owner(SymbolId head_id) {
    return abt_is_op(head_id) ||
        (prime_semantics_is_op_id &&
         prime_semantics_is_op_id(head_id)) ||
        (he_typing_is_op_id && he_typing_is_op_id(head_id));
}

static bool grounded_is_plain_scalar_truth_operator(
        SymbolId head_id, uint32_t nargs) {
    if (head_id == g_builtin_syms.op_not)
        return nargs == 1u;
    return nargs == 2u &&
        (head_id == g_builtin_syms.op_eq ||
         head_id == g_builtin_syms.op_and ||
         head_id == g_builtin_syms.op_or ||
         head_id == g_builtin_syms.op_xor ||
         head_id == g_builtin_syms.op_lt ||
         head_id == g_builtin_syms.op_gt ||
         head_id == g_builtin_syms.op_le ||
         head_id == g_builtin_syms.op_ge ||
         head_id == g_builtin_syms.numeric_eq);
}

static bool grounded_is_plain_scalar_arithmetic_operator(
        SymbolId head_id, uint32_t nargs) {
    return nargs == 2u &&
        (head_id == g_builtin_syms.op_plus ||
         head_id == g_builtin_syms.op_minus ||
         head_id == g_builtin_syms.op_mul);
}

bool grounded_is_plain_scalar_tree_operator(
        Atom *head, uint32_t nargs) {
    if (!head || head->kind != ATOM_SYMBOL) {
        return false;
    }
    /* Plans are compiled independently of the dynamic dialect owner.  This
     * records only source spelling and arity; the exact evaluators below
     * repeat guest-precedence admission at the execution boundary. */
    return grounded_is_plain_scalar_truth_operator(
               atom_symbol_current_id(head), nargs) ||
        grounded_is_plain_scalar_arithmetic_operator(
            atom_symbol_current_id(head), nargs);
}

static bool grounded_plain_scalar_truth_common(
        SymbolId head_id, Atom **args, uint32_t nargs,
        bool *truth_out) {
    if (!truth_out || (nargs > 0u && !args))
        return false;

    if (head_id == g_builtin_syms.op_eq) {
        if (nargs != 2u || !grounded_is_plain_scalar(args[0]) ||
            !grounded_is_plain_scalar(args[1])) {
            return false;
        }
        *truth_out = atom_value_eq(args[0], args[1]);
        return true;
    }

    if (head_id == g_builtin_syms.op_not) {
        if (nargs != 1u || !args[0] || args[0]->kind != ATOM_GROUNDED ||
            args[0]->ground.gkind != GV_BOOL) {
            return false;
        }
        *truth_out = !args[0]->ground.bval;
        return true;
    }
    if ((head_id == g_builtin_syms.op_and ||
         head_id == g_builtin_syms.op_or ||
         head_id == g_builtin_syms.op_xor) &&
        nargs == 2u) {
        if (!args[0] || !args[1] ||
            args[0]->kind != ATOM_GROUNDED ||
            args[1]->kind != ATOM_GROUNDED ||
            args[0]->ground.gkind != GV_BOOL ||
            args[1]->ground.gkind != GV_BOOL) {
            return false;
        }
        bool left = args[0]->ground.bval;
        bool right = args[1]->ground.bval;
        *truth_out = head_id == g_builtin_syms.op_and
            ? left && right
            : head_id == g_builtin_syms.op_or
                ? left || right
                : left != right;
        return true;
    }

    if (head_id == g_builtin_syms.numeric_eq &&
        (grounded_current_language_is_petta() ||
         eval_current_uses_rust_he_compat_semantics()))
        return false;
    bool numeric_truth =
        head_id == g_builtin_syms.op_lt ||
        head_id == g_builtin_syms.op_gt ||
        head_id == g_builtin_syms.op_le ||
        head_id == g_builtin_syms.op_ge ||
        head_id == g_builtin_syms.numeric_eq;
    if (!numeric_truth || nargs != 2u ||
        !grounded_is_plain_number(args[0]) ||
        !grounded_is_plain_number(args[1])) {
        return false;
    }

    CettaPlainScalar left;
    CettaPlainScalar right;
    int ordering = 0;
    if (!grounded_plain_scalar_from_atom(args[0], &left) ||
        !grounded_plain_scalar_from_atom(args[1], &right))
        return false;
    *truth_out = grounded_plain_scalar_order(&left, &right, &ordering) &&
                 grounded_order_truth(head_id, ordering);
    return true;
}

/* Substitution inside a nonempty ordinary expression preserves its
 * arity. Two symbols are already complete. In both cases the ordinary
 * equality operation reads no child, so no lexical scope can escape. */
bool grounded_try_root_equality(Atom *left, Atom *right, bool *truth) {
    if (!left || !right || !truth || !grounded_current_language_is_petta() ||
        grounded_spelling_has_guest_owner(g_builtin_syms.op_eq))
        return false;
    if (left->kind == ATOM_SYMBOL && right->kind == ATOM_SYMBOL) {
        *truth = atom_value_eq(left, right);
        return true;
    }
    if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR ||
        (left->expr.len && right->expr.len) ||
        atom_structural_may_have_list_carrier(left) ||
        atom_structural_may_have_list_carrier(right) ||
        atom_structural_has_rational(left) || atom_structural_has_rational(right))
        return false;
    *truth = left->expr.len == right->expr.len;
    return true;
}

bool grounded_try_plain_scalar_truth(
        Atom *head, Atom **args, uint32_t nargs, bool *truth_out) {
    if (!head || head->kind != ATOM_SYMBOL || !truth_out)
        return false;
    SymbolId head_id = atom_symbol_current_id(head);
    /* grounded_dispatch gives guest operators first refusal.  Mirror that
     * precedence and decline whenever a dialect owns this spelling. */
    if (grounded_spelling_has_guest_owner(head_id) ||
        !grounded_is_plain_scalar_truth_operator(head_id, nargs)) {
        return false;
    }
    return grounded_plain_scalar_truth_common(
        head_id, args, nargs, truth_out);
}

bool grounded_try_plain_scalar_arithmetic(
        Arena *arena, Atom *head, Atom **args, uint32_t nargs,
        Atom **value_out) {
    if (value_out)
        *value_out = NULL;
    if (!arena || !head || head->kind != ATOM_SYMBOL || !args ||
        !value_out || nargs != 2u ||
        grounded_spelling_has_guest_owner(atom_symbol_current_id(head))) {
        return false;
    }
    SymbolId head_id = atom_symbol_current_id(head);
    if (!grounded_is_plain_scalar_arithmetic_operator(
            head_id, nargs) ||
        !grounded_is_plain_number(args[0]) ||
        !grounded_is_plain_number(args[1])) {
        return false;
    }
    Atom *value = grounded_dispatch(arena, head, args, nargs);
    if (!grounded_is_plain_number(value))
        return false;
    *value_out = value;
    return true;
}

bool grounded_try_plain_scalar_operation(
        Atom *head, const CettaPlainScalar *arguments, uint32_t nargs,
        CettaPlainScalar *value_out) {
    if (!head || head->kind != ATOM_SYMBOL || !arguments || !value_out ||
        grounded_spelling_has_guest_owner(atom_symbol_current_id(head))) {
        return false;
    }
    SymbolId head_id = atom_symbol_current_id(head);

    if (grounded_is_plain_scalar_arithmetic_operator(head_id, nargs)) {
        if (nargs != 2u ||
            !grounded_plain_scalar_is_number(&arguments[0]) ||
            !grounded_plain_scalar_is_number(&arguments[1])) {
            return false;
        }
        if (arguments[0].kind == CETTA_PLAIN_SCALAR_INT &&
            arguments[1].kind == CETTA_PLAIN_SCALAR_INT) {
            CettaExactIntegerV1Operation operation =
                head_id == g_builtin_syms.op_plus
                ? CETTA_EXACT_INTEGER_V1_ADD
                : head_id == g_builtin_syms.op_minus
                    ? CETTA_EXACT_INTEGER_V1_SUB : CETTA_EXACT_INTEGER_V1_MUL;
            int64_t result = 0;
            if (cetta_exact_integer_small(operation,
                    arguments[0].as.integer, arguments[1].as.integer,
                    &result) != CETTA_EXACT_INTEGER_VALUE)
                return false;
            value_out->kind = CETTA_PLAIN_SCALAR_INT;
            value_out->as.integer = result;
            return true;
        }
        double left = grounded_plain_scalar_as_double(&arguments[0]);
        double right = grounded_plain_scalar_as_double(&arguments[1]);
        double result = head_id == g_builtin_syms.op_plus
            ? left + right
            : head_id == g_builtin_syms.op_minus
                ? left - right
                : left * right;
        /* SWI-PeTTa may raise for an exceptional result; the canonical
         * path asks it. */
        if (grounded_float_result_is_exceptional(result) &&
            grounded_current_language_is_petta())
            return false;
        value_out->kind = CETTA_PLAIN_SCALAR_FLOAT;
        value_out->as.floating = result;
        return true;
    }

    if (!grounded_is_plain_scalar_truth_operator(head_id, nargs) ||
        (head_id == g_builtin_syms.numeric_eq &&
         (grounded_current_language_is_petta() ||
          eval_current_uses_rust_he_compat_semantics())))
        return false;
    value_out->kind = CETTA_PLAIN_SCALAR_BOOL;
    if (head_id == g_builtin_syms.op_eq) {
        if (nargs != 2u)
            return false;
        value_out->as.boolean = grounded_plain_scalar_equal(
            &arguments[0], &arguments[1]);
        return true;
    }
    if (head_id == g_builtin_syms.op_not) {
        if (nargs != 1u ||
            arguments[0].kind != CETTA_PLAIN_SCALAR_BOOL) {
            return false;
        }
        value_out->as.boolean = !arguments[0].as.boolean;
        return true;
    }
    if (head_id == g_builtin_syms.op_and ||
        head_id == g_builtin_syms.op_or ||
        head_id == g_builtin_syms.op_xor) {
        if (nargs != 2u ||
            arguments[0].kind != CETTA_PLAIN_SCALAR_BOOL ||
            arguments[1].kind != CETTA_PLAIN_SCALAR_BOOL) {
            return false;
        }
        bool left = arguments[0].as.boolean;
        bool right = arguments[1].as.boolean;
        value_out->as.boolean = head_id == g_builtin_syms.op_and
            ? left && right
            : head_id == g_builtin_syms.op_or
                ? left || right
                : left != right;
        return true;
    }
    if (nargs != 2u ||
        !grounded_plain_scalar_is_number(&arguments[0]) ||
        !grounded_plain_scalar_is_number(&arguments[1])) {
        return false;
    }
    int ordering = 0;
    value_out->as.boolean =
        grounded_plain_scalar_order(
            &arguments[0], &arguments[1], &ordering) &&
        grounded_order_truth(head_id, ordering);
    return true;
}

CettaPlainOperation grounded_plain_operation(SymbolId head, uint32_t nargs) {
    const struct { SymbolId head; uint32_t nargs; CettaPlainOperation operation; } rows[] = {
        {g_builtin_syms.op_plus, 2u, CETTA_PLAIN_ADD},
        {g_builtin_syms.op_minus, 2u, CETTA_PLAIN_SUB},
        {g_builtin_syms.op_mul, 2u, CETTA_PLAIN_MUL},
        {g_builtin_syms.op_div, 2u, CETTA_PLAIN_DIV},
        {g_builtin_syms.op_eq, 2u, CETTA_PLAIN_EQ},
        {g_builtin_syms.op_lt, 2u, CETTA_PLAIN_LT},
        {g_builtin_syms.op_gt, 2u, CETTA_PLAIN_GT},
        {g_builtin_syms.op_le, 2u, CETTA_PLAIN_LE},
        {g_builtin_syms.op_ge, 2u, CETTA_PLAIN_GE},
        {g_builtin_syms.pow_math, 2u, CETTA_PLAIN_POW},
        {g_builtin_syms.log_math, 2u, CETTA_PLAIN_LOG},
        {g_builtin_syms.abs_math, 1u, CETTA_PLAIN_ABS},
        {g_builtin_syms.trunc_math, 1u, CETTA_PLAIN_TRUNC},
        {g_builtin_syms.ceil_math, 1u, CETTA_PLAIN_CEIL},
        {g_builtin_syms.floor_math, 1u, CETTA_PLAIN_FLOOR},
        {g_builtin_syms.round_math, 1u, CETTA_PLAIN_ROUND},
        {g_builtin_syms.sqrt_math, 1u, CETTA_PLAIN_SQRT},
        {g_builtin_syms.sin_math, 1u, CETTA_PLAIN_SIN},
        {g_builtin_syms.cos_math, 1u, CETTA_PLAIN_COS},
        {g_builtin_syms.tan_math, 1u, CETTA_PLAIN_TAN},
        {g_builtin_syms.asin_math, 1u, CETTA_PLAIN_ASIN},
        {g_builtin_syms.acos_math, 1u, CETTA_PLAIN_ACOS},
        {g_builtin_syms.atan_math, 1u, CETTA_PLAIN_ATAN},
        {g_builtin_syms.isnan_math, 1u, CETTA_PLAIN_ISNAN},
        {g_builtin_syms.isinf_math, 1u, CETTA_PLAIN_ISINF},
        {g_builtin_syms.lib_math_exp, 1u, CETTA_PLAIN_EXP},
        {g_builtin_syms.lib_math_ln, 1u, CETTA_PLAIN_LN},
        {g_builtin_syms.lib_math_min, 2u, CETTA_PLAIN_MIN},
        {g_builtin_syms.lib_math_max, 2u, CETTA_PLAIN_MAX},
        {g_builtin_syms.lib_math_clamp, 3u, CETTA_PLAIN_CLAMP},
        {g_builtin_syms.lib_math_quot, 2u, CETTA_PLAIN_QUOT},
        {g_builtin_syms.lib_math_rem, 2u, CETTA_PLAIN_REM},
        {g_builtin_syms.lib_math_div, 2u, CETTA_PLAIN_EUCLID_DIV},
        {g_builtin_syms.lib_math_mod, 2u, CETTA_PLAIN_EUCLID_MOD},
        {g_builtin_syms.lib_math_floor_div, 2u, CETTA_PLAIN_FLOOR_DIV},
        {g_builtin_syms.lib_math_floor_mod, 2u, CETTA_PLAIN_FLOOR_MOD},
    };
    if (head == SYMBOL_ID_NONE || grounded_spelling_has_guest_owner(head))
        return CETTA_PLAIN_NONE;
    if (nargs == 2u && grounded_current_language_is_petta() &&
        (head == g_builtin_syms.petta_min || head == g_builtin_syms.petta_max))
        return head == g_builtin_syms.petta_min ? CETTA_PLAIN_MIN : CETTA_PLAIN_MAX;
    for (size_t i = 0u; i < sizeof(rows) / sizeof(rows[0]); i++)
        if (rows[i].head == head)
            return rows[i].nargs == nargs ? rows[i].operation : CETTA_PLAIN_NONE;
    return CETTA_PLAIN_NONE;
}

static bool grounded_plain_int(int64_t integer, CettaPlainScalar *value) {
    *value = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_INT, .as.integer = integer};
    return true;
}
static bool grounded_plain_bool(bool boolean, CettaPlainScalar *value) {
    *value = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_BOOL, .as.boolean = boolean};
    return true;
}
/* A result that SWI's flags could have a say in is PeTTa's own arithmetic's. */
static bool grounded_plain_float(double floating, CettaPlainScalar *value) {
    *value = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_FLOAT, .as.floating = floating};
    return !grounded_float_result_is_exceptional(floating) || !grounded_current_language_is_petta();
}

/* The pairs of grounded_math_division, of two integers. */
static bool grounded_plain_division(CettaPlainOperation operation, int64_t x, int64_t y,
                                    CettaPlainScalar *value) {
    if (y == 0 || y == INT64_MIN || (x == INT64_MIN && y == -1))
        return false;
    int64_t q = x / y, r = x % y;
    const bool euclid = operation == CETTA_PLAIN_EUCLID_DIV || operation == CETTA_PLAIN_EUCLID_MOD;
    if (euclid ? r < 0 : operation >= CETTA_PLAIN_FLOOR_DIV && r != 0 && (r < 0) != (y < 0)) {
        const bool down = !euclid || y > 0;
        q += down ? -1 : 1;
        r += down ? y : -y;
    }
    return grounded_plain_int(operation == CETTA_PLAIN_QUOT || operation == CETTA_PLAIN_EUCLID_DIV ||
                              operation == CETTA_PLAIN_FLOOR_DIV ? q : r, value);
}

static bool grounded_plain_power(const CettaPlainScalar *operands, double x, double y,
                                 CettaPlainScalar *value) {
    const bool integers = operands[0].kind == CETTA_PLAIN_SCALAR_INT &&
        operands[1].kind == CETTA_PLAIN_SCALAR_INT;
    if (grounded_current_language_is_petta()) {
        if (integers) {
            int64_t power = operands[1].as.integer, base = operands[0].as.integer, result = 1;
            if (power < 0)
                return false;
            for (; power > 0; power /= 2) {
                if (power % 2 != 0 && __builtin_mul_overflow(result, base, &result))
                    return false;
                if (power > 1 && __builtin_mul_overflow(base, base, &base))
                    return false;
            }
            return grounded_plain_int(result, value);
        }
        return !(x == 0.0 && y < 0.0) &&
            grounded_plain_float(x == 1.0 ? 1.0 : pow(x, y), value);
    }
    const bool whole = operands[1].kind == CETTA_PLAIN_SCALAR_INT;
    if (whole && (operands[1].as.integer > INT32_MAX || operands[1].as.integer < INT32_MIN))
        return false;
    if (!grounded_uses_rust_numbers() &&
        ((x == 0.0 && y < 0.0) || (x < 0.0 && !whole)))
        return false;
    return grounded_plain_float(whole && grounded_language_is_he()
        ? grounded_rust_powi(x, (int32_t)operands[1].as.integer) : pow(x, y), value);
}

/* An integer stays what it is; PeTTa gives one for a floating-point number, too. */
static bool grounded_plain_rounded(const CettaPlainScalar *operand, double rounded,
                                   CettaPlainScalar *value) {
    *value = *operand;
    if (operand->kind == CETTA_PLAIN_SCALAR_INT)
        return true;
    if (!grounded_current_language_is_petta() || !isfinite(rounded)) {
        value->as.floating = rounded;
        return true;
    }
    return rounded >= -0x1p63 && rounded < 0x1p63 && grounded_plain_int((int64_t)rounded, value);
}

bool grounded_plain_compute(CettaPlainOperation operation, const CettaPlainScalar *operands,
                            CettaPlainScalar *value) {
    if (operation == CETTA_PLAIN_NONE)
        return false;
    if (operation == CETTA_PLAIN_EQ)
        return grounded_plain_bool(grounded_plain_scalar_equal(&operands[0], &operands[1]), value);
    const bool two = operation < CETTA_PLAIN_ABS || operation > CETTA_PLAIN_ISINF;
    if (!grounded_plain_scalar_is_number(&operands[0]) ||
        (two && !grounded_plain_scalar_is_number(&operands[1])))
        return false;
    const double x = grounded_plain_scalar_as_double(&operands[0]);
    const double y = two ? grounded_plain_scalar_as_double(&operands[1]) : 0.0;
    const int64_t i = operands[0].as.integer, j = two ? operands[1].as.integer : 0;
    const bool integers = operands[0].kind == CETTA_PLAIN_SCALAR_INT &&
        (!two || operands[1].kind == CETTA_PLAIN_SCALAR_INT);
    const bool rust = grounded_uses_rust_numbers();
    int64_t result;
    int ordering = 0;
    switch (operation) {
    case CETTA_PLAIN_ADD:
        return integers ? !__builtin_add_overflow(i, j, &result) && grounded_plain_int(result, value)
                        : grounded_plain_float(x + y, value);
    case CETTA_PLAIN_SUB:
        return integers ? !__builtin_sub_overflow(i, j, &result) && grounded_plain_int(result, value)
                        : grounded_plain_float(x - y, value);
    case CETTA_PLAIN_MUL:
        return integers ? !__builtin_mul_overflow(i, j, &result) && grounded_plain_int(result, value)
                        : grounded_plain_float(x * y, value);
    case CETTA_PLAIN_DIV:
        if (!integers)
            return grounded_plain_float(x / y, value);
        if (j == 0 || (i == INT64_MIN && j == -1))
            return false;
        return i % j == 0 || rust ? grounded_plain_int(i / j, value)
            : grounded_inexact_quotient_is_float() && grounded_plain_float(x / y, value);
    case CETTA_PLAIN_POW:
        return grounded_plain_power(operands, x, y, value);
    case CETTA_PLAIN_LOG:
        return x > 0.0 && x != 1.0 && y > 0.0 && grounded_plain_float(log(y) / log(x), value);
    case CETTA_PLAIN_MIN:
    case CETTA_PLAIN_MAX:
        /* of two equal numbers the first is the smaller one, and the second the larger */
        if (!integers && (operands[0].kind != operands[1].kind || isnan(x) || isnan(y)))
            return false;
        *value = (operation == CETTA_PLAIN_MIN ? (integers ? i <= j : x <= y)
                                               : (integers ? i > j : x > y))
            ? operands[0] : operands[1];
        return true;
    case CETTA_PLAIN_CLAMP: {
        if (!integers || operands[2].kind != CETTA_PLAIN_SCALAR_INT)
            return false;
        const int64_t lowered = operands[2].as.integer <= j ? operands[2].as.integer : j;
        return grounded_plain_int(i > lowered ? i : lowered, value);
    }
    case CETTA_PLAIN_QUOT:
    case CETTA_PLAIN_REM:
    case CETTA_PLAIN_EUCLID_DIV:
    case CETTA_PLAIN_EUCLID_MOD:
    case CETTA_PLAIN_FLOOR_DIV:
    case CETTA_PLAIN_FLOOR_MOD:
        return integers && grounded_plain_division(operation, i, j, value);
    case CETTA_PLAIN_ABS:
        if (integers)
            return i != INT64_MIN && grounded_plain_int(i < 0 ? -i : i, value);
        *value = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_FLOAT, .as.floating = fabs(x)};
        return true;
    case CETTA_PLAIN_TRUNC: return grounded_plain_rounded(operands, trunc(x), value);
    case CETTA_PLAIN_CEIL: return grounded_plain_rounded(operands, ceil(x), value);
    case CETTA_PLAIN_FLOOR: return grounded_plain_rounded(operands, floor(x), value);
    case CETTA_PLAIN_ROUND: return grounded_plain_rounded(operands, round(x), value);
    case CETTA_PLAIN_SQRT: return x >= 0.0 && grounded_plain_float(sqrt(x), value);
    case CETTA_PLAIN_EXP: return grounded_plain_float(exp(x), value);
    case CETTA_PLAIN_LN: return x > 0.0 && grounded_plain_float(log(x), value);
    case CETTA_PLAIN_SIN: return grounded_plain_float(sin(x), value);
    case CETTA_PLAIN_COS: return grounded_plain_float(cos(x), value);
    case CETTA_PLAIN_TAN: return grounded_plain_float(tan(x), value);
    case CETTA_PLAIN_ASIN: return fabs(x) <= 1.0 && grounded_plain_float(asin(x), value);
    case CETTA_PLAIN_ACOS: return fabs(x) <= 1.0 && grounded_plain_float(acos(x), value);
    case CETTA_PLAIN_ATAN: return grounded_plain_float(atan(x), value);
    case CETTA_PLAIN_ISNAN: return grounded_plain_bool(isnan(x), value);
    case CETTA_PLAIN_ISINF: return grounded_plain_bool(isinf(x), value);
    case CETTA_PLAIN_LT:
    case CETTA_PLAIN_GT:
    case CETTA_PLAIN_LE:
    case CETTA_PLAIN_GE: {
        const bool ordered = grounded_plain_scalar_order(&operands[0], &operands[1], &ordering);
        return grounded_plain_bool(ordered && (operation == CETTA_PLAIN_LT ? ordering < 0
            : operation == CETTA_PLAIN_GT ? ordering > 0
            : operation == CETTA_PLAIN_LE ? ordering <= 0 : ordering >= 0), value);
    }
    default:
        return false;
    }
}

static Atom *grounded_bool_bad_arg(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                                   int bad_idx, Atom *actual) {
    return grounded_bad_arg_type(a, head, args, nargs, bad_idx, atom_symbol(a, "Bool"), actual);
}

static Atom *grounded_format_args(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (!(args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_STRING))
        return grounded_string_error(a, head, args, nargs,
                                     "format-args expects format string as a first argument and expression as a second argument");
    Atom *arg_list = atom_prime_held_payload(args[1]);
    if (arg_list->kind != ATOM_EXPR)
        return grounded_string_error(a, head, args, nargs, "Atom is not an ExpressionAtom");

    const char *fmt = args[0]->ground.sval;
    size_t fmt_len = args[0]->ground.slen;
    StringBuf sb;
    sb_init(&sb);
    uint32_t argi = 0;
    for (size_t i = 0u; i < fmt_len; ) {
        if (fmt[i] == '{' && i + 1u < fmt_len && fmt[i + 1u] == '}') {
            if (argi < arg_list->expr.len) {
                Atom *arg = arg_list->expr.elems[argi++];
                if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING)
                    sb_append_n(&sb, arg->ground.sval, arg->ground.slen);
                else
                    sb_append(&sb, atom_to_string(a, arg));
            }
            i += 2u;
            continue;
        }
        sb_append_n(&sb, fmt + i, 1u);
        i++;
    }
    Atom *out = atom_string_n(a, sb.buf ? sb.buf : "", sb.len);
    sb_free(&sb);
    return out;
}

static int grounded_sort_strings_cmp(const void *lhs, const void *rhs) {
    const Atom *const *a = lhs;
    const Atom *const *b = rhs;
    return atom_string_compare(*a, *b);
}

static Atom *grounded_sort_strings(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);
    Atom *list = atom_prime_held_payload(args[0]);
    if (list->kind != ATOM_EXPR)
        return grounded_string_error(a, head, args, nargs,
                                     "sort-strings expects expression with strings as a first argument");

    Atom **sorted = arena_alloc(a, sizeof(Atom *) * list->expr.len);
    for (CettaExprIndex i = 0; i < list->expr.len; i++) {
        Atom *elem = list->expr.elems[i];
        if (!(elem->kind == ATOM_GROUNDED && elem->ground.gkind == GV_STRING)) {
            return grounded_string_error(a, head, args, nargs,
                                         "sort-strings expects expression with strings as a first argument");
        }
        sorted[i] = elem;
    }

    qsort(sorted, list->expr.len, sizeof(Atom *), grounded_sort_strings_cmp);
    return atom_expr(a, sorted, list->expr.len);
}

typedef struct {
    Atom *atom;
    const char *key;
    size_t key_len;
} GroundedAtomSortItem;

static int grounded_atom_sort_item_compare(
        const GroundedAtomSortItem *left,
        const GroundedAtomSortItem *right) {
    if (left->key_len < right->key_len)
        return -1;
    if (left->key_len > right->key_len)
        return 1;
    return memcmp(left->key, right->key, left->key_len);
}

/* Stable bottom-up merge sort.  Each atom's parseable key is materialized
 * exactly once; comparison is shortlex over the common reader syntax. */
static Atom *grounded_sort_atoms(
        Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR)
        return grounded_string_error(
            a, head, args, nargs,
            "sort-atom expects an expression as its argument");

    Atom *list = args[0];
    if (list->expr.len < 2u)
        return list;
    if (list->expr.len > (CettaExprLen)(SIZE_MAX / sizeof(GroundedAtomSortItem)) ||
        list->expr.len > (CettaExprLen)(SIZE_MAX / sizeof(Atom *))) {
        return grounded_string_error(
            a, head, args, nargs,
            "sort-atom input is too large to index on this platform");
    }

    size_t length = (size_t)list->expr.len;
    GroundedAtomSortItem *items =
        arena_alloc(a, sizeof(*items) * length);
    GroundedAtomSortItem *scratch =
        arena_alloc(a, sizeof(*scratch) * length);
    for (size_t index = 0u; index < length; index++) {
        items[index].atom = list->expr.elems[index];
        items[index].key = atom_to_parseable_string(a, items[index].atom);
        items[index].key_len = strlen(items[index].key);
    }

    GroundedAtomSortItem *source = items;
    GroundedAtomSortItem *destination = scratch;
    for (size_t width = 1u; width < length;) {
        size_t base = 0u;
        while (base < length) {
            size_t middle = base + (length - base < width
                                      ? length - base : width);
            size_t end = middle + (length - middle < width
                                     ? length - middle : width);
            size_t left = base;
            size_t right = middle;
            size_t output = base;
            while (left < middle && right < end) {
                /* Take equal keys from the left run: stability is semantic,
                 * not an accident of the platform's qsort implementation. */
                if (grounded_atom_sort_item_compare(
                        &source[left], &source[right]) <= 0) {
                    destination[output++] = source[left++];
                } else {
                    destination[output++] = source[right++];
                }
            }
            while (left < middle)
                destination[output++] = source[left++];
            while (right < end)
                destination[output++] = source[right++];
            base = end;
        }
        GroundedAtomSortItem *swap = source;
        source = destination;
        destination = swap;
        if (width > length / 2u)
            width = length;
        else
            width *= 2u;
    }

    Atom **sorted = arena_alloc(a, sizeof(*sorted) * length);
    for (size_t index = 0u; index < length; index++)
        sorted[index] = source[index].atom;
    return atom_expr(a, sorted, list->expr.len);
}

typedef struct {
    Atom *value;
    NumArg key;
    size_t original_index;
} GroundedKeyedItem;

static bool grounded_keyed_number_compare(
        const NumArg *left, const NumArg *right, int *ordering) {
    return num_arg_compare_value(left, right, ordering);
}

bool grounded_compare_numeric_atoms(Atom *left, Atom *right, int *ordering) {
    NumArg l, r;
    if (!left || !right || !ordering ||
        !get_numeric_arg(left, &l) || !get_numeric_arg(right, &r))
        return false;
    return grounded_keyed_number_compare(&l, &r, ordering);
}

typedef enum {
    GROUNDED_TOP_K_OK = 0,
    GROUNDED_TOP_K_INVALID_ENTRY,
    GROUNDED_TOP_K_INVALID_KEY,
    GROUNDED_TOP_K_INCOMPARABLE,
} GroundedTopKStatus;

typedef bool (*GroundedTopKProjection)(
    const void *context, size_t index, Atom **key_out,
    Atom **value_out);

/* Positive means left ranks above right.  Equal numeric keys retain the
 * earlier occurrence, so the later occurrence is the worse heap item. */
static bool grounded_top_k_rank_compare(
        const GroundedKeyedItem *left,
        const GroundedKeyedItem *right, int *ordering) {
    if (!grounded_keyed_number_compare(
            &left->key, &right->key, ordering)) {
        return false;
    }
    if (*ordering == 0) {
        *ordering = left->original_index < right->original_index
            ? 1 : left->original_index > right->original_index ? -1 : 0;
    }
    return true;
}

static bool grounded_top_k_heap_sift_up(
        GroundedKeyedItem *heap, size_t index) {
    while (index > 0u) {
        size_t parent = (index - 1u) / 2u;
        int comparison = 0;
        if (!grounded_top_k_rank_compare(
                &heap[index], &heap[parent], &comparison)) {
            return false;
        }
        if (comparison >= 0)
            break;
        GroundedKeyedItem swap = heap[parent];
        heap[parent] = heap[index];
        heap[index] = swap;
        index = parent;
    }
    return true;
}

static bool grounded_top_k_heap_sift_down(
        GroundedKeyedItem *heap, size_t length, size_t index) {
    for (;;) {
        size_t left = index * 2u + 1u;
        if (left >= length)
            return true;
        size_t worse = left;
        size_t right = left + 1u;
        if (right < length) {
            int comparison = 0;
            if (!grounded_top_k_rank_compare(
                    &heap[right], &heap[left], &comparison)) {
                return false;
            }
            if (comparison < 0)
                worse = right;
        }
        int comparison = 0;
        if (!grounded_top_k_rank_compare(
                &heap[worse], &heap[index], &comparison)) {
            return false;
        }
        if (comparison >= 0)
            return true;
        GroundedKeyedItem swap = heap[index];
        heap[index] = heap[worse];
        heap[worse] = swap;
        index = worse;
    }
}

static int grounded_top_k_source_index_compare(
        const void *left_raw, const void *right_raw) {
    const GroundedKeyedItem *left = left_raw;
    const GroundedKeyedItem *right = right_raw;
    return left->original_index < right->original_index
        ? -1 : left->original_index > right->original_index ? 1 : 0;
}

static GroundedTopKStatus grounded_retain_top_k_projected(
        Arena *arena, size_t length, size_t retained,
        GroundedTopKProjection projection, const void *context,
        Atom **result_out) {
    if (result_out)
        *result_out = NULL;
    if (!arena || !projection || !result_out || retained > length)
        return GROUNDED_TOP_K_INVALID_ENTRY;
    if (retained == 0u) {
        *result_out = atom_expr(arena, NULL, 0u);
        return *result_out ? GROUNDED_TOP_K_OK
                           : GROUNDED_TOP_K_INVALID_ENTRY;
    }

    if (retained == length) {
        Atom **result = arena_alloc(arena, sizeof(*result) * retained);
        for (size_t index = 0u; index < length; index++) {
            Atom *key = NULL;
            if (!projection(context, index, &key, &result[index]))
                return GROUNDED_TOP_K_INVALID_ENTRY;
            NumArg parsed = {0};
            if (!get_numeric_arg(key, &parsed) || isnan(parsed.val))
                return GROUNDED_TOP_K_INVALID_KEY;
            int comparison = 0;
            if (!grounded_keyed_number_compare(
                    &parsed, &parsed, &comparison)) {
                return GROUNDED_TOP_K_INCOMPARABLE;
            }
        }
        *result_out = atom_expr(
            arena, result, (CettaExprLen)retained);
        return *result_out ? GROUNDED_TOP_K_OK
                           : GROUNDED_TOP_K_INVALID_ENTRY;
    }

    GroundedKeyedItem *heap =
        arena_alloc(arena, sizeof(*heap) * retained);
    size_t heap_len = 0u;
    for (size_t index = 0u; index < length; index++) {
        Atom *key = NULL;
        Atom *value = NULL;
        if (!projection(context, index, &key, &value))
            return GROUNDED_TOP_K_INVALID_ENTRY;
        NumArg parsed = {0};
        if (!get_numeric_arg(key, &parsed) || isnan(parsed.val))
            return GROUNDED_TOP_K_INVALID_KEY;
        int comparison = 0;
        if (!grounded_keyed_number_compare(
                &parsed, &parsed, &comparison)) {
            return GROUNDED_TOP_K_INCOMPARABLE;
        }
        GroundedKeyedItem candidate = {
            .value = value,
            .key = parsed,
            .original_index = index,
        };
        if (heap_len < retained) {
            heap[heap_len] = candidate;
            if (!grounded_top_k_heap_sift_up(heap, heap_len))
                return GROUNDED_TOP_K_INCOMPARABLE;
            heap_len++;
            continue;
        }
        if (!grounded_top_k_rank_compare(
                &candidate, &heap[0], &comparison)) {
            return GROUNDED_TOP_K_INCOMPARABLE;
        }
        if (comparison <= 0)
            continue;
        heap[0] = candidate;
        if (!grounded_top_k_heap_sift_down(heap, heap_len, 0u))
            return GROUNDED_TOP_K_INCOMPARABLE;
    }

    qsort(heap, heap_len, sizeof(*heap),
          grounded_top_k_source_index_compare);
    Atom **result = arena_alloc(arena, sizeof(*result) * heap_len);
    for (size_t index = 0u; index < heap_len; index++)
        result[index] = heap[index].value;
    *result_out = atom_expr(arena, result, (CettaExprLen)heap_len);
    return *result_out ? GROUNDED_TOP_K_OK
                       : GROUNDED_TOP_K_INVALID_ENTRY;
}

typedef struct {
    Atom *entries;
} GroundedKeyedEntryProjection;

static bool grounded_keyed_entry_projection(
        const void *context_raw, size_t index,
        Atom **key_out, Atom **value_out) {
    const GroundedKeyedEntryProjection *context = context_raw;
    Atom *entry = context && context->entries &&
            index < (size_t)context->entries->expr.len
        ? context->entries->expr.elems[index] : NULL;
    if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u)
        return false;
    *key_out = entry->expr.elems[0];
    *value_out = entry;
    return true;
}

typedef struct {
    Atom *keys;
    Atom *values;
} GroundedParallelProjection;

static bool grounded_parallel_projection(
        const void *context_raw, size_t index,
        Atom **key_out, Atom **value_out) {
    const GroundedParallelProjection *context = context_raw;
    if (!context || !context->keys || !context->values ||
        index >= (size_t)context->keys->expr.len ||
        index >= (size_t)context->values->expr.len) {
        return false;
    }
    *key_out = context->keys->expr.elems[index];
    *value_out = context->values->expr.elems[index];
    return true;
}

bool grounded_retain_top_k_numeric_projection(
        Arena *arena, Atom *keys, Atom *values, int64_t requested,
        Atom **result_out) {
    if (result_out)
        *result_out = NULL;
    if (!arena || !keys || !values || !result_out ||
        keys->kind != ATOM_EXPR || values->kind != ATOM_EXPR ||
        keys->expr.len != values->expr.len) {
        return false;
    }
    size_t length = (size_t)keys->expr.len;
    size_t retained = requested <= 0
        ? 0u
        : (uint64_t)requested >= (uint64_t)length
            ? length : (size_t)requested;
    GroundedParallelProjection projection = {
        .keys = keys,
        .values = values,
    };
    return grounded_retain_top_k_projected(
               arena, length, retained,
               grounded_parallel_projection, &projection,
               result_out) == GROUNDED_TOP_K_OK;
}

typedef struct {
    Atom *atom;
    NumArg key;
} GroundedNumericSortItem;

/* Stable ascending order over the shared Number domain.  This is the
 * compiled realization of `sort-by (<=)` for numeric expression-backed
 * lists; equal occurrences retain their source order. */
static Atom *grounded_sort_numbers(
        Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1u)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR) {
        if (args[0]->kind == ATOM_GROUNDED) {
            return grounded_bad_arg_type(
                a, head, args, nargs, 1,
                atom_expression_type(a), args[0]);
        }
        return NULL;
    }
    Atom *list = args[0];
    if (list->expr.len < 2u)
        return list;
    if (list->expr.len >
        (CettaExprLen)(SIZE_MAX / sizeof(GroundedNumericSortItem))) {
        return grounded_raise(
            a, head, args, nargs,
            atom_symbol(a, "ArityTooLarge"));
    }

    size_t length = (size_t)list->expr.len;
    GroundedNumericSortItem *items =
        arena_alloc(a, sizeof(*items) * length);
    GroundedNumericSortItem *scratch =
        arena_alloc(a, sizeof(*scratch) * length);
    for (size_t index = 0u; index < length; index++) {
        NumArg key = {0};
        if (!get_numeric_arg(list->expr.elems[index], &key) ||
            isnan(key.val)) {
            return grounded_expr_message_error(
                a, head, args, nargs,
                "sort-numbers-atom expects ordered numbers: ", list);
        }
        items[index] = (GroundedNumericSortItem){
            .atom = list->expr.elems[index],
            .key = key,
        };
    }

    GroundedNumericSortItem *source = items;
    GroundedNumericSortItem *destination = scratch;
    for (size_t width = 1u; width < length;) {
        for (size_t base = 0u; base < length;) {
            size_t middle = base +
                (length - base < width ? length - base : width);
            size_t end = middle +
                (length - middle < width ? length - middle : width);
            size_t left = base;
            size_t right = middle;
            size_t output = base;
            while (left < middle && right < end) {
                int comparison = 0;
                if (!grounded_keyed_number_compare(
                        &source[left].key, &source[right].key,
                        &comparison)) {
                    return grounded_expr_message_error(
                        a, head, args, nargs,
                        "sort-numbers-atom values are not comparable: ",
                        list);
                }
                if (comparison <= 0)
                    destination[output++] = source[left++];
                else
                    destination[output++] = source[right++];
            }
            while (left < middle)
                destination[output++] = source[left++];
            while (right < end)
                destination[output++] = source[right++];
            base = end;
        }
        GroundedNumericSortItem *swap = source;
        source = destination;
        destination = swap;
        if (width > length / 2u)
            width = length;
        else
            width *= 2u;
    }

    Atom **sorted = arena_alloc(a, sizeof(*sorted) * length);
    for (size_t index = 0u; index < length; index++)
        sorted[index] = source[index].atom;
    return atom_expr(a, sorted, list->expr.len);
}

/* Retain the entries carrying the greatest numeric keys without changing
 * their occurrence order.  Each entry is `(key payload)`.  Earlier equal-key
 * occurrences win the boundary tie.  Returning keyed entries keeps the score
 * available to later control stages and receipts. */
static Atom *grounded_retain_top_k_keyed_atoms(
        Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 2u)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR)
        return grounded_bad_arg_type(
            a, head, args, nargs, 1, atom_expression_type(a), args[0]);
    if (args[1]->kind != ATOM_GROUNDED ||
        args[1]->ground.gkind != GV_INT)
        return grounded_bad_arg_type(
            a, head, args, nargs, 2, atom_symbol(a, "Number"), args[1]);

    Atom *entries = args[0];
    int64_t requested = args[1]->ground.ival;
    size_t length = (size_t)entries->expr.len;
    size_t retained = requested <= 0
        ? 0u
        : (uint64_t)requested >= (uint64_t)length
            ? length : (size_t)requested;
    GroundedKeyedEntryProjection projection = {.entries = entries};
    Atom *result = NULL;
    GroundedTopKStatus status = grounded_retain_top_k_projected(
        a, length, retained, grounded_keyed_entry_projection,
        &projection, &result);
    if (status == GROUNDED_TOP_K_OK)
        return result;
    if (status == GROUNDED_TOP_K_INVALID_ENTRY) {
        return grounded_expr_message_error(
            a, head, args, nargs,
            "retain-top-k-keyed-atom expects (number payload) entries: ",
            entries);
    }
    if (status == GROUNDED_TOP_K_INVALID_KEY) {
        return grounded_expr_message_error(
            a, head, args, nargs,
            "retain-top-k-keyed-atom expects ordered numeric keys: ",
            entries);
    }
    return grounded_expr_message_error(
        a, head, args, nargs,
        "retain-top-k-keyed-atom keys are not comparable: ", entries);
}

/* Second projection over a finite sequence of exact `(key value)` pairs.
 * Every occurrence is retained in source order; only the key coordinate is
 * forgotten.  Malformed entries are faults rather than computation zero:
 * HE treats Empty as a compatibility sentinel while Prime retains it as
 * ordinary data, so Empty cannot express this shared domain boundary. */
static Atom *grounded_unkey_atoms(
        Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1u)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR)
        return grounded_bad_arg_type(
            a, head, args, nargs, 1, atom_expression_type(a), args[0]);
    if (!cetta_expr_len_mul_fits_size(
            args[0]->expr.len, sizeof(Atom *))) {
        return grounded_raise(
            a, head, args, nargs,
            atom_symbol(a, "ArityTooLarge"));
    }
    Atom **values = args[0]->expr.len
        ? arena_alloc(
              a, sizeof(*values) * (size_t)args[0]->expr.len)
        : NULL;
    for (CettaExprIndex index = 0u;
         index < args[0]->expr.len; index++) {
        Atom *entry = args[0]->expr.elems[index];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u)
            return grounded_raise(
                a, head, args, nargs,
                atom_symbol(a, "ExpectedKeyValuePair"));
        values[index] = entry->expr.elems[1];
    }
    return atom_expr(a, values, args[0]->expr.len);
}

static Atom *grounded_repr(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);

    size_t len = 0u;
    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PRIME) {
        char *text = parser_render_syntax_bytes(
            a, args[0], PARSER_SYNTAX_PRINT_COMPACT, &len);
        if (text)
            return atom_string_n(a, text, len);
    }
    bool petta = eval_current_language_id &&
                 eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    char *text = atom_to_parseable_bytes(a, args[0], petta, &len);
    return atom_string_n(a, text, len);
}

static Atom *grounded_repra(
    Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1u)
        return grounded_incorrect_arity(a, head, args, nargs);
    StringBuf rendered;
    sb_init(&rendered);
    bool exact = petta_repra_render(a, args[0], &rendered);
    Atom *result = atom_symbol_data(
        a, exact && rendered.buf
            ? rendered.buf
            : (eval_current_language_id &&
                       eval_current_language_id() == CETTA_LANGUAGE_PETTA
                   ? atom_to_parseable_string_petta(a, args[0])
                   : atom_to_parseable_string(a, args[0])));
    sb_free(&rendered);
    return result;
}

static Atom *grounded_sha256(Arena *a, Atom *head, Atom **args,
                             uint32_t nargs) {
    char digest[65];

    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (!(args[0]->kind == ATOM_GROUNDED &&
          args[0]->ground.gkind == GV_STRING)) {
        if (args[0]->kind != ATOM_GROUNDED)
            return NULL;
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "String"), args[0]);
    }
    cetta_native_sha256_hex((const uint8_t *)args[0]->ground.sval,
                            args[0]->ground.slen, digest);
    return atom_string(a, digest);
}

/* Text parsing deliberately has two syntax forms:
   - parse is strict: the string must contain exactly one atom, with only
     whitespace/comments around it. This is the safer PeTTa-style default.
   - parse-first is stream-like: it returns the first parsed atom and ignores
     all remaining text, including malformed trailing text. */
/* PeTTa's parse and sread read the text of a string, a symbol or a number
 * (atom_string/2 gives a number its printed text), raise the reference's
 * instantiation error for an unbound argument and its syntax error for text
 * they cannot read. */
static Atom *grounded_petta_sread(Arena *a, Atom *argument) {
    if (argument->kind == ATOM_VAR) {
        g_grounded_raised = true;
        return petta_semantics_instantiation_error(
            a, "system", "atom_string", 2);
    }
    const char *text = NULL;
    size_t text_len = 0u;
    if (argument->kind == ATOM_GROUNDED &&
        argument->ground.gkind == GV_STRING) {
        /* Every byte of the string, a NUL among them. */
        text = argument->ground.sval;
        text_len = argument->ground.slen;
    } else if (argument->kind == ATOM_SYMBOL) {
        text = atom_name_cstr(argument);
        text_len = text ? strlen(text) : 0u;
    } else if (atom_is_number(argument)) {
        text = atom_to_parseable_bytes(a, argument, true, &text_len);
    }
    if (!text)
        return NULL;
    /* The session's PeTTa reader reads the term as it reads source forms:
     * $_ is fresh at each occurrence, True and False are the booleans and
     * 2/3 is a word. */
    bool session_reader = false;
    Atom *parsed = parser_read_document_term_n(a, text, text_len,
                                               &session_reader);
    if (!session_reader) {
        bool old_rational_literals = parser_set_rational_literals_enabled(true);
        size_t pos = 0;
        if (parser_text_well_formed_n(text, text_len)) {
            parsed = parse_data_sexpr_n(a, text, text_len, &pos);
            if (parsed && !parser_rest_is_delimiters_n(text, text_len, &pos))
                parsed = NULL;
        }
        parser_set_rational_literals_enabled(old_rational_literals);
    }
    CettaRegionReader regions = {
        .registry = eval_current_registry ? eval_current_registry() : NULL};
    if (parsed && regions.registry && eval_read_registry_words)
        parsed = eval_read_registry_words(NULL, &regions, a, parsed);
    if (regions.refused) {
        Atom *const *part = regions.refused->expr.elems;
        g_grounded_raised = true;
        parsed = atom_error(a, atom_expr2(a, part[0], part[1]), part[2]);
    } else if (!parsed) {
        g_grounded_raised = true;
        parsed = petta_semantics_syntax_error(a, text);
    }
    return parsed;
}

static Atom *grounded_parse_text(Arena *a, Atom *head, Atom **args,
                                uint32_t nargs, bool require_all_input) {
    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (require_all_input && grounded_current_language_is_petta())
        return grounded_petta_sread(a, args[0]);
    if (!(args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_STRING)) {
        if (args[0]->kind != ATOM_GROUNDED)
            return NULL;
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "String"), args[0]);
    }

    /* Hyperon's numbers have no rationals: there 2/3 is a symbol. */
    bool old_rational_literals = parser_set_rational_literals_enabled(
        !grounded_uses_rust_numbers());
    bool old_he_fixed_numbers = parser_set_he_fixed_numbers(
        space_session_he_dtt && space_session_he_dtt());
    bool old_he_numbers = parser_set_he_number_grammar(
        eval_current_uses_rust_he_compat_semantics());
    bool old_he_exponents = parser_set_he_exponent_floats(
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE);

    if (require_all_input && eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PRIME) {
        Atom *parsed = parser_read_source_form_n(a, args[0]->ground.sval,
                                                 args[0]->ground.slen);
        parser_set_rational_literals_enabled(old_rational_literals);
        parser_set_he_fixed_numbers(old_he_fixed_numbers);
        parser_set_he_number_grammar(old_he_numbers);
        parser_set_he_exponent_floats(old_he_exponents);
        if (!parsed)
            return grounded_raise(a, head, args, nargs,
                                  atom_symbol(a, "ParseFailed"));
        /* Code read from text is elaborated as the reader elaborates a
         * form (binders, ownership, the seal), under the profile in force:
         * the seal lives in the term, wherever the term is formed. */
        if (!prime_semantics_elaborate_form)
            return parsed;
        Atom *elaborated = prime_semantics_elaborate_form(a, parsed);
        if (elaborated)
            return elaborated;
        const char *why = prime_semantics_elaboration_error
            ? prime_semantics_elaboration_error() : NULL;
        return grounded_raise(a, head, args, nargs,
                              why ? atom_string(a, why)
                                  : atom_symbol(a, "ElaborationFailed"));
    }

    if (require_all_input &&
        !parser_text_well_formed_n(args[0]->ground.sval, args[0]->ground.slen)) {
        parser_set_rational_literals_enabled(old_rational_literals);
        parser_set_he_fixed_numbers(old_he_fixed_numbers);
        parser_set_he_number_grammar(old_he_numbers);
        parser_set_he_exponent_floats(old_he_exponents);
        return grounded_raise(a, head, args, nargs,
                              atom_symbol(a, "ParseFailed"));
    }

    size_t pos = 0;
    Atom *parsed = parse_data_sexpr_n(a, args[0]->ground.sval, args[0]->ground.slen,
                                 &pos);
    parser_set_rational_literals_enabled(old_rational_literals);
    parser_set_he_fixed_numbers(old_he_fixed_numbers);
    parser_set_he_number_grammar(old_he_numbers);
    parser_set_he_exponent_floats(old_he_exponents);
    if (!parsed)
        return grounded_raise(a, head, args, nargs,
                              atom_symbol(a, "ParseFailed"));
    if (require_all_input &&
        !parser_rest_is_delimiters_n(args[0]->ground.sval, args[0]->ground.slen, &pos))
        return grounded_raise(a, head, args, nargs,
                              atom_symbol(a, "ParseFailed"));
    /* HE reads text with the tokens bound before it, as it reads a
     * program's forms. */
    if (eval_current_language_id && eval_current_registry &&
        eval_read_registry_words &&
        eval_current_language_id() == CETTA_LANGUAGE_HE) {
        CettaRegionReader regions = {.registry = eval_current_registry()};
        parsed = eval_read_registry_words(eval_current_registry(), &regions, a, parsed);
        if (regions.refused)
            return grounded_raise(a, head, args, nargs, regions.refused->expr.elems[2]);
    }
    return parsed;
}

static Atom *grounded_collapse_add_next(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR)
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_expression_type(a), args[0]);

    Atom *pair = args[1];
    if (pair->kind != ATOM_EXPR || pair->expr.len != 2)
        return grounded_string_error(a, head, args, nargs,
                                     "(Atom Bindings) pair is expected as a second argument");

    Bindings bindings;
    if (!bindings_from_atom_scoped(pair->expr.elems[1], pair->expr.elems[0], NULL, &bindings))
        return grounded_string_error(a, head, args, nargs,
                                     "(Atom Bindings) pair is expected as a second argument");

    Atom *next_atom = bindings_apply(&bindings, a, pair->expr.elems[0]);
    bindings_free(&bindings);

    Atom *list = args[0];
    Atom **elems = arena_alloc(a, sizeof(Atom *) * (list->expr.len + 1));
    for (CettaExprIndex i = 0; i < list->expr.len; i++)
        elems[i] = list->expr.elems[i];
    elems[list->expr.len] = next_atom;
    return atom_expr(a, elems, list->expr.len + 1);
}

static Space *grounded_observed_space_read(Space *space) {
    if (eval_observe_space_read)
        return eval_observe_space_read(space);
    return eval_resolve_space_read ? eval_resolve_space_read(space) : space;
}

static Atom *grounded_space_contains_exact(Arena *a, Atom *head,
                                           Atom **args, uint32_t nargs) {
    if (nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (!(args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_SPACE))
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "SpaceType"), args[0]);
    Space *space = grounded_observed_space_read(
        (Space *)args[0]->ground.ptr);
    return atom_bool(a, space_contains_exact(space, args[1]));
}

static Atom *grounded_space_revision(Arena *a, Atom *head,
                                     Atom **args, uint32_t nargs) {
    if (nargs != 1)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (!(args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_SPACE))
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "SpaceType"), args[0]);
    Space *space = grounded_observed_space_read(
        (Space *)args[0]->ground.ptr);
    uint64_t revision = space_revision(space);
    if (revision > (uint64_t)INT64_MAX)
        return grounded_string_error(a, head, args, nargs,
                                     "space revision exceeds Number range");
    return atom_int(a, (int64_t)revision);
}

static Atom *grounded_space_replace_first(Arena *a, Atom *head,
                                          Atom **args, uint32_t nargs) {
    if (nargs != 3u)
        return grounded_incorrect_arity(a, head, args, nargs);
    Space *space = eval_operand_space(atom_prime_held_payload(args[0]), true);
    if (!space)
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "SpaceType"), args[0]);
    Atom *old_atom = atom_prime_held_payload(args[1]);
    Atom *new_atom = atom_prime_held_payload(args[2]);
    /* All it reads there is whether the space holds the old atom. */
    space_look_ask_matches(space, old_atom);
    CETTA_LOOK_COVER(asked);
    CETTA_SCOPED_SPACE_WRITE(replacing, space);
    bool replaced = space_replace_first_atom_in_place(space, old_atom, new_atom);
    return grounded_current_language_is_petta()
        ? petta_semantics_boolean_value(a, replaced)
        : atom_bool(a, replaced);
}

static Atom *grounded_foldl_in_space(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    if (nargs != 6)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[0]->kind != ATOM_EXPR)
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_expression_type(a), args[0]);
    if (args[2]->kind != ATOM_VAR)
        return grounded_bad_arg_type(a, head, args, nargs, 3,
                                     atom_variable_type(a), args[2]);
    if (args[3]->kind != ATOM_VAR)
        return grounded_bad_arg_type(a, head, args, nargs, 4,
                                     atom_variable_type(a), args[3]);
    if (!(args[5]->kind == ATOM_GROUNDED && args[5]->ground.gkind == GV_SPACE))
        return grounded_bad_arg_type(a, head, args, nargs, 6,
                                     atom_symbol(a, "SpaceType"), args[5]);

    Atom *list = args[0];
    Atom *init = args[1];
    Atom *acc_var = args[2];
    Atom *item_var = args[3];
    Atom *op_expr = args[4];
    Atom *space = args[5];

    /* The items are the elements of the one sequence view: a list's after
     * its tag.  An expression the view declines (a braces node, a list
     * pattern) is not a sequence and is not folded. */
    Atom *const *items = NULL;
    CettaExprLen item_len = 0u;
    if (!atom_sequence_view(list, &items, &item_len))
        return NULL;
    Atom *head_item;
    Atom *tail;
    if (item_len == 0)
        return atom_expr2(a, atom_symbol(a, "return"), init);
    head_item = items[0];
    /* The rest is folded as the expression of the remaining items, a view
     * of the same storage, so each step costs the same whatever the kind:
     * a fold's value does not depend on the sequence's kind. */
    tail = atom_is_list(list) ? atom_expr_suffix(a, list, 2u)
                              : atom_sequence_rest(a, list, items, item_len);

    Atom *step_op = cetta_fold_bind_step_atom(a, op_expr,
                                              acc_var, init,
                                              item_var, head_item);


    char tmp_name[256];
    snprintf(tmp_name, sizeof(tmp_name), "$__foldl_step#%" PRIu64, cetta_frame_identity_scope_fresh(&frame_identity_scope).word);
    Atom *tmp = atom_var(a, tmp_name);

    Atom *metta_args[4] = {
        atom_symbol(a, "metta"),
        step_op,
        atom_undefined_type(a),
        space
    };
    Atom *recur_args[7] = {
        head,
        tail,
        tmp,
        acc_var,
        item_var,
        op_expr,
        space
    };
    Atom *chain_args[4] = {
        atom_symbol(a, "chain"),
        atom_expr(a, metta_args, 4),
        tmp,
        atom_expr2(a, atom_symbol(a, "eval"), atom_expr(a, recur_args, 7))
    };
    return atom_expr(a, chain_args, 4);
}

static Atom *grounded_range_atom(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    int64_t start = 0;
    int64_t end = 0;

    if (nargs != 1 && nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);

    if (nargs == 1) {
        if (args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT) {
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_symbol(a, "Number"), args[0]);
            return NULL;
        }
        end = args[0]->ground.ival;
    } else {
        if (args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT) {
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_symbol(a, "Number"), args[0]);
            return NULL;
        }
        if (args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT) {
            if (args[1]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 2,
                                             atom_symbol(a, "Number"), args[1]);
            return NULL;
        }
        start = args[0]->ground.ival;
        end = args[1]->ground.ival;
    }

    if (end <= start)
        return atom_expr(a, NULL, 0);

    /* end > start, but their signed difference need not fit int64_t.
     * Unsigned subtraction represents the full positive distance exactly;
     * the allocation-size check below rejects an unmaterializable range. */
    CettaExprLen len = (uint64_t)end - (uint64_t)start;
    if (!cetta_expr_len_mul_fits_size(len, sizeof(Atom *))) {
        return grounded_raise(a, head, args, nargs,
                              atom_symbol(a, "RangeTooLarge"));
    }

    Atom **elems = arena_alloc(a, sizeof(Atom *) * (size_t)len);
    for (CettaExprIndex i = 0; i < len; i++)
        elems[i] = atom_int(a, start + (int64_t)i);
    return atom_expr(a, elems, len);
}

static Atom *grounded_repeat_atom(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);

    if (args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT) {
        if (args[0]->kind == ATOM_GROUNDED)
            return grounded_bad_arg_type(a, head, args, nargs, 1,
                                         atom_symbol(a, "Number"), args[0]);
        return NULL;
    }

    int64_t count = args[0]->ground.ival;
    if (count <= 0)
        return atom_expr(a, NULL, 0);
    if (!cetta_expr_len_mul_fits_size((CettaExprLen)count, sizeof(Atom *))) {
        return grounded_raise(a, head, args, nargs,
                              atom_symbol(a, "RepeatTooLarge"));
    }

    CettaExprLen len = (CettaExprLen)count;
    Atom **elems = arena_alloc(a, sizeof(Atom *) * (size_t)len);
    for (CettaExprIndex i = 0; i < len; i++)
        elems[i] = args[1];
    return atom_expr(a, elems, len);
}

/* Stable structural selection over the free-monoid Expression
 * representation.  This is the compiled form of
 * `filter (candidate != removed)`: it preserves order and multiplicity of
 * every survivor and compares each input occurrence exactly once. */
static Atom *grounded_remove_all_atom(
        Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 2u)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (args[1]->kind != ATOM_EXPR) {
        if (args[1]->kind == ATOM_GROUNDED) {
            return grounded_bad_arg_type(
                a, head, args, nargs, 2,
                atom_expression_type(a), args[1]);
        }
        return NULL;
    }
    if (!cetta_expr_len_mul_fits_size(
            args[1]->expr.len, sizeof(Atom *))) {
        return grounded_raise(
            a, head, args, nargs,
            atom_symbol(a, "ArityTooLarge"));
    }
    Atom **survivors = arena_alloc(
        a, sizeof(Atom *) * (size_t)args[1]->expr.len);
    CettaExprLen survivor_count = 0u;
    /* Held syntax is compared by the syntax it holds, as == compares it:
     * the item arrives held through its Atom parameter, and holding is not
     * part of either term. */
    Atom *removed = atom_prime_held_payload(args[0]);
    for (CettaExprIndex index = 0u;
         index < args[1]->expr.len; index++) {
        Atom *candidate = args[1]->expr.elems[index];
        if (!atom_eq(removed, atom_prime_held_payload(candidate)))
            survivors[survivor_count++] = candidate;
    }
    return atom_expr(a, survivors, survivor_count);
}

/* ── Dispatch ──────────────────────────────────────────────────────────── */


bool grounded_op_is_binary_numeric(SymbolId head_id) {
    return head_id == g_builtin_syms.op_plus ||
           head_id == g_builtin_syms.op_minus ||
           head_id == g_builtin_syms.op_mul ||
           head_id == g_builtin_syms.op_div ||
           head_id == g_builtin_syms.op_floor_div ||
           head_id == g_builtin_syms.op_mod ||
           head_id == g_builtin_syms.op_lt ||
           head_id == g_builtin_syms.op_gt ||
           head_id == g_builtin_syms.op_le ||
           head_id == g_builtin_syms.op_ge ||
           head_id == g_builtin_syms.numeric_eq;
}

/* The bits of the largest integer power PeTTa builds exactly: SWI's bound,
 * a result its default 1 GiB global stack holds. */
#define GROUNDED_PETTA_POWER_BITS_MAX ((unsigned __int128)1 << 33)

typedef enum {
    GROUNDED_MATH_DIV_QUOT = 0,
    GROUNDED_MATH_DIV_REM,
    GROUNDED_MATH_DIV_EUCLID_DIV,
    GROUNDED_MATH_DIV_EUCLID_MOD,
    GROUNDED_MATH_DIV_FLOOR_DIV,
    GROUNDED_MATH_DIV_FLOOR_MOD,
} GroundedMathDivOp;

static Atom *grounded_math_div_by_zero(Arena *a, Atom *head,
                                       Atom **args, uint32_t nargs) {
    if (grounded_current_language_is_petta()) {
        Atom *pair[2] = {atom_int(a, 1), atom_int(a, 0)};
        Atom *err = grounded_petta_is(
            a, head && head->kind == ATOM_SYMBOL ? atom_symbol_current_id(head)
                                                 : SYMBOL_ID_NONE,
            nargs, "mod", pair, 2u);
        if (err)
            return err;
    }
    return grounded_raise(a, head, args, nargs, atom_symbol(a, "DivisionByZero"));
}

/* Exact division/remainder pairs for the math: library:
 *   (quot, rem)          truncating toward zero (a = b*q + r)
 *   (div, mod)           Euclidean, 0 <= r < |b| (a = b*q + r)
 *   (floor-div, floor-mod) flooring toward -inf  (a = b*q + r)
 * Exact operands stay exact (including bigints and rationals); any float
 * operand propagates floating point. */
static Atom *grounded_math_division(Arena *a, Atom *head, SymbolId head_id,
                                    Atom **args, uint32_t nargs) {
    GroundedMathDivOp op;
    if (head_id == g_builtin_syms.lib_math_quot)
        op = GROUNDED_MATH_DIV_QUOT;
    else if (head_id == g_builtin_syms.lib_math_rem)
        op = GROUNDED_MATH_DIV_REM;
    else if (head_id == g_builtin_syms.lib_math_div)
        op = GROUNDED_MATH_DIV_EUCLID_DIV;
    else if (head_id == g_builtin_syms.lib_math_mod)
        op = GROUNDED_MATH_DIV_EUCLID_MOD;
    else if (head_id == g_builtin_syms.lib_math_floor_div)
        op = GROUNDED_MATH_DIV_FLOOR_DIV;
    else if (head_id == g_builtin_syms.lib_math_floor_mod)
        op = GROUNDED_MATH_DIV_FLOOR_MOD;
    else
        return NULL;

    if (nargs != 2u)
        return grounded_incorrect_arity(a, head, args, nargs);

    /* Fast path: machine integers without overflow edge cases. */
    if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT &&
        args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_INT) {
        int64_t x = args[0]->ground.ival;
        int64_t y = args[1]->ground.ival;
        if (y == 0)
            return grounded_math_div_by_zero(a, head, args, nargs);
        if (y != INT64_MIN && !(x == INT64_MIN && y == -1)) {
            int64_t q = x / y;
            int64_t r = x % y;
            switch (op) {
            case GROUNDED_MATH_DIV_QUOT:
                return atom_int(a, q);
            case GROUNDED_MATH_DIV_REM:
                return atom_int(a, r);
            case GROUNDED_MATH_DIV_EUCLID_DIV:
            case GROUNDED_MATH_DIV_EUCLID_MOD:
                if (r < 0) {
                    if (y > 0) { r += y; q -= 1; }
                    else       { r -= y; q += 1; }
                }
                return atom_int(a, op == GROUNDED_MATH_DIV_EUCLID_DIV ? q : r);
            case GROUNDED_MATH_DIV_FLOOR_DIV:
            case GROUNDED_MATH_DIV_FLOOR_MOD:
                if (r != 0 && ((r < 0) != (y < 0))) {
                    r += y;
                    q -= 1;
                }
                return atom_int(a, op == GROUNDED_MATH_DIV_FLOOR_DIV ? q : r);
            }
        }
    }

    bool petta = grounded_current_language_is_petta();
    Atom *resolved[2] = {args[0], args[1]};
    NumArg na = {0}, nb = {0};
    NumArg *parsed[2] = {&na, &nb};
    for (int i = 0; i < 2; i++) {
        if (!get_numeric_arg_for_math(resolved[i], parsed[i])) {
            if (petta) {
                Atom *val = grounded_petta_is(a, head_id, nargs, NULL,
                                              &resolved[i], 1u);
                if (!val || atom_is_error(val))
                    return val ? val : grounded_bad_arg_type(
                        a, head, args, nargs, i + 1,
                        atom_symbol(a, "Number"), args[i]);
                resolved[i] = val;
                if (!get_numeric_arg_for_math(resolved[i], parsed[i]))
                    return grounded_bad_arg_type(
                        a, head, args, nargs, i + 1,
                        atom_symbol(a, "Number"), args[i]);
            } else {
                return grounded_bad_arg_type(
                    a, head, args, nargs, i + 1,
                    atom_symbol(a, "Number"), args[i]);
            }
        }
    }

    bool want_quot = op == GROUNDED_MATH_DIV_QUOT ||
                     op == GROUNDED_MATH_DIV_EUCLID_DIV ||
                     op == GROUNDED_MATH_DIV_FLOOR_DIV;

#if CETTA_BUILD_WITH_GMP
    if (!na.is_float && !nb.is_float) {
        if (na.is_rational || nb.is_rational) {
            mpq_t ai, bi, ratio, rq;
            mpz_t qz;
            mpq_inits(ai, bi, ratio, rq, NULL);
            mpz_init(qz);
            Atom *res = NULL;
            if (num_arg_to_mpq(&na, ai) && num_arg_to_mpq(&nb, bi)) {
                if (mpq_sgn(bi) == 0) {
                    res = grounded_math_div_by_zero(a, head, args, nargs);
                } else {
                    mpq_div(ratio, ai, bi);
                    if (op == GROUNDED_MATH_DIV_QUOT || op == GROUNDED_MATH_DIV_REM) {
                        mpz_tdiv_q(qz, mpq_numref(ratio), mpq_denref(ratio));
                    } else if (op == GROUNDED_MATH_DIV_FLOOR_DIV ||
                               op == GROUNDED_MATH_DIV_FLOOR_MOD) {
                        mpz_fdiv_q(qz, mpq_numref(ratio), mpq_denref(ratio));
                    } else {
                        if (mpq_sgn(bi) > 0)
                            mpz_fdiv_q(qz, mpq_numref(ratio), mpq_denref(ratio));
                        else
                            mpz_cdiv_q(qz, mpq_numref(ratio), mpq_denref(ratio));
                    }
                    if (want_quot) {
                        res = atom_from_mpz(a, qz);
                    } else {
                        mpq_set_z(rq, qz);
                        mpq_mul(rq, rq, bi);
                        mpq_sub(rq, ai, rq);
                        res = grounded_atom_from_mpq(a, head, args, nargs, rq);
                    }
                }
            }
            mpz_clear(qz);
            mpq_clears(ai, bi, ratio, rq, NULL);
            if (res)
                return res;
        } else {
            mpz_t ai, bi, qz, rz;
            mpz_inits(ai, bi, qz, rz, NULL);
            Atom *res = NULL;
            if (num_arg_to_mpz(&na, ai) && num_arg_to_mpz(&nb, bi)) {
                if (mpz_sgn(bi) == 0) {
                    res = grounded_math_div_by_zero(a, head, args, nargs);
                } else {
                    if (op == GROUNDED_MATH_DIV_QUOT || op == GROUNDED_MATH_DIV_REM) {
                        mpz_tdiv_qr(qz, rz, ai, bi);
                    } else if (op == GROUNDED_MATH_DIV_FLOOR_DIV ||
                               op == GROUNDED_MATH_DIV_FLOOR_MOD) {
                        mpz_fdiv_qr(qz, rz, ai, bi);
                    } else {
                        if (mpz_sgn(bi) > 0)
                            mpz_fdiv_qr(qz, rz, ai, bi);
                        else
                            mpz_cdiv_qr(qz, rz, ai, bi);
                    }
                    res = atom_from_mpz(a, want_quot ? qz : rz);
                }
            }
            mpz_clears(ai, bi, qz, rz, NULL);
            if (res)
                return res;
        }
    }
#else
    if (!na.is_float && !nb.is_float) {
        /* The quotient by the operation's rounding: toward zero for quot
         * and rem, down for the floor pair, and for the Euclidean pair down
         * when the divisor is positive, up when it is negative. */
        bool euclid_up = false;
        Atom *res = NULL;
        if (na.is_rational || nb.is_rational) {
            CettaDecRat ai, bi, ratio, rq;
            CettaDecInt qz;
            cetta_decrat_init(&ai);
            cetta_decrat_init(&bi);
            cetta_decrat_init(&ratio);
            cetta_decrat_init(&rq);
            cetta_decint_init(&qz);
            if (num_arg_to_decrat(&na, &ai) && num_arg_to_decrat(&nb, &bi)) {
                if (cetta_decrat_sign(&bi) == 0) {
                    res = grounded_math_div_by_zero(a, head, args, nargs);
                } else {
                    euclid_up = cetta_decrat_sign(&bi) < 0;
                    bool ok = cetta_decrat_div(&ratio, &ai, &bi) &&
                        (op == GROUNDED_MATH_DIV_QUOT || op == GROUNDED_MATH_DIV_REM
                             ? cetta_decrat_trunc(&qz, &ratio)
                         : op == GROUNDED_MATH_DIV_FLOOR_DIV ||
                                   op == GROUNDED_MATH_DIV_FLOOR_MOD || !euclid_up
                             ? cetta_decrat_floor(&qz, &ratio)
                             : cetta_decrat_ceil(&qz, &ratio));
                    if (ok && want_quot)
                        res = cetta_decint_atom(a, &qz);
                    else if (ok && cetta_decrat_set_int(&rq, &qz) &&
                             cetta_decrat_mul(&rq, &rq, &bi) &&
                             cetta_decrat_sub(&rq, &ai, &rq))
                        res = cetta_decrat_atom(a, &rq);
                }
            }
            cetta_decint_free(&qz);
            cetta_decrat_free(&ai);
            cetta_decrat_free(&bi);
            cetta_decrat_free(&ratio);
            cetta_decrat_free(&rq);
        } else {
            CettaDecInt ai, bi, qz, rz;
            cetta_decint_init(&ai);
            cetta_decint_init(&bi);
            cetta_decint_init(&qz);
            cetta_decint_init(&rz);
            if (num_arg_to_decint(&na, &ai) && num_arg_to_decint(&nb, &bi)) {
                if (cetta_decint_sign(&bi) == 0) {
                    res = grounded_math_div_by_zero(a, head, args, nargs);
                } else {
                    euclid_up = cetta_decint_sign(&bi) < 0;
                    bool ok =
                        op == GROUNDED_MATH_DIV_QUOT || op == GROUNDED_MATH_DIV_REM
                            ? cetta_decint_tdivmod(&qz, &rz, &ai, &bi)
                        : op == GROUNDED_MATH_DIV_FLOOR_DIV ||
                                  op == GROUNDED_MATH_DIV_FLOOR_MOD || !euclid_up
                            ? cetta_decint_fdivmod(&qz, &rz, &ai, &bi)
                            : cetta_decint_cdivmod(&qz, &rz, &ai, &bi);
                    if (ok)
                        res = cetta_decint_atom(a, want_quot ? &qz : &rz);
                }
            }
            cetta_decint_free(&ai);
            cetta_decint_free(&bi);
            cetta_decint_free(&qz);
            cetta_decint_free(&rz);
        }
        if (res)
            return res;
    }
#endif

    double da = na.val;
    double db = nb.val;
    if (db == 0.0)
        return grounded_math_div_by_zero(a, head, args, nargs);
    double q = 0.0, r = 0.0;
    if (isnan(da) || isnan(db) || isinf(da)) {
        q = NAN;
        r = NAN;
    } else if (isinf(db)) {
        if (op == GROUNDED_MATH_DIV_QUOT || op == GROUNDED_MATH_DIV_REM) {
            q = 0.0;
            r = da;
        } else if (op == GROUNDED_MATH_DIV_FLOOR_DIV ||
                   op == GROUNDED_MATH_DIV_FLOOR_MOD) {
            if (da == 0.0 || (da > 0.0) == (db > 0.0)) {
                q = 0.0;
                r = da;
            } else {
                q = -1.0;
                r = db;
            }
        } else {
            if (da >= 0.0) {
                q = 0.0;
                r = da;
            } else {
                q = db > 0.0 ? -1.0 : 1.0;
                r = INFINITY;
            }
        }
    } else if (op == GROUNDED_MATH_DIV_FLOOR_DIV ||
               op == GROUNDED_MATH_DIV_FLOOR_MOD) {
        grounded_float_floor_divmod(da, db, &q, &r);
    } else if (op == GROUNDED_MATH_DIV_EUCLID_DIV ||
               op == GROUNDED_MATH_DIV_EUCLID_MOD) {
        if (db > 0.0) {
            grounded_float_floor_divmod(da, db, &q, &r);
        } else {
            grounded_float_floor_divmod(da, -db, &q, &r);
            q = -q;
        }
    } else {
        r = fmod(da, db);
        double div = (da - r) / db;
        q = trunc(div);
        if (fabs(div - q) > 0.5)
            q += copysign(1.0, div);
    }
    if (q == 0.0) q = 0.0;
    if (r == 0.0) r = 0.0;
    double out = want_quot ? q : r;
    if (petta && grounded_float_result_is_exceptional(out)) {
        Atom *pair[2] = {atom_float(a, out), atom_float(a, 0.0)};
        Atom *checked = grounded_petta_is(a, head_id, nargs, "+", pair, 2u);
        if (checked)
            return checked;
    }
    return atom_float(a, out);
}

static inline Atom *grounded_float_min_max_pair(bool want_min,
                                                Atom *ax, Atom *ay) {
    double x = ax->ground.fval;
    double y = ay->ground.fval;
    if (isnan(x))
        return ax;
    if (isnan(y))
        return ay;
    if (x < y)
        return want_min ? ax : ay;
    if (x > y)
        return want_min ? ay : ax;
    /* A tie, -0.0 and 0.0 included: min's first operand, max's second. */
    return want_min ? ax : ay;
}

/* Direct C implementations for the remaining math: library functions:
 *   exp, ln          true libm exp/log (with PeTTa float flags & HE domain checks)
 *   min, max         an operand by exact value, a NaN operand propagating; on
 *                    a tie min's first operand and max's second
 *   clamp            (clamp lo hi x) is (max lo (min x hi)) */
static Atom *grounded_math_extras(Arena *a, Atom *head, SymbolId head_id,
                                  Atom **args, uint32_t nargs) {
    if (head_id == g_builtin_syms.lib_math_exp) {
        if (nargs != 1u)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (args[0]->kind == ATOM_GROUNDED &&
            (args[0]->ground.gkind == GV_FLOAT ||
             args[0]->ground.gkind == GV_INT)) {
            double x = args[0]->ground.gkind == GV_FLOAT
                ? args[0]->ground.fval : (double)args[0]->ground.ival;
            double out = exp(x);
            if (!grounded_current_language_is_petta() ||
                !grounded_float_result_is_exceptional(out))
                return atom_float(a, out);
            return grounded_petta_is(a, head_id, nargs, "exp", args, 1u);
        }
        if (grounded_current_language_is_petta())
            return grounded_petta_is(a, head_id, nargs, "exp", args, 1u);
        NumArg input = {0};
        if (!get_numeric_arg_for_math(args[0], &input))
            return grounded_bad_arg_type(a, head, args, nargs, 1,
                                         atom_symbol(a, "Number"), args[0]);
        return atom_float(a, exp(input.val));
    }

    if (head_id == g_builtin_syms.lib_math_ln) {
        if (nargs != 1u)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (args[0]->kind == ATOM_GROUNDED &&
            (args[0]->ground.gkind == GV_FLOAT ||
             args[0]->ground.gkind == GV_INT)) {
            double x = args[0]->ground.gkind == GV_FLOAT
                ? args[0]->ground.fval : (double)args[0]->ground.ival;
            if (grounded_current_language_is_petta()) {
                if (x > 0.0) {
                    double out = log(x);
                    if (!grounded_float_result_is_exceptional(out))
                        return atom_float(a, out);
                }
                return grounded_petta_is(a, head_id, nargs, "log", args, 1u);
            }
            bool rust_compat = eval_current_uses_rust_he_compat_semantics();
            if (!rust_compat && !(x > 0.0))
                return grounded_math_domain_error(a, head, args, nargs, 1,
                                                  "PositiveReal");
            return atom_float(a, log(x));
        }
        if (grounded_current_language_is_petta())
            return grounded_petta_is(a, head_id, nargs, "log", args, 1u);
        NumArg input = {0};
        if (!get_numeric_arg_for_math(args[0], &input))
            return grounded_bad_arg_type(a, head, args, nargs, 1,
                                         atom_symbol(a, "Number"), args[0]);
        bool rust_compat = eval_current_uses_rust_he_compat_semantics();
        if (!rust_compat && !(input.val > 0.0))
            return grounded_math_domain_error(a, head, args, nargs, 1,
                                              "PositiveReal");
        return atom_float(a, log(input.val));
    }

    if (head_id == g_builtin_syms.lib_math_min ||
        head_id == g_builtin_syms.lib_math_max) {
        bool want_min = head_id == g_builtin_syms.lib_math_min;
        if (nargs != 2u)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (args[0]->kind == ATOM_GROUNDED && args[1]->kind == ATOM_GROUNDED) {
            if (args[0]->ground.gkind == GV_INT &&
                args[1]->ground.gkind == GV_INT) {
                int64_t x = args[0]->ground.ival;
                int64_t y = args[1]->ground.ival;
                return want_min ? (x <= y ? args[0] : args[1])
                                : (x > y ? args[0] : args[1]);
            }
            if (args[0]->ground.gkind == GV_FLOAT &&
                args[1]->ground.gkind == GV_FLOAT) {
                return grounded_float_min_max_pair(want_min, args[0], args[1]);
            }
        }
        Atom *out = NULL;
        if (petta_numeric_min_max(a, want_min, args[0], args[1], &out))
            return out;
        if (grounded_current_language_is_petta())
            return grounded_petta_is(a, head_id, nargs,
                                     want_min ? "min" : "max", args, 2u);
        NumArg check = {0};
        if (!get_numeric_arg(args[0], &check))
            return grounded_bad_arg_type(a, head, args, nargs, 1,
                                         atom_symbol(a, "Number"), args[0]);
        return grounded_bad_arg_type(a, head, args, nargs, 2,
                                     atom_symbol(a, "Number"), args[1]);
    }

    if (head_id == g_builtin_syms.lib_math_clamp) {
        if (nargs != 3u)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (args[0]->kind == ATOM_GROUNDED &&
            args[1]->kind == ATOM_GROUNDED &&
            args[2]->kind == ATOM_GROUNDED) {
            /* (clamp lo hi x) is (max lo (min x hi)): x whenever lo <= x
             * <= hi by value, a tie with either bound included, else the
             * bound x crosses; lo where lo > hi. */
            if (args[0]->ground.gkind == GV_INT &&
                args[1]->ground.gkind == GV_INT &&
                args[2]->ground.gkind == GV_INT) {
                int64_t lo = args[0]->ground.ival;
                int64_t hi = args[1]->ground.ival;
                int64_t v = args[2]->ground.ival;
                Atom *lowered = v <= hi ? args[2] : args[1];
                int64_t lv = v <= hi ? v : hi;
                return lo > lv ? args[0] : lowered;
            }
            if (args[0]->ground.gkind == GV_FLOAT &&
                args[1]->ground.gkind == GV_FLOAT &&
                args[2]->ground.gkind == GV_FLOAT) {
                Atom *lowered = grounded_float_min_max_pair(true, args[2], args[1]);
                return grounded_float_min_max_pair(false, args[0], lowered);
            }
        }
        Atom *lowered = NULL;
        Atom *clamped = NULL;
        if (petta_numeric_min_max(a, true, args[2], args[1], &lowered) &&
            petta_numeric_min_max(a, false, args[0], lowered, &clamped))
            return clamped;
        for (uint32_t i = 0u; i < 3u; i++) {
            NumArg check = {0};
            if (!get_numeric_arg(args[i], &check)) {
                if (grounded_current_language_is_petta()) {
                    Atom *pair[2] = {args[i], atom_int(a, 0)};
                    Atom *err = grounded_petta_is(a, head_id, nargs, "min",
                                                  pair, 2u);
                    if (err)
                        return err;
                }
                return grounded_bad_arg_type(a, head, args, nargs,
                                             (int)(i + 1u),
                                             atom_symbol(a, "Number"), args[i]);
            }
        }
        return grounded_bad_arg_type(a, head, args, nargs, 1,
                                     atom_symbol(a, "Number"), args[0]);
    }

    return NULL;
}

/* metta.pl's arith_arg/1 refuses a string or an expression (a Prolog
 * list) before is/2 evaluates anything. */
static bool grounded_petta_arith_arg_refuses(const Atom *atom) {
    return atom->kind == ATOM_EXPR ||
        (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING);
}

/* The number ELEMENT stands for in min-atom's or max-atom's fold, read as
 * is/2 reads an operand in CLAUSE: a number or a constant as
 * get_numeric_arg reads it, any other constant SWI evaluates by its value;
 * false with *RAISED the error is/2 raises for anything else. */
static bool grounded_petta_fold_operand(Arena *a,
                                        const PettaArithmeticClause *clause,
                                        Atom *element, NumArg *out,
                                        Atom **raised) {
    *raised = NULL;
    if (get_numeric_arg(element, out))
        return true;
    CettaCallOutcome outcome = cetta_call_failure();
    if (!petta_arithmetic_evaluate(a, clause, NULL, &element, 1u, &outcome))
        return false;
    if (outcome.kind == CETTA_CALL_RAISED) {
        g_grounded_raised = true;
        *raised = outcome.term;
        return false;
    }
    return outcome.kind == CETTA_CALL_VALUE && outcome.term &&
           get_numeric_arg(outcome.term, out);
}

/* Whether PeTTa's LIST, a value, has no proper end: a chain of cells that
 * does not close, or a variable alone. */
static bool grounded_petta_list_is_unfinished(Atom *list) {
    return list->kind == ATOM_VAR ||
           (petta_semantics_is_open_cons_value(list) &&
            !petta_semantics_is_closed_list(list));
}

/* PeTTa's intersection-atom and subtraction-atom: each element of LEFT in
 * turn takes the first element of RIGHT that equals it and is not taken yet
 * (select/3); intersection keeps the elements that take one, subtraction the
 * others.  A value that can never become a list (non_list/1) has no elements
 * for them: the intersection with it, or with a chain that ends in it, stops
 * there, while subtraction has no answer where LEFT is one or ends in one.
 * An element with variables would bind them, which is no value to return:
 * NULL. */
static Atom *grounded_petta_multiset(Arena *a, bool intersection,
                                     Atom *left, Atom *right) {
    Atom **elements, **others;
    size_t length, other_length;
    Atom *end;
    if (atom_has_vars(left) || atom_has_vars(right))
        return NULL;
    PeTTaListWalk shape = petta_semantics_list_walk(
        a, left, &elements, &length, &end);
    if (shape == PETTA_LIST_WALK_CAPACITY ||
        petta_semantics_list_walk(a, right, &others, &other_length, &end) ==
            PETTA_LIST_WALK_CAPACITY)
        return NULL;
    Atom **kept = arena_alloc(a, sizeof(*kept) * (length + 1u));
    bool *taken = arena_alloc(a, sizeof(*taken) * (other_length + 1u));
    memset(taken, 0, sizeof(*taken) * (other_length + 1u));
    CettaExprLen kept_length = 0u;
    for (size_t index = 0u; index < length; index++) {
        CettaExprIndex at = 0u;
        bool found = find_unused_alpha_equal_atom(
            others, taken, (CettaExprLen)other_length, elements[index], &at);
        if (found)
            taken[at] = true;
        if (found == intersection)
            kept[kept_length++] = elements[index];
    }
    if (shape != PETTA_LIST_WALK_PROPER && !intersection)
        return atom_petta_no_result(a);
    return atom_sequence_like(a, petta_semantics_closed_list(a, left), kept,
                              kept_length);
}

/* SWI-PeTTa's min-atom and max-atom of a nonempty expression (metta.pl):
 * arith_num/1 reads the first element, then num_min/3 (num_max/3) folds
 * the rest, Min1 is min(H, Min0): arith_arg/1 reads H, then is/2
 * evaluates Min0, then H, in num_min/3's clause, so the error raised is the
 * reference's, (Error (type_error evaluable (/ a 0)) (context (/ num_min 3)
 * _)) for (min-atom (1 a)).  One element is answered as it is.  The
 * answer is an element, a constant answered as itself, as min and max
 * answer an operand; a tie of an integer and a float is the float, as
 * the reference's; a NaN propagates. */
static Atom *grounded_petta_min_max_atom(Arena *a, bool want_max,
                                         Atom *list) {
    Atom *best_atom = list->expr.elems[0];
    if (grounded_petta_arith_arg_refuses(best_atom)) {
        g_grounded_raised = true;
        return petta_semantics_arithmetic_operand_error(a, best_atom);
    }
    if (list->expr.len == 1u)
        return best_atom;
    PettaArithmeticClause clause = {
        .op = symbol_intern_cstr(g_symbols, want_max ? "num_max" : "num_min"),
        .arity = 3,
    };
    NumArg best;
    bool best_read = false;
    for (CettaExprIndex i = 1u; i < list->expr.len; i++) {
        Atom *candidate = list->expr.elems[i];
        if (grounded_petta_arith_arg_refuses(candidate)) {
            g_grounded_raised = true;
            return petta_semantics_arithmetic_operand_error(a, candidate);
        }
        Atom *raised = NULL;
        if (!best_read) {
            if (!grounded_petta_fold_operand(a, &clause, best_atom, &best,
                                             &raised))
                return raised;
            best_read = true;
        }
        NumArg current;
        if (!grounded_petta_fold_operand(a, &clause, candidate, &current,
                                         &raised))
            return raised;
        if (best.is_float && isnan(best.val))
            continue;
        if (current.is_float && isnan(current.val)) {
            best_atom = candidate;
            best = current;
            continue;
        }
        int comparison = 0;
        if (!num_arg_compare_value(&current, &best, &comparison))
            return NULL;
        bool better = want_max ? comparison > 0 : comparison < 0;
        bool equal_float_promotion =
            comparison == 0 && current.is_float != best.is_float &&
            current.is_float;
        if (better || equal_float_promotion) {
            best_atom = candidate;
            best = current;
        }
    }
    return best_atom;
}

/* max-atom and min-atom of a list without a proper end fold the elements
 * before it and raise there, as SWI's max_list and min_list do. */
static Atom *grounded_petta_min_max_unfinished(Arena *a, bool want_max,
                                               Atom *list) {
    Atom **elements;
    size_t length;
    Atom *end;
    if (petta_semantics_list_walk(a, list, &elements, &length, &end) ==
        PETTA_LIST_WALK_CAPACITY)
        return NULL;
    /* The first element is compared with the next one only, so alone it is
     * not read as a number. */
    Atom *best = length > 0u ? elements[0] : NULL;
    if (length > 1u) {
        best = grounded_petta_min_max_atom(
            a, want_max, atom_expr(a, elements, (CettaExprLen)length));
        /* An element that is no number has raised already. */
        if (!best || best->kind == ATOM_EXPR)
            return best;
    }
    g_grounded_raised = true;
    return petta_semantics_list_fold_error(
        a, want_max ? "max_list" : "min_list", end, best);
}

/* The -math functions; NULL for any other head.  Dispatch is its only
 * caller, and its heads are tested in dispatch's own code. */
/* SWI-PeTTa's isnan-math and isinf-math compare their operand with =:=,
 * which evaluates it: a constant stands for its value, and an operand that
 * does not evaluate raises is/2's error in the operation's clause (*RAISED).
 * True with *INPUT read; false otherwise, or outside PeTTa. */
static __attribute__((noinline, cold)) bool grounded_petta_float_test_operand(
    Arena *a, SymbolId head_id, Atom *operand, NumArg *input, Atom **raised) {
    *raised = NULL;
    if (!grounded_current_language_is_petta())
        return false;
    Atom *value = grounded_petta_is(a, head_id, 1u, NULL, &operand, 1u);
    if (!value || atom_is_error(value)) {
        *raised = value;
        return false;
    }
    return get_numeric_arg_for_math(value, input);
}

static inline __attribute__((always_inline)) Atom *grounded_math_function(
    Arena *a, Atom *head, SymbolId head_id, Atom **args, uint32_t nargs) {
    {
        Atom *div_result = grounded_math_division(a, head, head_id, args, nargs);
        if (div_result)
            return div_result;
    }
    {
        Atom *extras_result = grounded_math_extras(a, head, head_id, args, nargs);
        if (extras_result)
            return extras_result;
    }
    if (head_id == g_builtin_syms.pow_math) {
        if (nargs != 2)
            return grounded_incorrect_arity(a, head, args, nargs);
        NumArg base = {0};
        if (!get_numeric_arg_for_math(args[0], &base))
            return grounded_string_error(a, head, args, nargs,
                                         "pow-math expects two arguments: number (base) and number (power)");
        NumArg power = {0};
        double power_val;
        if (args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_INT) {
            int64_t n = args[1]->ground.ival;
            if (n > INT32_MAX || n < INT32_MIN)
                return grounded_string_error(a, head, args, nargs,
                                             "power argument is too big, try using float value");
            power.ival = n;
            power.val = (double)n;
            power.is_float = false;
            power_val = (double)n;
        } else {
            if (!get_numeric_arg_for_math(args[1], &power))
                return grounded_string_error(a, head, args, nargs,
                                             "pow-math expects two arguments: number (base) and number (power)");
            power_val = power.val;
        }
        bool rust_compat = grounded_uses_rust_numbers();
        if (!rust_compat && base.val == 0.0 && power.val < 0.0)
            return grounded_math_domain_error(a, head, args, nargs, 1,
                                              "NonZeroBaseWhenExponentNegative");
        if (!rust_compat && base.val < 0.0 && !numeric_arg_is_integral(&power))
            return grounded_math_domain_error(a, head, args, nargs, 2,
                                              "IntegralExponentWhenBaseNegative");
#if CETTA_BUILD_WITH_GMP
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
            !base.is_float && !base.is_rational &&
            !power.is_float && !power.is_rational) {
            mpz_t exact_base;
            mpz_t exact_power;
            mpz_t exact_result;
            mpz_inits(exact_base, exact_power, exact_result, NULL);
            bool exact =
                num_arg_to_mpz(&base, exact_base) &&
                num_arg_to_mpz(&power, exact_power) &&
                mpz_sgn(exact_power) >= 0;
            Atom *result = NULL;
            if (exact && mpz_cmpabs_ui(exact_base, 1u) <= 0) {
                /* 0, 1 and -1 to any power, as SWI takes them. */
                mpz_set_si(exact_result,
                           mpz_sgn(exact_base) == 0
                               ? (mpz_sgn(exact_power) == 0 ? 1 : 0)
                           : mpz_sgn(exact_base) > 0 || mpz_even_p(exact_power)
                               ? 1 : -1);
                result = atom_from_mpz(a, exact_result);
            } else if (exact &&
                       (!mpz_fits_ulong_p(exact_power) ||
                        (unsigned __int128)mpz_sizeinbase(exact_base, 2) *
                                mpz_get_ui(exact_power) >
                            GROUNDED_PETTA_POWER_BITS_MAX)) {
                /* A power no stack holds: SWI raises a resource error
                 * rather than build it. */
                Atom *formal = atom_expr2(a, atom_symbol(a, "resource_error"),
                                          atom_symbol(a, "stack"));
                result = formal
                    ? atom_error(a, formal, atom_var_with_id(
                          a, "_", fresh_var_id()))
                    : NULL;
                if (result)
                    g_grounded_raised = true;
            } else if (exact) {
                mpz_pow_ui(
                    exact_result, exact_base,
                    mpz_get_ui(exact_power));
                result = atom_from_mpz(a, exact_result);
            }
            mpz_clears(exact_base, exact_power, exact_result, NULL);
            if (result)
                return result;
        }
#else
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
            !base.is_float && !base.is_rational &&
            !power.is_float && !power.is_rational) {
            CettaDecInt exact_base, exact_power, exact_result;
            cetta_decint_init(&exact_base);
            cetta_decint_init(&exact_power);
            cetta_decint_init(&exact_result);
            int64_t e = 0;
            bool exact =
                num_arg_to_decint(&base, &exact_base) &&
                num_arg_to_decint(&power, &exact_power) &&
                cetta_decint_fits_i64(&exact_power, &e) && e >= 0;
            Atom *result = exact &&
                cetta_decint_pow(&exact_result, &exact_base, (uint64_t)e)
                ? cetta_decint_atom(a, &exact_result) : NULL;
            cetta_decint_free(&exact_base);
            cetta_decint_free(&exact_power);
            cetta_decint_free(&exact_result);
            if (result)
                return result;
        }
#endif
        double res = grounded_language_is_he() && args[1]->kind == ATOM_GROUNDED &&
                     args[1]->ground.gkind == GV_INT
            ? grounded_rust_powi(base.val, (int32_t)args[1]->ground.ival)
            : pow(base.val, power_val);
        return atom_float(a, res);
    }

    if (head_id == g_builtin_syms.log_math) {
        if (nargs != 2)
            return grounded_incorrect_arity(a, head, args, nargs);
        NumArg base, input;
        if (!get_numeric_arg_for_math(args[0], &base) ||
            !get_numeric_arg_for_math(args[1], &input))
            return grounded_string_error(a, head, args, nargs,
                                         "log-math expects two arguments: base (number) and input value (number)");
        bool rust_compat = grounded_uses_rust_numbers();
        if (!rust_compat && (!(base.val > 0.0) || base.val == 1.0))
            return grounded_math_domain_error(a, head, args, nargs, 1,
                                              "PositiveRealNotOne");
        if (!rust_compat && !(input.val > 0.0))
            return grounded_math_domain_error(a, head, args, nargs, 2,
                                              "PositiveReal");
        return atom_float(a, log(input.val) / log(base.val));
    }

    if (head_id == g_builtin_syms.sqrt_math || head_id == g_builtin_syms.abs_math ||
        head_id == g_builtin_syms.trunc_math || head_id == g_builtin_syms.ceil_math ||
        head_id == g_builtin_syms.floor_math || head_id == g_builtin_syms.round_math ||
        head_id == g_builtin_syms.sin_math || head_id == g_builtin_syms.asin_math ||
        head_id == g_builtin_syms.cos_math || head_id == g_builtin_syms.acos_math ||
        head_id == g_builtin_syms.tan_math || head_id == g_builtin_syms.atan_math ||
        head_id == g_builtin_syms.isnan_math || head_id == g_builtin_syms.isinf_math) {
        if (nargs != 1)
            return grounded_incorrect_arity(a, head, args, nargs);
        NumArg input;
        bool read = get_numeric_arg_for_math(args[0], &input);
        if (!read && (head_id == g_builtin_syms.isnan_math ||
                      head_id == g_builtin_syms.isinf_math)) {
            Atom *raised = NULL;
            read = grounded_petta_float_test_operand(a, head_id, args[0],
                                                     &input, &raised);
            if (raised)
                return raised;
        }
        if (!read) {
            const char *msg = NULL;
            if (head_id == g_builtin_syms.sqrt_math)
                msg = "sqrt-math expects one argument: number";
            else if (head_id == g_builtin_syms.abs_math)
                msg = "abs-math expects one argument: number";
            else if (head_id == g_builtin_syms.trunc_math)
                msg = "trunc-math expects one argument: input number";
            else if (head_id == g_builtin_syms.ceil_math)
                msg = "ceil-math expects one argument: input number";
            else if (head_id == g_builtin_syms.floor_math)
                msg = "floor-math expects one argument: input number";
            else if (head_id == g_builtin_syms.round_math)
                msg = "round-math expects one argument: input number";
            else if (head_id == g_builtin_syms.sin_math)
                msg = "sin-math expects one argument: input number";
            else if (head_id == g_builtin_syms.asin_math)
                msg = "asin-math expects one argument: input number";
            else if (head_id == g_builtin_syms.cos_math)
                msg = "cos-math expects one argument: input number";
            else if (head_id == g_builtin_syms.acos_math)
                msg = "acos-math expects one argument: input number";
            else if (head_id == g_builtin_syms.tan_math)
                msg = "tan-math expects one argument: input number";
            else if (head_id == g_builtin_syms.atan_math)
                msg = "atan-math expects one argument: input number";
            else if (head_id == g_builtin_syms.isnan_math)
                msg = "isnan-math expects one argument: input number";
            else
                msg = "isinf-math expects one argument: input number";
            return grounded_string_error(a, head, args, nargs, msg);
        }

        if (head_id == g_builtin_syms.sqrt_math) {
            bool rust_compat = grounded_uses_rust_numbers();
            if (!rust_compat && input.val < 0.0)
                return grounded_math_domain_error(a, head, args, nargs, 1,
                                                  "NonNegativeReal");
            if (input.is_rational) {
                bool was_exact = false;
                Atom *exact = atom_from_rational_square_root(a, head, args, nargs,
                                                             &input, &was_exact);
                if (was_exact)
                    return exact;
            }
            return atom_float(a, sqrt(input.val));
        }
        if (head_id == g_builtin_syms.abs_math) {
            if (args[0]->kind == ATOM_GROUNDED &&
                args[0]->ground.gkind == GV_INT) {
                if (args[0]->ground.ival == INT64_MIN) {
#if CETTA_BUILD_WITH_GMP
                    mpz_t z;
                    mpz_init(z);
                    NumArg min_arg = {
                        .ival = args[0]->ground.ival,
                        .bigint = NULL,
                        .is_float = false,
                        .is_bigint = false,
                    };
                    num_arg_to_mpz(&min_arg, z);
                    mpz_abs(z, z);
                    Atom *out = atom_from_mpz(a, z);
                    mpz_clear(z);
                    return out;
#else
                    return atom_bigint(a, "9223372036854775808");
#endif
                }
                return atom_int(a, llabs(args[0]->ground.ival));
            }
            if (args[0]->kind == ATOM_GROUNDED &&
                args[0]->ground.gkind == GV_BIGINT) {
#if CETTA_BUILD_WITH_GMP
                mpz_t z;
                mpz_init(z);
                atom_bigint_get_mpz(args[0], z);
                mpz_abs(z, z);
                Atom *out = atom_from_mpz(a, z);
                mpz_clear(z);
                return out;
#else
                const char *text = atom_bigint_cstr(args[0]);
                return atom_bigint(a, text && text[0] == '-' ? text + 1 : text);
#endif
            }
            if (input.is_rational)
                return atom_from_rational_abs(a, head, args, nargs, &input);
            return atom_float(a, fabs(input.val));
        }
        if (head_id == g_builtin_syms.trunc_math) {
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT)
                return atom_int(a, args[0]->ground.ival);
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_BIGINT)
                return atom_bigint_copy(a, args[0]);
            if (input.is_rational)
                return atom_from_rational_integer_part(a, &input,
                                                       g_builtin_syms.trunc_math);
            if (eval_current_language_id &&
                eval_current_language_id() == CETTA_LANGUAGE_PETTA)
                return atom_from_integral_double(a, trunc(input.val));
            return atom_float(a, trunc(input.val));
        }
        if (head_id == g_builtin_syms.ceil_math) {
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT)
                return atom_int(a, args[0]->ground.ival);
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_BIGINT)
                return atom_bigint_copy(a, args[0]);
            if (input.is_rational)
                return atom_from_rational_integer_part(a, &input,
                                                       g_builtin_syms.ceil_math);
            if (eval_current_language_id &&
                eval_current_language_id() == CETTA_LANGUAGE_PETTA)
                return atom_from_integral_double(a, ceil(input.val));
            return atom_float(a, ceil(input.val));
        }
        if (head_id == g_builtin_syms.floor_math) {
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT)
                return atom_int(a, args[0]->ground.ival);
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_BIGINT)
                return atom_bigint_copy(a, args[0]);
            if (input.is_rational)
                return atom_from_rational_integer_part(a, &input,
                                                       g_builtin_syms.floor_math);
            if (eval_current_language_id &&
                eval_current_language_id() == CETTA_LANGUAGE_PETTA)
                return atom_from_integral_double(a, floor(input.val));
            return atom_float(a, floor(input.val));
        }
        if (head_id == g_builtin_syms.round_math) {
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT)
                return atom_int(a, args[0]->ground.ival);
            if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_BIGINT)
                return atom_bigint_copy(a, args[0]);
            if (input.is_rational)
                return atom_from_rational_round(a, &input);
            if (eval_current_language_id &&
                eval_current_language_id() == CETTA_LANGUAGE_PETTA)
                return atom_from_integral_double(a, round(input.val));
            return atom_float(a, round(input.val));
        }
        if (head_id == g_builtin_syms.sin_math)
            return atom_float(a, sin(input.val));
        if (head_id == g_builtin_syms.asin_math) {
            bool rust_compat = grounded_uses_rust_numbers();
            if (!rust_compat && (input.val < -1.0 || input.val > 1.0))
                return grounded_math_domain_error(a, head, args, nargs, 1,
                                                  "ClosedUnitInterval");
            return atom_float(a, asin(input.val));
        }
        if (head_id == g_builtin_syms.cos_math)
            return atom_float(a, cos(input.val));
        if (head_id == g_builtin_syms.acos_math) {
            bool rust_compat = grounded_uses_rust_numbers();
            if (!rust_compat && (input.val < -1.0 || input.val > 1.0))
                return grounded_math_domain_error(a, head, args, nargs, 1,
                                                  "ClosedUnitInterval");
            return atom_float(a, acos(input.val));
        }
        if (head_id == g_builtin_syms.tan_math)
            return atom_float(a, tan(input.val));
        if (head_id == g_builtin_syms.atan_math)
            return atom_float(a, atan(input.val));
        if (head_id == g_builtin_syms.isnan_math)
            return isnan(input.val) ? atom_true(a) : atom_false(a);
        return isinf(input.val) ? atom_true(a) : atom_false(a);
    }
    return NULL;
}

/* PeTTa's log-math (Base X) is log(X) / log(Base) behind arith_arg/1,
 * which reads Base, then X; is/2 evaluates the quotient's arguments last
 * to first, log(Base), then log(X). */
static Atom *grounded_petta_log(Arena *a, SymbolId head_id, Atom **args) {
    for (uint32_t i = 0u; i < 2u; i++) {
        if (grounded_petta_arith_arg_refuses(args[i]))
            return grounded_petta_is(a, head_id, 2u, NULL, &args[i], 1u);
    }
    Atom *parts[2];
    parts[1] = grounded_petta_is(a, head_id, 2u, "log", &args[0], 1u);
    if (!parts[1] || atom_is_error(parts[1]))
        return parts[1];
    parts[0] = grounded_petta_is(a, head_id, 2u, "log", &args[1], 1u);
    if (!parts[0] || atom_is_error(parts[0]))
        return parts[0];
    return grounded_petta_is(a, head_id, 2u, "/", parts, 2u);
}

/* PeTTa's math functions and exp are metta.pl's `Out is F(A)` behind
 * arith_arg/1: SWI's is/2 throughout, with its float flags and errors.
 * NULL for any other head or arity. */
static Atom *grounded_petta_math(Arena *a, SymbolId head_id, Atom **args,
                                 uint32_t nargs) {
    if (head_id == g_builtin_syms.log_math)
        return nargs == 2u ? grounded_petta_log(a, head_id, args) : NULL;
    if (head_id == g_builtin_syms.op_plus ||
        head_id == g_builtin_syms.op_minus ||
        head_id == g_builtin_syms.op_mul ||
        head_id == g_builtin_syms.op_div ||
        head_id == g_builtin_syms.op_mod)
        return NULL;
    const char *function = grounded_petta_function(head_id);
    uint32_t arity = head_id == g_builtin_syms.pow_math ? 2u : 1u;
    return function && nargs == arity
        ? grounded_petta_is(a, head_id, nargs, function, args, nargs) : NULL;
}

static bool grounded_builds_value_head(Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL)
        return false;
    SymbolId id = atom_symbol_current_id(head);
    return id == g_builtin_syms.parse ||
           id == g_builtin_syms.parse_first ||
           id == g_builtin_syms.readln_bang ||
           (he_typing_is_op_id && he_typing_is_op_id(id));
}

bool grounded_op_is_sequence_constructor(SymbolId id) {
#define SEQUENCE_CONSTRUCTOR(field, arities, mask) if (id == g_builtin_syms.field) return true;
    CETTA_GSLT_SEQUENCE_VALUE_CONSTRUCTOR_ROWS(SEQUENCE_CONSTRUCTOR)
#undef SEQUENCE_CONSTRUCTOR
    return false;
}

bool grounded_op_preserves_result_origin(SymbolId id) {
#define PRESERVED_RESULT(field) if (id == g_builtin_syms.field) return true;
    CETTA_NATIVE_PRESERVED_RESULT_ROWS(PRESERVED_RESULT)
#undef PRESERVED_RESULT
    return false;
}

bool grounded_op_sequence_accepts_arity(SymbolId id, uint32_t arity) {
    if (arity > 16u)
        return false;
#define SEQUENCE_CONSTRUCTOR(field, arities, mask) \
    if (id == g_builtin_syms.field) return ((arities) & (1u << arity)) != 0u;
    CETTA_GSLT_SEQUENCE_VALUE_CONSTRUCTOR_ROWS(SEQUENCE_CONSTRUCTOR)
#undef SEQUENCE_CONSTRUCTOR
    return false;
}

bool grounded_op_sequence_data_arg(SymbolId id, uint32_t argument_index) {
    if (argument_index >= 16u)
        return false;
#define SEQUENCE_CONSTRUCTOR(field, arities, mask) \
    if (id == g_builtin_syms.field) return ((mask) & (1u << argument_index)) != 0u;
    CETTA_GSLT_SEQUENCE_VALUE_CONSTRUCTOR_ROWS(SEQUENCE_CONSTRUCTOR)
#undef SEQUENCE_CONSTRUCTOR
    return false;
}

bool grounded_op_reads_list_cells(SymbolId id, uint32_t arity) {
    return (arity == 1u && (id == g_builtin_syms.size || id == g_builtin_syms.size_atom ||
                            id == g_builtin_syms.car_atom ||
                            id == g_builtin_syms.cdr_atom)) ||
           (arity == 2u && (id == g_builtin_syms.index_atom ||
                            id == g_builtin_syms.op_eq ||
                            id == g_builtin_syms.op_neq ||
                            grounded_op_is_term_order(id)));
}

static Atom *grounded_dispatch_with_operand_types(Arena *a, Atom *head,
    Atom **args, uint32_t nargs, bool checked);

bool grounded_call_with_operand_types(Arena *a, Atom *head, Atom **args,
        uint32_t nargs, bool checked, CettaCallOutcome *out) {
    /* An operation run inside another, by a callback, keeps the enclosing
     * operation's mark. */
    bool enclosing_raised = g_grounded_raised;
    bool enclosing_interrupted = g_grounded_interrupted;
    g_grounded_raised = false;
    g_grounded_interrupted = false;
    Atom *result = grounded_dispatch_with_operand_types(a, head, args, nargs, checked);
    bool raised = g_grounded_raised;
    bool interrupted = g_grounded_interrupted;
    g_grounded_raised = enclosing_raised;
    g_grounded_interrupted = enclosing_interrupted;
    if (!out)
        return false;
    if (interrupted) {
        *out = cetta_call_interrupted();
        return true;
    }
    if (!result)
        return false;
    if (raised && atom_is_error(result) &&
        (grounded_current_language_is_petta() ||
         (eval_current_uses_failure_values && eval_current_uses_failure_values()) ||
         (eval_outcome_kernel_native_raise && eval_outcome_kernel_native_raise(result))))
        *out = cetta_call_raised(result);
    else if (atom_is_petta_no_result(result))
        *out = cetta_call_failure();
    else if (!raised && eval_current_uses_failure_values && eval_current_uses_failure_values() &&
             head->kind == ATOM_SYMBOL &&
             (grounded_op_preserves_result_origin(atom_symbol_current_id(head)) ||
              grounded_op_is_sequence_constructor(atom_symbol_current_id(head))))
        *out = cetta_call_preserved_value(result);
    else if ((!raised && head->kind == ATOM_SYMBOL &&
              grounded_op_is_sequence_constructor(atom_symbol_current_id(head))) ||
             (eval_current_language_id &&
              eval_current_language_id() == CETTA_LANGUAGE_PRIME &&
              grounded_builds_value_head(head) && !atom_is_error(result)))
        *out = cetta_call_completed_value(result);
    else
        *out = cetta_call_value(result);
    return true;
}

bool grounded_call(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                   CettaCallOutcome *out) {
    return grounded_call_with_operand_types(a, head, args, nargs, false, out);
}

static Atom *grounded_dispatch_open(Arena *a, Atom *head, Atom **args,
                                    uint32_t nargs, bool checked);

/* The operations that write a term as text, and how many of their first
 * arguments they write. */
static uint32_t grounded_written_arguments(SymbolId head_id, uint32_t nargs) {
    if (head_id == g_builtin_syms.trace_bang)
        return nargs ? 1u : 0u;
    if (head_id == g_builtin_syms.println_bang ||
        head_id == g_builtin_syms.repr ||
        head_id == g_builtin_syms.format_args ||
        petta_semantics_form(head_id) == PETTA_FORM_REPRA)
        return nargs;
    return 0u;
}

/* A rational term among the arguments.  A term that is not a finite tree
 * has no text, so an operation that would write one raises
 * representation_error(cyclic_term) (P-GRAPH-6).  Any other operation reads
 * a node among its arguments as its term one level open, so it sees the
 * structure the node's unfolding has at that level. */
static Atom *grounded_dispatch_rational(Arena *a, Atom *head, Atom **args,
                                        uint32_t nargs, bool checked) {
    uint32_t written = grounded_written_arguments(atom_symbol_current_id(head), nargs);
    for (uint32_t i = 0u; i < written; i++) {
        if (atom_structural_has_rational(args[i]) &&
            grounded_current_language_is_petta()) {
            g_grounded_raised = true;
            return petta_semantics_cyclic_term_error(a, NULL, NULL, 0);
        }
    }
    Atom **opened = arena_alloc(a, sizeof(*opened) * nargs);
    for (uint32_t i = 0u; i < nargs; i++) {
        opened[i] = atom_rational_open(a, args[i]);
        if (!opened[i])
            return NULL;
    }
    return grounded_dispatch_open(a, head, opened, nargs, checked);
}

bool grounded_dispatch_declines_head(const Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    SymbolId id = atom_symbol_current_id(head);
    return !(symbol_flags(g_symbols, id) & CETTA_SYMBOL_FLAG_CORE_GROUNDED_OP) &&
        grounded_op_is_library_native(id) && !cetta_dense_tensor_v1_owns_head(head);
}

static Atom *grounded_dispatch_with_operand_types(Arena *a, Atom *head,
        Atom **args, uint32_t nargs, bool checked) {
    if (head->kind != ATOM_SYMBOL) return NULL;
    if (cetta_speculative_active() && !cetta_speculative_op_allowed(atom_symbol_current_id(head)))
        return is_grounded_op(atom_symbol_current_id(head)) ? cetta_effect_denied(a) : NULL;
    /* A type's normalization stops at an operation it may not run. */
    if (space_he_dtt_converting() &&
        is_grounded_op(atom_symbol_current_id(head)) &&
        !space_he_dtt_conversion_allows(atom_symbol_current_id(head))) {
        space_he_dtt_conversion_block();
        return atom_error(a, head, atom_symbol(a, "ConversionStopped"));
    }
    if (grounded_dispatch_declines_head(head)) return NULL;
    for (uint32_t i = 0u; i < nargs; i++) {
        if (atom_structural_has_rational(args[i]))
            return grounded_dispatch_rational(a, head, args, nargs, checked);
    }
    return grounded_dispatch_open(a, head, args, nargs, checked);
}

uint32_t grounded_sequence_operands(SymbolId head_id, uint32_t nargs, bool *sequence_result) {
    uint32_t sequences = 0u;
    *sequence_result = false;
    if ((head_id == g_builtin_syms.index_atom && nargs == 2u) ||
        ((head_id == g_builtin_syms.max_atom ||
          head_id == g_builtin_syms.min_atom) && nargs == 1u)) {
        sequences = 1u;
    } else if (((head_id == g_builtin_syms.unique_atom ||
                 head_id == g_builtin_syms.sort_atom ||
                 head_id == g_builtin_syms.sort_numbers_atom ||
                 head_id == g_builtin_syms.unkey_atom) && nargs == 1u) ||
               (head_id == g_builtin_syms.retain_top_k_keyed_atom &&
                nargs == 2u)) {
        sequences = 1u;
        *sequence_result = true;
    } else if ((head_id == g_builtin_syms.intersection_atom ||
                head_id == g_builtin_syms.subtraction_atom) &&
               nargs == 2u) {
        sequences = 3u;
        *sequence_result = true;
    } else if (head_id == g_builtin_syms.remove_all_atom && nargs == 2u) {
        sequences = 2u;
        *sequence_result = true;
    }
    return sequences;
}

Atom *grounded_dispatch(Arena *a, Atom *head, Atom **args, uint32_t nargs) {
    return grounded_dispatch_with_operand_types(a, head, args, nargs, false);
}

/* The term on the next line of the standard input. */
static Atom *grounded_read_line(Arena *a, Atom *head) {
    char *line = NULL;
    size_t capacity = 0u;
    ssize_t length = getline(&line, &capacity, stdin);
    if (length < 0) {
        free(line);
        return atom_symbol(a, "end_of_file");
    }
    while (length > 0 &&
           (line[length - 1] == '\n' ||
            line[length - 1] == '\r')) {
        line[--length] = '\0';
    }
    Atom *text = atom_string_n(a, line, (size_t)length);
    free(line);
    return text ? grounded_parse_text(a, head, &text, 1u, true) : NULL;
}

static Atom *grounded_dispatch_open(Arena *a, Atom *head, Atom **args,
                                    uint32_t nargs, bool checked) {
    Atom *tensor = cetta_dense_tensor_v1_dispatch(a, head, args, nargs);
    if (tensor) return tensor;
    {
        Atom *abt = abt_grounded_dispatch(a, head, args, nargs);
        if (abt) return abt;
    }
    {
        Atom *prime = prime_semantics_dispatch
            ? prime_semantics_dispatch(a, head, args, nargs) : NULL;
        if (prime) return prime;
    }
    {
        Atom *he = he_typing_dispatch
            ? he_typing_dispatch(a, head, args, nargs) : NULL;
        if (he) return he;
    }
    SymbolId head_id = atom_symbol_current_id(head);

    if (grounded_current_language_is_petta() && nargs == 2u &&
        (head_id == g_builtin_syms.intersection_atom ||
         head_id == g_builtin_syms.subtraction_atom))
        return grounded_petta_multiset(
            a, head_id == g_builtin_syms.intersection_atom, args[0], args[1]);

    /* A Prolog compound is no list (the reference's non_list/1): index-atom
     * has no answer for it, and the total observers min-atom, max-atom,
     * unique-atom, sort-atom and size-atom give (), as their non_list
     * clauses do. */
    if (grounded_current_language_is_petta() && nargs >= 1u &&
        petta_semantics_is_nonlist_carrier(args[0])) {
        if (head_id == g_builtin_syms.index_atom && nargs == 2u)
            return atom_petta_no_result(a);
        if (nargs == 1u &&
            (head_id == g_builtin_syms.min_atom ||
             head_id == g_builtin_syms.max_atom ||
             head_id == g_builtin_syms.unique_atom ||
             head_id == g_builtin_syms.sort_atom ||
             head_id == g_builtin_syms.size_atom))
            return atom_unit(a);
    }

    /* The sequence operations read a list's elements as they read an
     * expression's, and a sequence they build is of the kind of their first
     * sequence argument.  car-atom, cdr-atom and size-atom read the elements
     * directly below. */
    {
        bool sequence_result;
        uint32_t sequences = grounded_sequence_operands(head_id, nargs, &sequence_result);
        bool adapt = false;
        bool held = false;
        for (uint32_t i = 0u; i < nargs && i < 2u; i++) {
            if (!(sequences & (1u << i)))
                continue;
            Atom *sequence = atom_prime_held_payload(args[i]);
            held = held || atom_prime_held_is(args[i]);
            adapt = adapt || sequence != args[i] || atom_is_list(sequence);
            /* An expression the one sequence view declines (a braces node,
             * for which no set form is defined yet, or a list pattern) is
             * not a sequence: none of its internal tags is read as an
             * element, and the operation does not reduce, as size-atom
             * does not.  PeTTa's carriers keep their answers above. */
            Atom *const *view_elems = NULL;
            CettaExprLen view_len = 0u;
            if (!grounded_current_language_is_petta() &&
                sequence->kind == ATOM_EXPR &&
                !atom_sequence_view(sequence, &view_elems, &view_len))
                return NULL;
        }
        if (adapt) {
            Atom *elements[2] = {args[0], nargs > 1u ? args[1] : NULL};
            const Atom *kind = NULL;
            for (uint32_t i = 0u; i < nargs && i < 2u; i++) {
                if (!(sequences & (1u << i)))
                    continue;
                elements[i] = atom_prime_held_payload(args[i]);
                if (!kind)
                    kind = elements[i];
                if (atom_is_list(elements[i]))
                    elements[i] = atom_sequence_like(
                        a, NULL, atom_list_elems(elements[i]),
                        atom_list_len(elements[i]));
            }
            Atom *result = grounded_dispatch(a, head, elements, nargs);
            if (sequence_result && atom_is_list(kind) && result &&
                result->kind == ATOM_EXPR && !g_grounded_raised)
                result = atom_list(a, result->expr.elems, result->expr.len);
            return result && held && !g_grounded_raised
                ? atom_prime_held_wrap(a, result) : result;
        }
    }

    bool scalar_truth = false;
    if (grounded_plain_scalar_truth_common(
            head_id, args, nargs, &scalar_truth)) {
        return scalar_truth ? atom_true(a) : atom_false(a);
    }

    /* ── Equality of values (any atom type) ──────────────────────────────
     * Past the scalar cases no operation below reads == or its negation, so
     * they are answered here rather than after every other operation. */
    if (nargs == 2u &&
        (head_id == g_builtin_syms.op_eq ||
         (head_id == g_builtin_syms.op_neq && is_grounded_op(head_id)))) {
        bool equal = false;
        if (grounded_current_language_is_petta()) {
            if (!petta_semantics_values_equal(a, args[0], args[1], &equal))
                return NULL;
        } else {
            Atom *left, *right;
            if (!grounded_observe_syntax_pair(a, args, &left, &right)) return NULL;
            left = atom_prime_held_payload(left);
            right = atom_prime_held_payload(right);
            /* In Prime `==` compares authored terms: inferred ownership is not
             * part of them, and bound names are compared by position, never by
             * spelling (prime_semantics_binders_eq). */
            equal = atom_value_eq(left, right) ||
                (eval_current_language_id &&
                 eval_current_language_id() == CETTA_LANGUAGE_PRIME &&
                 (atom_prime_authored_eq(left, right) ||
                  (prime_semantics_binders_eq &&
                   prime_semantics_binders_eq(a, left, right))));
        }
        return equal == (head_id == g_builtin_syms.op_eq) ? atom_true(a)
                                                          : atom_false(a);
    }

    if (head_id == g_builtin_syms.println_bang) {
        if (nargs != 1)
            return grounded_incorrect_arity(a, head, args, nargs);
        CettaHostOutput output;
        if (!cetta_output_open(&output, 0u))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA) {
            atom_print_petta(args[0], output.stream);
        } else if (args[0]->kind == ATOM_GROUNDED &&
                   args[0]->ground.gkind == GV_STRING) {
            fwrite(args[0]->ground.sval, 1u, args[0]->ground.slen, output.stream);
        } else {
            atom_print(args[0], output.stream);
        }
        fputc('\n', output.stream);
        if (!cetta_output_close(&output))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA) {
            return petta_semantics_boolean_value(a, true);
        }
        return atom_unit(a);
    }

    if (head_id == g_builtin_syms.readln_bang) {
        if (nargs != 0)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (!cetta_eval_outside_call_begin)
            return grounded_read_line(a, head);
        CettaOutsideCall outside;
        CettaCallOutcome line;
        if (cetta_eval_outside_call_begin(&outside, a, head, args, nargs, NULL, &line)) {
            Atom *read = grounded_read_line(a, head);
            line = g_grounded_raised && read ? cetta_call_raised(read)
                                             : cetta_call_value(read);
            cetta_eval_outside_call_end(&outside, read ? &line : NULL);
        } else if (line.kind == CETTA_CALL_RAISED) {
            g_grounded_raised = true;
        }
        return line.term;
    }

    if (head_id == g_builtin_syms.flush_output_bang) {
        if (nargs != 0)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (!cetta_output_flush(0u))
            return grounded_raise(
                a, head, args, nargs,
                atom_symbol(a, "FlushFailed"));
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA) {
            return petta_semantics_boolean_value(a, true);
        }
        return atom_unit(a);
    }

    if (head_id == g_builtin_syms.trace_bang) {
        if (nargs != 2)
            return grounded_incorrect_arity(a, head, args, nargs);
        bool petta =
            eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA;
        CettaHostOutput output;
        if (!cetta_output_open(&output, petta ? 0u : 1u))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        FILE *destination = output.stream;
        if (petta)
            atom_print_petta(args[0], destination);
        else
            atom_print(args[0], destination);
        fputc('\n', destination);
        if (!cetta_output_close(&output))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        return args[1];
    }

    if (head_id == g_builtin_syms.format_args)
        return grounded_format_args(a, head, args, nargs);

    if (head_id == g_builtin_syms.raise_op) {
        if (nargs != 1u)
            return grounded_incorrect_arity(a, head, args, nargs);
        Atom *context = atom_symbol(a, "raise");
        Atom *error = context ? atom_error(a, args[0], context) : NULL;
        if (error)
            g_grounded_raised = true;
        return error;
    }

    if (grounded_op_is_term_order(head_id)) {
        if (nargs != 2u)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (grounded_current_language_is_petta()) {
            /* PeTTa's operators and msort share SWI's standard term order.
             * HE's structural ordering below is a different contract. */
            int order = 0;
            if (!petta_semantics_term_compare(args[0], args[1], &order))
                return grounded_raise(a, head, args, nargs,
                    atom_symbol(a, "IncomparableTermOrder"));
            bool truth = head_id == g_builtin_syms.term_lt ? order < 0 :
                head_id == g_builtin_syms.term_gt ? order > 0 :
                head_id == g_builtin_syms.term_le ? order <= 0 : order >= 0;
            return petta_semantics_boolean_value(a, truth);
        }
        CettaTermOrder order = term_graph_value_compare(args[0], args[1]);
        if (order == CETTA_TERM_ORDER_INCOMPARABLE ||
            order == CETTA_TERM_ORDER_INVALID ||
            order == CETTA_TERM_ORDER_NO_MEMORY)
            return grounded_raise(a, head, args, nargs, atom_symbol(a,
                order == CETTA_TERM_ORDER_INCOMPARABLE ? "IncomparableTermOrder" :
                order == CETTA_TERM_ORDER_INVALID ? "InvalidTermGraph" : "TermCapacityLimit"));
        bool truth = head_id == g_builtin_syms.term_lt ? order < 0 :
            head_id == g_builtin_syms.term_gt ? order > 0 :
            head_id == g_builtin_syms.term_le ? order <= 0 : order >= 0;
        return grounded_current_language_is_petta()
            ? petta_semantics_boolean_value(a, truth) : atom_bool(a, truth);
    }

    if (head_id == g_builtin_syms.sort_atom) {
        /* PeTTa's sort-atom sorts a list in SWI's standard order, gives ()
         * for any other atomic value, and raises SWI's list type error
         * otherwise. */
        if (grounded_current_language_is_petta() && nargs == 1u) {
            bool type_error = false;
            Atom *sorted =
                petta_semantics_sort_value(a, args[0], true, &type_error);
            if (!type_error)
                return sorted;
            return grounded_raise(
                a, head, args, nargs,
                atom_expr3(a, atom_symbol(a, "TypeError"),
                           atom_symbol(a, "list"), args[0]));
        }
        return grounded_sort_atoms(a, head, args, nargs);
    }

    if (head_id == g_builtin_syms.retain_top_k_keyed_atom)
        return grounded_retain_top_k_keyed_atoms(a, head, args, nargs);

    if (head_id == g_builtin_syms.unkey_atom)
        return grounded_unkey_atoms(a, head, args, nargs);

    if (head_id == g_builtin_syms.sort_numbers_atom)
        return grounded_sort_numbers(a, head, args, nargs);

    if (head_id == g_builtin_syms.remove_all_atom)
        return grounded_remove_all_atom(a, head, args, nargs);

    if (head_id == g_builtin_syms.sort_strings)
        return grounded_sort_strings(a, head, args, nargs);

    if (head_id == g_builtin_syms.repr)
        return grounded_repr(a, head, args, nargs);

    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        petta_semantics_form(head_id) == PETTA_FORM_REPRA)
        return grounded_repra(a, head, args, nargs);

    if (head_id == g_builtin_syms.sha256)
        return grounded_sha256(a, head, args, nargs);

    if (head_id == g_builtin_syms.parse)
        return grounded_parse_text(a, head, args, nargs,
                                   !eval_current_uses_rust_he_compat_semantics());

    if (head_id == g_builtin_syms.parse_first)
        return grounded_parse_text(a, head, args, nargs, false);

    if (head_id == g_builtin_syms.collapse_add_next)
        return grounded_collapse_add_next(a, head, args, nargs);

    if (head_id == g_builtin_syms.minimal_space_contains_exact)
        return grounded_space_contains_exact(a, head, args, nargs);

    if (head_id == g_builtin_syms.minimal_space_revision)
        return grounded_space_revision(a, head, args, nargs);

    if (head_id == g_builtin_syms.lib_space_replace_first)
        return grounded_space_replace_first(a, head, args, nargs);

    if (head_id == g_builtin_syms.minimal_foldl_atom ||
        head_id == g_builtin_syms.foldl_atom_in_space)
        return grounded_foldl_in_space(a, head, args, nargs);

    if (head_id == g_builtin_syms.range_atom ||
        head_id == g_builtin_syms.lib_list_range)
        return grounded_range_atom(a, atom_symbol_id(a, g_builtin_syms.range_atom), args, nargs);

    if (head_id == g_builtin_syms.repeat_atom ||
        head_id == g_builtin_syms.lib_list_repeat)
        return grounded_repeat_atom(a, atom_symbol_id(a, g_builtin_syms.repeat_atom), args, nargs);

    /*
     * Pure atom observers are also used directly by the PeTTa machine after
     * its readiness phase.  Wrong arities remain owned by the ordinary
     * evaluator so this shared capability is an exact refinement of the
     * existing one-argument cases.
     */
    /* lib/list's conversions: the list of a sequence's elements, and the
     * expression of them.  A sequence already of the asked kind is returned
     * as it is. */
    if ((head_id == g_builtin_syms.lib_list_from_expression ||
         head_id == g_builtin_syms.lib_list_to_expression) &&
        nargs == 1u) {
        Atom *const *elems;
        CettaExprLen len;
        bool to_list = head_id == g_builtin_syms.lib_list_from_expression;
        Atom *value = atom_prime_held_payload(args[0]);
        if (grounded_current_language_is_petta() &&
            petta_semantics_is_open_cons_value(value))
            value = petta_semantics_materialize_closed_logical_list(a, value);
        if (!atom_sequence_view(value, &elems, &len)) {
            if (eval_current_uses_failure_values && eval_current_uses_failure_values())
                return grounded_raise(a, head, args, nargs,
                    atom_symbol(a, "ExpectedListOrExpression"));
            return atom_error(
                a, grounded_call_expr(a, head, args, nargs),
                atom_symbol(a, "ExpectedListOrExpression"));
        }
        if (atom_is_list(value) == to_list)
            return value;
        Atom *converted = to_list ? atom_list(a, elems, len)
                                 : atom_sequence_like(a, NULL, elems, len);
        return eval_current_uses_failure_values && eval_current_uses_failure_values()
            ? cetta_ai_constructed_value(a, converted) : converted;
    }

    if ((head_id == g_builtin_syms.car_atom ||
         head_id == g_builtin_syms.cdr_atom) &&
        nargs == 1u) {
        /* A fragment of held syntax is held syntax. */
        bool held = grounded_projection_holds_syntax(a, args[0]);
        Atom *argument = atom_prime_held_payload(args[0]);
        /* A list's elements are read as an expression's are. */
        Atom *const *elems = NULL;
        CettaExprLen len = 0u;
        bool petta = grounded_current_language_is_petta();
        bool sequence = petta
            ? petta_semantics_sequence_view(argument, &elems, &len)
            : atom_sequence_view(argument, &elems, &len);
        /* PeTTa's car-atom and cdr-atom are total: a cell gives its head or
         * tail, and anything but a non-empty list gives ().  PeTTa's typed
         * line raises on car-atom of the empty sequence. */
        if (petta && petta_semantics_is_open_cons_value(argument))
            return argument->expr.elems[
                head_id == g_builtin_syms.car_atom ? 1u : 2u];
        CettaSequenceProjectionPolicy policy = !petta ? CETTA_SEQUENCE_STRICT_VALUE
            : eval_current_petta_typed_line && eval_current_petta_typed_line()
                ? CETTA_SEQUENCE_PETTA_RAISE_EMPTY_HEAD : CETTA_SEQUENCE_PETTA_VALUE;
        CettaSequenceProjectionView view = cetta_sequence_projection_view(
            cetta_sequence_projection_call(head_id, nargs, policy),
            argument, sequence, elems, len);
        if (view.result == CETTA_SEQUENCE_PROJECT_RAISE) {
            g_grounded_raised = true;
            return petta_semantics_empty_head_error(a);
        }
        if (view.result == CETTA_SEQUENCE_PROJECT_ELEMENT ||
            view.result == CETTA_SEQUENCE_PROJECT_SUFFIX) {
            /* The rest keeps the sequence's kind and, like the view, leaves
             * an elaborated template's own list out. */
            Atom *part = view.result == CETTA_SEQUENCE_PROJECT_ELEMENT
                ? elems[0]
                : atom_sequence_rest(a, argument, elems, len);
            if (view.result == CETTA_SEQUENCE_PROJECT_SUFFIX &&
                atom_is_he_evaluated(argument) && part &&
                part->kind == ATOM_EXPR && part->expr.len > 0u &&
                !atom_has_vars(part))
                part = atom_he_evaluated_copy(a, part);
            return held ? atom_prime_held_wrap(a, part) : part;
        }
        if (view.result != CETTA_SEQUENCE_PROJECT_ARGUMENT_ERROR)
            return cetta_sequence_projection_materialize(a, &view);
        return grounded_raise(
            a, head, args, nargs,
            atom_string(
                a, head_id == g_builtin_syms.car_atom
                       ? "car-atom expects a non-empty expression as an argument"
                       : "cdr-atom expects a non-empty expression as an argument"));
    }

    if (head_id == g_builtin_syms.alpha_eq) {
        if (nargs != 2)
            return grounded_incorrect_arity(a, head, args, nargs);
        Atom *left, *right;
        if (!grounded_observe_syntax_pair(a, args, &left, &right)) return NULL;
        return atom_alpha_eq(left, right) ? atom_true(a) : atom_false(a);
    }

    if (head_id == g_builtin_syms.if_equal) {
        if (nargs != 4)
            return grounded_incorrect_arity(a, head, args, nargs);
        Atom *left, *right;
        if (!grounded_observe_syntax_pair(a, args, &left, &right)) return NULL;
        return atom_alpha_eq(left, right) ? args[2] : args[3];
    }

    if (head_id == g_builtin_syms.sealed_text) {
        const CettaLanguageId sealed_language = eval_current_language_id
            ? eval_current_language_id() : CETTA_LANGUAGE_HE;
        /* PeTTa's translator reads `sealed` only with two arguments; at any
           other arity it is an ordinary application, which is data. */
        if (nargs != 2)
            return sealed_language == CETTA_LANGUAGE_PETTA
                ? grounded_call_expr(a, head, args, nargs)
                : grounded_incorrect_arity(a, head, args, nargs);
        /* Two dialects use this name differently. HE's operator standardizes
           free metavariables apart: every variable NOT protected by the
           binder list is renamed.  PeTTa's translator form is the exact
           complement (SWI copy_term/4): ONLY the listed variables are
           freshened and every other variable keeps caller identity — rule
           compilers depend on the retained sharing, and an empty seal list
           is the identity.  Object-binder ABT indices are ordinary canonical
           expressions and remain untouched either way. */
        Atom *renamed = sealed_language == CETTA_LANGUAGE_PETTA
            ? rename_vars_only(a, args[1], args[0])
            : rename_vars_except(a, args[1], args[0]);
        return renamed ? renamed
                       : grounded_raise(a, head, args, nargs,
                                        atom_symbol(a, "SealedInvalidTerm"));
    }

    if (head_id == g_builtin_syms.print_alternatives_bang) {
        if (nargs != 2)
            return grounded_incorrect_arity(a, head, args, nargs);
        Atom *alternatives = atom_prime_held_payload(args[1]);
        if (alternatives->kind != ATOM_EXPR)
            return grounded_string_error(a, head, args, nargs, "Atom is not an ExpressionAtom");
        char *label = atom_to_string(a, args[0]);
        CettaHostOutput output;
        if (!cetta_output_open(&output, 0u))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        fprintf(output.stream, "%" PRIu64 " %s:\n", (uint64_t)alternatives->expr.len, label);
        for (CettaExprIndex i = 0; i < alternatives->expr.len; i++) {
            char *rendered = atom_to_string(a, alternatives->expr.elems[i]);
            fprintf(output.stream, "    %s\n", rendered);
        }
        if (!cetta_output_close(&output))
            return grounded_raise(a, head, args, nargs, atom_symbol(a, "OutputFailed"));
        return atom_unit(a);
    }

    if (grounded_current_language_is_petta()) {
        Atom *math = grounded_petta_math(a, head_id, args, nargs);
        if (math)
            return math;
        if (petta_prelude_function(head_id, nargs)) {
            bool raised = false;
            Atom *value = petta_prelude_apply(a, head_id, args, nargs,
                                              &raised);
            if (raised)
                g_grounded_raised = true;
            return value;
        }
    }
    {
        Atom *math = grounded_math_function(a, head, head_id, args, nargs);
        if (math)
            return math;
    }

    if (head_id == g_builtin_syms.max_atom || head_id == g_builtin_syms.min_atom) {
        bool want_max = head_id == g_builtin_syms.max_atom;
        bool rust_compat = eval_current_uses_rust_he_compat_semantics();
        if (nargs != 1)
            return grounded_incorrect_arity(a, head, args, nargs);
        if (grounded_current_language_is_petta() &&
            grounded_petta_list_is_unfinished(args[0]))
            return grounded_petta_min_max_unfinished(a, want_max, args[0]);
        if (args[0]->kind != ATOM_EXPR) {
            if (grounded_current_language_is_petta())
                return atom_unit(a);
            return grounded_string_error(a, head, args, nargs,
                                         "Atom is not an ExpressionAtom");
        }
        if (args[0]->expr.len == 0) {
            if (grounded_current_language_is_petta())
                return atom_petta_no_result(a);
            return grounded_string_error(a, head, args, nargs, "Empty expression");
        }

        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA)
            return grounded_petta_min_max_atom(a, want_max, args[0]);

        bool has_float = false;
        bool has_exact_extended = false;
        for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
            NumArg n;
            if (!get_numeric_arg(args[0]->expr.elems[i], &n) ||
                (rust_compat && n.is_rational))
                return grounded_expr_message_error(
                    a, head, args, nargs,
                    "Only numbers are allowed in expression: ",
                    args[0]);
            has_float = has_float || n.is_float;
            has_exact_extended = has_exact_extended || n.is_bigint || n.is_rational;
        }

#if CETTA_BUILD_WITH_GMP
        if (has_exact_extended && !has_float) {
            mpq_t best_q, cur_q;
            mpq_inits(best_q, cur_q, NULL);
            Atom *best_atom = NULL;
            for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
                NumArg n;
                if (!get_numeric_arg(args[0]->expr.elems[i], &n) ||
                    (rust_compat && n.is_rational) ||
                    !num_arg_to_mpq(&n, cur_q)) {
                    mpq_clears(best_q, cur_q, NULL);
                    return grounded_expr_message_error(
                        a, head, args, nargs,
                        "Only numbers are allowed in expression: ",
                        args[0]);
                }
                if (!best_atom ||
                    (want_max ? mpq_cmp(cur_q, best_q) > 0
                              : mpq_cmp(cur_q, best_q) < 0)) {
                    mpq_set(best_q, cur_q);
                    best_atom = args[0]->expr.elems[i];
                }
            }
            mpq_clears(best_q, cur_q, NULL);
            return best_atom;
        }
#else
        if (has_exact_extended && !has_float) {
            CettaDecRat best_q, cur_q;
            cetta_decrat_init(&best_q);
            cetta_decrat_init(&cur_q);
            Atom *best_atom = NULL;
            for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
                NumArg n;
                if (!get_numeric_arg(args[0]->expr.elems[i], &n) ||
                    (rust_compat && n.is_rational) ||
                    !num_arg_to_decrat(&n, &cur_q)) {
                    cetta_decrat_free(&best_q);
                    cetta_decrat_free(&cur_q);
                    return grounded_expr_message_error(
                        a, head, args, nargs,
                        "Only numbers are allowed in expression: ",
                        args[0]);
                }
                if (!best_atom ||
                    (want_max ? cetta_decrat_cmp(&cur_q, &best_q) > 0
                              : cetta_decrat_cmp(&cur_q, &best_q) < 0)) {
                    CettaDecRat swap = best_q;
                    best_q = cur_q;
                    cur_q = swap;
                    best_atom = args[0]->expr.elems[i];
                }
            }
            cetta_decrat_free(&best_q);
            cetta_decrat_free(&cur_q);
            return best_atom;
        }
#endif

        double acc = want_max ? -INFINITY : INFINITY;
        for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
            NumArg n;
            (void)get_numeric_arg(args[0]->expr.elems[i], &n);
            acc = want_max ? fmax(acc, n.val) : fmin(acc, n.val);
        }
        return atom_float(a, acc);
    }

    /* ── Expression introspection ─────────────────────────────────────── */
    if ((head_id == g_builtin_syms.size || head_id == g_builtin_syms.size_atom) && nargs == 1) {
        if (grounded_current_language_is_petta() &&
            petta_semantics_is_open_cons_value(args[0])) {
            CettaExprLen length;
            /* Prepared consumers can share a private spine. Its physical
             * arity is not its logical list length. Unresolved tails remain
             * the relational evaluator's, not a guessed finite length. */
            if (!petta_semantics_logical_list_length(args[0], &length) ||
                length > INT64_MAX)
                return NULL;
            return atom_int(a, (int64_t)length);
        }
        int64_t counted_collection = 0;
        if (atom_counted_collection_count(
                args[0], &counted_collection)) {
            return atom_int(a, counted_collection);
        }
        /* A held value has the size of the syntax it holds. */
        Atom *const *size_elems;
        CettaExprLen size_len;
        if (grounded_current_language_is_petta()
                ? petta_semantics_sequence_view(args[0], &size_elems, &size_len)
                : atom_sequence_view(atom_prime_held_payload(args[0]),
                                     &size_elems, &size_len))
            return atom_int(a, (int64_t)size_len);
        if (head_id == g_builtin_syms.size_atom &&
            grounded_current_language_is_petta()) {
            return atom_unit(a);
        }
        if (head_id == g_builtin_syms.size &&
            args[0]->kind == ATOM_GROUNDED &&
            args[0]->ground.gkind == GV_SPACE) {
            Space *space = grounded_observed_space_read(
                (Space *)args[0]->ground.ptr);
            return atom_int(a, (int64_t)space_length64(space));
        }
        if (head_id == g_builtin_syms.size_atom &&
            eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_HE) {
            return grounded_string_error(a, head, args, nargs,
                                         "Atom is not an ExpressionAtom");
        }
        if (args[0]->kind == ATOM_GROUNDED) {
            Atom *expected = (head_id == g_builtin_syms.size_atom)
                ? atom_expression_type(a)
                : atom_symbol(a, "ExpressionOrSpace");
            return grounded_bad_arg_type(a, head, args, nargs, 1, expected, args[0]);
        }
        return NULL;
    }

    if (head_id == g_builtin_syms.index_atom && nargs == 2) {
        /* Every index answers an unknown one, each with its binding. */
        if (grounded_current_language_is_petta() &&
            args[1]->kind == ATOM_VAR)
            return NULL;
        bool held = grounded_projection_holds_syntax(a, args[0]);
        args[0] = atom_prime_held_payload(args[0]);
        /* A held list is read by its elements, as the sequence operations
         * above read an unheld one. */
        if (held && atom_is_list(args[0])) {
            Atom *elements = atom_sequence_like(
                a, NULL, atom_list_elems(args[0]), atom_list_len(args[0]));
            if (!elements)
                return NULL;
            args[0] = elements;
        }
        if (grounded_current_language_is_petta() &&
            petta_semantics_is_open_cons_value(args[0])) {
            if (args[1]->kind != ATOM_GROUNDED ||
                args[1]->ground.gkind != GV_INT || args[1]->ground.ival < 0)
                return atom_petta_no_result(a);
            PeTTaLogicalListCursor cursor;
            petta_semantics_logical_list_cursor_init(&cursor, args[0]);
            for (int64_t index = 0;; index++) {
                Atom *item = NULL;
                PeTTaLogicalListStep step =
                    petta_semantics_logical_list_cursor_next(&cursor, &item);
                /* The walk ends where the list does. Past a variable the
                 * element would bind it, which is no value to return. */
                if (step == PETTA_LOGICAL_LIST_INVALID)
                    return cursor.rest && cursor.rest->kind == ATOM_VAR
                        ? NULL : atom_petta_no_result(a);
                if (step == PETTA_LOGICAL_LIST_END)
                    return atom_petta_no_result(a);
                if (index == args[1]->ground.ival)
                    return item;
            }
        }
        if (grounded_current_language_is_petta() &&
            args[0]->kind != ATOM_EXPR && args[0]->kind != ATOM_VAR)
            return atom_petta_no_result(a);
        if (args[0]->kind != ATOM_EXPR) {
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_expression_type(a), args[0]);
            /* Hyperon refuses a symbol or a variable to index. */
            if (grounded_language_is_he())
                return grounded_string_error(a, head, args, nargs,
                                             "Atom is not an ExpressionAtom");
            return NULL;
        }
        int64_t idx = 0;
        bool number_index = args[1]->kind == ATOM_GROUNDED &&
            (args[1]->ground.gkind == GV_BIGINT ||
             args[1]->ground.gkind == GV_RATIONAL ||
             args[1]->ground.gkind == GV_FLOAT);
        if (number_index && !grounded_current_language_is_petta() &&
            args[1]->ground.gkind == GV_BIGINT) {
            /* An integer wider than 64 bits indexes past every expression. */
            idx = -1;
        } else if (number_index && args[1]->ground.gkind == GV_RATIONAL &&
                   grounded_language_is_he()) {
            /* As a float index: toward zero.  GMP's conversion to double
             * truncates, so a fraction just below an integer stays below it;
             * beyond 2^53 every index is out of bounds anyway. */
            double index = 0.0;
#if CETTA_BUILD_WITH_GMP
            mpq_t q;
            mpq_init(q);
            if (atom_rational_get_mpq(args[1], q))
                index = mpq_get_d(q);
            mpq_clear(q);
#endif
            idx = index >= 9223372036854775807.0 ? INT64_MAX
                : index <= -9223372036854775808.0 ? INT64_MIN
                : (int64_t)index;
        } else if (number_index && !grounded_language_is_he() &&
                   !grounded_current_language_is_petta()) {
            /* Prime indexes by integers only. */
            return grounded_raise(a, head, args, nargs,
                                  atom_string(a, "Index must be an integer"));
        } else if (args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_FLOAT &&
            grounded_language_is_he()) {
            /* Hyperon takes any number and converts it as Rust's `as` does:
             * toward zero, saturating, a NaN to 0. */
            double index = args[1]->ground.fval;
            idx = isnan(index) ? 0
                : index >= 9223372036854775807.0 ? INT64_MAX
                : index <= -9223372036854775808.0 ? INT64_MIN
                : (int64_t)index;
        } else if (args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT) {
            if (grounded_current_language_is_petta())
                return atom_petta_no_result(a);
            /* Rust's Hyperon refuses every index that is not a number alike. */
            if (args[1]->kind == ATOM_GROUNDED &&
                !eval_current_uses_rust_he_compat_semantics())
                return grounded_bad_arg_type(a, head, args, nargs, 2,
                                             atom_symbol(a, "Number"), args[1]);
            /* Hyperon refuses an index that is no number, as it refuses a
             * symbol to index. */
            if (grounded_language_is_he())
                return grounded_string_error(
                    a, head, args, nargs,
                    "index-atom expects two arguments: expression and atom");
            return NULL;
        } else {
            idx = args[1]->ground.ival;
        }
        if (idx < 0 || (uint64_t)idx >= args[0]->expr.len) {
            if (grounded_current_language_is_petta())
                return atom_petta_no_result(a);
            /* Hyperon's message is a symbol; Prime keeps a string. */
            return eval_current_language_id &&
                   eval_current_language_id() == CETTA_LANGUAGE_HE
                ? grounded_string_error(a, head, args, nargs,
                                        "Index is out of bounds")
                : grounded_raise(a, head, args, nargs,
                                 atom_string(a, "Index is out of bounds"));
        }
        return held ? atom_prime_held_wrap(a, args[0]->expr.elems[idx]) : args[0]->expr.elems[idx];
    }

    if (head_id == g_builtin_syms.unique_atom && nargs == 1) {
        if (grounded_current_language_is_petta() &&
            grounded_petta_list_is_unfinished(args[0])) {
            g_grounded_raised = true;
            return petta_semantics_list_error(a, head_id, args[0]);
        }
        if (args[0]->kind != ATOM_EXPR) {
            if (grounded_current_language_is_petta())
                return atom_unit(a);
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_expression_type(a), args[0]);
            if (grounded_language_is_he())
                return grounded_string_error(a, head, args, nargs,
                                             "Atom is not an ExpressionAtom");
            return NULL;
        }
        if (!cetta_expr_len_fits_u32(args[0]->expr.len))
            return grounded_raise(a, head, args, nargs,
                                  atom_symbol(a, "ArityTooLarge"));
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA) {
            return petta_semantics_list_to_set(a, args[0]);
        }
        /* HE keys the table by value and compares values, so 1 and 1.0 are
         * one element, and so are 1/2 and 0.5 outside he-compat, while a NaN
         * is never a duplicate. */
        bool he_lane = eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_HE;
        bool value_keys = he_lane;
        Atom **uniq = arena_alloc(a, sizeof(Atom *) * args[0]->expr.len);
        uint32_t table_cap = next_pow2_u32(args[0]->expr.len > 0
            ? args[0]->expr.len * 2
            : 1);
        uint32_t *ground_slots = arena_alloc(a, sizeof(uint32_t) * table_cap);
        uint32_t *slot_hashes = arena_alloc(a, sizeof(uint32_t) * table_cap);
        for (uint32_t i = 0; i < table_cap; i++)
            ground_slots[i] = UINT32_MAX;
        CettaExprLen out_len = 0;
        for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
            Atom *candidate = args[0]->expr.elems[i];
            bool seen = false;
            bool candidate_has_vars = atom_has_vars(candidate);
            if (!candidate_has_vars) {
                uint32_t mask = table_cap - 1;
                uint32_t hash = value_keys
                    ? atom_value_hash(candidate) : atom_hash(candidate);
                uint32_t slot = hash & mask;
                while (true) {
                    uint32_t existing = ground_slots[slot];
                    if (existing == UINT32_MAX)
                        break;
                    if (slot_hashes[slot] == hash &&
                        (he_lane ? atom_value_eq(uniq[existing], candidate)
                                 : atom_eq(uniq[existing], candidate))) {
                        seen = true;
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
                if (!seen) {
                    uniq[out_len] = candidate;
                    ground_slots[slot] = (uint32_t)out_len;
                    slot_hashes[slot] = hash;
                    out_len++;
                }
                continue;
            }
            for (CettaExprIndex j = 0; j < out_len; j++) {
                if (atom_alpha_eq(uniq[j], candidate)) {
                    seen = true;
                    break;
                }
            }
            if (!seen)
                uniq[out_len++] = candidate;
        }
        return atom_expr(a, uniq, out_len);
    }

    if (head_id == g_builtin_syms.intersection_atom && nargs == 2) {
        if (args[0]->kind != ATOM_EXPR || args[1]->kind != ATOM_EXPR) {
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_expression_type(a), args[0]);
            if (args[1]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 2,
                                             atom_expression_type(a), args[1]);
            return NULL;
        }
        Atom **out = arena_alloc(a, sizeof(Atom *) * args[0]->expr.len);
        bool *rhs_used = arena_alloc(a, sizeof(bool) * args[1]->expr.len);
        memset(rhs_used, 0, sizeof(bool) * args[1]->expr.len);
        CettaExprLen out_len = 0;
        for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
            Atom *candidate = args[0]->expr.elems[i];
            CettaExprIndex match_idx = 0;
            if (find_unused_alpha_equal_atom(args[1]->expr.elems, rhs_used,
                                             args[1]->expr.len, candidate,
                                             &match_idx)) {
                rhs_used[match_idx] = true;
                out[out_len++] = candidate;
            }
        }
        return atom_expr(a, out, out_len);
    }

    if (head_id == g_builtin_syms.subtraction_atom && nargs == 2) {
        if (args[0]->kind != ATOM_EXPR || args[1]->kind != ATOM_EXPR) {
            if (args[0]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 1,
                                             atom_expression_type(a), args[0]);
            if (args[1]->kind == ATOM_GROUNDED)
                return grounded_bad_arg_type(a, head, args, nargs, 2,
                                             atom_expression_type(a), args[1]);
            return NULL;
        }
        Atom **out = arena_alloc(a, sizeof(Atom *) * args[0]->expr.len);
        bool *rhs_used = arena_alloc(a, sizeof(bool) * args[1]->expr.len);
        memset(rhs_used, 0, sizeof(bool) * args[1]->expr.len);
        CettaExprLen out_len = 0;
        for (CettaExprIndex i = 0; i < args[0]->expr.len; i++) {
            Atom *candidate = args[0]->expr.elems[i];
            CettaExprIndex match_idx = 0;
            if (find_unused_alpha_equal_atom(args[1]->expr.elems, rhs_used,
                                             args[1]->expr.len, candidate,
                                             &match_idx)) {
                rhs_used[match_idx] = true;
                continue;
            }
            out[out_len++] = candidate;
        }
        return atom_expr(a, out, out_len);
    }


    /* ── Boolean ops ───────────────────────────────────────────────────── */
    /* A computed sequence or match can supply a held scalar. Truth-value
     * observation reads that value, just as sequence and equality observers
     * read their operands. Unwrapping never evaluates held expression data. */
    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PRIME &&
        ((head_id == g_builtin_syms.op_not && nargs == 1u) ||
         ((head_id == g_builtin_syms.op_and || head_id == g_builtin_syms.op_or ||
           head_id == g_builtin_syms.op_xor) && nargs == 2u))) {
        Atom *values[2] = {NULL, NULL};
        bool held = false;
        for (uint32_t i = 0u; i < nargs; i++) {
            values[i] = atom_prime_held_payload(args[i]);
            held = held || values[i] != args[i];
        }
        if (held)
            return grounded_dispatch_open(a, head, values, nargs, checked);
    }
    if (head_id == g_builtin_syms.op_not) {
        if (nargs != 1)
            return grounded_incorrect_arity(a, head, args, nargs);
        bool bv;
        if (get_bool_arg(args[0], &bv))
            return bv ? atom_false(a) : atom_true(a);
        /* SWI-PeTTa's not/2 holds of a truth value alone: any other value
         * fails there, as its and/2, or/2 and xor/2 do, where HE raises a
         * type error. */
        if (args[0]->kind == ATOM_GROUNDED)
            return grounded_current_language_is_petta()
                ? atom_petta_no_result(a)
                : grounded_bool_bad_arg(a, head, args, nargs, 1, args[0]);
        return NULL;
    }
    if ((head_id == g_builtin_syms.op_and || head_id == g_builtin_syms.op_or || head_id == g_builtin_syms.op_xor) && nargs != 2)
        return grounded_incorrect_arity(a, head, args, nargs);
    if (nargs == 2) {
        bool bx, by;
        if (head_id == g_builtin_syms.op_and || head_id == g_builtin_syms.op_or || head_id == g_builtin_syms.op_xor) {
            bool okx = get_bool_arg(args[0], &bx);
            bool oky = get_bool_arg(args[1], &by);
            if (okx && oky) {
                if (head_id == g_builtin_syms.op_and)
                    return (bx && by) ? atom_true(a) : atom_false(a);
                if (head_id == g_builtin_syms.op_or)
                    return (bx || by) ? atom_true(a) : atom_false(a);
                return (bx != by) ? atom_true(a) : atom_false(a);
            }
            if (!okx && args[0]->kind == ATOM_GROUNDED)
                return grounded_bool_bad_arg(a, head, args, nargs, 1, args[0]);
            if (!oky && args[1]->kind == ATOM_GROUNDED)
                return grounded_bool_bad_arg(a, head, args, nargs, 2, args[1]);
            return NULL;
        }
    }

    /* ── Numeric ops ───────────────────────────────────────────────────── */
    if (nargs != 2) return NULL;

    /* Check if this is an arithmetic op that expects numeric args */
    bool is_arith = grounded_op_is_binary_numeric(head_id);
    bool rust_compat = eval_current_uses_rust_he_compat_semantics();
    bool rust_numbers = grounded_uses_rust_numbers();
    if (rust_numbers && head_id == g_builtin_syms.op_floor_div)
        return NULL;
    bool petta = grounded_current_language_is_petta();
    /* SWI-PeTTa defines neither, so both stay data there; Hyperon has no
     * numeric-eq either. */
    if ((petta && petta_semantics_grounded_undefined(head_id)) ||
        (rust_numbers && head_id == g_builtin_syms.numeric_eq))
        return NULL;
    NumArg na = {0}, nb = {0};
    bool na_ok = get_binary_arg(args[0], args[1], &na);
    bool nb_ok = get_binary_arg(args[1], args[0], &nb);
    if (petta && is_arith && (!na_ok || !nb_ok)) {
        /* SWI evaluates an operand such as pi or e, and raises its own
         * error for one it cannot evaluate: a non-numeric operand of
         * PeTTa's arithmetic is an exception, never an inert expression. */
        Atom *value = grounded_petta_operation(a, head_id, args, nargs);
        if (value)
            return value;
        /* A comparison: arith_arg/1 reads both operands, then the
         * comparison evaluates them first to last. */
        for (uint32_t i = 0u; i < 2u; i++) {
            if (grounded_petta_arith_arg_refuses(args[i]))
                return grounded_petta_is(a, head_id, nargs, NULL, &args[i],
                                         1u);
        }
        for (uint32_t i = 0u; i < 2u; i++) {
            if (i == 0u ? na_ok : nb_ok)
                continue;
            value = grounded_petta_is(a, head_id, nargs, NULL, &args[i], 1u);
            if (!value || atom_is_error(value))
                return value;
            if (i == 0u)
                na_ok = get_numeric_arg(value, &na);
            else
                nb_ok = get_numeric_arg(value, &nb);
        }
    }
    if (is_arith && (!na_ok || !nb_ok)) {
        /* HE and Prime keep an unknown symbol or variable operand
         * unevaluated. */
        Atom *bad_arg = !na_ok ? args[0] : args[1];
        if (rust_compat) {
            /* The compatibility division reports an operand error where
             * the other arithmetic operations leave the call unreduced. */
            if (head_id == g_builtin_syms.op_div &&
                !(space_session_he_dtt && space_session_he_dtt()))
                return grounded_string_error(a, head, args, nargs,
                    "Divide expects two numbers: dividend and divisor");
            return NULL;
        }
        /* Rust's Hyperon leaves an arithmetic call on any non-number as it
         * is. Its unrepaired division alone refuses one; HE-fixed's leaves
         * it as the others do (#1144), and he-dtt follows HE-fixed. */
        if (rust_compat) {
            if (head_id == g_builtin_syms.op_div &&
                !(space_session_he_dtt && space_session_he_dtt()))
                return grounded_string_error(a, head, args, nargs,
                                             "Divide expects two numbers: dividend and divisor");
            return NULL;
        }
        if (bad_arg->kind == ATOM_GROUNDED) {
            /* Formal HE checks the written call before evaluating its
             * operands. The arithmetic operation may then be inapplicable
             * to those values, leaving the evaluated call unreduced. */
            if (checked && head_id != g_builtin_syms.op_floor_div &&
                head_id != g_builtin_syms.numeric_eq &&
                eval_uses_fork_he_laws && eval_uses_fork_he_laws())
                return NULL;
            return grounded_bad_arg_type(a, head, args, nargs,
                                         !na_ok ? 1 : 2,
                                         atom_symbol(a, "Number"),
                                         bad_arg);
        }
        return NULL; /* Symbol/variable args → return unchanged */
    }
    if (!na_ok || !nb_ok)
        return NULL;
    if (rust_compat && (na.is_rational || nb.is_rational))
        return NULL;
    /* Both args are numeric from here */
    if (head_id == g_builtin_syms.numeric_eq) {
        if (na.is_float || nb.is_float) {
            int ordering = 0;
            return grounded_number_order(&na, &nb, &ordering) &&
                   ordering == 0 ? atom_true(a) : atom_false(a);
        }
#if CETTA_BUILD_WITH_GMP
        if (na.is_bigint || nb.is_bigint ||
            na.is_rational || nb.is_rational) {
            mpq_t ai, bi;
            mpq_inits(ai, bi, NULL);
            bool ok = num_arg_to_mpq(&na, ai) && num_arg_to_mpq(&nb, bi);
            bool eq = ok && mpq_cmp(ai, bi) == 0;
            mpq_clears(ai, bi, NULL);
            return eq ? atom_true(a) : atom_false(a);
        }
#else
        if (na.is_bigint || nb.is_bigint ||
            na.is_rational || nb.is_rational) {
            int ordering = 0;
            return num_arg_compare_value(&na, &nb, &ordering) && ordering == 0
                ? atom_true(a) : atom_false(a);
        }
#endif
        return na.ival == nb.ival ? atom_true(a) : atom_false(a);
    }
    if (petta && head_id == g_builtin_syms.op_mod &&
        (na.is_rational || nb.is_rational || na.is_float || nb.is_float)) {
        Atom *value = grounded_petta_operation(a, head_id, args, nargs);
        if (value)
            return value;
    }
    if (head_id == g_builtin_syms.op_mod &&
        (na.is_rational || nb.is_rational) &&
        !grounded_uses_python_division()) {
        int bad_idx = na.is_rational ? 1 : 2;
        return grounded_bad_arg_type(a, head, args, nargs,
                                     bad_idx, atom_symbol(a, "Number"),
                                     args[bad_idx - 1]);
    }
    bool fl = na.is_float || nb.is_float;
    bool prefer_rationals = eval_current_prefer_rationals();

    if (!fl && (na.is_bigint || nb.is_bigint ||
                na.is_rational || nb.is_rational)) {
        return eval_integer_binary_exact(
            a, head, head_id, args, nargs, &na, &nb,
            prefer_rationals || (head_id == g_builtin_syms.op_div &&
                                 grounded_petta_prefers_rationals()),
            rust_numbers);
    }

    if (!fl) {
        int64_t ai = na.ival;
        int64_t bi = nb.ival;

        CettaExactIntegerV1Operation operation;
        if (grounded_integer_operation(head_id, rust_numbers, &operation)) {
            int64_t exact = 0;
            switch (cetta_exact_integer_small(operation, ai, bi, &exact)) {
            case CETTA_EXACT_INTEGER_VALUE:
                return atom_int(a, exact);
            case CETTA_EXACT_INTEGER_UNDEFINED:
                return grounded_division_by_zero(a, head, args, nargs);
            case CETTA_EXACT_INTEGER_PROMOTE:
                break;
            }
            return eval_integer_binary_exact(a, head, head_id, args, nargs, &na, &nb,
                                           prefer_rationals, rust_numbers);
        }
        if (head_id == g_builtin_syms.op_div) {
            if (bi == 0)
                return grounded_division_by_zero(a, head, args, nargs);
            if (ai == INT64_MIN && bi == -1)
                return eval_integer_binary_exact(a, head, head_id, args, nargs, &na, &nb,
                                               prefer_rationals, rust_numbers);
            if (rust_numbers || ai % bi == 0)
                return atom_int(a, ai / bi);
            if (prefer_rationals || grounded_petta_prefers_rationals())
                return eval_integer_binary_exact(a, head, head_id, args, nargs, &na, &nb,
                                               true, rust_compat);
            return atom_float(a, (double)ai / (double)bi);
        }
        if (head_id == g_builtin_syms.op_lt)  return ai < bi  ? atom_true(a) : atom_false(a);
        if (head_id == g_builtin_syms.op_gt)  return ai > bi  ? atom_true(a) : atom_false(a);
        if (head_id == g_builtin_syms.op_le) return ai <= bi ? atom_true(a) : atom_false(a);
        if (head_id == g_builtin_syms.op_ge) return ai >= bi ? atom_true(a) : atom_false(a);
    }

    if (petta && fl &&
        (head_id == g_builtin_syms.op_plus ||
         head_id == g_builtin_syms.op_minus ||
         head_id == g_builtin_syms.op_mul ||
         head_id == g_builtin_syms.op_div)) {
        double value = head_id == g_builtin_syms.op_plus
            ? na.val + nb.val
            : head_id == g_builtin_syms.op_minus
                ? na.val - nb.val
                : head_id == g_builtin_syms.op_mul
                    ? na.val * nb.val
                    : na.val / nb.val;
        if (grounded_float_result_is_exceptional(value)) {
            Atom *checked = grounded_petta_operation(a, head_id, args, nargs);
            if (checked)
                return checked;
        }
        return atom_float(a, value);
    }
    if (head_id == g_builtin_syms.op_plus) return make_numeric(a, na.val + nb.val, fl);
    if (head_id == g_builtin_syms.op_minus) return make_numeric(a, na.val - nb.val, fl);
    if (head_id == g_builtin_syms.op_mul) return make_numeric(a, na.val * nb.val, fl);
    /* Keep IEEE float division semantics so `isnan-math` / `isinf-math`
       remain usable on direct arithmetic results. */
    if (head_id == g_builtin_syms.op_div) return nb.val != 0 ? make_numeric(a, na.val / nb.val, fl)
                                                              : atom_float(a, na.val / nb.val);
    if ((head_id == g_builtin_syms.op_floor_div ||
         head_id == g_builtin_syms.op_mod) &&
        grounded_uses_python_division()) {
        /* An exact zero divisor is an error, as for integers; a float zero
         * follows IEEE arithmetic, as / does. */
        if (!nb.is_float && nb.val == 0)
            return grounded_division_by_zero(a, head, args, nargs);
        double quotient = 0.0;
        double remainder = 0.0;
        grounded_float_floor_divmod(na.val, nb.val, &quotient, &remainder);
        return atom_float(a, head_id == g_builtin_syms.op_floor_div
                                 ? quotient : remainder);
    }
    /* Hyperon promotes to floats and takes Rust's remainder, which is NaN
     * for a zero divisor. */
    if (head_id == g_builtin_syms.op_mod && rust_numbers)
        return atom_float(a, fmod(na.val, nb.val));
    if (head_id == g_builtin_syms.op_floor_div) return nb.val != 0 ? atom_float(a, floor(na.val / nb.val))
                                                                   : grounded_division_by_zero(a, head, args, nargs);
    if (head_id == g_builtin_syms.op_mod) return nb.val != 0 ? make_numeric(a, fmod(na.val, nb.val), fl)
                                                              : grounded_division_by_zero(a, head, args, nargs);
    if (head_id == g_builtin_syms.op_lt || head_id == g_builtin_syms.op_gt ||
        head_id == g_builtin_syms.op_le || head_id == g_builtin_syms.op_ge) {
        /* mpq_get_d truncates, whereas SWI rounds a rational in a mixed
         * float comparison to the nearest float (petta_arithmetic.c). */
        if (petta && fl && (na.is_rational || nb.is_rational)) {
            const char *relation = head_id == g_builtin_syms.op_lt ? "<"
                : head_id == g_builtin_syms.op_gt ? ">"
                : head_id == g_builtin_syms.op_le ? "=<" : ">=";
            CettaCallOutcome out = cetta_call_failure();
            PettaArithmeticClause clause =
                grounded_petta_clause(head_id, nargs);
            if (!petta_arithmetic_compare(a, &clause, relation, args, &out))
                return NULL;
            if (out.kind == CETTA_CALL_RAISED)
                g_grounded_raised = true;
            return out.term;
        }
        int ordering = 0;
        return grounded_number_order(&na, &nb, &ordering) &&
               grounded_order_truth(head_id, ordering)
            ? atom_true(a) : atom_false(a);
    }

    return NULL;
}
