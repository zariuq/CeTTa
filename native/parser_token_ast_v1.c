#include "parser_token_ast_v1.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The heads that the projection looks for, found once. */
typedef struct {
    SymbolId cons, nil, rule, token, position, text_cons, text_nil;
    SymbolId constructor, coercion, list_empty, list_cons, list_singleton;
} AstForms;

/* The symbols that the tree is made of, one atom for each. */
typedef enum {
    AST_NODE, AST_LIST, AST_TOKEN, AST_SPAN, AST_POSITION, AST_NO_POSITION,
    AST_CONS, AST_NIL, AST_TEXT_CONS, AST_TEXT_NIL, AST_WORD_COUNT
} AstWord;
static const char *const ast_words[AST_WORD_COUNT] = {
    "LbnfAstNodeV1", "LbnfAstListV1", "LbnfAstTokenV1", "LbnfSourceSpanV1", "LbnfTokenPositionV1",
    "LbnfNoTokenPositionV1", "LCons", "LNil", "bnf-v1:text-cons", "bnf-v1:text-nil"
};

/* What the profile says of a label in a category. The nodes that a production
 * makes share both atoms, so one search serves them all, and the tree has one
 * copy of each. A token has no label. */
typedef struct {
    const Atom *label;
    Atom *category, *projection, *element_category, *label_copy, *category_copy;
} AstRule;

enum { AST_SHARED_SCALARS = 128u };

typedef struct {
    Arena *arena;
    /* Everything that is not part of the tree. */
    Arena scratch;
    const CettaParserTokenProfileV1 *profile;
    const CettaLpNativeUtf8ScalarView *source;
    AstForms forms;
    Atom *words[AST_WORD_COUNT];
    Atom *empty_text, *scalars[AST_SHARED_SCALARS];
    AstRule **rules;
    uint32_t rule_len, rule_cap;
    Atom **text;
    uint32_t text_cap;
    uint32_t depth_limit;
    uint32_t work;
    bool incomplete;
    char *error;
    size_t error_size;
} AstProjection;

/* The innermost cause is kept: an enclosing projection adds no detail. */
static bool fail(AstProjection *p, const char *message) {
    if (p->error && p->error_size && !p->error[0])
        (void)snprintf(p->error, p->error_size, "%s", message);
    return false;
}

static AstForms ast_forms(void) {
    return (AstForms){
        .cons = symbol_intern_cstr(g_symbols, "LCons"),
        .nil = symbol_intern_cstr(g_symbols, "LNil"),
        .rule = symbol_intern_cstr(g_symbols, "CstRuleV1"),
        .token = symbol_intern_cstr(g_symbols, "ParserTokenV1"),
        .position = symbol_intern_cstr(g_symbols, "ParserPositionTokenV1"),
        .text_cons = symbol_intern_cstr(g_symbols, "bnf-v1:text-cons"),
        .text_nil = symbol_intern_cstr(g_symbols, "bnf-v1:text-nil"),
        .constructor = symbol_intern_cstr(g_symbols, "BnfcConstructorV1"),
        .coercion = symbol_intern_cstr(g_symbols, "BnfcCoercionV1"),
        .list_empty = symbol_intern_cstr(g_symbols, "BnfcListEmptyV1"),
        .list_cons = symbol_intern_cstr(g_symbols, "BnfcListConsV1"),
        .list_singleton = symbol_intern_cstr(g_symbols, "BnfcListSingletonV1"),
    };
}

static bool is_symbol(const Atom *a, SymbolId id) {
    return atom_is_symbol_id((Atom *)a, id);
}

static bool form(const Atom *a, SymbolId head, uint32_t arity) {
    return a && a->kind == ATOM_EXPR && a->expr.len == arity + 1u && is_symbol(a->expr.elems[0], head);
}

static Atom *word(AstProjection *p, AstWord which) {
    if (!p->words[which]) p->words[which] = atom_symbol(p->arena, ast_words[which]);
    return p->words[which];
}

static bool span_ends(AstProjection *p, const Atom *left, const Atom *right, uint32_t *l, uint32_t *r) {
    if (!left || !right || left->kind != ATOM_GROUNDED || right->kind != ATOM_GROUNDED ||
        left->ground.gkind != GV_INT || right->ground.gkind != GV_INT || left->ground.ival < 0 ||
        right->ground.ival < left->ground.ival || right->ground.ival > p->source->scalar_len) return false;
    *l = (uint32_t)left->ground.ival; *r = (uint32_t)right->ground.ival;
    return true;
}

static Atom *span(AstProjection *p, const Atom *left, const Atom *right) {
    uint32_t l, r;
    if (!span_ends(p, left, right, &l, &r)) return NULL;
    uint32_t left_byte = cetta_lp_native_utf8_scalar_view_byte_offset(p->source, l);
    uint32_t right_byte = cetta_lp_native_utf8_scalar_view_byte_offset(p->source, r);
    Atom *first = atom_int(p->arena, l), *last = l == r ? first : atom_int(p->arena, r);
    Atom *items[] = {word(p, AST_SPAN), first, last,
        left_byte == l ? first : atom_int(p->arena, left_byte),
        right_byte == r ? last : atom_int(p->arena, right_byte)};
    return atom_expr(p->arena, items, 5u);
}

/* The admitted projection of a source-spanned CST constructor of `category`. */
static Atom *category_projection(AstProjection *p, const char *label, Atom *category) {
    SymbolId unary = !strcmp(label, "_") ? p->forms.coercion : !strcmp(label, "[]") ? p->forms.list_empty :
        !strcmp(label, "(:)") ? p->forms.list_cons : !strcmp(label, "(:[])") ? p->forms.list_singleton : SYMBOL_ID_NONE;
    Atom *projection = NULL;
    for (Atom *rows = p->profile->productions; form(rows, p->forms.cons, 2u); rows = rows->expr.elems[2]) {
        Atom *meta = rows->expr.elems[1]->expr.elems[3];
        if (form(meta, p->forms.constructor, 3u)
                ? !strcmp(meta->expr.elems[1]->ground.sval, label) && atom_eq(meta->expr.elems[2], category)
                : form(meta, unary, 1u) && atom_eq(meta->expr.elems[1], category)) projection = meta;
    }
    return projection;
}

static size_t rule_slot(const AstProjection *p, const Atom *label, const Atom *category) {
    uint64_t h = (uint64_t)((uintptr_t)label >> 3) * UINT64_C(0x9e3779b97f4a7c15) ^
        (uint64_t)((uintptr_t)category >> 3) * UINT64_C(0xc2b2ae3d27d4eb4f);
    size_t slot = (size_t)(h ^ (h >> 32)) & (p->rule_cap - 1u);
    while (p->rules[slot] && (p->rules[slot]->label != label || p->rules[slot]->category != category))
        slot = (slot + 1u) & (p->rule_cap - 1u);
    return slot;
}

/* The rule for a label, NULL for a token, in a category; NULL without memory. */
static AstRule *rule_of(AstProjection *p, const Atom *label, Atom *category) {
    if (p->rule_len >= p->rule_cap / 4u * 3u) {
        AstRule **old = p->rules;
        uint32_t old_cap = p->rule_cap, cap = old_cap ? old_cap * 2u : 64u;
        AstRule **grown = cap > old_cap ? arena_alloc(&p->scratch, (size_t)cap * sizeof(*grown)) : NULL;
        if (!grown) return NULL;
        memset(grown, 0, (size_t)cap * sizeof(*grown));
        p->rules = grown; p->rule_cap = cap;
        for (uint32_t i = 0u; i < old_cap; ++i)
            if (old[i]) grown[rule_slot(p, old[i]->label, old[i]->category)] = old[i];
    }
    size_t slot = rule_slot(p, label, category);
    if (!p->rules[slot]) {
        AstRule *rule = arena_alloc(&p->scratch, sizeof(*rule));
        if (!rule) return NULL;
        *rule = (AstRule){.label = label, .category = category,
            .projection = label ? category_projection(p, label->ground.sval, category) : NULL};
        p->rules[slot] = rule; ++p->rule_len;
    }
    return p->rules[slot];
}

static Atom *rule_category(AstProjection *p, AstRule *rule) {
    if (!rule->category_copy) rule->category_copy = atom_deep_copy(p->arena, rule->category);
    return rule->category_copy;
}

static Atom *rule_label(AstProjection *p, AstRule *rule) {
    if (!rule->label_copy) rule->label_copy = atom_deep_copy(p->arena, (Atom *)rule->label);
    return rule->label_copy;
}

static bool is_list_projection(const AstProjection *p, const Atom *projection) {
    return form(projection, p->forms.list_empty, 1u) || form(projection, p->forms.list_cons, 1u) ||
        form(projection, p->forms.list_singleton, 1u);
}

/* A source-spanned CST constructor: (CstRuleV1 LABEL LEFT RIGHT CHILD...). */
static bool is_rule_node(const AstProjection *p, const Atom *value) {
    return value && value->kind == ATOM_EXPR && value->expr.len >= 4u &&
        is_symbol(value->expr.elems[0], p->forms.rule) &&
        value->expr.elems[1] && value->expr.elems[1]->kind == ATOM_GROUNDED &&
        value->expr.elems[1]->ground.gkind == GV_STRING;
}

/* The list projection of a CST cell of `category`, or NULL when the cell is
 * not a list cell of that category, such as a coercion. */
static Atom *list_cell_projection(AstProjection *p, Atom *cell, Atom *category) {
    uint32_t left, right;
    if (!is_rule_node(p, cell) ||
        !span_ends(p, cell->expr.elems[2], cell->expr.elems[3], &left, &right)) return NULL;
    AstRule *rule = rule_of(p, cell->expr.elems[1], category);
    return rule && is_list_projection(p, rule->projection) ? rule->projection : NULL;
}

/* A text is a list of scalars, (bnf-v1:text-cons SCALAR REST). */
static bool same_text(const AstProjection *p, const Atom *left, const Atom *right) {
    for (; form(left, p->forms.text_cons, 2u) && form(right, p->forms.text_cons, 2u);
            left = left->expr.elems[2], right = right->expr.elems[2]) {
        const Atom *a = left->expr.elems[1], *b = right->expr.elems[1];
        if (!a || !b || a->kind != ATOM_GROUNDED || b->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT ||
            b->ground.gkind != GV_INT || a->ground.ival != b->ground.ival) return false;
    }
    return form(left, p->forms.text_nil, 0u) && form(right, p->forms.text_nil, 0u);
}

/* The copy of a text has one atom for each of the scalars that texts are mostly
 * made of. Anything else in its place is copied as it is. */
static Atom *text_copy(AstProjection *p, Atom *text) {
    uint32_t len = 0u;
    Atom *rest = text;
    for (; form(rest, p->forms.text_cons, 2u); rest = rest->expr.elems[2]) {
        Atom *scalar = rest->expr.elems[1];
        if (!scalar || scalar->kind != ATOM_GROUNDED || scalar->ground.gkind != GV_INT)
            return atom_deep_copy(p->arena, text);
        if (len == p->text_cap) {
            uint32_t cap = len ? len * 2u : 64u;
            Atom **grown = cap > len ? arena_alloc(&p->scratch, (size_t)cap * sizeof(*grown)) : NULL;
            if (!grown) return NULL;
            if (len) memcpy(grown, p->text, (size_t)len * sizeof(*grown));
            p->text = grown; p->text_cap = cap;
        }
        p->text[len++] = scalar;
    }
    if (!form(rest, p->forms.text_nil, 0u)) return atom_deep_copy(p->arena, text);
    if (!p->empty_text) {
        Atom *nil = word(p, AST_TEXT_NIL);
        p->empty_text = atom_expr(p->arena, &nil, 1u);
    }
    Atom *copy = p->empty_text;
    while (copy && len) {
        int64_t value = p->text[--len]->ground.ival;
        bool shared = value >= 0 && value < AST_SHARED_SCALARS;
        Atom *scalar = shared ? p->scalars[value] : NULL;
        if (!scalar) scalar = atom_int(p->arena, value);
        if (shared) p->scalars[value] = scalar;
        copy = scalar ? atom_expr3(p->arena, word(p, AST_TEXT_CONS), scalar, copy) : NULL;
    }
    return copy;
}

typedef struct {
    Atom *value, *category, *categories;
    AstRule *rule;
    Atom **inputs, **children;
    uint32_t depth, child_len, next;
    bool entered, list, list_tail;
} AstFrame;

static bool frame_push(AstProjection *p, AstFrame **frames, uint32_t *len,
                        uint32_t *capacity, Atom *value, Atom *category, uint32_t depth) {
    if (*len == *capacity) {
        uint32_t cap = *capacity ? *capacity * 2u : 32u;
        AstFrame *grown = cap > *capacity && (size_t)cap <= SIZE_MAX / sizeof(**frames)
            ? realloc(*frames, (size_t)cap * sizeof(**frames)) : NULL;
        if (!grown) return fail(p, "AST projection stack allocation failed");
        *frames = grown; *capacity = cap;
    }
    (*frames)[(*len)++] = (AstFrame){.value = value, .category = category, .depth = depth};
    return true;
}

/* Flatten only the right spine. Nested elements and non-list tails are
 * scheduled on the same projection stack as ordinary constructors. */
static bool list_inputs(AstProjection *p, AstFrame *frame) {
    if (!frame->rule->element_category) {
        const char *name = frame->category->ground.sval;
        size_t n = strlen(name);
        if (n < 3u || name[0] != '[' || name[n - 1u] != ']') return fail(p, "a list projection requires a list category");
        char *element_name = arena_alloc(&p->scratch, n - 1u);
        if (!element_name) return false;
        memcpy(element_name, name + 1u, n - 2u); element_name[n - 2u] = '\0';
        frame->rule->element_category = atom_string(&p->scratch, element_name);
    }
    Atom **items = NULL;
    uint32_t item_len = 0u, item_cap = 0u;
    Atom *projection = frame->rule->projection;
    for (Atom *cell = frame->value;;) {
        uint32_t child_len = (uint32_t)cell->expr.len - 4u;
        if (form(projection, p->forms.list_empty, 1u)) {
            if (child_len) return fail(p, "an empty list CST has retained children");
            break;
        }
        bool cons = form(projection, p->forms.list_cons, 1u);
        if (child_len != (cons ? 2u : 1u)) return fail(p, "list CST children disagree with their signature");
        if (item_cap - item_len < 2u) {
            uint32_t cap = item_cap ? item_cap * 2u : 16u;
            Atom **grown = cap > item_cap ? arena_alloc(&p->scratch, (size_t)cap * sizeof(*items)) : NULL;
            if (!grown) return fail(p, "AST list allocation failed");
            if (item_len) memcpy(grown, items, (size_t)item_len * sizeof(*items));
            items = grown; item_cap = cap;
        }
        items[item_len++] = cell->expr.elems[4];
        if (!cons) break;
        Atom *next = cell->expr.elems[5];
        Atom *next_projection = list_cell_projection(p, next, frame->category);
        if (!next_projection) {
            items[item_len++] = next;
            frame->list_tail = true;
            break;
        }
        if (!p->work) { p->incomplete = true; return fail(p, "labelled AST projection work or depth limit"); }
        --p->work;
        cell = next;
        projection = next_projection;
    }
    frame->inputs = items;
    frame->child_len = item_len;
    return true;
}

static bool enter_frame(AstProjection *p, AstFrame *frame, Atom **leaf) {
    Atom *value = frame->value, *category = frame->category;
    if (!p->work || frame->depth > p->depth_limit) {
        p->incomplete = true;
        return fail(p, "labelled AST projection work or depth limit");
    }
    if (!value || !category) return fail(p, "missing labelled AST projection value or category");
    --p->work;
    Atom *position = NULL;
    if (form(value, p->forms.position, 3u)) {
        position = atom_expr3(p->arena, word(p, AST_POSITION), atom_deep_copy(p->arena, value->expr.elems[1]),
                              atom_deep_copy(p->arena, value->expr.elems[2]));
        value = value->expr.elems[3];
    }
    if (form(value, p->forms.token, 7u)) {
        Atom *raw = value->expr.elems[2], *payload = value->expr.elems[3];
        AstRule *rule = rule_of(p, NULL, category);
        Atom *extent = span(p, value->expr.elems[4], value->expr.elems[5]);
        if (!extent) return fail(p, "token AST source span is invalid");
        if (!rule) return fail(p, "AST rule allocation failed");
        Atom *raw_copy = text_copy(p, raw);
        Atom *items[] = {word(p, AST_TOKEN), rule_category(p, rule), atom_deep_copy(p->arena, value->expr.elems[1]),
            same_text(p, payload, raw) ? raw_copy : text_copy(p, payload),
            position ? position : word(p, AST_NO_POSITION), extent, raw_copy};
        *leaf = atom_expr(p->arena, items, 7u);
        return *leaf != NULL;
    }
    if (!is_rule_node(p, value)) return fail(p, "labelled AST projection requires a source-spanned CST");
    uint32_t left, right;
    if (!span_ends(p, value->expr.elems[2], value->expr.elems[3], &left, &right))
        return fail(p, "constructor AST source span is invalid");
    AstRule *rule = rule_of(p, value->expr.elems[1], category);
    if (!rule) return fail(p, "AST rule allocation failed");
    Atom *projection = rule->projection;
    if (!projection) return fail(p, "CST constructor has no admitted category projection");
    frame->value = value; frame->rule = rule;
    frame->entered = true; frame->list = is_list_projection(p, projection);
    if (frame->list) {
        if (!list_inputs(p, frame)) return false;
    } else {
        frame->child_len = (uint32_t)value->expr.len - 4u;
        frame->inputs = value->expr.elems + 4u;
        frame->categories = form(projection, p->forms.constructor, 3u) ? projection->expr.elems[3] : NULL;
        if (!frame->categories && (!form(projection, p->forms.coercion, 1u) || frame->child_len != 1u))
            return fail(p, "a coercion CST must retain exactly one child");
    }
    frame->children = frame->child_len
        ? arena_alloc(&p->scratch, (size_t)frame->child_len * sizeof(*frame->children)) : NULL;
    return !frame->child_len || frame->children || fail(p, "AST child allocation failed");
}

static bool finish_frame(AstProjection *p, const AstFrame *frame, Atom **out) {
    if (!frame->list && form(frame->rule->projection, p->forms.coercion, 1u)) {
        *out = frame->children[0];
        return true;
    }
    if (!frame->list && !is_symbol(frame->categories, p->forms.nil))
        return fail(p, "constructor has too few retained CST children");
    Atom *list = word(p, AST_NIL);
    uint32_t child_len = frame->child_len;
    if (frame->list_tail) {
        Atom *tail = frame->children[--child_len];
        if (!tail || tail->kind != ATOM_EXPR || tail->expr.len != 4u ||
            !atom_is_symbol(tail->expr.elems[0], ast_words[AST_LIST]) ||
            !atom_eq(tail->expr.elems[1], frame->category))
            return fail(p, "a list tail has the wrong projected category");
        list = tail->expr.elems[3];
    }
    for (uint32_t i = child_len; i > 0u; --i)
        list = atom_expr3(p->arena, word(p, AST_CONS), frame->children[i - 1u], list);
    Atom *category = rule_category(p, frame->rule);
    Atom *extent = span(p, frame->value->expr.elems[2], frame->value->expr.elems[3]);
    if (frame->list) {
        Atom *items[] = {word(p, AST_LIST), category, extent, list};
        *out = atom_expr(p->arena, items, 4u);
    } else {
        Atom *items[] = {word(p, AST_NODE), category, rule_label(p, frame->rule), extent, list};
        *out = atom_expr(p->arena, items, 5u);
    }
    return *out != NULL;
}

static bool project(AstProjection *p, Atom *value, Atom *category,
                    uint32_t depth, Atom **out) {
    AstFrame *frames = NULL;
    uint32_t len = 0u, capacity = 0u;
    Atom *produced = NULL;
    bool ok = false;
    if (!frame_push(p, &frames, &len, &capacity, value, category, depth)) goto done;
    while (len) {
        AstFrame *frame = &frames[len - 1u];
        if (!frame->entered && !enter_frame(p, frame, &produced)) goto done;
        if (!produced && frame->next < frame->child_len) {
            uint32_t index = frame->next++;
            Atom *child_category = frame->category;
            if (frame->list) {
                if (!frame->list_tail || index + 1u != frame->child_len) child_category = frame->rule->element_category;
            } else if (frame->categories) {
                if (!form(frame->categories, p->forms.cons, 2u)) {
                    fail(p, "CST children disagree with their constructor signature"); goto done;
                }
                child_category = frame->categories->expr.elems[1];
                frame->categories = frame->categories->expr.elems[2];
            }
            if (frame->depth == UINT32_MAX) {
                p->incomplete = true; fail(p, "labelled AST projection work or depth limit"); goto done;
            }
            if (!frame_push(p, &frames, &len, &capacity,
                    frame->inputs[index], child_category, frame->depth + 1u)) goto done;
            continue;
        }
        if (!produced && !finish_frame(p, frame, &produced)) goto done;
        --len;
        if (len) {
            AstFrame *parent = &frames[len - 1u];
            parent->children[parent->next - 1u] = produced;
            produced = NULL;
        }
    }
    *out = produced;
    ok = produced != NULL;
done:
    free(frames);
    return ok;
}

static bool token_ast_project(
    Arena *arena, const CettaParserTokenProfileV1 *profile,
    const CettaLdTextV1 *start_category,
    const CettaLpNativeUtf8ScalarView *source, Atom *cst,
    uint32_t depth_limit, uint32_t work_limit, Atom **out,
    char *error, size_t error_size, bool owned, CettaParserTokenAstOutcomeV1 *outcome) {
    AstProjection p = {.arena = arena, .profile = profile, .source = source,
        .depth_limit = depth_limit, .work = work_limit, .error = error, .error_size = error_size};
    if (outcome) *outcome = CETTA_PARSER_TOKEN_AST_INVALID_V1;
    if (error && error_size) error[0] = '\0';
    if (!arena || !profile || !start_category || !source || !cst || !out ||
        (!owned && !cetta_lp_native_utf8_scalar_view_validate(source, error, error_size)))
        return fail(&p, "bad labelled AST projection arguments");
    Atom *category = cetta_parser_token_category_v1_normalize(arena, start_category);
    if (!category) return fail(&p, "AST start category is not a normalized textual category");
    Atom *candidate = NULL;
    p.forms = ast_forms();
    arena_init_detached(&p.scratch);
    bool projected = project(&p, cst, category, 0u, &candidate);
    arena_free(&p.scratch);
    if (!projected) {
        if (outcome && p.incomplete) *outcome = CETTA_PARSER_TOKEN_AST_INCOMPLETE_V1;
        return false;
    }
    *out = candidate;
    if (outcome) *outcome = CETTA_PARSER_TOKEN_AST_COMPLETED_V1;
    return true;
}

bool cetta_parser_token_ast_v1_project(
    Arena *arena, const CettaParserTokenProfileV1 *profile,
    const CettaLdTextV1 *start_category,
    const CettaLpNativeUtf8ScalarView *source, Atom *cst,
    uint32_t depth_limit, uint32_t work_limit, Atom **out,
    char *error, size_t error_size) {
    return token_ast_project(arena, profile, start_category, source, cst,
        depth_limit, work_limit, out, error, error_size, false, NULL);
}

bool cetta_parser_token_ast_v1_project_owned(
    Arena *arena, const CettaParserTokenProfileV1 *profile,
    const CettaLdTextV1 *start_category,
    const CettaLpNativeUtf8ScalarView *source, Atom *cst,
    uint32_t depth_limit, uint32_t work_limit, Atom **out,
    char *error, size_t error_size) {
    return token_ast_project(arena, profile, start_category, source, cst,
        depth_limit, work_limit, out, error, error_size, true, NULL);
}

bool cetta_parser_token_ast_v1_project_owned_outcome(
    Arena *arena, const CettaParserTokenProfileV1 *profile,
    const CettaLdTextV1 *start_category, const CettaLpNativeUtf8ScalarView *source,
    Atom *cst, uint32_t depth_limit, uint32_t work_limit, Atom **out,
    CettaParserTokenAstOutcomeV1 *outcome, char *error, size_t error_size) {
    return token_ast_project(arena, profile, start_category, source, cst,
        depth_limit, work_limit, out, error, error_size, true, outcome);
}
