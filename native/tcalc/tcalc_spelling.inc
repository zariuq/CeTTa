/* Display information for an occurrence of a binding term.
 *
 * A spelling is an immutable tree with the same ports as the underlying
 * expression. Equal subterms in different ports can have different names.
 * Its children are offsets into the same storage, so neither term
 * compaction nor a growing name table moves a reference. Index zero
 * stands for a subtree without labels. Labels only serve the display, so
 * the functions that call themselves once a level stop at TC_RULE_DEPTH, and
 * what stands deeper is written with indices. */
TcSpelling tc_spelling(const TcTerms *terms, TcTerm term) {
    return term < terms->spelling_cap ? terms->spelling[term] : 0;
}

TcSpelling tc_spell_child(const TcTerms *terms, TcSpelling parent, uint32_t position) {
    return parent && position < terms->labels[parent] ? terms->labels[parent + 2 + position] : 0;
}

void tc_remember_spelling(TcTerms *terms, TcTerm term, TcSpelling spelling) {
    if (!term || !spelling || tc_spelling(terms, term)) return;
    if (term >= terms->spelling_cap) {
        size_t old = terms->spelling_cap;
        uint32_t *index = grow_work(terms->spelling, &terms->spelling_cap, (size_t)term + 1, sizeof *index);
        if (!index) { terms->failed = true; return; }
        memset(index + old, 0, (terms->spelling_cap - old) * sizeof *index);
        terms->spelling = index;
    }
    terms->spelling[term] = spelling;
}

static TcSpelling spell_ports(TcTerms *terms, TcTerm term, uint32_t name,
                              const char *label, size_t length, const TcSpelling *children, uint32_t count) {
    if (terms->failed) return 0;
    if (!length && !name) {
        uint32_t i = 0;
        while (i < count && !children[i]) ++i;
        if (i == count) return 0;
    }
    if (!terms->labels_len) terms->labels_len = 1;
    size_t from = terms->labels_len;
    size_t words = length ? length / sizeof(uint32_t) + 1 : 0;
    if (from + (uint64_t)count + 2 + words > UINT32_MAX) { terms->failed = true; return 0; }
    size_t end = from + 2 + count + words;
    uint32_t *arena = grow_work(terms->labels, &terms->labels_cap, end, sizeof *arena);
    if (!arena) { terms->failed = true; return 0; }
    terms->labels = arena;
    terms->labels_len = end;
    arena[from] = count;
    if (length) {
        /* A copied label must be addressed after any arena growth. */
        if (!label) label = (const char *)(arena + name);
        name = (uint32_t)(from + 2 + count);
        arena[end - 1] = 0;
        memcpy(arena + name, label, length);
    }
    arena[from + 1] = name;
    if (count) memcpy(arena + from + 2, children, count * sizeof(*children));
    tc_remember_spelling(terms, term, (TcSpelling)from);
    return (TcSpelling)from;
}

TcSpelling tc_spell(TcTerms *terms, TcTerm term, const char *label, size_t length,
                    const TcSpelling *children, uint32_t count) {
    return spell_ports(terms, term, 0, label, length, children, count);
}

/* Occurrences, including equal members of a bag, retain independent
 * spellings. A list is persistent. Reusing the semantic state never
 * changes the spelling of an earlier state on the same path. */
TcSpelling tc_spell_cons(TcTerms *terms, TcSpelling list, uint32_t key, TcSpelling value) {
    if (!terms->labels_len) terms->labels_len = 1;
    size_t i = terms->labels_len;
    if (i > UINT32_MAX - 3) { terms->failed = true; return 0; }
    uint32_t *arena = grow_work(terms->labels, &terms->labels_cap, i + 3, sizeof *arena);
    if (!arena) { terms->failed = true; return 0; }
    terms->labels = arena;
    terms->labels_len += 3;
    arena[i] = list;
    arena[i + 1] = key;
    arena[i + 2] = value;
    return (TcSpelling)i;
}

static uint32_t find_spelling(const TcTerms *terms, TcSpelling list, uint32_t key, uint32_t copy) {
    for (uint32_t p = list; p; p = terms->labels[p])
        if (terms->labels[p + 1] == key && !copy--) return p;
    return 0;
}

TcSpelling tc_spell_get(const TcTerms *terms, TcSpelling list, uint32_t key, uint32_t copy,
                        TcSpelling fallback) {
    uint32_t p = find_spelling(terms, list, key, copy);
    return p ? terms->labels[p + 2] : fallback;
}

TcSpelling tc_spell_remove(TcTerms *terms, TcSpelling list, const uint64_t *gone, size_t count) {
    if (!list || !count) return list;
    size_t n = 0;
    for (size_t i = 0; i < count; ++i)
        if (tc_has_binding(terms, (TcTerm)gone[i])) ++n;
    if (!n) return list;
    uint32_t *leaving = calloc(n, sizeof *leaving);
    if (!leaving) { terms->failed = true; return 0; }
    size_t found = 0;
    for (size_t i = 0; i < count; ++i) {
        uint32_t at = find_spelling(terms, list, (TcTerm)gone[i], (uint32_t)(gone[i] >> 32));
        if (at) leaving[found++] = at;
    }
    TcSpelling result = list;
    if (found) {
        uint32_t previous = 0;
        result = 0;
        for (uint32_t p = list; p; p = terms->labels[p]) {
            size_t i = 0;
            while (i < found && leaving[i] != p) ++i;
            if (i < found) continue;
            uint32_t next = tc_spell_cons(terms, 0, terms->labels[p + 1], terms->labels[p + 2]);
            if (!next) break;
            if (previous) terms->labels[previous] = next;
            else result = next;
            previous = next;
        }
    }
    free(leaving);
    return result;
}

typedef struct PrintScope {
    const struct PrintScope *outer;
    const char *label;
    size_t length;
} PrintScope;

static const PrintScope *printed_name(const PrintScope *scope, uint32_t index) {
    while (scope && index) { scope = scope->outer; --index; }
    return scope && scope->length ? scope : NULL;
}

/* The spellings LABEL, LABEL_1, LABEL_2, ... of a binder that its body
 * already uses, by number, those from LIMIT on left out. */
typedef struct {
    const char *label;
    size_t length;
    const PrintScope *outside;
    uint64_t *used;
    uint32_t limit;
    bool deep;  /* the body nests too deep to know them all */
} PrintedNames;

static void use_printed_name(PrintedNames *names, const char *text, size_t length) {
    if (length < names->length || memcmp(text, names->label, names->length)) return;
    uint64_t number = 0;
    size_t at = names->length;
    if (length > at) {
        if (length < at + 2 || text[at] != '_' || text[at + 1] == '0') return;
        for (at += 1; at < length && number < names->limit; ++at) {
            if (text[at] < '0' || text[at] > '9') return;
            number = 10 * number + (uint64_t)(text[at] - '0');
        }
    }
    if (number < names->limit) names->used[number / 64] |= UINT64_C(1) << (number % 64);
}

/* Shadowing is harmless until the body needs to refer to the older
 * binding. A free symbol of the same spelling must also stay free.
 * What a body has too deep inside is not looked at. */
static void find_printed_names(const TcTerms *terms, TcTerm term, uint32_t depth, uint32_t level, PrintedNames *names) {
    if (level == TC_RULE_DEPTH) { names->deep = true; return; }
    if (tc_kind(terms, term) == TC_SYMBOL) {
        size_t length;
        const char *text = tc_bytes(terms, term, &length);
        use_printed_name(names, text, length);
        return;
    }
    TcBinderTag tag = tc_binder_tag(terms, term);
    if (tag == TC_BINDER_INDEX) {
        uint32_t index = tc_index(terms, tc_item(terms, term, 1));
        const PrintScope *name = index > depth ? printed_name(names->outside, index - depth - 1) : NULL;
        if (name) use_printed_name(names, name->label, name->length);
    } else if (tag == TC_BINDER_LAMBDA) {
        find_printed_names(terms, tc_item(terms, term, 1), depth + 1, level + 1, names);
    } else {
        for (uint32_t i = 0; i < tc_length(terms, term); ++i)
            find_printed_names(terms, tc_item(terms, term, i), depth, level + 1, names);
    }
}

/* The number of the first spelling that the body does not use: 0 is the
 * label itself. A second look follows only when every spelling below the
 * limit is in use, so its cost is that of the names it found. */
static bool free_printed_name(const TcTerms *terms, TcTerm body, const PrintScope *outside,
                              const char *label, size_t length, uint32_t level, uint32_t *number) {
    uint64_t few[1] = {0}, *used = few;
    for (uint32_t limit = 64;; limit *= 8) {
        PrintedNames names = {label, length, outside, used, limit, false};
        find_printed_names(terms, body, 0, level, &names);
        uint32_t i = 0;
        while (i < limit && (used[i / 64] >> (i % 64)) & 1) ++i;
        if (used != few) free(used);
        *number = i;
        if (names.deep) return false;
        if (i < limit) return true;
        used = limit <= UINT32_MAX / 8 ? calloc(limit / 8, sizeof *used) : NULL;
        if (!used) return false;
    }
}

static void print_under(const TcTerms *terms, TcTerm term, TcSpelling spelling,
                        const PrintScope *outer, uint32_t level, FILE *out) {
    TcBinderTag tag = tc_binder_tag(terms, term);
    if (level == TC_RULE_DEPTH) {
        tc_print(terms, term, out);
    } else if (tag == TC_BINDER_INDEX) {
        const PrintScope *name = printed_name(outer, tc_index(terms, tc_item(terms, term, 1)));
        if (name) fwrite(name->label, 1, name->length, out);
        else tc_print(terms, term, out);
    } else if (tag == TC_BINDER_LAMBDA) {
        TcTerm body = tc_item(terms, term, 1);
        uint32_t offset = spelling ? terms->labels[spelling + 1] : 0;
        /* A derived abstraction can have no surviving source label.
         * Named syntax is valid under every native-binder declaration. */
        const char *head = offset ? (const char *)(terms->labels + offset) : "v.";
        size_t n = strlen(head);
        size_t length = n && head[n - 1] == '.' ? n - 1 : 0;
        char *fresh = NULL;
        uint32_t number = 0;
        bool found = !length || free_printed_name(terms, body, outer, head, length, level, &number);
        if (!found || number) {
            fresh = found ? malloc(length + 12) : NULL;
            if (fresh) {
                memcpy(fresh, head, length);
                snprintf(fresh + length, 12, "_%u", number);
                length = strlen(fresh);
            } else {
                head = "lam";
                length = 0;
            }
        }
        PrintScope scope = {outer,fresh ? fresh : head,length};
        fprintf(out, "(%s%s ", scope.label, fresh ? "." : "");
        print_under(terms, body, tc_spell_child(terms, spelling, 1), &scope, level + 1, out);
        fputc(')', out);
        free(fresh);
    } else if (tag == TC_BINDER_NAME || tag == TC_BINDER_BUILD_FRESH ||
               !tc_has_binding(terms, term) || !tc_length(terms, term)) {
        tc_print(terms, term, out);
    } else {
        fputc('(', out);
        if (tc_tuple_escape(terms, term)) fputs("@tuple ", out);
        for (uint32_t i = 0; i < tc_length(terms, term); ++i) {
            if (i) fputc(' ', out);
            TcTerm child = tc_item(terms, term, i);
            TcSpelling view = tc_spell_child(terms, spelling, i);
            print_under(terms, child, view, outer, level + 1, out);
        }
        fputc(')', out);
    }
}

void tc_print_spelling(const TcTerms *terms, TcTerm term, TcSpelling spelling, FILE *out) {
    if (terms->spelling) print_under(terms, term, spelling, NULL, 0, out);
    else tc_print(terms, term, out);
}
/* Transport names along a completed substitution. The supplied result
 * fixes every constructor, binder and index. These visits only choose
 * the spelling of an existing abstraction. */
typedef struct NameBindings NameBindings;
typedef struct NameOrigin {
    TcTerm term;
    TcSpelling spelling;
    const NameBindings *scope;
    const TcDisplayBindings *locals;
} NameOrigin;

struct DisplayArgs;
static TcSpelling residual_names(TcTerms *terms, NameOrigin origin, const struct DisplayArgs *args,
                                 TcTerm result, uint32_t level);

static uint32_t spelling_name(const TcTerms *terms, TcSpelling spelling) {
    return spelling ? terms->labels[spelling + 1] : 0;
}

/* Every binder position is a separate parameter of a shared call,
 * even when two positions came from the very same occurrence. Its
 * identity is the offset of its name, independent of the text there.
 * Rule-introduced labels lie outside this finite substitution. */
static TcSpelling transform_names(TcTerms *terms, TcTerm source, TcSpelling shape, const TcTermMemo *replace,
                                  uint32_t level) {
    if (level == TC_RULE_DEPTH || (source ? !tc_has_binding(terms, source) : !shape)) return 0;
    uint32_t n = source ? tc_length(terms, source) : terms->labels[shape];
    uint32_t name = spelling_name(terms, shape);
    TcSpelling small[8] = {0};
    TcSpelling *children = n <= 8 ? small : calloc(n, sizeof *children);
    if (!children) { terms->failed = true; return 0; }
    bool changed = false;
    for (uint32_t i = 0; i < n; ++i) {
        TcSpelling before = tc_spell_child(terms, shape, i);
        children[i] = transform_names(terms, source ? tc_item(terms, source, i) : 0, before, replace, level + 1);
        changed |= children[i] != before;
    }
    TcSpelling result = shape;
    if (!replace && !name && tc_binder_tag(terms, source) == TC_BINDER_LAMBDA) {
        result = spell_ports(terms, 0, 0, "v.", 2, children, n);
    } else if (name && !replace) {
        size_t length = strlen((const char *)(terms->labels + name));
        result = spell_ports(terms, 0, name, NULL, length, children, n);
    } else {
        TcTerm next = name ? tc_memo_get(replace, name) : 0;
        if (next) { changed |= next-1 != name; name = next-1; }
        if (changed) result = spell_ports(terms, 0, name, NULL, 0, children, n);
    }
    if (children != small) free(children);
    return result;
}

TcSpelling tc_spelling_parameters(TcTerms *terms, TcTerm source, TcSpelling names) {
    return terms->spelling ? transform_names(terms, source, names, NULL, 0) : 0;
}

static void bind_names(const TcTerms *terms, TcSpelling formal, TcSpelling actual, TcTermMemo *map, uint32_t level) {
    if (!formal || formal == actual || level == TC_RULE_DEPTH) return;
    uint32_t name = spelling_name(terms, formal);
    if (name) tc_memo_put(map, name, spelling_name(terms, actual) + 1);
    for (uint32_t i = 0; i < terms->labels[formal]; ++i)
        bind_names(terms, tc_spell_child(terms, formal, i), tc_spell_child(terms, actual, i), map, level + 1);
}

TcSpelling tc_spelling_instance(TcTerms *terms, TcSpelling formal, TcSpelling actual, TcSpelling result) {
    if (!result || !formal || formal == actual) return result;
    if (result == formal) return actual;
    TcTermMemo names = {0};
    bind_names(terms, formal, actual, &names, 0);
    TcSpelling view = transform_names(terms, 0, result, &names, 0);
    free(names.slots);
    return view;
}

typedef struct CaptureNames { uint32_t label; const struct CaptureNames *outer; } CaptureNames;

/* Each fresh slot stands for one opening of a binder. Its trailing
 * entry records the label seen on opening, for a later abstraction. */
static NameOrigin *opening(const TcTerms *terms, const TcDisplayBindings *slots, TcTerm arg) {
    if (!slots || tc_binder_tag(terms, arg) != TC_BINDER_BUILD_FRESH) return NULL;
    uint32_t i = tc_index(terms, tc_item(terms, arg, 1));
    return i < slots->fresh ? &slots->entry[(size_t)slots->size + i] : NULL;
}

/* The call table has already matched this application. Invert the
 * same spine, which may contain both indices and opened names. */
static TcTerm captured_origin(TcTerms *terms, const TcDisplayBindings *slots, TcTerm pattern, TcTerm value) {
    uint32_t n = tc_length(terms, pattern) - 2;
    if (!n) return value;
    uint32_t small[16] = {0};
    uint32_t *spine = n <= 8 ? small : calloc(n, 2 * sizeof *spine);
    if (!spine) { terms->failed = true; return 0; }
    TcTerm *names = spine + n;
    for (uint32_t j = 0; j < n; ++j) {
        TcTerm arg = tc_item(terms, pattern, 2+j);
        uint32_t index = tc_index(terms, tc_item(terms, arg, 1));
        if (tc_binder_tag(terms, arg) == TC_BINDER_INDEX) spine[j] = index;
        else {
            TcTerm name = tc_integer(terms, (int64_t)slots->first_name + index);
            names[j] = tc_binding_form(terms, TC_BINDER_NAME, &name, 1);
        }
    }
    TcTerm body = capture(terms, names, spine, n, value, NULL);
    if (spine != small) free(spine);
    return body;
}

static void capture_labels(TcTerms *terms, TcDisplayBindings *slots, TcTerm pattern,
                           TcTerm value, TcSpelling spelling, const CaptureNames *scope) {
    if (tc_kind(terms, pattern) == TC_LOCAL) {
        uint32_t slot = tc_index(terms, pattern);
        if (slot < slots->size && !slots->entry[slot].term && !slots->entry[slot].spelling)
            slots->entry[slot] = (NameOrigin){.term=value,.spelling=spelling};
        return;
    }
    if (tc_ground(terms, pattern)) return;
    uint32_t n = tc_length(terms, pattern);
    TcBinderTag kind = tc_binder_tag(terms, pattern);
    if (kind == TC_BINDER_TEXT && n == 2) {
        capture_labels(terms, slots, tc_item(terms, pattern, 1), value, spelling, scope);
        return;
    }
    if (kind == TC_BINDER_APPLY && n >= 2 && tc_kind(terms, tc_item(terms, pattern, 1)) == TC_LOCAL) {
        /* The stored solution abstracts the arguments of a pattern in
         * spine order. Their labels come from the matched term. */
        uint32_t slot = tc_index(terms, tc_item(terms, pattern, 1));
        if (slot >= slots->size || slots->entry[slot].term || slots->entry[slot].spelling) return;
        for (uint32_t i = n; i > 2; --i) {
            TcTerm arg = tc_item(terms, pattern, i - 1);
            NameOrigin *fresh = opening(terms, slots, arg);
            uint32_t label;
            if (fresh) label = spelling_name(terms, fresh->spelling);
            else {
                if (tc_binder_tag(terms, arg) != TC_BINDER_INDEX) return;
                uint32_t index = tc_index(terms, tc_item(terms, arg, 1));
                const CaptureNames *owner = scope;
                while (owner && index--) owner = owner->outer;
                if (!owner) return;
                label = owner->label;
            }
            TcSpelling pair[] = {0,spelling};
            spelling = spell_ports(terms, 0, label, NULL, 0, pair, 2);
        }
        slots->entry[slot].spelling = spelling;
        if (slots->abstract) slots->entry[slot].term = captured_origin(terms, slots, pattern, value);
        return;
    }
    if (n != tc_length(terms, value)) return;
    CaptureNames inner = {spelling_name(terms, spelling),scope};
    for (uint32_t i = 0; i < n; ++i)
        capture_labels(terms, slots, tc_item(terms, pattern, i), tc_item(terms, value, i),
                       tc_spell_child(terms, spelling, i), kind == TC_BINDER_LAMBDA ? &inner : scope);
}

TcSpelling tc_spell_like(TcTerms *terms, TcTerm target, TcSpelling spelling,
                                   const TcSpelling *children, uint32_t n) {
    if (spelling && n == terms->labels[spelling] &&
        !memcmp(children, terms->labels + spelling + 2, n * sizeof *children)) {
        tc_remember_spelling(terms, target, spelling);
        return spelling;
    }
    return spell_ports(terms, target, spelling_name(terms, spelling), NULL, 0, children, n);
}

static TcSpelling fill_labels(TcTerms *terms, const TcDisplayBindings *slots, TcTerm pattern,
                              TcSpelling style, TcTerm result) {
    if (!tc_has_binding(terms, result)) return 0;
    if (tc_kind(terms, pattern) == TC_LOCAL) {
        uint32_t slot = tc_index(terms, pattern);
        if (slot < slots->size && slots->entry[slot].term)
            return residual_names(terms, slots->entry[slot], NULL, result, 0);
        if (slot < slots->size && slots->entry[slot].spelling) return slots->entry[slot].spelling;
    }
    if (pattern == result) return style;
    uint32_t n = tc_length(terms, pattern);
    if (!n || n != tc_length(terms, result)) return tc_spelling(terms, result);
    TcSpelling *fields = calloc(n, sizeof *fields);
    if (!fields) { terms->failed = true; return 0; }
    for (uint32_t i = 0; i < n; ++i)
        fields[i] = fill_labels(terms, slots, tc_item(terms, pattern, i), tc_spell_child(terms, style, i),
                                tc_item(terms, result, i));
    TcSpelling out = tc_spell_like(terms, result, style, fields, n);
    free(fields);
    return out;
}

/* A binder in the made term can come from the function or from a
 * supplied argument. Follow that occurrence in the uncontracted term.
 * An empty binding slot represents an abstraction retained in the result. */
struct NameBindings { NameOrigin value; const NameBindings *outer; };
typedef struct DisplayArgs {
    NameOrigin application;
    uint32_t at;
    const struct DisplayArgs *more;
} DisplayArgs;

static NameOrigin child_origin(const TcTerms *terms, NameOrigin parent, uint32_t position) {
    return (NameOrigin){tc_item(terms, parent.term, position),
                        tc_spell_child(terms, parent.spelling, position),parent.scope,parent.locals};
}

static const DisplayArgs *next_argument(const TcTerms *terms, DisplayArgs *args) {
    return ++args->at < tc_length(terms, args->application.term) ? args : args->more;
}

static TcSpelling residual_names(TcTerms *terms, NameOrigin origin, const DisplayArgs *args, TcTerm result,
                                 uint32_t level) {
    if (level == TC_RULE_DEPTH || !tc_has_binding(terms, result)) return 0;
    if (!args && !origin.scope && origin.term == result) return origin.spelling;
    if (origin.locals && tc_kind(terms, origin.term) == TC_LOCAL) {
        uint32_t slot = tc_index(terms, origin.term);
        if (slot >= origin.locals->size) return 0;
        NameOrigin binding = origin.locals->entry[slot];
        return binding.term ? residual_names(terms, binding, args, result, level + 1) : binding.spelling;
    }
    TcBinderTag tag = tc_binder_tag(terms, origin.term);
    if (tag == TC_BINDER_INDEX) {
        const NameBindings *scope = origin.scope;
        uint32_t i = tc_index(terms, tc_item(terms, origin.term, 1));
        while (scope && i--) scope = scope->outer;
        if (scope && scope->value.term) return residual_names(terms, scope->value, args, result, level + 1);
    }
    uint32_t n = tc_length(terms, origin.term);
    if (tag == TC_BINDER_TEXT && n == 2)
        return residual_names(terms, child_origin(terms, origin, 1), args, result, level + 1);
    if (tag == TC_BINDER_APPLY && n >= 2) {
        DisplayArgs more = {origin,2,args};
        return residual_names(terms, child_origin(terms, origin, 1), n > 2 ? &more : args, result, level + 1);
    }
    if (tag == TC_BINDER_LAMBDA && n == 2 && args) {
        DisplayArgs pending = *args;
        NameBindings substituted = {child_origin(terms, args->application, args->at), origin.scope};
        NameOrigin *slot = opening(terms, substituted.value.locals, substituted.value.term);
        if (slot && !slot->spelling) slot->spelling = origin.spelling;
        NameOrigin body = child_origin(terms, origin, 1);
        body.scope = &substituted;
        return residual_names(terms, body, next_argument(terms, &pending), result, level + 1);
    }
    uint32_t count = tc_length(terms, result);
    if (!count || (args ? tc_binder_tag(terms, result) != TC_BINDER_APPLY || count < 2 : n != count))
        return tc_spelling(terms, result);
    TcSpelling *fields = calloc(count, sizeof *fields);
    if (!fields) { terms->failed = true; return 0; }
    if (args) {
        fields[1] = residual_names(terms, origin, NULL, tc_item(terms, result, 1), level + 1);
        DisplayArgs pending;
        for (uint32_t i = 2; i < count && args; ++i) {
            NameOrigin child = child_origin(terms, args->application, args->at);
            fields[i] = residual_names(terms, child, NULL, tc_item(terms, result, i), level + 1);
            pending = *args;
            args = next_argument(terms, &pending);
        }
    } else {
        NameBindings retained = {{0},origin.scope};
        for (uint32_t i = 0; i < n; ++i) {
            NameOrigin child = child_origin(terms, origin, i);
            if (tag == TC_BINDER_LAMBDA && i == 1) child.scope = &retained;
            fields[i] = residual_names(terms, child, NULL, tc_item(terms, result, i), level + 1);
        }
    }
    TcSpelling spelling = tc_spell_like(terms, result, args ? 0 : origin.spelling, fields, count);
    free(fields);
    return spelling;
}

bool tc_display_bindings(TcDisplayBindings *bindings, uint32_t size, uint32_t first_name, uint32_t fresh) {
    *bindings = (TcDisplayBindings){.size = size, .abstract = true, .first_name = first_name, .fresh = fresh};
    size_t count = (size_t)size + fresh;
    if (count < size) return false;
    if (count) bindings->entry = calloc(count, sizeof *bindings->entry);
    return !count || bindings->entry;
}

void tc_display_local(TcDisplayBindings *bindings, uint32_t slot, TcTerm value, TcSpelling spelling) {
    if (slot < bindings->size) bindings->entry[slot] = (NameOrigin){.term=value,.spelling=spelling};
}

void tc_display_bind(TcTerms *terms, TcDisplayBindings *bindings, TcTerm pattern, TcTerm actual,
                     TcSpelling spelling) {
    if (pattern && actual) capture_labels(terms, bindings, pattern, actual, spelling, NULL);
}

TcSpelling tc_display_instance(TcTerms *terms, const TcDisplayBindings *bindings, TcTerm pattern,
                               TcSpelling names, TcTerm actual) {
    if (!pattern || !actual) return 0;
    NameOrigin origin = {.term = pattern, .spelling = names, .locals = bindings};
    return residual_names(terms, origin, NULL, actual, 0);
}

/* A lifted template has no names for the surrounding binders. Borrow
 * them from the selected occurrence, retaining the template's names
 * inside. Different copies of one term can carry different spellings. */
static TcSpelling surrounding_names(TcTerms *t, TcTerm pattern, TcSpelling source,
                                    TcSpelling inner, uint32_t count) {
    typedef struct { TcTerm wrapper, binder; TcSpelling label, name; } Layer;
    Layer *layers = calloc(count, sizeof(*layers));
    if (!layers) { t->failed = true; return 0; }
    for (uint32_t j = 0; j < count; ++j) {
        TcTerm lambda = tc_item(t, pattern, 2);
        TcSpelling name = tc_spell_child(t, source, 2);
        layers[j] = (Layer){pattern, lambda, source, name};
        pattern = tc_item(t, lambda, 1);
        source = tc_spell_child(t, name, 1);
    }
    while (count) {
        Layer row = layers[--count];
        inner = tc_spell_plug(t, row.name, 1, row.binder, inner);
        inner = tc_spell_plug(t, row.label, 2, row.wrapper, inner);
    }
    free(layers);
    return inner;
}

TcSpelling tc_product_spelling(TcTerms *terms, const TcTerm *patterns, const uint64_t *selection,
                               uint32_t count, uint32_t locals, TcSpelling state, TcTerm pattern,
                               TcSpelling spelling, TcTerm closed, TcTerm made, TcSpelling ports,
                               uint32_t surrounding) {
    if (!terms->spelling || !tc_has_binding(terms, made)) return 0;
    TcDisplayBindings slots = {.size = locals, .entry = locals ? calloc(locals, sizeof *slots.entry) : NULL};
    if (locals && !slots.entry) { terms->failed = true; return 0; }
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm value = (TcTerm)selection[i];
        uint32_t copy = (uint32_t)(selection[i] >> 32);
        TcSpelling view = ports ? tc_spell_get(terms, ports, i, 0, 0) :
            tc_spell_get(terms, state, value, copy, tc_spelling(terms, value));
        if (surrounding && !i) spelling = surrounding_names(terms, pattern, view, spelling, surrounding);
        capture_labels(terms, &slots, patterns[i], value, view, NULL);
    }
    TcSpelling raw = fill_labels(terms, &slots, pattern, spelling, closed);
    free(slots.entry);
    TcSpelling result = residual_names(terms, (NameOrigin){.term=closed,.spelling=raw}, NULL, made, 0);
    const TcProductObserver *observer = terms->product_observer;
    if (observer && !terms->failed) observer->observe(observer->context, terms, made, result);
    return result;
}

/* Carry the annotation of the outer expression and replace only the
 * selected port. This is the action of a one-hole context on names. */
TcSpelling tc_spell_plug(TcTerms *terms, TcSpelling parent, uint32_t place, TcTerm result,
                         TcSpelling child) {
    if (!terms->spelling || !tc_has_binding(terms, result)) return 0;
    uint32_t n = tc_length(terms, result);
    if (!n || place >= n) return tc_spelling(terms, result);
    TcSpelling *fields = calloc(n, sizeof *fields);
    if (!fields) { terms->failed = true; return 0; }
    for (uint32_t i = 0; i < n; ++i)
        fields[i] = i == place ? child : tc_spell_child(terms, parent, i);
    TcSpelling out = tc_spell_like(terms, result, parent, fields, n);
    free(fields);
    return out;
}
