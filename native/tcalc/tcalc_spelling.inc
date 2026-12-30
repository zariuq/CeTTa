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
    TcSpellingWrites *writes = terms->question_spellings;
    if (writes) {
        TcTerm *slots = grow_work(writes->slots, &writes->capacity,
                                  writes->used + 1, sizeof *slots);
        if (!slots) { terms->failed = true; return; }
        writes->slots = slots;
        slots[writes->used++] = term;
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

/* Renumbering unknowns changes the keys of whole atoms, including
 * suspended continuations. Transfer occurrence labels simultaneously,
 * since two keys can exchange places. Keep equal copies in their order. */
TcSpelling tc_spell_renumber(TcTerms *terms, TcSpelling list, const TcTerm *before,
                             const uint32_t *order, const TcTerm *after, uint32_t count) {
    TcTermMemo moved = {0};
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm old = before[order[i]];
        if (old != after[i] && tc_has_binding(terms, old) && !tc_memo_put(&moved, old, after[i])) {
            terms->failed = true;
            free(moved.slots);
            return 0;
        }
    }
    if (!moved.used) return list;
    TcSpelling result = 0, last = 0;
    for (TcSpelling p = list; p; p = terms->labels[p]) {
        TcTerm old = terms->labels[p + 1], key = tc_memo_get(&moved, old);
        TcSpelling next = tc_spell_cons(terms, 0, key ? key : old, terms->labels[p + 2]);
        if (!next) break;
        if (last) terms->labels[last] = next;
        else result = next;
        last = next;
    }
    free(moved.slots);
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
            if (!i && tc_length(terms, term) == 2 && tc_escape_head(terms, child)) fputc('\\', out);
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

/* A term can be reused with different binder names at each occurrence.
 * Compare the name's arena offset and every child spelling. Equal text
 * alone cannot identify a binder parameter of a shared call. */
static bool same_spelling_ports(const TcTerms *terms, TcSpelling shape, const TcSpelling *children, uint32_t n) {
    return shape && n == terms->labels[shape] &&
           (!n || !memcmp(children, terms->labels + shape + 2, n * sizeof *children));
}

TcSpelling tc_spell_like(TcTerms *terms, TcTerm target, TcSpelling spelling,
                         const TcSpelling *children, uint32_t n) {
    if (same_spelling_ports(terms, spelling, children, n)) {
        tc_remember_spelling(terms, target, spelling);
        return spelling;
    }
    uint32_t name = spelling_name(terms, spelling);
    TcSpelling known = tc_spelling(terms, target);
    if (known && known != spelling && spelling_name(terms, known) == name &&
        same_spelling_ports(terms, known, children, n))
        return known;
    return spell_ports(terms, target, name, NULL, 0, children, n);
}

static TcNormEntry spelling_norm_for(const TcTerms *terms, TcTerm head) {
    if (terms->quote_head && terms->drop_head && (head == terms->quote_head || head == terms->drop_head))
        return (TcNormEntry){.head = head, .norm_kind = TC_NORM_CANCEL,
            .aux = head == terms->quote_head ? terms->drop_head : terms->quote_head};
    for (uint32_t i = 0; i < terms->norm_count; ++i) {
        TcNormEntry e = tc_norm_entry_at(terms, i);
        if (e.head == head) return e;
    }
    return (TcNormEntry){0};
}

static bool spelling_sort_pairs(const TcTerms *terms, TcTerm *items, TcSpelling *sps, uint32_t n) {
    if (n <= 1) return true;
    if (n <= 16) {
        for (uint32_t i = 1; i < n; ++i) {
            TcTerm vt = items[i];
            TcSpelling vs = sps[i];
            uint32_t j = i;
            while (j > 0 && tc_term_order(terms, items[j - 1], vt) > 0) {
                items[j] = items[j - 1];
                sps[j] = sps[j - 1];
                --j;
            }
            items[j] = vt;
            sps[j] = vs;
        }
        return true;
    }
    TcTerm *tt = malloc(n * sizeof *tt);
    TcSpelling *ts = malloc(n * sizeof *ts);
    if (!tt || !ts) { free(tt); free(ts); return false; }
    for (uint32_t width = 1; width < n; width *= 2) {
        for (uint32_t lo = 0; lo < n; lo += 2 * width) {
            uint32_t mid = lo + width < n ? lo + width : n;
            uint32_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint32_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (tc_term_order(terms, items[i], items[j]) <= 0) {
                    tt[k] = items[i]; ts[k] = sps[i]; ++i; ++k;
                } else {
                    tt[k] = items[j]; ts[k] = sps[j]; ++j; ++k;
                }
            }
            while (i < mid) { tt[k] = items[i]; ts[k] = sps[i]; ++i; ++k; }
            while (j < hi) { tt[k] = items[j]; ts[k] = sps[j]; ++j; ++k; }
        }
        memcpy(items, tt, n * sizeof *items);
        memcpy(sps, ts, n * sizeof *sps);
    }
    free(tt);
    free(ts);
    return true;
}

static bool spelling_push_pair(TcTerm **items, TcSpelling **sps, uint32_t *len, uint32_t *cap,
                               TcTerm term, TcSpelling sp) {
    if (*len == *cap) {
        uint32_t ncap = *cap ? (*cap <= UINT32_MAX / 2 ? *cap * 2 : 0) : 8;
        if (!ncap) return false;
        TcTerm *nt = realloc(*items, ncap * sizeof *nt);
        if (!nt) return false;
        *items = nt;
        TcSpelling *ns = realloc(*sps, ncap * sizeof *ns);
        if (!ns) return false;
        *sps = ns;
        *cap = ncap;
    }
    (*items)[*len] = term;
    (*sps)[*len] = sp;
    ++*len;
    return true;
}

static TcSpelling finish_carrier_spelling(TcTerms *terms, TcNormEntry e, TcTerm *items,
                                          TcSpelling *sps, uint32_t m, TcTerm result) {
    if (!tc_has_binding(terms, result)) return 0;
    if (m == 0) return 0;
    if (m == 1 && e.flatten)
        return items[0] == result ? sps[0] : tc_spelling(terms, result);
    if ((e.coll_kind == TC_BAG || e.coll_kind == TC_SET) && m > 1) {
        if (!spelling_sort_pairs(terms, items, sps, m)) {
            terms->failed = true;
            return 0;
        }
    }
    if (e.coll_kind == TC_SET && m > 1) {
        uint32_t uniq = 0;
        for (uint32_t i = 1; i < m; ++i) {
            if (items[i] != items[uniq]) {
                ++uniq;
                items[uniq] = items[i];
                sps[uniq] = sps[i];
            }
        }
        m = uniq + 1;
        if (m == 1 && e.flatten)
            return items[0] == result ? sps[0] : tc_spelling(terms, result);
    }
    uint32_t rlen = tc_length(terms, result);
    if (rlen == m + 1 && tc_item(terms, result, 0) == e.head) {
        bool aligned = true;
        for (uint32_t i = 0; i < m; ++i)
            if (items[i] != tc_item(terms, result, i + 1)) { aligned = false; break; }
        TcSpelling *fields = calloc(rlen, sizeof *fields);
        if (!fields) { terms->failed = true; return 0; }
        if (aligned) {
            for (uint32_t i = 0; i < m; ++i)
                if (tc_has_binding(terms, items[i])) fields[i + 1] = sps[i];
        } else {
            bool *used = calloc(m, sizeof *used);
            if (!used) { free(fields); terms->failed = true; return 0; }
            for (uint32_t k = 1; k < rlen; ++k) {
                TcTerm elem = tc_item(terms, result, k);
                if (!tc_has_binding(terms, elem)) continue;
                TcSpelling found = 0;
                for (uint32_t j = 0; j < m; ++j) {
                    if (!used[j] && items[j] == elem) {
                        used[j] = true;
                        found = sps[j];
                        break;
                    }
                }
                fields[k] = found ? found : tc_spelling(terms, elem);
            }
            free(used);
        }
        TcSpelling out = tc_spell_like(terms, result, 0, fields, rlen);
        free(fields);
        return out;
    }
    for (uint32_t i = 0; i < m; ++i)
        if (items[i] == result) return sps[i];
    return tc_spelling(terms, result);
}

static TcTerm fill_subst_term(TcTerms *terms, const TcDisplayBindings *slots, TcTerm pat, uint32_t level) {
    if (!pat || level == TC_RULE_DEPTH) return pat;
    if (tc_ground(terms, pat)) return pat;
    if (tc_kind(terms, pat) == TC_LOCAL) {
        uint32_t slot = tc_index(terms, pat);
        if (slot < slots->size && slots->entry[slot].term) return slots->entry[slot].term;
        return pat;
    }
    if (tc_kind(terms, pat) != TC_EXPRESSION || tc_is_number(terms, pat)) return pat;
    uint32_t n = tc_length(terms, pat);
    if (!n) return pat;
    TcTerm small[16];
    TcTerm *args = n <= 16 ? small : malloc(n * sizeof *args);
    if (!args) { terms->failed = true; return 0; }
    bool changed = false;
    for (uint32_t i = 0; i < n; ++i) {
        TcTerm orig = tc_item(terms, pat, i);
        TcTerm sub = fill_subst_term(terms, slots, orig, level + 1);
        if (!sub) { if (args != small) free(args); return 0; }
        args[i] = sub;
        if (sub != orig) changed = true;
    }
    TcTerm out = changed ? tc_expression(terms, args, n) : pat;
    if (args != small) free(args);
    return out;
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
    if ((terms->norm_count || tc_flexible_patterns(terms)) && n) {
        TcNormEntry e = spelling_norm_for(terms, tc_item(terms, pattern, 0));
        if (e.norm_kind == TC_NORM_CANCEL && n == 2) {
            TcTerm pat_arg = tc_item(terms, pattern, 1);
            TcTerm val_arg = fill_subst_term(terms, slots, pat_arg, 0);
            if (!val_arg) return 0;
            if (tc_kind(terms, val_arg) == TC_EXPRESSION && tc_length(terms, val_arg) == 2 &&
                tc_item(terms, val_arg, 0) == e.aux) {
                /* A returned quotation may still have holes in the entry
                 * occurrence. Follow its body through the completed tell. */
                TcTerm body = tc_item(terms, val_arg, 1);
                if (body != result && tc_kind(terms, pat_arg) == TC_LOCAL && !tc_ground(terms, val_arg)) {
                    uint32_t slot = tc_index(terms, pat_arg);
                    if (slot < slots->size) {
                        TcSpelling inner = tc_spell_child(terms, slots->entry[slot].spelling, 1);
                        return residual_names(terms, (NameOrigin){.term=body,.spelling=inner}, NULL, result, 0);
                    }
                }
                if (body == result) {
                    TcSpelling arg_sp = fill_labels(terms, slots, pat_arg, tc_spell_child(terms, style, 1), val_arg);
                    return tc_spell_child(terms, arg_sp, 1);
                }
            }
        } else if (e.norm_kind == TC_NORM_CARRIER) {
            TcTerm *items = NULL;
            TcSpelling *sps = NULL;
            uint32_t m = 0, cap = 0;
            bool ok = true;
            for (uint32_t j = 1; ok && j < n; ++j) {
                TcTerm pj = tc_item(terms, pattern, j);
                TcTerm vj = fill_subst_term(terms, slots, pj, 0);
                if (!vj) { ok = false; break; }
                TcSpelling spj = tc_has_binding(terms, vj) ?
                    fill_labels(terms, slots, pj, tc_spell_child(terms, style, j), vj) : 0;
                if (terms->failed) { ok = false; break; }
                if (e.flatten && tc_kind(terms, vj) == TC_EXPRESSION && tc_length(terms, vj) >= 1 &&
                    tc_item(terms, vj, 0) == e.head) {
                    uint32_t clen = tc_length(terms, vj);
                    for (uint32_t k = 1; ok && k < clen; ++k) {
                        TcTerm sub = tc_item(terms, vj, k);
                        if (e.aux && sub == e.aux) continue;
                        TcSpelling ssp = tc_has_binding(terms, sub) ? tc_spell_child(terms, spj, k) : 0;
                        if (!spelling_push_pair(&items, &sps, &m, &cap, sub, ssp)) {
                            terms->failed = true;
                            ok = false;
                        }
                    }
                    continue;
                }
                if (e.aux && vj == e.aux) continue;
                if (!spelling_push_pair(&items, &sps, &m, &cap, vj, spj)) {
                    terms->failed = true;
                    ok = false;
                }
            }
            TcSpelling out = ok ? finish_carrier_spelling(terms, e, items, sps, m, result)
                                : (terms->failed ? 0 : tc_spelling(terms, result));
            free(items);
            free(sps);
            return out;
        }
    }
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

static TcTerm eval_origin_term(TcTerms *terms, NameOrigin origin, const DisplayArgs *args, uint32_t level);

static TcTerm eval_apply_pending(TcTerms *terms, TcTerm fn, const DisplayArgs *args, uint32_t level) {
    if (!fn || !args) return fn;
    uint32_t argc = 0;
    for (const DisplayArgs *a = args; a; a = a->more) {
        uint32_t len = tc_length(terms, a->application.term);
        if (len > a->at) argc += len - a->at;
    }
    if (!argc) return fn;
    TcTerm small[8];
    TcTerm *vals = argc <= 8 ? small : malloc(argc * sizeof *vals);
    if (!vals) { terms->failed = true; return 0; }
    uint32_t k = 0;
    for (const DisplayArgs *a = args; a; a = a->more) {
        uint32_t len = tc_length(terms, a->application.term);
        for (uint32_t p = a->at; p < len; ++p) {
            vals[k] = eval_origin_term(terms, child_origin(terms, a->application, p), NULL, level + 1);
            if (!vals[k]) { if (vals != small) free(vals); return 0; }
            ++k;
        }
    }
    TcBinder *b = tc_binder_new(terms);
    TcTerm out = b ? tc_binder_apply(b, fn, vals, argc) : 0;
    tc_binder_free(b);
    if (vals != small) free(vals);
    return out;
}

static TcTerm eval_origin_term(TcTerms *terms, NameOrigin origin, const DisplayArgs *args, uint32_t level) {
    if (level == TC_RULE_DEPTH || !origin.term) return 0;
    /* A closed, application-free subterm uses no entry of either
     * surrounding substitution. Keep it shared even below a binder. */
    if (!args && tc_fixed_form(terms, origin.term)) return origin.term;
    if (origin.locals && tc_kind(terms, origin.term) == TC_LOCAL) {
        uint32_t slot = tc_index(terms, origin.term);
        if (slot >= origin.locals->size) return 0;
        NameOrigin binding = origin.locals->entry[slot];
        return binding.term ? eval_origin_term(terms, binding, args, level + 1) : 0;
    }
    TcBinderTag tag = tc_binder_tag(terms, origin.term);
    if (tag == TC_BINDER_INDEX) {
        uint32_t idx = tc_index(terms, tc_item(terms, origin.term, 1));
        uint32_t retained = 0, k = 0;
        const NameBindings *scope = origin.scope;
        while (scope && k < idx) {
            if (!scope->value.term) ++retained;
            scope = scope->outer;
            ++k;
        }
        if (scope && scope->value.term) {
            TcTerm val = eval_origin_term(terms, scope->value, NULL, level + 1);
            if (!val) return 0;
            if (retained) {
                TcBinder *b = tc_binder_new(terms);
                if (!b) return 0;
                val = tc_binder_shift(b, val, retained);
                tc_binder_free(b);
                if (!val) return 0;
            }
            return eval_apply_pending(terms, val, args, level);
        }
        uint32_t target_idx = retained + (idx - k);
        TcTerm idx_term = origin.term;
        if (target_idx != idx) {
            TcTerm num = tc_integer(terms, (int64_t)target_idx);
            idx_term = num ? tc_binding_form(terms, TC_BINDER_INDEX, &num, 1) : 0;
        }
        return eval_apply_pending(terms, idx_term, args, level);
    }
    uint32_t n = tc_length(terms, origin.term);
    if (tag == TC_BINDER_TEXT && n == 2)
        return eval_origin_term(terms, child_origin(terms, origin, 1), args, level + 1);
    if (tag == TC_BINDER_APPLY && n >= 2) {
        DisplayArgs more = {origin, 2, args};
        return eval_origin_term(terms, child_origin(terms, origin, 1), n > 2 ? &more : args, level + 1);
    }
    if (tag == TC_BINDER_LAMBDA && n == 2 && args) {
        DisplayArgs pending = *args;
        NameBindings substituted = {child_origin(terms, args->application, args->at), origin.scope};
        NameOrigin body = child_origin(terms, origin, 1);
        body.scope = &substituted;
        return eval_origin_term(terms, body, next_argument(terms, &pending), level + 1);
    }
    TcTerm base = origin.term;
    if (tc_kind(terms, origin.term) == TC_EXPRESSION && n && !tc_is_number(terms, origin.term)) {
        TcTerm small[16];
        TcTerm *parts = n <= 16 ? small : malloc(n * sizeof *parts);
        if (!parts) { terms->failed = true; return 0; }
        NameBindings retained = {{0}, origin.scope};
        for (uint32_t i = 0; i < n; ++i) {
            NameOrigin child = child_origin(terms, origin, i);
            if (tag == TC_BINDER_LAMBDA && i == 1) child.scope = &retained;
            parts[i] = eval_origin_term(terms, child, NULL, level + 1);
            if (!parts[i]) { if (parts != small) free(parts); return 0; }
        }
        base = tc_expression(terms, parts, n);
        if (parts != small) free(parts);
    }
    return eval_apply_pending(terms, base, args, level);
}

static TcSpelling residual_names(TcTerms *terms, NameOrigin origin, const DisplayArgs *args, TcTerm result,
                                 uint32_t level) {
    if (level == TC_RULE_DEPTH || !tc_has_binding(terms, result)) return 0;
    /* A suspended application may still contain state unknowns while
     * using no binder from this substitution. In that case the same
     * term keeps this occurrence's presentation. With a loose index,
     * opening a binder can return an alpha-equivalent term written
     * with different names, so equality of term numbers alone fails. */
    if (!args && origin.term == result &&
        (!origin.scope || tc_fixed_form(terms, result) ||
         (!origin.locals && tc_indices_within(terms, result, 0))))
        return origin.spelling;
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
    if ((terms->norm_count || tc_flexible_patterns(terms)) && !args && n) {
        TcNormEntry e = spelling_norm_for(terms, tc_item(terms, origin.term, 0));
        if (e.norm_kind == TC_NORM_CANCEL && n == 2) {
            NameOrigin arg_orig = child_origin(terms, origin, 1);
            TcTerm arg_val = eval_origin_term(terms, arg_orig, NULL, level + 1);
            if (arg_val && tc_kind(terms, arg_val) == TC_EXPRESSION && tc_length(terms, arg_val) == 2 &&
                tc_item(terms, arg_val, 0) == e.aux && tc_item(terms, arg_val, 1) == result) {
                TcSpelling arg_sp = residual_names(terms, arg_orig, NULL, arg_val, level + 1);
                return tc_spell_child(terms, arg_sp, 1);
            }
        } else if (e.norm_kind == TC_NORM_CARRIER) {
            TcTerm *items = NULL;
            TcSpelling *sps = NULL;
            uint32_t m = 0, cap = 0;
            bool ok = true;
            for (uint32_t j = 1; ok && j < n; ++j) {
                NameOrigin cj = child_origin(terms, origin, j);
                TcTerm vj = eval_origin_term(terms, cj, NULL, level + 1);
                if (!vj) { ok = false; break; }
                TcSpelling spj = tc_has_binding(terms, vj) ?
                    residual_names(terms, cj, NULL, vj, level + 1) : 0;
                if (terms->failed) { ok = false; break; }
                if (e.flatten && tc_kind(terms, vj) == TC_EXPRESSION && tc_length(terms, vj) >= 1 &&
                    tc_item(terms, vj, 0) == e.head) {
                    uint32_t clen = tc_length(terms, vj);
                    for (uint32_t k = 1; ok && k < clen; ++k) {
                        TcTerm sub = tc_item(terms, vj, k);
                        if (e.aux && sub == e.aux) continue;
                        TcSpelling ssp = tc_has_binding(terms, sub) ? tc_spell_child(terms, spj, k) : 0;
                        if (!spelling_push_pair(&items, &sps, &m, &cap, sub, ssp)) {
                            terms->failed = true;
                            ok = false;
                        }
                    }
                    continue;
                }
                if (e.aux && vj == e.aux) continue;
                if (!spelling_push_pair(&items, &sps, &m, &cap, vj, spj)) {
                    terms->failed = true;
                    ok = false;
                }
            }
            TcSpelling out = ok ? finish_carrier_spelling(terms, e, items, sps, m, result)
                                : (terms->failed ? 0 : tc_spelling(terms, result));
            free(items);
            free(sps);
            return out;
        }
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
                               const TcTerm *views, uint32_t surrounding) {
    if (!terms->spelling || !tc_has_binding(terms, made)) return 0;
    TcDisplayBindings slots = {.size = locals, .abstract = terms->norm_count != 0,
                               .entry = locals ? calloc(locals, sizeof *slots.entry) : NULL};
    if (locals && !slots.entry) { terms->failed = true; return 0; }
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm value = (TcTerm)selection[i];
        uint32_t copy = (uint32_t)(selection[i] >> 32);
        TcSpelling view = ports ? tc_spell_get(terms, ports, i, 0, 0) :
            tc_spell_get(terms, state, value, copy, tc_spelling(terms, value));
        if (views) {
            value = views[2 * (size_t)i];
            view = views[2 * (size_t)i + 1];
        }
        if (surrounding && !i) spelling = surrounding_names(terms, pattern, view, spelling, surrounding);
        capture_labels(terms, &slots, patterns[i], value, view, NULL);
        if (terms->failed) { free(slots.entry); return 0; }
    }
    TcSpelling raw = fill_labels(terms, &slots, pattern, spelling, closed);
    free(slots.entry);
    if (terms->failed) return 0;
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
