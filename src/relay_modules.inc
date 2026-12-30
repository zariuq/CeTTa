/* Relay's modules, included by library.c.
 *
 * A module is a name and the files that make it.  Its files are loaded once
 * per program, into one space that every importer links, and it owns the
 * names they define or declare: the module memory's KEEP is the symbol
 * memory::keep, which prints and reads the same in every program.  A
 * program's module that is called like one of the library's is ./NAME.
 *
 * A file writes those names in words of its own.  (import! &self memory)
 * gives it the words memory:..., (import-as! &self memory m) the words m:...
 * and (import! &self memory (keep)) the word keep.  They hold in that file
 * alone, from its next statement on.  A file of a module reads the module's
 * names as its files define them.  A word no one gave a meaning is shared
 * data.  (include FILE) reads another file's text in this place. */

typedef struct {
    SymbolId word;
    SymbolId name;
} RelayWord;

/* In the order of the words. */
typedef struct {
    RelayWord *items;
    uint32_t len, cap;
} RelayWords;

typedef enum { RELAY_WAITING, RELAY_LOADING, RELAY_LOADED } RelayLoadState;

typedef struct {
    char *given;        /* as the module list names it */
    char *path;         /* NULL: no such file */
} RelayFile;

typedef struct {
    char *name;
    char *prefix;       /* what its files put before its names, or NULL */
    uint32_t list;      /* the list that names it; 0: one file, unlisted */
    RelayFile *files;
    uint32_t file_count;
    bool has_exports;
    RelayWords exports, open;    /* as an importer writes them */
    RelayWords written;          /* its names, as its files write them */
    RelayWords local;            /* its names, as an importer writes them */
    RelayLoadState state;
    Space *space;
} RelayModule;

typedef struct RelayDocument {
    struct RelayDocument *outer;
    RelayModule *module;         /* whose file is read; NULL: a program's */
    RelayWords words;
} RelayDocument;

/* An expression being read: its elements so far begin at FIRST. */
typedef struct {
    AtomId id;
    size_t first;
    CettaExprLen arity;
    bool changed;
} RelayOpen;

struct CettaRelayModules {
    RelayModule **items;
    uint32_t len, cap;
    char **lists;                /* the module lists read so far */
    uint32_t list_len;
    uint32_t library;            /* the library's own list */
    /* (own FILE WORDS...): words FILE owns without defining them. */
    struct { char *path; SymbolId word; } *owns;
    uint32_t own_len;
    Space **discarded;           /* of loads that failed; a value may hold one */
    uint32_t discarded_len;
    uint32_t loaded;
    bool including;              /* the next file belongs to the text read now */
    RelayDocument program;       /* the program's own text */
    RelayDocument *document;     /* the text being read */
    RelayOpen *open;             /* the statement being read, outermost first */
    AtomId *read;
    size_t open_cap, read_cap;
};

static struct CettaRelayModules *relay_modules(CettaLibraryContext *ctx) {
    if (!ctx->relay_modules && (ctx->relay_modules = calloc(1u, sizeof *ctx->relay_modules)))
        ctx->relay_modules->document = &ctx->relay_modules->program;
    return ctx->relay_modules;
}

/* ── Words ────────────────────────────────────────────────────────────── */

static uint32_t relay_words_at(const RelayWords *words, SymbolId word) {
    uint32_t lo = 0u, hi = words->len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (words->items[mid].word < word) lo = mid + 1u;
        else hi = mid;
    }
    return lo;
}

static const RelayWord *relay_words_find(const RelayWords *words, SymbolId word) {
    uint32_t at = relay_words_at(words, word);
    return at < words->len && words->items[at].word == word ? &words->items[at] : NULL;
}

static void relay_words_free(RelayWords *words) {
    free(words->items);
    *words = (RelayWords){0};
}

/* WORD stands for NAME: it had no other meaning in WORDS. */
static bool relay_words_put(RelayWords *words, SymbolId word, SymbolId name) {
    uint32_t at = relay_words_at(words, word);
    if (at < words->len && words->items[at].word == word) return true;
    if (words->len == words->cap) {
        uint32_t cap = words->cap ? words->cap * 2u : 16u;
        RelayWord *items = cetta_realloc(words->items, (size_t)cap * sizeof *items);
        if (!items) return false;
        words->items = items;
        words->cap = cap;
    }
    memmove(words->items + at + 1u, words->items + at,
            (size_t)(words->len - at) * sizeof *words->items);
    words->items[at] = (RelayWord){word, name};
    ++words->len;
    return true;
}

/* WORDS, and those of MORE, which agree with them. */
static bool relay_words_join(RelayWords *words, const RelayWords *more) {
    if (!more->len) return true;
    uint32_t cap = words->len + more->len, len = 0u, i = 0u, j = 0u;
    RelayWord *items = cetta_malloc((size_t)cap * sizeof *items);
    if (!items) return false;
    while (i < words->len || j < more->len) {
        if (j == more->len ||
            (i < words->len && words->items[i].word < more->items[j].word)) {
            items[len++] = words->items[i++];
            continue;
        }
        if (i < words->len && words->items[i].word == more->items[j].word) ++i;
        items[len++] = more->items[j++];
    }
    free(words->items);
    *words = (RelayWords){items, len, cap};
    return true;
}

static SymbolId relay_spelled(const char *left, const char *between, const char *right) {
    size_t size = strlen(left) + strlen(between) + strlen(right) + 1u;
    char *text = cetta_malloc(size);
    if (!text) return SYMBOL_ID_NONE;
    snprintf(text, size, "%s%s%s", left, between, right);
    SymbolId symbol = symbol_intern_cstr(g_symbols, text);
    free(text);
    return symbol;
}

/* What TEXT says after PREFIX and a colon, or all of TEXT. */
static const char *relay_after(const char *text, const char *prefix) {
    size_t width = prefix ? strlen(prefix) : 0u;
    return width && !strncmp(text, prefix, width) && text[width] == ':' &&
            text[width + 1u] && text[width + 1u] != ':' ? text + width + 1u : text;
}

static Atom *relay_refusal(Arena *a, const char *tag, const char *module, const char *word) {
    Atom *parts[] = {atom_symbol(a, tag), atom_symbol(a, module), word ? atom_symbol(a, word) : NULL};
    return atom_expr(a, parts, word ? 3u : 2u);
}

/* ── Names ────────────────────────────────────────────────────────────── */

/* M owns WORD, which its files write so. */
static bool relay_own(RelayModule *m, SymbolId word, Arena *a, Atom **error_out) {
    if (relay_words_find(&m->written, word)) return true;
    const char *text = symbol_bytes(g_symbols, word);
    const char *local = relay_after(text, m->prefix);
    SymbolId key = symbol_intern_cstr(g_symbols, local);
    if (m->list && relay_words_find(&m->local, key)) {
        *error_out = relay_refusal(a, "ModuleNamesTwoThings", m->name, local);
        return false;
    }
    /* An unlisted file's names keep its own spelling, so that it can define
     * both obs:normal and normal.  Its importer has one word for the two. */
    SymbolId name = relay_spelled(m->name, "::", m->list ? local : text);
    return name != SYMBOL_ID_NONE && relay_words_put(&m->written, word, name) &&
        relay_words_put(&m->local, key, name);
}

/* The function that ATOM is an equation of, or NONE. */
static SymbolId relay_defined_function(const Atom *atom) {
    SpaceTheoryAtomKind kind = space_theory_classify_head_arity(atom_head_symbol_id(atom),
                                                                atom->expr.len);
    if (kind != SPACE_THEORY_ATOM_DEFINITION && kind != SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION)
        return SYMBOL_ID_NONE;
    const Atom *head = atom->expr.elems[1];
    while (head->kind == ATOM_EXPR && head->expr.len) head = head->expr.elems[0];
    return head->kind == ATOM_SYMBOL ? atom_symbol_current_id(head) : SYMBOL_ID_NONE;
}

/* MODULE::NAME is a module's name. */
static bool relay_exact(SymbolId word) {
    return strstr(symbol_bytes(g_symbols, word), "::") != NULL;
}

/* The heads that one atom of a file defines or declares: those import-as!
 * counts, a curried or a strategy's function, and the constructors of a
 * family or a binding signature. */
static bool relay_defined_words(const Atom *atom, ImportAsRename **words, uint32_t *len,
                                uint32_t *cap) {
    if (atom->kind == ATOM_EXPR && atom->expr.len == 3u &&
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.colon)) {
        const Atom *subject = atom->expr.elems[1], *type = atom->expr.elems[2];
        if (subject->kind == ATOM_EXPR && subject->expr.len == 2u &&
            (atom_is_symbol(subject->expr.elems[0], "Strategy") ||
             atom_is_symbol(subject->expr.elems[0], "Levels")))
            return subject->expr.elems[1]->kind != ATOM_SYMBOL ||
                import_as_push_symbol(words, len, cap, atom_symbol_current_id(subject->expr.elems[1]));
        const Atom *made = type->kind == ATOM_EXPR && type->expr.len == 4u &&
            atom_is_symbol(type->expr.elems[0], "Inductive") ? type->expr.elems[3] : NULL;
        for (CettaExprIndex i = 1u; made && made->kind == ATOM_EXPR && i < made->expr.len; ++i) {
            const Atom *one = made->expr.elems[i];
            if (one->kind == ATOM_EXPR && one->expr.len && one->expr.elems[0]->kind == ATOM_SYMBOL &&
                !import_as_push_symbol(words, len, cap, atom_symbol_current_id(one->expr.elems[0]))) return false;
        }
        bool set = type->kind == ATOM_EXPR && type->expr.len &&
            atom_is_symbol(type->expr.elems[0], "AbtSignatures");
        for (CettaExprIndex i = 0u; i < (set ? type->expr.len : 1u); ++i) {
            const Atom *one = set ? type->expr.elems[i] : type;
            if (one->kind == ATOM_EXPR && one->expr.len > 1u &&
                atom_is_symbol(one->expr.elems[0], "AbtSignature") &&
                one->expr.elems[1]->kind == ATOM_SYMBOL &&
                !import_as_push_symbol(words, len, cap, atom_symbol_current_id(one->expr.elems[1]))) return false;
        }
    }
    SymbolId function = relay_defined_function(atom);
    return (function == SYMBOL_ID_NONE || import_as_push_symbol(words, len, cap, function)) &&
        import_as_collect_defined_symbols_atom(atom, words, len, cap);
}

/* Whether the atom defines or declares something: most are facts. */
static bool relay_defines(TermUniverse *universe, AtomId id) {
    if (tu_kind(universe, id) != ATOM_EXPR || tu_arity(universe, id) < 3u) return false;
    AtomId head = tu_child(universe, id, 0u);
    return tu_kind(universe, head) == ATOM_SYMBOL &&
        space_theory_classify_head_arity(tu_sym(universe, head), tu_arity(universe, id)) !=
            SPACE_THEORY_ATOM_DATA;
}

/* The second of the two or three parts of ID, if its first is HEAD. */
static AtomId relay_named_by(TermUniverse *universe, AtomId id, const char *head, CettaExprLen arity) {
    if (tu_kind(universe, id) != ATOM_EXPR || tu_arity(universe, id) != arity) return CETTA_ATOM_ID_NONE;
    AtomId first = tu_child(universe, id, 0u);
    return tu_kind(universe, first) == ATOM_SYMBOL &&
        symbol_eq_cstr(g_symbols, tu_sym(universe, first), head) ?
        tu_child(universe, id, 1u) : CETTA_ATOM_ID_NONE;
}

static const char *relay_text(const Atom *atom) {
    return atom->kind == ATOM_SYMBOL ? symbol_bytes(g_symbols, atom_symbol_current_id(atom)) :
        atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING ? atom->ground.sval : NULL;
}

/* The path of the file GIVEN names from the current directory, or NULL. */
static char *relay_file_path(CettaLibraryContext *ctx, const char *given, Arena *a) {
    CettaModuleSpec spec;
    CettaImportPlan plan;
    Atom *unused = NULL;
    return parse_module_spec(given, &spec, a, &unused) &&
        resolve_import_plan(ctx, &spec, NULL, NULL, false, &plan, a, &unused) &&
        plan.format.kind == CETTA_MODULE_FORMAT_METTA ? strdup(plan.canonical_path) : NULL;
}

/* The files whose text is being read for names, innermost first. */
typedef struct RelayText {
    const struct RelayText *outer;
    const char *path;
} RelayText;

typedef struct {
    ImportAsRename *items;
    uint32_t len, cap;
} RelayNames;

/* The names that the text at PATH, of M, and what it includes define. */
static bool relay_text_names(CettaLibraryContext *ctx, const RelayModule *m, const char *path,
                             const RelayText *outer, RelayNames *names, Arena *a, Atom **error_out) {
    const struct CettaRelayModules *all = ctx->relay_modules;
    TermUniverse *universe = m->space->native.universe;
    RelayText text = {outer, path};
    for (const RelayText *it = outer; it; it = it->outer)
        if (!strcmp(it->path, path)) return true;
    char dir[PATH_MAX];
    copy_parent_dir(dir, sizeof dir, path);
    AtomId *ids = NULL;
    int n = parse_metta_file_ids(path, universe, &ids);
    if (n < 0) *error_out = module_reason(ctx, a, "ModuleParseFailed", path);
    if (n < 0 || !cetta_library_push_dir(ctx, dir)) {
        free(ids);
        return false;
    }
    bool ok = true;
    for (int i = 0; ok && i < n; ++i) {
        if (tu_kind(universe, ids[i]) == ATOM_SYMBOL &&
            tu_sym(universe, ids[i]) == g_builtin_syms.bang && i + 1 < n) {
            AtomId bound = relay_named_by(universe, ids[++i], "bind!", 3u);
            AtomId file = relay_named_by(universe, ids[i], "include", 2u);
            if (bound != CETTA_ATOM_ID_NONE && tu_kind(universe, bound) == ATOM_SYMBOL)
                ok = import_as_push_symbol(&names->items, &names->len, &names->cap,
                                           tu_sym(universe, bound));
            const char *given = file == CETTA_ATOM_ID_NONE ? NULL :
                relay_text(term_universe_copy_atom(universe, a, file));
            char *included = given ? relay_file_path(ctx, given, a) : NULL;
            if (included) ok = relay_text_names(ctx, m, included, &text, names, a, error_out);
            free(included);
            continue;
        }
        if (!relay_defines(universe, ids[i])) continue;
        Atom *atom = term_universe_copy_atom(universe, a, ids[i]);
        ok = atom && relay_defined_words(atom, &names->items, &names->len, &names->cap);
        SymbolId fixed = ok ? relay_defined_function(atom) : SYMBOL_ID_NONE;
        if (fixed != SYMBOL_ID_NONE && !import_as_symbol_renameable(fixed)) {
            /* That word keeps its meaning in every file. */
            *error_out = relay_refusal(a, "ModuleDefinesOperation", m->name,
                                       symbol_bytes(g_symbols, fixed));
            ok = false;
        }
    }
    cetta_library_pop_dir(ctx);
    free(ids);
    for (uint32_t i = 0u; ok && i < all->own_len; ++i)
        if (!strcmp(all->owns[i].path, path))
            ok = import_as_push_symbol(&names->items, &names->len, &names->cap, all->owns[i].word);
    return ok;
}

/* Read M's files for the names they define, before any of them runs: a file
 * may use a name before it, or another file of the module, defines it. */
static bool relay_module_names(CettaLibraryContext *ctx, RelayModule *m, Arena *a, Atom **error_out) {
    RelayNames names = {0};
    bool ok = true;
    for (uint32_t f = 0u; ok && f < m->file_count; ++f) {
        ok = m->files[f].path != NULL;
        if (ok) ok = relay_text_names(ctx, m, m->files[f].path, NULL, &names, a, error_out);
        else *error_out = relay_refusal(a, "ModuleFileMissing", m->name, m->files[f].given);
    }
    /* An importer's prefix stands for the namespace a lone file keeps. */
    char shared[CETTA_IMPORT_PREFIX_MAX];
    if (ok && !m->list) {
        import_as_shared_namespace(names.items, names.len, shared, sizeof shared);
        if (shared[0]) ok = (m->prefix = strdup(shared)) != NULL;
    }
    for (uint32_t i = 0u; ok && i < names.len; ++i) {
        /* Another module's name is refused when its statement is read. */
        if (!relay_exact(names.items[i].from)) ok = relay_own(m, names.items[i].from, a, error_out);
    }
    free(names.items);
    return ok;
}

/* The module whose name TEXT, spelled MODULE::NAME, is; *LOCAL is NAME. */
static RelayModule *relay_owner(const struct CettaRelayModules *all, const char *text,
                                const char **local) {
    const char *colons = strstr(text, "::");
    if (!colons) return NULL;
    *local = colons + 2;
    size_t width = (size_t)(colons - text);
    for (uint32_t i = 0u; i < all->len; ++i)
        if (all->items[i]->state != RELAY_WAITING && !strncmp(all->items[i]->name, text, width) &&
            !all->items[i]->name[width]) return all->items[i];
    return NULL;
}

/* A module's name that ATOM, written in a file of HERE or in a program when
 * HERE is NULL, would define although its module does not leave it open. */
static SymbolId relay_foreign_definition(const struct CettaRelayModules *all,
                                         const RelayModule *here, const Atom *atom) {
    ImportAsRename *words = NULL;
    uint32_t len = 0u, cap = 0u;
    SymbolId found = SYMBOL_ID_NONE;
    if (!relay_defined_words(atom, &words, &len, &cap)) len = 0u;
    for (uint32_t i = 0u; !found && i < len; ++i) {
        const char *text = symbol_bytes(g_symbols, words[i].from), *local = NULL;
        if (!strstr(text, "::")) continue;
        const RelayModule *owner = relay_owner(all, text, &local);
        if (owner ? owner != here &&
                !relay_words_find(&owner->open, symbol_intern_cstr(g_symbols, local)) : here != NULL)
            found = words[i].from;
    }
    free(words);
    return found;
}

static const RelayModule *relay_module_in(const struct CettaRelayModules *all, const Space *space) {
    for (uint32_t i = 0u; all && space && i < all->len; ++i)
        if (all->items[i]->space == space) return all->items[i];
    return NULL;
}

const char *cetta_relay_module_name(const CettaLibraryContext *ctx, const Space *space) {
    const RelayModule *m = relay_module_in(ctx->relay_modules, space);
    return m ? m->name : NULL;
}

const Space *cetta_relay_owner(const CettaLibraryContext *ctx, SymbolId name) {
    const char *local = NULL;
    const RelayModule *m = ctx && ctx->relay_modules && name != SYMBOL_ID_NONE ?
        relay_owner(ctx->relay_modules, symbol_bytes(g_symbols, name), &local) : NULL;
    return m ? m->space : NULL;
}

const Space *cetta_relay_module_space(const CettaLibraryContext *ctx, const Atom *name) {
    const struct CettaRelayModules *all = ctx->relay_modules;
    for (uint32_t i = 0u; all && i < all->len; ++i)
        if (all->items[i]->space && atom_is_symbol((Atom *)name, all->items[i]->name))
            return all->items[i]->space;
    return NULL;
}

Atom *cetta_relay_refused_definition(const CettaLibraryContext *ctx, Arena *a,
                                     const Space *destination, const Space *writer,
                                     const Atom *atom) {
    const struct CettaRelayModules *all = ctx->relay_modules;
    if (!all || !all->loaded || atom->kind != ATOM_EXPR || atom->expr.len < 3u ||
        space_theory_classify_head_arity(atom_head_symbol_id(atom), atom->expr.len) ==
            SPACE_THEORY_ATOM_DATA) return NULL;
    SymbolId name = relay_foreign_definition(all, relay_module_in(all, writer), atom);
    if (name != SYMBOL_ID_NONE) {
        /* In a space that does not read the module, the atom is data. */
        const char *local = NULL;
        const RelayModule *owner = relay_owner(all, symbol_bytes(g_symbols, name), &local);
        bool reads = owner && destination == owner->space;
        for (uint32_t i = 0u; owner && !reads && i < space_dependency_count(destination); ++i)
            reads = space_dependency_at(destination, i) == owner->space;
        if (reads) return atom_expr2(a, atom_symbol(a, "ModuleOwnsName"), atom_symbol_id(a, name));
    }
    /* A module's own space defines its names alone, which its importers can
     * tell from theirs. */
    const RelayModule *m = relay_module_in(all, destination);
    name = m ? relay_defined_function(atom) : SYMBOL_ID_NONE;
    return name == SYMBOL_ID_NONE || relay_exact(name) ? NULL :
        atom_expr3(a, atom_symbol(a, "UndeclaredName"), atom_symbol(a, m->name), atom_symbol_id(a, name));
}

/* ── Reading a statement ──────────────────────────────────────────────── */

/* The name that WORD stands for in the file being read, WORD itself when it
 * was given no meaning there, or NONE with *ERROR_OUT set. */
static SymbolId relay_read_word(RelayDocument *document, SymbolId word, Arena *a, Atom **error_out) {
    const RelayWord *known = relay_words_find(&document->words, word);
    if (known) return known->name;
    /* Written with the module's own prefix, a word is one of its names. */
    RelayModule *m = document->module;
    const char *text = symbol_bytes(g_symbols, word);
    if (!m || !m->list || relay_after(text, m->prefix) == text || cetta_relay_operation_named(word))
        return word;
    if (!relay_own(m, word, a, error_out)) return SYMBOL_ID_NONE;
    SymbolId name = relay_words_find(&m->written, word)->name;
    return relay_words_put(&document->words, word, name) ? name : SYMBOL_ID_NONE;
}

/* ITEMS with room for WANT of them, or NULL. */
static void *relay_room(void *items, size_t *cap, size_t want, size_t width) {
    if (want <= *cap) return items;
    size_t grown = *cap ? *cap : 64u;
    while (grown < want) grown *= 2u;
    items = cetta_realloc(items, grown * width);
    if (items) *cap = grown;
    return items;
}

/* The statement ID with its words so read.  It can be deeper than the C
 * stack. */
static AtomId relay_read(struct CettaRelayModules *all, TermUniverse *universe, AtomId id,
                         Arena *a, Atom **error_out) {
    size_t depth = 0u, len = 0u;
    for (;;) {
        AtomKind kind = tu_kind(universe, id);
        CettaExprLen arity = kind == ATOM_EXPR ? tu_arity(universe, id) : 0u;
        if (arity) {
            RelayOpen *open = relay_room(all->open, &all->open_cap, depth + 1u, sizeof *open);
            if (!open) return CETTA_ATOM_ID_NONE;
            all->open = open;
            AtomId *elements = relay_room(all->read, &all->read_cap, len + arity, sizeof *elements);
            if (!elements) return CETTA_ATOM_ID_NONE;
            all->read = elements;
            open[depth++] = (RelayOpen){id, len, arity, false};
            id = tu_child(universe, id, 0u);
            continue;
        }
        AtomId read = id;
        if (kind == ATOM_SYMBOL) {
            SymbolId word = tu_sym(universe, id);
            SymbolId name = relay_read_word(all->document, word, a, error_out);
            if (name == SYMBOL_ID_NONE) return CETTA_ATOM_ID_NONE;
            if (name != word) read = tu_intern_symbol(universe, name);
        }
        /* The last element of an expression completes it. */
        for (;;) {
            if (read == CETTA_ATOM_ID_NONE || !depth) return read;
            RelayOpen *in = &all->open[depth - 1u];
            in->changed |= read != id;
            all->read[len++] = read;
            if (len - in->first < in->arity) {
                id = tu_child(universe, in->id, len - in->first);
                break;
            }
            id = in->id;
            read = in->changed ? tu_expr_from_ids(universe, all->read + in->first, in->arity) : id;
            len = in->first;
            --depth;
        }
    }
}

/* An import line names modules, files and words, not values. */
static bool relay_line_head(SymbolId head) {
    return symbol_eq_cstr(g_symbols, head, "import!") ||
        symbol_eq_cstr(g_symbols, head, "import-as!") || symbol_eq_cstr(g_symbols, head, "include");
}

bool cetta_relay_import_line(const Atom *statement) {
    return statement->kind == ATOM_EXPR && statement->expr.len &&
        statement->expr.elems[0]->kind == ATOM_SYMBOL &&
        relay_line_head(atom_symbol_current_id(statement->expr.elems[0]));
}

static bool relay_import_line(TermUniverse *universe, AtomId id) {
    if (tu_kind(universe, id) != ATOM_EXPR || !tu_arity(universe, id)) return false;
    AtomId head = tu_child(universe, id, 0u);
    return tu_kind(universe, head) == ATOM_SYMBOL && relay_line_head(tu_sym(universe, head));
}

AtomId cetta_relay_read_statement(CettaLibraryContext *ctx, TermUniverse *universe,
                                  Arena *arena, AtomId statement, bool directive,
                                  Atom **error_out) {
    struct CettaRelayModules *all = ctx->relay_modules;
    if (!all || !all->loaded || statement == CETTA_ATOM_ID_NONE ||
        (directive && relay_import_line(universe, statement))) return statement;
    RelayDocument *document = all->document;
    if (document->words.len || document->module) {
        Atom *reason = NULL;
        AtomId read = relay_read(all, universe, statement, arena, &reason);
        if (read == CETTA_ATOM_ID_NONE) {
            *error_out = atom_error(arena, term_universe_copy_atom(universe, arena, statement),
                                    reason ? reason : atom_symbol(arena, "StatementNotRead"));
            return CETTA_ATOM_ID_NONE;
        }
        statement = read;
    }
    if (directive || !relay_defines(universe, statement)) return statement;
    Atom *atom = term_universe_copy_atom(universe, arena, statement);
    SymbolId name = atom ? relay_foreign_definition(all, document->module, atom) : SYMBOL_ID_NONE;
    if (name == SYMBOL_ID_NONE) return statement;
    *error_out = atom_error(arena, atom, atom_expr2(arena, atom_symbol(arena, "ModuleOwnsName"),
                                                    atom_symbol_id(arena, name)));
    return CETTA_ATOM_ID_NONE;
}

/* ── Texts ────────────────────────────────────────────────────────────── */

/* The file at PATH is about to be read into SPACE: a text with words of its
 * own, unless another text includes it. */
static bool relay_open_document(CettaLibraryContext *ctx, RelayDocument *document,
                                const Space *space, const char *path) {
    struct CettaRelayModules *all = relay_modules(ctx);
    if (!all) return false;
    *document = (RelayDocument){.outer = all->including ? NULL : all->document};
    all->including = false;
    if (!document->outer) return true;
    for (uint32_t i = 0u; i < all->len; ++i)
        for (uint32_t f = 0u; all->items[i]->space == space && f < all->items[i]->file_count; ++f)
            if (all->items[i]->files[f].path && !strcmp(all->items[i]->files[f].path, path))
                document->module = all->items[i];
    if (document->module && !relay_words_join(&document->words, &document->module->written))
        return false;
    all->document = document;
    return true;
}

static void relay_close_document(CettaLibraryContext *ctx, RelayDocument *document) {
    if (document->outer) ctx->relay_modules->document = document->outer;
    relay_words_free(&document->words);
}

/* ── Module lists ─────────────────────────────────────────────────────── */

static void relay_forget_names(RelayModule *m) {
    relay_words_free(&m->written);
    relay_words_free(&m->local);
    if (!m->list) {
        free(m->prefix);
        m->prefix = NULL;
    }
}

/* The module that LIST calls NAME. */
static RelayModule *relay_listed_module(const struct CettaRelayModules *all, uint32_t list,
                                        const char *name) {
    for (uint32_t i = 0u; i < all->len; ++i) {
        const char *called = all->items[i]->name;
        if (!strncmp(called, "./", 2u)) called += 2;
        if (all->items[i]->list == list && !strcmp(called, name)) return all->items[i];
    }
    return NULL;
}

static RelayModule *relay_new_module(struct CettaRelayModules *all, const char *name,
                                     uint32_t list, uint32_t file_count) {
    if (all->len == all->cap) {
        uint32_t cap = all->cap ? all->cap * 2u : 8u;
        RelayModule **items = cetta_realloc(all->items, (size_t)cap * sizeof *items);
        if (!items) return NULL;
        all->items = items;
        all->cap = cap;
    }
    RelayModule *m = calloc(1u, sizeof *m);
    if (!m) return NULL;
    bool taken = all->library && list != all->library &&
        relay_listed_module(all, all->library, name);
    if ((m->name = cetta_malloc(strlen(name) + 3u)))
        sprintf(m->name, "%s%s", taken ? "./" : "", name);
    m->files = calloc(file_count ? file_count : 1u, sizeof *m->files);
    m->file_count = file_count;
    m->list = list;
    if (!m->name || !m->files) {
        free(m->name);
        free(m->files);
        free(m);
        return NULL;
    }
    return all->items[all->len++] = m;
}

/* Find the files of M that were not there yet: beside its list, or else
 * where an import would find them. */
static void relay_find_files(CettaLibraryContext *ctx, RelayModule *m, Arena *a) {
    char dir[PATH_MAX], beside[PATH_MAX];
    copy_parent_dir(dir, sizeof dir, ctx->relay_modules->lists[m->list - 1u]);
    if (!cetta_library_push_dir(ctx, dir)) return;
    for (uint32_t f = 0u; f < m->file_count; ++f) {
        RelayFile *file = &m->files[f];
        int width = snprintf(beside, sizeof beside, "%s/%s", dir, file->given);
        if (!file->path && width > 0 && (size_t)width < sizeof beside)
            file->path = relay_file_path(ctx, beside, a);
        if (!file->path) file->path = relay_file_path(ctx, file->given, a);
    }
    cetta_library_pop_dir(ctx);
}

/* (module NAME FILES... (prefix P) (exports NAMES...) (open NAMES...)) */
static bool relay_list_module(CettaLibraryContext *ctx, uint32_t list, const Atom *form) {
    const char *name = form->expr.len > 2u ? relay_text(form->expr.elems[1]) : NULL;
    if (!name || !*name || strchr(name, ':')) return false;
    RelayModule *m = relay_new_module(ctx->relay_modules, name, list, (uint32_t)form->expr.len - 2u);
    if (!m || !(m->prefix = strdup(name))) return false;
    m->file_count = 0u;
    for (CettaExprIndex i = 2u; i < form->expr.len; ++i) {
        Atom *item = form->expr.elems[i];
        const char *text = relay_text(item);
        if (text) {
            m->files[m->file_count++].given = strdup(text);
            continue;
        }
        if (item->kind != ATOM_EXPR || !item->expr.len) return false;
        Atom *head = item->expr.elems[0];
        if (atom_is_symbol(head, "prefix") && item->expr.len == 2u && relay_text(item->expr.elems[1])) {
            free(m->prefix);
            if (!(m->prefix = strdup(relay_text(item->expr.elems[1])))) return false;
            continue;
        }
        bool exports = atom_is_symbol(head, "exports");
        if (!exports && !atom_is_symbol(head, "open")) return false;
        m->has_exports |= exports;
        for (CettaExprIndex j = 1u; j < item->expr.len; ++j)
            if (item->expr.elems[j]->kind != ATOM_SYMBOL ||
                !relay_words_put(exports ? &m->exports : &m->open, atom_symbol_current_id(item->expr.elems[j]),
                                 atom_symbol_current_id(item->expr.elems[j]))) return false;
    }
    return m->file_count != 0u;
}

/* (own FILE WORDS...) */
static bool relay_list_own(CettaLibraryContext *ctx, const Atom *form, Arena *a) {
    struct CettaRelayModules *all = ctx->relay_modules;
    const char *file = form->expr.len > 2u ? relay_text(form->expr.elems[1]) : NULL;
    char *path = file ? relay_file_path(ctx, file, a) : NULL;
    if (!path) return false;
    void *owns = cetta_realloc(all->owns,
        (all->own_len + (size_t)form->expr.len) * sizeof *all->owns);
    if (owns) all->owns = owns;
    bool ok = owns != NULL;
    for (CettaExprIndex i = 2u; ok && i < form->expr.len; ++i) {
        ok = form->expr.elems[i]->kind == ATOM_SYMBOL;
        if (!ok) break;
        all->owns[all->own_len].path = strdup(path);
        all->owns[all->own_len].word = atom_symbol_current_id(form->expr.elems[i]);
        ok = all->owns[all->own_len++].path != NULL;
    }
    free(path);
    return ok;
}

static void relay_free_module(RelayModule *m) {
    if (m->space) {
        space_free(m->space);
        free(m->space);
    }
    relay_forget_names(m);
    relay_words_free(&m->exports);
    relay_words_free(&m->open);
    for (uint32_t f = 0u; f < m->file_count; ++f) {
        free(m->files[f].given);
        free(m->files[f].path);
    }
    free(m->files);
    free(m->prefix);
    free(m->name);
    free(m);
}

/* The number of the module list at GIVEN, which is read once, or 0 if there
 * is none or it is wrong.  A file of that name that begins otherwise is some
 * other program and lists nothing. */
static uint32_t relay_module_list(CettaLibraryContext *ctx, const char *given, Arena *a,
                                  Atom **error_out) {
    struct CettaRelayModules *all = ctx->relay_modules;
    char path[PATH_MAX], dir[PATH_MAX];
    if (!realpath(given, path)) return 0u;
    for (uint32_t i = 0u; i < all->list_len; ++i)
        if (!strcmp(all->lists[i], path)) return i + 1u;
    char **lists = cetta_realloc(all->lists, (all->list_len + (size_t)1u) * sizeof *lists);
    if (!lists) return 0u;
    all->lists = lists;
    if (!(lists[all->list_len] = strdup(path))) return 0u;
    uint32_t list = ++all->list_len, modules = all->len, owns = all->own_len;
    copy_parent_dir(dir, sizeof dir, path);
    TermUniverse *universe = cetta_library_context_universe(ctx);
    AtomId *ids = NULL;
    int n = parse_metta_file_ids(path, universe, &ids);
    bool pushed = n >= 0 && cetta_library_push_dir(ctx, dir), listed = false, ok = pushed;
    for (int i = 0; ok && i < n; ++i) {
        Atom *form = term_universe_get_atom(universe, ids[i]);
        Atom *head = form && form->kind == ATOM_EXPR && form->expr.len ? form->expr.elems[0] : NULL;
        if (head && atom_is_symbol(head, "module")) ok = relay_list_module(ctx, list, form);
        else if (head && atom_is_symbol(head, "own")) ok = relay_list_own(ctx, form, a);
        else if (listed) ok = false;
        else break;
        listed = true;
        if (!ok) *error_out = module_reason_with_detail(ctx, a, "ModuleListForm", path, form);
    }
    if (pushed) cetta_library_pop_dir(ctx);
    free(ids);
    if (ok) return list;
    if (!*error_out) *error_out = module_reason(ctx, a, "ModuleParseFailed", path);
    /* Nothing of it stays: once mended, it is read again. */
    while (all->len > modules) relay_free_module(all->items[--all->len]);
    while (all->own_len > owns) free(all->owns[--all->own_len].path);
    free(all->lists[--all->list_len]);
    return 0u;
}

/* The module the file at PATH belongs to. */
static RelayModule *relay_module_of_file(CettaLibraryContext *ctx, const char *path, Arena *a) {
    const struct CettaRelayModules *all = ctx->relay_modules;
    for (uint32_t i = 0u; i < all->len; ++i) {
        RelayModule *m = all->items[i];
        if (m->list) relay_find_files(ctx, m, a);
        for (uint32_t f = 0u; f < m->file_count; ++f)
            if (m->files[f].path && !strcmp(m->files[f].path, path)) return m;
    }
    return NULL;
}

/* An unlisted file is a module of its own, named by where it lies: from
 * the library, or from the program. */
static RelayModule *relay_file_module(CettaLibraryContext *ctx, const char *path) {
    char display[PATH_MAX];
    const char *name = cetta_library_display_path(ctx, path, display, sizeof display);
    if (*name == '/') name = strrchr(name, '/') + 1;
    else if (!strncmp(name, "lib/relay/", 10u)) name += 10;
    else if (!strncmp(name, "lib/", 4u)) name += 4;
    char *bare = strdup(name);
    size_t len = bare ? strlen(bare) : 0u;
    if (len > 6u && !strcmp(bare + len - 6u, ".metta")) bare[len - 6u] = '\0';
    RelayModule *m = bare ? relay_new_module(ctx->relay_modules, bare, 0u, 1u) : NULL;
    free(bare);
    if (m) m->files[0].path = strdup(path);
    return m;
}

/* ── Loading ──────────────────────────────────────────────────────────── */

bool cetta_relay_file_loaded(const CettaLibraryContext *ctx, const char *given) {
    const struct CettaRelayModules *all = ctx->relay_modules;
    for (uint32_t i = 0u; all && i < all->len; ++i) {
        const RelayModule *m = all->items[i];
        for (uint32_t f = 0u; m->list && m->state != RELAY_WAITING && f < m->file_count; ++f)
            if (!strcmp(m->files[f].given, given)) return true;
    }
    return false;
}

/* One file of M, into M's space. */
static bool relay_load_file(CettaLibraryContext *ctx, RelayModule *m, uint32_t file,
                            Arena *eval_arena, Arena *persistent_arena, Registry *registry,
                            int fuel, Atom **error_out) {
    /* A listed file with a native library's name gives the words for it. */
    const CettaLibrarySpec *spec = m->list ? cetta_library_lookup(m->files[file].given) : NULL;
    const CettaNativeBuiltinModule *native = m->list && !spec ?
        cetta_native_module_lookup(m->files[file].given) : NULL;
    if (spec || native) {
        ctx->active_mask |= spec ? spec->bit : native->import_bit;
        cetta_native_modules_note_loaded(ctx);
        space_global_mutation_epoch_advance();
    }
    return load_module_file(ctx, m->files[file].path, m->space, m->space, eval_arena,
                            persistent_arena, registry, fuel, NULL, NULL, error_out);
}

/* Load M's files, or none of them. */
static bool relay_load(CettaLibraryContext *ctx, RelayModule *m, Arena *eval_arena,
                       Arena *persistent_arena, Registry *registry, int fuel, Atom **error_out) {
    struct CettaRelayModules *all = ctx->relay_modules;
    if (m->state == RELAY_LOADED) return true;
    if (m->state == RELAY_LOADING) {
        *error_out = relay_refusal(eval_arena, "ModuleImportCycle", m->name, NULL);
        return false;
    }
    for (uint32_t i = 0u; i < all->len; ++i)
        if (all->items[i]->state != RELAY_WAITING && !strcmp(all->items[i]->name, m->name)) {
            *error_out = relay_refusal(eval_arena, "ModuleNameTaken", m->name, NULL);
            return false;
        }
    Space **discarded = cetta_realloc(all->discarded,
        (all->discarded_len + (size_t)1u) * sizeof *discarded);
    if (discarded) all->discarded = discarded;
    m->space = discarded ? cetta_malloc(sizeof *m->space) : NULL;
    if (!m->space) return false;
    space_init_with_universe(m->space, cetta_library_space_universe(ctx, persistent_arena));
    m->state = RELAY_LOADING;
    ++all->loaded;
    if (m->list) relay_find_files(ctx, m, eval_arena);
    bool ok = relay_module_names(ctx, m, eval_arena, error_out);
    for (uint32_t f = 0u; ok && f < m->file_count; ++f)
        ok = relay_load_file(ctx, m, f, eval_arena, persistent_arena, registry, fuel, error_out);
    for (uint32_t k = 0u; k < 2u; ++k) {
        const RelayWords *promised = k ? &m->open : &m->exports;
        for (uint32_t i = 0u; ok && i < promised->len; ++i)
            if (!relay_words_find(&m->local, promised->items[i].word)) {
                *error_out = relay_refusal(eval_arena, "NotInModule", m->name,
                    symbol_bytes(g_symbols, promised->items[i].word));
                ok = false;
            }
    }
    m->state = ok ? RELAY_LOADED : RELAY_WAITING;
    if (ok) return true;
    --all->loaded;
    forget_files_imported_into(ctx, m->space);
    all->discarded = cetta_realloc(all->discarded,
        (all->discarded_len + (size_t)1u) * sizeof *all->discarded);
    all->discarded[all->discarded_len++] = m->space;
    m->space = NULL;
    relay_forget_names(m);
    cetta_native_modules_note_loaded(ctx);
    return false;
}

void cetta_relay_modules_free(CettaLibraryContext *ctx) {
    struct CettaRelayModules *all = ctx->relay_modules;
    if (!all) return;
    for (uint32_t i = 0u; i < all->len; ++i) relay_free_module(all->items[i]);
    for (uint32_t i = 0u; i < all->discarded_len; ++i) {
        space_free(all->discarded[i]);
        free(all->discarded[i]);
    }
    for (uint32_t i = 0u; i < all->list_len; ++i) free(all->lists[i]);
    for (uint32_t i = 0u; i < all->own_len; ++i) free(all->owns[i].path);
    relay_words_free(&all->program.words);
    free(all->open);
    free(all->read);
    free(all->items);
    free(all->discarded);
    free(all->lists);
    free(all->owns);
    free(all);
    ctx->relay_modules = NULL;
}

/* ── Importing ────────────────────────────────────────────────────────── */

/* Whether SPACE has an equation or a declaration for WORD already. */
static bool relay_space_defines(Space *space, SymbolId word) {
    if (space_head_declares_type(space, word)) return true;
    SpaceEquationCursor cursor;
    SpaceEquationOccurrenceId id;
    if (!space_rule_cursor_init(space, word, CETTA_RULE_SYNTAX_ORDINARY, &cursor)) return false;
    while (space_equation_cursor_next(&cursor, &id) == SPACE_EQUATION_CURSOR_ITEM) {
        SpaceEquationOccurrence found;
        if (!space_equation_occurrence_resolve(id, &found)) return false;
        const Atom *left = found.equation->expr.elems[1];
        if (left->kind == ATOM_EXPR && left->expr.len) left = left->expr.elems[0];
        if (left->kind == ATOM_SYMBOL && atom_symbol_current_id(left) == word) return true;
    }
    return false;
}

/* The words an import line gives for M's names: PREFIX before each, or just
 * those NAMES lists. */
static bool relay_given_words(const RelayModule *m, const char *prefix, const Atom *names,
                              RelayWords *out, Arena *a, Atom **error_out) {
    if (names && names->kind != ATOM_EXPR) {
        *error_out = atom_symbol(a, "ExpectedNames");
        return false;
    }
    for (CettaExprIndex i = 0u; names && i < names->expr.len; ++i) {
        const Atom *word = names->expr.elems[i];
        const RelayWord *found = word->kind != ATOM_SYMBOL || m->list ? NULL :
            relay_words_find(&m->written, atom_symbol_current_id(word));
        if (!found && word->kind == ATOM_SYMBOL)
            found = relay_words_find(&m->local, atom_symbol_current_id(word));
        if (!found || (m->has_exports && !relay_words_find(&m->exports, atom_symbol_current_id(word)))) {
            *error_out = atom_expr3(a, atom_symbol(a, "NotInModule"), atom_symbol(a, m->name),
                                    (Atom *)word);
            return false;
        }
        if (!relay_words_put(out, atom_symbol_current_id(word), found->name)) return false;
    }
    for (uint32_t i = 0u; !names && i < m->local.len; ++i) {
        const RelayWord *one = &m->local.items[i];
        if (m->has_exports && !relay_words_find(&m->exports, one->word)) continue;
        SymbolId word = relay_spelled(prefix, ":", symbol_bytes(g_symbols, one->word));
        if (word == SYMBOL_ID_NONE || !relay_words_put(out, word, one->name)) return false;
    }
    return true;
}

/* Whether DOCUMENT may read the words GIVEN so: none has another meaning in
 * it, and neither they nor M's names are defined in SPACE. */
static bool relay_may_give(const RelayDocument *document, Space *space, const RelayModule *m,
                           const RelayWords *given, Arena *a, Atom **error_out) {
    for (uint32_t i = 0u; i < given->len; ++i) {
        const RelayWord *one = &given->items[i], *old = relay_words_find(&document->words, one->word);
        if (old ? old->name != one->name : relay_space_defines(space, one->word)) {
            *error_out = atom_expr2(a, atom_symbol(a, "AmbiguousName"), atom_symbol_id(a, one->word));
            return false;
        }
    }
    bool linked = space == m->space;
    for (uint32_t i = 0u; !linked && i < space_dependency_count(space); ++i)
        linked = space_dependency_at(space, i) == m->space;
    for (uint32_t i = 0u; !linked && i < m->written.len; ++i)
        if (relay_space_defines(space, m->written.items[i].name)) {
            *error_out = atom_expr2(a, atom_symbol(a, "ModuleOwnsName"),
                                    atom_symbol_id(a, m->written.items[i].name));
            return false;
        }
    return true;
}

/* Let SPACE read M and what M imports, which comes first: a declaration
 * may use the declarations before it alone. */
static bool relay_link(CettaLibraryContext *ctx, Space *space, const RelayModule *m,
                       Arena *a, Atom **error_out) {
    for (uint32_t i = 0u; i < space_dependency_count(m->space); ++i)
        if (!library_link_he_module(ctx, space, space_dependency_at(m->space, i), a, error_out))
            return false;
    return library_link_he_module(ctx, space, m->space, a, error_out);
}

/* An import in Relay: PREFIX and NAMES are what its line gives besides the
 * module, or NULL.  A LINE of a text gives that text its words; an import
 * that a function runs lets SPACE read the module, no more.  *HANDLED is
 * false for a native library that no module list names, and for a file that
 * is not MeTTa text. */
static bool relay_import(CettaLibraryContext *ctx, const char *spec, Space *space, bool line, bool standard,
                         const char *prefix, const Atom *names, Arena *eval_arena,
                         Arena *persistent_arena, Registry *registry, int fuel, bool *handled,
                         Atom **error_out) {
    struct CettaRelayModules *all = relay_modules(ctx);
    if (!all) return false;
    RelayDocument *document = all->document;
    char path[PATH_MAX];
    uint32_t own = 0u;
    *handled = true;
    if (build_library_path(ctx, "modules", path, sizeof path) &&
        !(all->library = relay_module_list(ctx, path, eval_arena, error_out)) && *error_out) return false;
    if (!standard) {
        int width = snprintf(path, sizeof path, "%s/modules.metta", cetta_library_relative_base_dir(ctx));
        if (width > 0 && (size_t)width < sizeof path &&
            !(own = relay_module_list(ctx, path, eval_arena, error_out)) && *error_out) return false;
    }
    RelayModule *m = own ? relay_listed_module(all, own, spec) : NULL;
    if (!m && all->library) m = relay_listed_module(all, all->library, spec);
    if (!m) {
        CettaModuleSpec parsed;
        CettaImportPlan plan;
        *handled = !cetta_library_lookup(spec) && !cetta_native_module_lookup(spec);
        if (standard && *handled) {
            *error_out = relay_refusal(eval_arena, "UnknownLibraryModule", spec, NULL);
            return false;
        }
        if (!*handled || !parse_module_spec(spec, &parsed, eval_arena, error_out) ||
            !resolve_import_plan(ctx, &parsed, space, space, false, &plan, eval_arena, error_out))
            return false;
        *handled = plan.format.kind == CETTA_MODULE_FORMAT_METTA;
        if (!*handled) return false;
        m = relay_module_of_file(ctx, plan.canonical_path, eval_arena);
        if (m && m->list) {
            *error_out = relay_refusal(eval_arena, "PartOfModule", m->name, NULL);
            return false;
        }
        if (!m && !(m = relay_file_module(ctx, plan.canonical_path))) return false;
    }
    if (!relay_load(ctx, m, eval_arena, persistent_arena, registry, fuel, error_out)) return false;
    /* An unlisted file is named by where it lies; its words, by its name. */
    const char *last = strrchr(m->name, '/');
    RelayWords given = {0};
    bool ok = relay_given_words(m, prefix ? prefix : last ? last + 1 : m->name, names, &given,
                                eval_arena, error_out) &&
        relay_may_give(document, space, m, &given, eval_arena, error_out) &&
        relay_link(ctx, space, m, eval_arena, error_out) &&
        (!line || relay_words_join(&document->words, &given));
    relay_words_free(&given);
    return ok;
}
