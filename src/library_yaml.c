/* Native (library yaml): YAML read through libyaml into the values PyYAML 6's
 * safe loader gives (YAML 1.1).
 *
 * (__cetta_lib_yaml safe-load (TEXT)) answers one document's value and
 * (__cetta_lib_yaml safe-load-all (TEXT)) (YamlDocumentsV1 (VALUE ...)); text
 * the loader refuses answers (yaml:failed KIND DETAIL).  lib/yaml.metta
 * describes the values.
 *
 * Composition and construction follow PyYAML's: a node's tag is resolved as
 * it is read; collections are filled in the order PyYAML's generators fill
 * them; merge keys are flattened in place in the node graph; mapping keys are
 * equal when their Python values are.  A node constructs one value, shared by
 * its aliases; only a value that holds itself has no atom. */
#define _POSIX_C_SOURCE 200809L
#include "library_yaml.h"
#include "eval.h"
#include "library.h"

#if CETTA_BUILD_WITH_YAML
#include "decimal_integer.h"
#include "float_natives.h"
#include "str_natives.h"
#include <dlfcn.h>
#include <math.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <yaml.h>

/* libyaml, found when a program first reads YAML: a linked library costs every
 * process its relocations at start.  Elsewhere than on Linux it is linked. */
#define YAML_FUNCTIONS(X) X(parser_initialize) X(parser_delete) X(parser_set_input_string) X(parser_parse) X(event_delete)
static struct {
#define YAML_FIELD(name) __typeof__(&yaml_##name) name;
    YAML_FUNCTIONS(YAML_FIELD)
#undef YAML_FIELD
    bool ready;
} g_yaml;
static pthread_once_t g_yaml_once = PTHREAD_ONCE_INIT;

static void yaml_find(void) {
#ifdef __linux__
    void *library = dlopen("libyaml-0.so.2", RTLD_NOW | RTLD_LOCAL);
    if (!library) return;
#define YAML_LOOKUP(name) if (!(*(void **)&g_yaml.name = dlsym(library, "yaml_" #name))) return;
#else
#define YAML_LOOKUP(name) g_yaml.name = yaml_##name;
#endif
    YAML_FUNCTIONS(YAML_LOOKUP)
    g_yaml.ready = true;
}

static bool yaml_available(void) {
    pthread_once(&g_yaml_once, yaml_find);
    return g_yaml.ready;
}

/* ── lists and tables of node numbers ──────────────────────────────────── */

typedef struct {
    uint32_t *at;
    size_t count, capacity;
} IdList;

static bool list_reserve(IdList *list, size_t count) {
    if (count <= list->capacity) return true;
    size_t capacity = list->capacity ? list->capacity : 8u;
    while (capacity < count) capacity *= 2u;
    uint32_t *grown = capacity <= SIZE_MAX / sizeof(uint32_t) ? realloc(list->at, capacity * sizeof(uint32_t)) : NULL;
    if (!grown) return false;
    list->at = grown;
    list->capacity = capacity;
    return true;
}

static bool list_push(IdList *list, uint32_t id) {
    if (!list_reserve(list, list->count + 1u)) return false;
    list->at[list->count++] = id;
    return true;
}

static bool list_append(IdList *list, const IdList *more) {
    if (!more->count) return true;
    if (!list_reserve(list, list->count + more->count)) return false;
    memcpy(list->at + list->count, more->at, more->count * sizeof(uint32_t));
    list->count += more->count;
    return true;
}

/* Entries found by the hash of their key; `same` decides. */
typedef struct {
    uint64_t hash;
    uint32_t entry; /* one more than the entry's number; 0 for an empty slot */
} Slot;

typedef struct {
    Slot *slots;
    size_t capacity, count;
} Table;

typedef bool (*SameKey)(const void *context, uint32_t entry, const void *key);

static bool table_find(const Table *table, uint64_t hash, SameKey same, const void *context,
                       const void *key, uint32_t *entry) {
    if (!table->capacity) return false;
    size_t mask = table->capacity - 1u;
    for (size_t i = hash & mask; table->slots[i].entry; i = (i + 1u) & mask) {
        if (table->slots[i].hash != hash || !same(context, table->slots[i].entry - 1u, key)) continue;
        *entry = table->slots[i].entry - 1u;
        return true;
    }
    return false;
}

static void table_place(Table *table, uint64_t hash, uint32_t entry) {
    size_t i = hash & (table->capacity - 1u);
    while (table->slots[i].entry) i = (i + 1u) & (table->capacity - 1u);
    table->slots[i] = (Slot){hash, entry + 1u};
}

static bool table_add(Table *table, uint64_t hash, uint32_t entry) {
    if (2u * (table->count + 1u) > table->capacity) {
        Table grown = {NULL, table->capacity ? 2u * table->capacity : 16u, table->count};
        if (!(grown.slots = calloc(grown.capacity, sizeof(Slot)))) return false;
        for (size_t i = 0u; i < table->capacity; i++)
            if (table->slots[i].entry) table_place(&grown, table->slots[i].hash, table->slots[i].entry - 1u);
        free(table->slots);
        *table = grown;
    }
    table_place(table, hash, entry);
    table->count++;
    return true;
}

static uint64_t hash_bytes(const void *bytes, size_t length) {
    const unsigned char *at = bytes;
    uint64_t hash = UINT64_C(14695981039346656037);
    for (size_t i = 0u; i < length; i++) hash = (hash ^ at[i]) * UINT64_C(1099511628211);
    return hash ^ hash >> 32;
}

/* ── the node graph ────────────────────────────────────────────────────── */

typedef enum {
    TAG_NULL, TAG_BOOL, TAG_INT, TAG_FLOAT, TAG_BINARY, TAG_TIMESTAMP, TAG_OMAP, TAG_PAIRS,
    TAG_SET, TAG_STR, TAG_SEQ, TAG_MAP, TAG_MERGE, TAG_VALUE, TAG_YAML, TAG_OTHER
} Tag;

#define YAML_TAG_PREFIX "tag:yaml.org,2002:"
static const char *const tag_names[TAG_OTHER] = {
    "null", "bool", "int", "float", "binary", "timestamp", "omap", "pairs",
    "set", "str", "seq", "map", "merge", "value", "yaml"};

typedef enum { NODE_SCALAR, NODE_SEQUENCE, NODE_MAPPING } NodeKind;
static const char *const kind_names[] = {"scalar", "sequence", "mapping"};

/* What a mapping key compares as: values of different kinds are never equal,
 * and a collection is no key. */
typedef enum { KEY_NONE, KEY_NULL, KEY_NUMBER, KEY_TEXT, KEY_BYTES, KEY_DATE, KEY_LOCAL_TIME, KEY_INSTANT } KeyKind;

typedef enum { VALUE_ABSENT, VALUE_OPEN, VALUE_BUILDING, VALUE_READY } ValueState;

typedef struct {
    size_t line, column;
} Mark;

typedef struct {
    NodeKind kind;
    Tag tag;
    Mark mark;
    char *unknown_tag; /* the tag's text for TAG_OTHER */
    char *text;        /* a scalar's */
    size_t length;
    IdList children; /* a sequence's items; a mapping's keys and values in turn */
    ValueState state;
    KeyKind key;
    bool shared_nan; /* ".nan" is one object in PyYAML, so as a key it equals itself */
    int64_t instant; /* a date's or time's microseconds */
    Atom *number;    /* what a number or a boolean (1, 0) compares as */
    Atom *atom;
} Node;

typedef struct {
    char *name;
    uint32_t node;
} Anchor;

typedef struct {
    Arena *arena;
    Node *nodes;
    size_t node_count, node_capacity;
    Anchor *anchors;
    size_t anchor_count, anchor_capacity;
    Table anchor_table;
    uint32_t root;
    IdList pending; /* collections made and not yet filled, in order */
    const char *failure;
    char detail[512];
} Document;

#define NO_NODE UINT32_MAX

/* Records the first refusal, at a mark when there is one; always false. */
__attribute__((format(printf, 4, 5)))
static bool refuse(Document *document, const char *kind, const Mark *mark, const char *format, ...) {
    if (document->failure) return false;
    document->failure = kind;
    size_t at = 0u;
    if (mark)
        at = (size_t)snprintf(document->detail, sizeof(document->detail), "%zu:%zu: ", mark->line + 1u, mark->column + 1u);
    va_list arguments;
    va_start(arguments, format);
    vsnprintf(document->detail + at, sizeof(document->detail) - at, format, arguments);
    va_end(arguments);
    return false;
}

static bool out_of_memory(Document *document) {
    return refuse(document, "yaml:capacity", NULL, "out of memory");
}

static void document_free(Document *document) {
    for (size_t i = 0u; i < document->node_count; i++) {
        free(document->nodes[i].unknown_tag);
        free(document->nodes[i].text);
        free(document->nodes[i].children.at);
    }
    free(document->nodes);
    for (size_t i = 0u; i < document->anchor_count; i++) free(document->anchors[i].name);
    free(document->anchors);
    free(document->anchor_table.slots);
    free(document->pending.at);
}

/* ── implicit tags: PyYAML's Resolver ──────────────────────────────────── */

static bool digit(char c) { return c >= '0' && c <= '9'; }

static bool text_is(const char *at, const char *end, const char *word) {
    size_t length = strlen(word);
    return (size_t)(end - at) == length && !memcmp(at, word, length);
}

static bool text_among(const char *at, const char *end, const char *const *words) {
    for (; *words; words++)
        if (text_is(at, end, *words)) return true;
    return false;
}

static const char *skip_digits(const char *at, const char *end, bool underscores) {
    while (at < end && (digit(*at) || (underscores && *at == '_'))) at++;
    return at;
}

static const char *skip_sign(const char *at, const char *end) {
    return at < end && (*at == '-' || *at == '+') ? at + 1 : at;
}

/* (?::[0-5]?[0-9])+ from `at`: its end, or `at` when there is none. */
static const char *skip_sixties(const char *at, const char *end) {
    while (end - at >= 2 && at[0] == ':' && digit(at[1]))
        at += at[1] <= '5' && end - at >= 3 && digit(at[2]) ? 3 : 2;
    return at;
}

/* (?:[eE][-+][0-9]+)?$ */
static bool exponent_to_end(const char *at, const char *end) {
    if (at == end) return true;
    if (end - at < 3 || (*at != 'e' && *at != 'E') || (at[1] != '-' && at[1] != '+')) return false;
    return skip_digits(at + 2, end, false) == end;
}

static bool float_shape(const char *at, const char *end) {
    static const char *const infinities[] = {".inf", ".Inf", ".INF", NULL};
    static const char *const nans[] = {".nan", ".NaN", ".NAN", NULL};
    const char *body = skip_sign(at, end);
    if (text_among(body, end, infinities) || text_among(at, end, nans)) return true;
    if (end - at >= 2 && at[0] == '.' && digit(at[1]))
        return exponent_to_end(skip_digits(at + 1, end, true), end);
    if (body == end || !digit(*body)) return false;
    const char *point = skip_digits(body, end, true);
    if (point < end && *point == '.')
        return exponent_to_end(skip_digits(point + 1, end, true), end);
    const char *after = skip_sixties(point, end);
    return after != point && after < end && *after == '.' && skip_digits(after + 1, end, true) == end;
}

static bool all_among(const char *at, const char *end, const char *characters) {
    if (at == end) return false;
    for (; at < end; at++)
        if (!*at || !strchr(characters, *at)) return false;
    return true;
}

static bool int_shape(const char *at, const char *end) {
    at = skip_sign(at, end);
    if (at == end || !digit(*at)) return false;
    if (*at == '0') {
        if (at + 1 == end) return true;
        if (at[1] == 'b') return all_among(at + 2, end, "01_");
        if (at[1] == 'x') return all_among(at + 2, end, "0123456789abcdefABCDEF_");
        return all_among(at + 1, end, "01234567_");
    }
    return skip_sixties(skip_digits(at, end, true), end) == end;
}

typedef struct {
    int year, month, day, hour, minute, second, microsecond, offset_minutes;
    bool full_date; /* month and day written with two digits */
    bool has_time, has_offset;
} Timestamp;

static bool read_character(const char **at, const char *end, char c) {
    if (*at == end || **at != c) return false;
    (*at)++;
    return true;
}

/* [0-9][0-9]?, or [0-9][0-9] when `two`; the digits read, 0 for none. */
static int read_digits(const char **at, const char *end, bool two, int *value) {
    const char *start = *at;
    if (start == end || !digit(*start)) return 0;
    int width = end - start >= 2 && digit(start[1]) ? 2 : 1;
    if (two && width != 2) return 0;
    *value = width == 2 ? 10 * (start[0] - '0') + (start[1] - '0') : start[0] - '0';
    *at = start + width;
    return width;
}

/* PyYAML's timestamp_regexp. */
static bool read_timestamp(const char *at, const char *end, Timestamp *out) {
    *out = (Timestamp){0};
    if (end - at < 4 || skip_digits(at, at + 4, false) != at + 4) return false;
    for (int i = 0; i < 4; i++) out->year = 10 * out->year + (at[i] - '0');
    at += 4;
    int month = 0, day = 0;
    if (!read_character(&at, end, '-') || !(month = read_digits(&at, end, false, &out->month)) ||
        !read_character(&at, end, '-') || !(day = read_digits(&at, end, false, &out->day)))
        return false;
    out->full_date = month == 2 && day == 2;
    if (at == end) return true;
    if (*at == 'T' || *at == 't') {
        at++;
    } else {
        const char *blank = at;
        while (at < end && (*at == ' ' || *at == '\t')) at++;
        if (at == blank) return false;
    }
    out->has_time = true;
    if (!read_digits(&at, end, false, &out->hour) || !read_character(&at, end, ':') ||
        !read_digits(&at, end, true, &out->minute) || !read_character(&at, end, ':') ||
        !read_digits(&at, end, true, &out->second))
        return false;
    if (read_character(&at, end, '.'))
        for (int scale = 100000; at < end && digit(*at); at++, scale /= 10) out->microsecond += scale * (*at - '0');
    if (at == end) return true;
    while (at < end && (*at == ' ' || *at == '\t')) at++;
    out->has_offset = true;
    if (read_character(&at, end, 'Z')) return at == end;
    if (at == end || (*at != '-' && *at != '+')) return false;
    int sign = *at++ == '-' ? -1 : 1, hours = 0, minutes = 0;
    if (!read_digits(&at, end, false, &hours)) return false;
    if (at < end && (!read_character(&at, end, ':') || !read_digits(&at, end, true, &minutes))) return false;
    out->offset_minutes = sign * (60 * hours + minutes);
    return at == end;
}

/* Where a pattern's "$" ends a text: before a final newline. */
static const char *dollar(const char *text, size_t length) {
    return text + (length && text[length - 1u] == '\n' ? length - 1u : length);
}

/* A plain scalar's tag.  PyYAML picks the patterns by the first character, so
 * a lone newline matches none. */
static Tag implicit_tag(const char *text, size_t length) {
    static const char *const nulls[] = {"~", "null", "Null", "NULL", NULL};
    static const char *const bools[] = {"yes", "Yes", "YES", "no", "No", "NO", "true", "True", "TRUE",
                                        "false", "False", "FALSE", "on", "On", "ON", "off", "Off", "OFF", NULL};
    if (!length) return TAG_NULL;
    const char *end = dollar(text, length);
    Timestamp timestamp;
    if (text == end) return TAG_STR;
    if (text_among(text, end, bools)) return TAG_BOOL;
    if (float_shape(text, end)) return TAG_FLOAT;
    if (int_shape(text, end)) return TAG_INT;
    if (text_is(text, end, "<<")) return TAG_MERGE;
    if (text_among(text, end, nulls)) return TAG_NULL;
    if (read_timestamp(text, end, &timestamp) && (timestamp.has_time || timestamp.full_date)) return TAG_TIMESTAMP;
    if (text_is(text, end, "=")) return TAG_VALUE;
    return text_is(text, end, "!") || text_is(text, end, "&") || text_is(text, end, "*") ? TAG_YAML : TAG_STR;
}

/* ── composing one document from libyaml's events ──────────────────────── */

static bool parser_problem(Document *document, const yaml_parser_t *parser) {
    if (parser->error == YAML_MEMORY_ERROR) return out_of_memory(document);
    Mark mark = {parser->problem_mark.line, parser->problem_mark.column};
    return refuse(document, "yaml:invalid", parser->error == YAML_READER_ERROR ? NULL : &mark, "%s",
                  parser->problem ? parser->problem : "text libyaml cannot read");
}

static bool same_anchor(const void *context, uint32_t entry, const void *name) {
    return !strcmp(((const Document *)context)->anchors[entry].name, name);
}

static bool anchor_find(const Document *document, const char *name, uint32_t *entry) {
    return table_find(&document->anchor_table, hash_bytes(name, strlen(name)), same_anchor, document, name, entry);
}

static bool anchor_add(Document *document, const char *name, uint32_t node) {
    uint32_t entry;
    if (anchor_find(document, name, &entry))
        return refuse(document, "yaml:invalid", &document->nodes[node].mark, "found duplicate anchor '%s'", name);
    if (document->anchor_count == document->anchor_capacity) {
        size_t capacity = document->anchor_capacity ? 2u * document->anchor_capacity : 8u;
        Anchor *grown = realloc(document->anchors, capacity * sizeof(Anchor));
        if (!grown) return out_of_memory(document);
        document->anchors = grown;
        document->anchor_capacity = capacity;
    }
    char *copy = strdup(name);
    if (!copy) return out_of_memory(document);
    document->anchors[document->anchor_count] = (Anchor){copy, node};
    return table_add(&document->anchor_table, hash_bytes(name, strlen(name)), (uint32_t)document->anchor_count++) ||
        out_of_memory(document);
}

/* A new node at an event, its tag explicit or the one it has without. */
static bool node_add(Document *document, NodeKind kind, const yaml_event_t *event, const yaml_char_t *explicit_tag,
                     Tag implicit, uint32_t *id) {
    if (document->node_count == document->node_capacity) {
        size_t capacity = document->node_capacity ? 2u * document->node_capacity : 32u;
        Node *grown = capacity < NO_NODE ? realloc(document->nodes, capacity * sizeof(Node)) : NULL;
        if (!grown) return out_of_memory(document);
        document->nodes = grown;
        document->node_capacity = capacity;
    }
    *id = (uint32_t)document->node_count;
    Node *node = &document->nodes[document->node_count++];
    *node = (Node){.kind = kind, .tag = implicit, .mark = {event->start_mark.line, event->start_mark.column}};
    const char *tag = (const char *)explicit_tag;
    if (!tag || !strcmp(tag, "!")) return true;
    node->tag = TAG_OTHER;
    size_t prefix = strlen(YAML_TAG_PREFIX);
    for (int i = 0; !strncmp(tag, YAML_TAG_PREFIX, prefix) && i < TAG_OTHER; i++)
        if (!strcmp(tag + prefix, tag_names[i])) node->tag = (Tag)i;
    return node->tag != TAG_OTHER || (node->unknown_tag = strdup(tag)) || out_of_memory(document);
}

/* One event of a document; `open` holds the collections not yet ended. */
static bool compose_event(Document *document, const yaml_event_t *event, IdList *open, bool *done) {
    uint32_t id = NO_NODE;
    const yaml_char_t *anchor = NULL;
    bool opens = false;
    switch (event->type) {
    case YAML_ALIAS_EVENT: {
        uint32_t entry;
        const char *name = (const char *)event->data.alias.anchor;
        Mark mark = {event->start_mark.line, event->start_mark.column};
        if (!anchor_find(document, name, &entry))
            return refuse(document, "yaml:invalid", &mark, "found undefined alias '%s'", name);
        id = document->anchors[entry].node;
        break;
    }
    case YAML_SCALAR_EVENT: {
        const char *text = (const char *)event->data.scalar.value;
        size_t length = event->data.scalar.length;
        anchor = event->data.scalar.anchor;
        if (!node_add(document, NODE_SCALAR, event, event->data.scalar.tag,
                      event->data.scalar.plain_implicit ? implicit_tag(text, length) : TAG_STR, &id))
            return false;
        Node *node = &document->nodes[id];
        if (!(node->text = malloc(length + 1u))) return out_of_memory(document);
        memcpy(node->text, text, length);
        node->text[length] = '\0';
        node->length = length;
        break;
    }
    case YAML_SEQUENCE_START_EVENT:
        anchor = event->data.sequence_start.anchor;
        opens = true;
        if (!node_add(document, NODE_SEQUENCE, event, event->data.sequence_start.tag, TAG_SEQ, &id)) return false;
        break;
    case YAML_MAPPING_START_EVENT:
        anchor = event->data.mapping_start.anchor;
        opens = true;
        if (!node_add(document, NODE_MAPPING, event, event->data.mapping_start.tag, TAG_MAP, &id)) return false;
        break;
    case YAML_SEQUENCE_END_EVENT:
    case YAML_MAPPING_END_EVENT:
        open->count--;
        return true;
    default:
        *done = event->type == YAML_DOCUMENT_END_EVENT;
        return *done || refuse(document, "yaml:invalid", NULL, "an unexpected event in a document");
    }
    if (anchor && !anchor_add(document, (const char *)anchor, id)) return false;
    if (!open->count) document->root = id;
    else if (!list_push(&document->nodes[open->at[open->count - 1u]].children, id)) return out_of_memory(document);
    return !opens || list_push(open, id) || out_of_memory(document);
}

/* The document whose start event has been read. */
static bool compose(Document *document, yaml_parser_t *parser) {
    IdList open = {0};
    bool done = false, ok = true;
    while (ok && !done) {
        yaml_event_t event;
        if (!g_yaml.parser_parse(parser, &event)) {
            ok = parser_problem(document, parser);
        } else {
            ok = compose_event(document, &event, &open, &done);
            g_yaml.event_delete(&event);
        }
    }
    free(open.at);
    return ok;
}

/* ── scalar values: PyYAML's SafeConstructor ───────────────────────────── */

#define INVALID_VALUE "yaml:invalid-value"

/* construct_scalar: a scalar, or that of a mapping's first "=" key. */
static const Node *scalar_of(Document *document, const Node *node) {
    const Node *at = node;
    for (size_t steps = 0u; at->kind == NODE_MAPPING && steps <= document->node_count; steps++) {
        size_t i = 0u;
        while (i < at->children.count && document->nodes[at->children.at[i]].tag != TAG_VALUE) i += 2u;
        if (i >= at->children.count) break;
        at = &document->nodes[at->children.at[i + 1u]];
    }
    if (at->kind == NODE_SCALAR) return at;
    refuse(document, INVALID_VALUE, &at->mark, "expected a scalar node, but found %s", kind_names[at->kind]);
    return NULL;
}

typedef struct {
    char *at;
    size_t length;
} Text;

static bool ascii_space(char c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

/* The text int() and float() parse: ASCII, without the white space around it. */
static bool number_text(const char *text, size_t length, Text *out) {
    char *buffer = malloc(length + 1u);
    if (!buffer) return false;
    size_t end = cetta_python_number_ascii(text, length, buffer), start = 0u;
    while (start < end && ascii_space(buffer[start])) start++;
    while (end > start && ascii_space(buffer[end - 1u])) end--;
    memmove(buffer, buffer + start, end - start);
    buffer[end - start] = '\0';
    *out = (Text){buffer, end - start};
    return true;
}

static unsigned radix_digit(char c) {
    return digit(c) ? (unsigned)(c - '0') : c >= 'a' && c <= 'f' ? (unsigned)(c - 'a') + 10u :
        c >= 'A' && c <= 'F' ? (unsigned)(c - 'A') + 10u : 99u;
}

/* A number written in digits of 1, 3 or 4 bits. */
static bool set_bits(CettaDecInt *out, const char *at, const char *end, unsigned bits) {
    size_t count = ((size_t)(end - at) * bits + 31u) / 32u, position = 0u;
    uint32_t *words = calloc(count + 1u, sizeof(uint32_t));
    if (!words) return false;
    for (const char *c = end; c-- > at; position += bits) {
        uint64_t value = (uint64_t)radix_digit(*c) << position % 32u;
        words[position / 32u] |= (uint32_t)value;
        words[position / 32u + 1u] |= (uint32_t)(value >> 32);
    }
    while (count && !words[count - 1u]) count--;
    bool ok = cetta_decint_set_words(out, words, count, false);
    free(words);
    return ok;
}

/* int(TEXT, BASE), BASE 2, 8, 10 or 16. */
static bool read_int(const char *text, size_t length, unsigned base, CettaDecInt *out) {
    Text ascii;
    if (!number_text(text, length, &ascii)) return false;
    const char *end = ascii.at + ascii.length, *at = skip_sign(ascii.at, end);
    bool negative = ascii.at[0] == '-';
    char mark = base == 16u ? 'x' : base == 8u ? 'o' : 'b';
    if (base != 10u && end - at >= 2 && at[0] == '0' && (at[1] | 0x20) == mark) at += 2;
    bool ok = at < end;
    for (const char *c = at; c < end; c++) ok = ok && radix_digit(*c) < base;
    if (ok) ok = base == 10u ? cetta_decint_set_text(out, at) : set_bits(out, at, end, base == 16u ? 4u : base == 8u ? 3u : 1u);
    free(ascii.at);
    return ok && (!negative || cetta_decint_neg(out, out));
}

/* float(TEXT). */
static bool read_float(const char *text, size_t length, double *out) {
    Text ascii;
    if (!number_text(text, length, &ascii)) return false;
    bool ok = strlen(ascii.at) == ascii.length && cetta_float_text(ascii.at, out);
    free(ascii.at);
    return ok;
}

/* A number's text without its underscores, in lower case for a float, and its
 * first sign apart; false when there is none to read. */
static bool signed_text(const Node *scalar, bool lower, Text *out, int *sign) {
    char *buffer = malloc(scalar->length + 1u);
    if (!buffer) return false;
    size_t length = 0u;
    for (size_t i = 0u; i < scalar->length; i++) {
        char c = scalar->text[i];
        if (c != '_') buffer[length++] = lower && c >= 'A' && c <= 'Z' ? (char)(c + 32) : c;
    }
    if (!length) {
        free(buffer);
        return false;
    }
    *sign = buffer[0] == '-' ? -1 : 1;
    size_t skip = buffer[0] == '-' || buffer[0] == '+';
    memmove(buffer, buffer + skip, length - skip);
    *out = (Text){buffer, length - skip};
    return true;
}

static const char *colon_or_end(const char *at, const char *end) {
    const char *colon = at < end ? memchr(at, ':', (size_t)(end - at)) : NULL;
    return colon ? colon : end;
}

/* 1:02:03 in base 60, each part an int() of its own. */
static bool sixties_value(const char *at, const char *end, CettaDecInt *out) {
    CettaDecInt sixty, part;
    cetta_decint_init(&sixty);
    cetta_decint_init(&part);
    bool ok = cetta_decint_set_i64(&sixty, 60) && cetta_decint_set_i64(out, 0), more = true;
    while (ok && more) {
        const char *colon = colon_or_end(at, end);
        ok = read_int(at, (size_t)(colon - at), 10u, &part) && cetta_decint_mul(out, out, &sixty) &&
            cetta_decint_add(out, out, &part);
        more = colon != end;
        at = colon + 1;
    }
    cetta_decint_free(&sixty);
    cetta_decint_free(&part);
    return ok;
}

static bool int_value(const Text *text, int sign, CettaDecInt *out) {
    const char *at = text->at, *end = at + text->length;
    bool ok, zero = at < end && *at == '0';
    if (zero && end - at >= 2 && (at[1] == 'b' || at[1] == 'x'))
        ok = read_int(at + 2, (size_t)(end - at) - 2u, at[1] == 'b' ? 2u : 16u, out);
    else if (zero)
        ok = read_int(at, text->length, 8u, out);
    else if (colon_or_end(at, end) != end)
        ok = sixties_value(at, end, out);
    else
        ok = read_int(at, text->length, 10u, out);
    return ok && (sign > 0 || cetta_decint_neg(out, out));
}

static Atom *int_atom(Arena *arena, const CettaDecInt *value) {
    int64_t small;
    if (cetta_decint_fits_i64(value, &small)) return atom_int(arena, small);
    char *text = cetta_decint_text(value);
    Atom *atom = text ? atom_bigint(arena, text) : NULL;
    free(text);
    return atom;
}

/* 60 to the n as Python converts that integer to a float: nearest, and
 * refused past the largest float. */
static bool sixty_power(size_t n, double *out) {
    *out = 1.0;
    for (size_t i = 0u; i < n && i < 13u; i++) *out *= 60.0; /* exact */
    if (n <= 13u) return true;
    if (n > 173u) return false;
    CettaDecInt power;
    cetta_decint_init(&power);
    char *text = cetta_decint_set_i64(&power, 60) && cetta_decint_pow(&power, &power, n) ? cetta_decint_text(&power) : NULL;
    bool ok = text && cetta_float_text(text, out) && isfinite(*out);
    cetta_decint_free(&power);
    free(text);
    return ok;
}

/* PyYAML adds the parts of 1:02:30.5 from the last. */
static bool float_value(const Text *text, int sign, double *out, bool *shared_nan) {
    const char *start = text->at, *end = start + text->length;
    *shared_nan = text_is(start, end, ".nan");
    if (*shared_nan) {
        *out = (double)NAN;
        return true;
    }
    if (text_is(start, end, ".inf")) {
        *out = sign * HUGE_VAL;
        return true;
    }
    if (colon_or_end(start, end) == end) {
        if (!read_float(start, text->length, out)) return false;
        *out *= sign;
        return true;
    }
    double total = 0.0;
    for (size_t n = 0u;; n++) {
        const char *at = end;
        double part, power;
        while (at > start && at[-1] != ':') at--;
        if (!read_float(at, (size_t)(end - at), &part) || !sixty_power(n, &power)) return false;
        total += part * power;
        if (at == start) break;
        end = at - 1;
    }
    *out = sign * total;
    return true;
}

/* base64.decodebytes: characters outside the alphabet are passed over, and so
 * is all that follows the padding.  NULL for text it refuses. */
static Atom *binary_atom(Arena *arena, const Node *scalar) {
    uint8_t *bytes = malloc(scalar->length + 1u);
    if (!bytes) return NULL;
    size_t length = 0u;
    unsigned position = 0u, padding = 0u, left = 0u;
    bool ascii = true, ended = false;
    for (size_t i = 0u; i < scalar->length; i++) {
        char c = scalar->text[i];
        if ((unsigned char)c >= 0x80u) ascii = false;
        unsigned value = c >= 'A' && c <= 'Z' ? (unsigned)(c - 'A') : c >= 'a' && c <= 'z' ? (unsigned)(c - 'a') + 26u :
            digit(c) ? (unsigned)(c - '0') + 52u : c == '+' ? 62u : c == '/' ? 63u : 64u;
        if (c == '=' && position >= 2u && position + ++padding >= 4u) ended = true;
        if (ended || value == 64u) continue;
        padding = 0u;
        if (position) bytes[length++] = (uint8_t)(left << 2u * position | value >> (6u - 2u * position));
        left = value;
        position = (position + 1u) % 4u;
    }
    Atom *atom = ascii && (ended || !position) ? atom_string_n(arena, (const char *)bytes, length) : NULL;
    free(bytes);
    return atom ? atom_expr2(arena, atom_symbol(arena, "YamlBinaryV1"), atom) : NULL;
}

/* Days from 1970-01-01 in the proleptic Gregorian calendar. */
static int64_t day_number(int year, int month, int day) {
    int64_t y = month <= 2 ? year - 1 : year, era = y / 400, of_era = y - 400 * era;
    int64_t of_year = (153 * (month + (month > 2 ? -3 : 9)) + 2) / 5 + day - 1;
    return 146097 * era + 365 * of_era + of_era / 4 - of_era / 100 + of_year - 719468;
}

/* A datetime.date or datetime.datetime in isoformat; NULL for text that names
 * none. */
static Atom *timestamp_atom(Arena *arena, Node *node) {
    static const int month_days[] = {31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    Timestamp t;
    if (!read_timestamp(node->text, dollar(node->text, node->length), &t) || t.year < 1 || t.month < 1 ||
        t.month > 12 || t.day < 1 || t.day > month_days[t.month - 1] ||
        (t.month == 2 && t.day == 29 && (t.year % 4 || (t.year % 100 == 0 && t.year % 400))) ||
        t.hour > 23 || t.minute > 59 || t.second > 59 || abs(t.offset_minutes) >= 1440)
        return NULL;
    char date[40], time[48] = "", fraction[16] = "", offset[32] = "";
    snprintf(date, sizeof(date), "%04d-%02d-%02d", t.year, t.month, t.day);
    if (t.has_time) snprintf(time, sizeof(time), "T%02d:%02d:%02d", t.hour, t.minute, t.second);
    if (t.microsecond) snprintf(fraction, sizeof(fraction), ".%06d", t.microsecond);
    if (t.has_offset)
        snprintf(offset, sizeof(offset), "%c%02d:%02d", t.offset_minutes < 0 ? '-' : '+', abs(t.offset_minutes) / 60,
                 abs(t.offset_minutes) % 60);
    char text[sizeof(date) + sizeof(time) + sizeof(fraction) + sizeof(offset)];
    snprintf(text, sizeof(text), "%s%s%s%s", date, time, fraction, offset);
    node->key = t.has_offset ? KEY_INSTANT : t.has_time ? KEY_LOCAL_TIME : KEY_DATE;
    node->instant = (((day_number(t.year, t.month, t.day) * 24 + t.hour) * 60 + t.minute - t.offset_minutes) * 60 +
                     t.second) * 1000000 + t.microsecond;
    return atom_expr3(arena, atom_symbol(arena, "YamlTemporalV1"),
                      atom_symbol(arena, t.has_offset ? "datetime-offset" : t.has_time ? "datetime" : "date"),
                      atom_string(arena, text));
}

static bool bool_value(const Node *scalar, bool *value) {
    static const char *const words[] = {"yes", "true", "on", "no", "false", "off"};
    for (size_t i = 0u; i < 6u; i++) {
        size_t j = 0u, length = strlen(words[i]);
        if (scalar->length != length) continue;
        while (j < length && (scalar->text[j] == words[i][j] || scalar->text[j] == words[i][j] - 32)) j++;
        if (j < length) continue;
        *value = i < 3u;
        return true;
    }
    return false;
}

static bool construct_scalar(Document *document, Node *node) {
    Arena *arena = document->arena;
    const Node *scalar = node->tag == TAG_TIMESTAMP && node->kind != NODE_SCALAR ? NULL : scalar_of(document, node);
    Text text = {0};
    int sign = 1;
    bool truth = false;
    double number = 0.0;
    const char *what = "a date or a time";
    if (!scalar) return refuse(document, INVALID_VALUE, &node->mark, "expected a scalar node");
    switch (node->tag) {
    case TAG_NULL:
        node->key = KEY_NULL;
        node->atom = atom_symbol(arena, "YamlNullV1");
        break;
    case TAG_STR:
        node->key = KEY_TEXT;
        node->atom = atom_string_n(arena, scalar->text, scalar->length);
        break;
    case TAG_BOOL:
        what = "a boolean";
        node->key = KEY_NUMBER;
        if (bool_value(scalar, &truth)) {
            node->number = atom_int(arena, truth);
            node->atom = cetta_library_truth(arena, truth);
        }
        break;
    case TAG_INT: {
        CettaDecInt value;
        cetta_decint_init(&value);
        what = "an integer";
        node->key = KEY_NUMBER;
        if (signed_text(scalar, false, &text, &sign) && int_value(&text, sign, &value))
            node->atom = node->number = int_atom(arena, &value);
        cetta_decint_free(&value);
        break;
    }
    case TAG_FLOAT:
        what = "a float";
        node->key = KEY_NUMBER;
        if (signed_text(scalar, true, &text, &sign) && float_value(&text, sign, &number, &node->shared_nan))
            node->atom = node->number = atom_float(arena, number);
        break;
    case TAG_BINARY:
        what = "base64 text";
        node->key = KEY_BYTES;
        node->atom = binary_atom(arena, scalar);
        break;
    default:
        node->atom = timestamp_atom(arena, node);
        break;
    }
    free(text.at);
    node->state = VALUE_READY;
    return node->atom || refuse(document, INVALID_VALUE, &node->mark, "expected %s", what);
}

/* ── collections ───────────────────────────────────────────────────────── */

/* construct_object: a scalar's value, or a collection to fill later. */
static bool construct(Document *document, uint32_t id) {
    Node *node = &document->nodes[id];
    if (node->state != VALUE_ABSENT) return true;
    switch (node->tag) {
    case TAG_SEQ: case TAG_MAP: case TAG_SET: case TAG_OMAP: case TAG_PAIRS:
        node->state = VALUE_OPEN;
        return list_push(&document->pending, id) || out_of_memory(document);
    case TAG_MERGE: case TAG_VALUE: case TAG_YAML: case TAG_OTHER:
        return refuse(document, INVALID_VALUE, &node->mark, "could not determine a constructor for the tag '%s%s'",
                      node->unknown_tag ? "" : YAML_TAG_PREFIX, node->unknown_tag ? node->unknown_tag : tag_names[node->tag]);
    default:
        return construct_scalar(document, node);
    }
}

/* PyYAML meets its recursion limit near this depth of merges. */
#define MERGE_DEPTH_MAX 1000u

static bool flatten(Document *document, uint32_t id, unsigned depth);

/* The pairs a merge key's value names: a mapping's, or those of a list of
 * mappings, the last mapping's first. */
static bool merged_pairs(Document *document, uint32_t id, unsigned depth, IdList *merge) {
    const Node *value = &document->nodes[id];
    if (value->kind == NODE_MAPPING)
        return flatten(document, id, depth + 1u) && (list_append(merge, &value->children) || out_of_memory(document));
    if (value->kind != NODE_SEQUENCE)
        return refuse(document, INVALID_VALUE, &value->mark,
                      "expected a mapping or list of mappings for merging, but found scalar");
    for (size_t i = 0u; i < value->children.count; i++) {
        uint32_t item = value->children.at[i];
        if (document->nodes[item].kind != NODE_MAPPING)
            return refuse(document, INVALID_VALUE, &document->nodes[item].mark,
                          "expected a mapping for merging, but found %s", kind_names[document->nodes[item].kind]);
        if (!flatten(document, item, depth + 1u)) return false;
    }
    for (size_t i = value->children.count; i-- > 0u;)
        if (!list_append(merge, &document->nodes[value->children.at[i]].children)) return out_of_memory(document);
    return true;
}

/* flatten_mapping: "<<" keys replaced by the pairs they name, which come
 * before the mapping's own; "=" keys are text.  In place, as PyYAML does it:
 * a mapping that merges itself sees the pairs it has left. */
static bool flatten(Document *document, uint32_t id, unsigned depth) {
    Node *mapping = &document->nodes[id];
    if (depth > MERGE_DEPTH_MAX) return refuse(document, INVALID_VALUE, &mapping->mark, "merge keys nest too deeply");
    IdList merge = {0};
    bool ok = true;
    for (size_t i = 0u; ok && i < mapping->children.count;) {
        IdList *pairs = &mapping->children;
        Node *key = &document->nodes[pairs->at[i]];
        uint32_t value = pairs->at[i + 1u];
        if (key->tag == TAG_MERGE) {
            memmove(pairs->at + i, pairs->at + i + 2u, (pairs->count - i - 2u) * sizeof(uint32_t));
            pairs->count -= 2u;
            ok = merged_pairs(document, value, depth, &merge);
        } else {
            if (key->tag == TAG_VALUE) key->tag = TAG_STR;
            i += 2u;
        }
    }
    if (ok && merge.count) {
        if (list_append(&merge, &mapping->children)) {
            IdList own = mapping->children;
            mapping->children = merge;
            merge = own;
        } else {
            ok = out_of_memory(document);
        }
    }
    free(merge.at);
    return ok;
}

static double number_double(const Atom *number) {
    double value = 0.0;
    if (number->ground.gkind == GV_INT) return (double)number->ground.ival;
    if (number->ground.gkind == GV_FLOAT) return number->ground.fval;
    return cetta_float_text(atom_bigint_cstr(number), &value) ? value : 0.0;
}

/* Python's == between integers and floats: exact.  Numbers of equal doubles
 * are equal when the integers they are are. */
static bool same_number(const Atom *left, const Atom *right) {
    double value = number_double(left);
    if (value != number_double(right)) return false;
    if (left->ground.gkind == GV_FLOAT && right->ground.gkind == GV_FLOAT) return true;
    const Atom *const numbers[2] = {left, right};
    CettaDecInt integers[2];
    bool ok = true;
    for (int i = 0; i < 2; i++) {
        cetta_decint_init(&integers[i]);
        ok = ok && (numbers[i]->ground.gkind == GV_INT ? cetta_decint_set_i64(&integers[i], numbers[i]->ground.ival) :
                    numbers[i]->ground.gkind == GV_FLOAT ? isfinite(value) && cetta_decint_set_d(&integers[i], value) :
                    cetta_decint_set_text(&integers[i], atom_bigint_cstr(numbers[i])));
    }
    ok = ok && cetta_decint_cmp(&integers[0], &integers[1]) == 0;
    cetta_decint_free(&integers[0]);
    cetta_decint_free(&integers[1]);
    return ok;
}

static uint64_t key_hash(const Node *key) {
    if (key->key == KEY_NULL) return 0u;
    if (key->key == KEY_TEXT) return hash_bytes(key->atom->ground.sval, atom_string_len(key->atom));
    if (key->key == KEY_BYTES) {
        const Atom *bytes = key->atom->expr.elems[1];
        return hash_bytes(bytes->ground.sval, atom_string_len(bytes));
    }
    if (key->key != KEY_NUMBER) return hash_bytes(&key->instant, sizeof(key->instant));
    double number = number_double(key->number) + 0.0; /* -0.0 is 0.0 */
    return hash_bytes(&number, sizeof(number));
}

typedef struct {
    const Document *document;
    const IdList *pairs;
} Keys;

/* A dict's keys: one object, or equal values. */
static bool same_key(const void *context, uint32_t entry, const void *key) {
    const Keys *keys = context;
    const Node *left = &keys->document->nodes[keys->pairs->at[2u * (size_t)entry]], *right = key;
    if (left == right) return true;
    if (left->key != right->key) return false;
    switch (left->key) {
    case KEY_NULL: return true;
    case KEY_NUMBER: return (left->shared_nan && right->shared_nan) || same_number(left->number, right->number);
    case KEY_TEXT: return atom_string_equal(left->atom, right->atom);
    case KEY_BYTES: return atom_string_equal(left->atom->expr.elems[1], right->atom->expr.elems[1]);
    default: return left->instant == right->instant;
    }
}

/* construct_mapping: a repeated key keeps its first place and takes its last
 * value. */
static bool fill_mapping(Document *document, uint32_t id) {
    Node *mapping = &document->nodes[id];
    if (mapping->kind != NODE_MAPPING)
        return refuse(document, INVALID_VALUE, &mapping->mark, "expected a mapping node, but found %s",
                      kind_names[mapping->kind]);
    if (!flatten(document, id, 0u)) return false;
    IdList *pairs = &mapping->children;
    Keys keys = {document, pairs};
    Table table = {0};
    size_t written = 0u;
    bool ok = true;
    for (size_t i = 0u; ok && i < pairs->count; i += 2u) {
        uint32_t key = pairs->at[i], value = pairs->at[i + 1u], found;
        const Node *node = &document->nodes[key];
        ok = construct(document, key) &&
            (node->key != KEY_NONE || refuse(document, INVALID_VALUE, &node->mark, "found unhashable key")) &&
            construct(document, value);
        if (!ok) break;
        uint64_t hash = key_hash(node);
        if (table_find(&table, hash, same_key, &keys, node, &found)) {
            pairs->at[2u * (size_t)found + 1u] = value;
            continue;
        }
        pairs->at[written] = key;
        pairs->at[written + 1u] = value;
        ok = table_add(&table, hash, (uint32_t)(written / 2u)) || out_of_memory(document);
        written += 2u;
    }
    free(table.slots);
    if (ok) pairs->count = written;
    return ok;
}

/* construct_yaml_omap and construct_yaml_pairs: a list of one-pair mappings. */
static bool fill_pairs(Document *document, const Node *node) {
    if (node->kind != NODE_SEQUENCE)
        return refuse(document, INVALID_VALUE, &node->mark, "expected a sequence, but found %s", kind_names[node->kind]);
    for (size_t i = 0u; i < node->children.count; i++) {
        const Node *pair = &document->nodes[node->children.at[i]];
        if (pair->kind != NODE_MAPPING || pair->children.count != 2u)
            return refuse(document, INVALID_VALUE, &pair->mark, "expected a mapping of length 1");
        if (!construct(document, pair->children.at[0]) || !construct(document, pair->children.at[1])) return false;
    }
    return true;
}

static bool fill(Document *document, uint32_t id) {
    const Node *node = &document->nodes[id];
    if (node->tag == TAG_MAP || node->tag == TAG_SET) return fill_mapping(document, id);
    if (node->tag != TAG_SEQ) return fill_pairs(document, node);
    if (node->kind != NODE_SEQUENCE)
        return refuse(document, INVALID_VALUE, &node->mark, "expected a sequence node, but found %s",
                      kind_names[node->kind]);
    for (size_t i = 0u; i < node->children.count; i++)
        if (!construct(document, node->children.at[i])) return false;
    return true;
}

/* ── the value's atom ──────────────────────────────────────────────────── */

/* The i-th node a collection's value holds, or NO_NODE after the last. */
static uint32_t value_child(const Document *document, const Node *node, size_t i) {
    if (node->tag == TAG_OMAP || node->tag == TAG_PAIRS)
        return i / 2u < node->children.count ? document->nodes[node->children.at[i / 2u]].children.at[i % 2u] : NO_NODE;
    size_t at = node->tag == TAG_SET ? 2u * i : i;
    return at < node->children.count ? node->children.at[at] : NO_NODE;
}

static Atom *collection_atom(Document *document, const Node *node, size_t count) {
    Arena *arena = document->arena;
    Atom **items = malloc((count + 1u) * sizeof(Atom *));
    if (!items) return NULL;
    for (size_t i = 0u; i < count; i++) items[i] = document->nodes[value_child(document, node, i)].atom;
    if (node->tag != TAG_SEQ && node->tag != TAG_SET) {
        Atom *pair = atom_symbol(arena, "YamlPairV1");
        count /= 2u;
        for (size_t i = 0u; i < count; i++) items[i] = atom_expr3(arena, pair, items[2u * i], items[2u * i + 1u]);
    }
    const char *name = node->tag == TAG_SEQ ? "YamlSeqV1" : node->tag == TAG_SET ? "YamlSetV1" :
        node->tag == TAG_MAP ? "YamlMapV1" : "YamlPairsV1";
    Atom *value = atom_expr2(arena, atom_symbol(arena, name), atom_expr(arena, items, (CettaExprLen)count));
    free(items);
    return value;
}

/* The root's atom, each part built before what holds it.  A collection
 * reached while it is being built holds itself. */
static Atom *build(Document *document) {
    typedef struct {
        uint32_t id;
        size_t next;
    } Frame;
    Frame *frames = NULL;
    size_t count = 0u, capacity = 0u;
    uint32_t next = document->root;
    bool ok = true;
    for (;;) {
        Node *node = &document->nodes[next];
        if (node->state == VALUE_BUILDING) {
            ok = refuse(document, "yaml:cyclic", &node->mark, "a value that holds itself");
            break;
        }
        if (node->state == VALUE_OPEN) {
            if (count == capacity) {
                capacity = capacity ? 2u * capacity : 16u;
                Frame *grown = realloc(frames, capacity * sizeof(Frame));
                if (!grown) {
                    ok = out_of_memory(document);
                    break;
                }
                frames = grown;
            }
            node->state = VALUE_BUILDING;
            frames[count++] = (Frame){next, 0u};
        }
        /* The next part not yet looked at, finishing what has none left. */
        while (count && (next = value_child(document, &document->nodes[frames[count - 1u].id],
                                            frames[count - 1u].next++)) == NO_NODE) {
            Node *whole = &document->nodes[frames[--count].id];
            whole->atom = collection_atom(document, whole, frames[count].next - 1u);
            whole->state = VALUE_READY;
            if (!whole->atom) ok = out_of_memory(document);
        }
        if (!ok || !count) break;
    }
    free(frames);
    return ok ? document->nodes[document->root].atom : NULL;
}

/* construct_document. */
static Atom *document_atom(Document *document) {
    bool ok = construct(document, document->root);
    for (size_t i = 0u; ok && i < document->pending.count; i++) ok = fill(document, document->pending.at[i]);
    return ok ? build(document) : NULL;
}

/* ── streams ───────────────────────────────────────────────────────────── */

static Atom *failed(Arena *arena, const char *kind, const char *detail) {
    return atom_expr3(arena, atom_symbol(arena, "yaml:failed"), atom_symbol(arena, kind), atom_string(arena, detail));
}

/* The next document's start (found), or the stream's end. */
static bool next_document(Document *document, yaml_parser_t *parser, bool *found) {
    yaml_event_type_t type;
    do {
        yaml_event_t event;
        if (!g_yaml.parser_parse(parser, &event)) return parser_problem(document, parser);
        type = event.type;
        g_yaml.event_delete(&event);
    } while (type == YAML_STREAM_START_EVENT);
    *found = type == YAML_DOCUMENT_START_EVENT;
    return true;
}

static Atom *load(Arena *arena, const char *text, size_t length, bool all) {
    if (!yaml_available()) return failed(arena, "yaml:unavailable", "libyaml-0.so.2 is not installed");
    yaml_parser_t parser;
    if (!g_yaml.parser_initialize(&parser)) return failed(arena, "yaml:capacity", "out of memory");
    g_yaml.parser_set_input_string(&parser, (const unsigned char *)text, length);
    Atom **values = NULL, *answer = NULL;
    size_t count = 0u, capacity = 0u;
    for (bool found = true; found && !answer;) {
        Document document = {.arena = arena, .root = NO_NODE};
        found = false;
        if (next_document(&document, &parser, &found) && found) {
            Atom *value = NULL;
            if (count && !all) refuse(&document, "yaml:invalid", NULL, "expected a single document in the stream");
            else if (compose(&document, &parser)) value = document_atom(&document);
            if (value && count == capacity) {
                capacity = capacity ? 2u * capacity : 4u;
                Atom **grown = realloc(values, capacity * sizeof(Atom *));
                if (grown) values = grown;
                else out_of_memory(&document);
            }
            if (value && !document.failure) values[count++] = value;
        }
        if (document.failure) answer = failed(arena, document.failure, document.detail);
        document_free(&document);
    }
    if (!answer && all)
        answer = atom_expr2(arena, atom_symbol(arena, "YamlDocumentsV1"), atom_expr(arena, values, (CettaExprLen)count));
    if (!answer) answer = count ? values[0] : atom_symbol(arena, "YamlNullV1");
    free(values);
    g_yaml.parser_delete(&parser);
    return answer;
}

static Atom *yaml_value(Arena *arena, Atom **args, uint32_t nargs) {
    const char *operation = nargs == 2u && args[0] && args[0]->kind == ATOM_SYMBOL && args[1] &&
        args[1]->kind == ATOM_EXPR && args[1]->expr.len == 1u ? atom_name_cstr(args[0]) : "";
    bool all = !strcmp(operation, "safe-load-all");
    const Atom *text = all || !strcmp(operation, "safe-load") ? args[1]->expr.elems[0] : NULL;
    if (!text || text->kind != ATOM_GROUNDED || text->ground.gkind != GV_STRING)
        return failed(arena, "yaml:invalid-argument", "expected the document as text");
    return load(arena, text->ground.sval, atom_string_len(text), all);
}
#else
static Atom *yaml_value(Arena *arena, Atom **args, uint32_t nargs) {
    (void)args;
    (void)nargs;
    return atom_expr3(arena, atom_symbol(arena, "yaml:failed"), atom_symbol(arena, "yaml:unavailable"),
                      atom_string(arena, "this build has no YAML reader (ENABLE_YAML=0)"));
}
#endif

bool cetta_yaml_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                     Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    (void)ctx;
    if (!atom_is_symbol(head, "__cetta_lib_yaml")) return false;
    *out = cetta_call_completed_value(yaml_value(arena, args, nargs));
    return true;
}
