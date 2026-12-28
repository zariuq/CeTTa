/* What a character is: its class for the reader, its other form, and the types
 * of SWI-Prolog's char_type/2 and code_type/2. */
#include "activation.h"
#include "native/unicode_class_v1.h"
#include "str_natives.h"
#include "utf8.h"
#include <pthread.h>

/* The first class that has one of the character's Unicode properties. */
static struct {
    const char *property, *value;
    CharClass class;
    UnicodeV1Ranges ranges;
} unicode_classes[] = {
    {"General_Category", "Lu", CHAR_CAPITAL, {0}},
    {"XID_Start", NULL, CHAR_LETTER, {0}},
    {"XID_Continue", NULL, CHAR_EXTENDER, {0}},
    {"General_Category", "Zl", CHAR_LAYOUT, {0}},
    {"General_Category", "Zp", CHAR_LAYOUT, {0}},
    {"General_Category", "S", CHAR_SOLO, {0}},
    {"General_Category", "Po", CHAR_SOLO, {0}},
    {"General_Category", "Pd", CHAR_SOLO, {0}},
    {"General_Category", "Pc", CHAR_SOLO, {0}},
    {"General_Category", "P", CHAR_BRACKET, {0}},
};
#define UNICODE_CLASSES (sizeof(unicode_classes) / sizeof(*unicode_classes))
static void find_unicode_classes(void) {
    for (size_t i = 0; i < UNICODE_CLASSES; i++)
        unicode_v1_property(unicode_classes[i].property, unicode_classes[i].value,
                            &unicode_classes[i].ranges);
}
static bool in_ranges(UnicodeV1Ranges ranges, uint32_t c) {
    size_t low = 0, high = ranges.len;
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        if (c > ranges.items[middle].high)
            low = middle + 1;
        else if (c < ranges.items[middle].low)
            high = middle;
        else
            return true;
    }
    return false;
}
bool pl_has_property(int c, const char *name) {
    UnicodeV1Ranges ranges;
    return unicode_v1_character_class(name, &ranges) && in_ranges(ranges, (uint32_t)c);
}
/* The characters that take two columns, which Unicode calls wide or fullwidth. */
static const CettaLpNativeUnicodeRange wide_characters[] = {
    {0x1100, 0x115f}, {0x231a, 0x231b}, {0x2329, 0x232a}, {0x23e9, 0x23ec}, {0x23f0, 0x23f0},
    {0x23f3, 0x23f3}, {0x25fd, 0x25fe}, {0x2614, 0x2615}, {0x2630, 0x2637}, {0x2648, 0x2653},
    {0x267f, 0x267f}, {0x268a, 0x268f}, {0x2693, 0x2693}, {0x26a1, 0x26a1}, {0x26aa, 0x26ab},
    {0x26bd, 0x26be}, {0x26c4, 0x26c5}, {0x26ce, 0x26ce}, {0x26d4, 0x26d4}, {0x26ea, 0x26ea},
    {0x26f2, 0x26f3}, {0x26f5, 0x26f5}, {0x26fa, 0x26fa}, {0x26fd, 0x26fd}, {0x2705, 0x2705},
    {0x270a, 0x270b}, {0x2728, 0x2728}, {0x274c, 0x274c}, {0x274e, 0x274e}, {0x2753, 0x2755},
    {0x2757, 0x2757}, {0x2795, 0x2797}, {0x27b0, 0x27b0}, {0x27bf, 0x27bf}, {0x2b1b, 0x2b1c},
    {0x2b50, 0x2b50}, {0x2b55, 0x2b55}, {0x2e80, 0x2e99}, {0x2e9b, 0x2ef3}, {0x2f00, 0x2fd5},
    {0x2ff0, 0x3029}, {0x302e, 0x303e}, {0x3041, 0x3096}, {0x309b, 0x30ff}, {0x3105, 0x312f},
    {0x3131, 0x318e}, {0x3190, 0x31e5}, {0x31ef, 0x321e}, {0x3220, 0x3247}, {0x3250, 0xa48c},
    {0xa490, 0xa4c6}, {0xa960, 0xa97c}, {0xac00, 0xd7a3}, {0xf900, 0xfaff}, {0xfe10, 0xfe19},
    {0xfe30, 0xfe52}, {0xfe54, 0xfe66}, {0xfe68, 0xfe6b}, {0xff01, 0xff60}, {0xffe0, 0xffe6},
    {0x16fe0, 0x16fe3}, {0x16ff0, 0x16ff6}, {0x17000, 0x18cd5}, {0x18cff, 0x18d1e},
    {0x18d80, 0x18df2}, {0x1aff0, 0x1aff3}, {0x1aff5, 0x1affb}, {0x1affd, 0x1affe},
    {0x1b000, 0x1b122}, {0x1b132, 0x1b132}, {0x1b150, 0x1b152}, {0x1b155, 0x1b155},
    {0x1b164, 0x1b167}, {0x1b170, 0x1b2fb}, {0x1d300, 0x1d356}, {0x1d360, 0x1d376},
    {0x1f004, 0x1f004}, {0x1f0cf, 0x1f0cf}, {0x1f18e, 0x1f18e}, {0x1f191, 0x1f19a},
    {0x1f200, 0x1f202}, {0x1f210, 0x1f23b}, {0x1f240, 0x1f248}, {0x1f250, 0x1f251},
    {0x1f260, 0x1f265}, {0x1f300, 0x1f320}, {0x1f32d, 0x1f335}, {0x1f337, 0x1f37c},
    {0x1f37e, 0x1f393}, {0x1f3a0, 0x1f3ca}, {0x1f3cf, 0x1f3d3}, {0x1f3e0, 0x1f3f0},
    {0x1f3f4, 0x1f3f4}, {0x1f3f8, 0x1f43e}, {0x1f440, 0x1f440}, {0x1f442, 0x1f4fc},
    {0x1f4ff, 0x1f53d}, {0x1f54b, 0x1f54e}, {0x1f550, 0x1f567}, {0x1f57a, 0x1f57a},
    {0x1f595, 0x1f596}, {0x1f5a4, 0x1f5a4}, {0x1f5fb, 0x1f64f}, {0x1f680, 0x1f6c5},
    {0x1f6cc, 0x1f6cc}, {0x1f6d0, 0x1f6d2}, {0x1f6d5, 0x1f6d8}, {0x1f6dc, 0x1f6df},
    {0x1f6eb, 0x1f6ec}, {0x1f6f4, 0x1f6fc}, {0x1f7e0, 0x1f7eb}, {0x1f7f0, 0x1f7f0},
    {0x1f90c, 0x1f93a}, {0x1f93c, 0x1f945}, {0x1f947, 0x1f9ff}, {0x1fa70, 0x1fa7c},
    {0x1fa80, 0x1fa8a}, {0x1fa8e, 0x1fac6}, {0x1fac8, 0x1fac8}, {0x1facd, 0x1fadc},
    {0x1fadf, 0x1faea}, {0x1faef, 0x1faf8}, {0x20000, 0x2fffd}, {0x30000, 0x3fffd},
};
/* The marks that combine with a letter and the characters that only control
 * something. These and the later parts of a Korean syllable take no column. */
static UnicodeV1Ranges marks[3];
static void find_marks(void) {
    static const char *const categories[] = {"Mn", "Me", "Cf"};
    for (size_t i = 0; i < 3; i++)
        unicode_v1_property("General_Category", categories[i], &marks[i]);
}
unsigned pl_character_width(uint32_t c) {
    static pthread_once_t found = PTHREAD_ONCE_INIT;
    if (c < 0x300)
        return c >= ' ' && (c < 0x7f || c >= 0xa0);
    if (c >= 0x1160 && c <= 0x11ff)
        return 0;
    pthread_once(&found, find_marks);
    for (size_t i = 0; i < 3; i++)
        if (in_ranges(marks[i], c))
            return 0;
    size_t n = sizeof(wide_characters) / sizeof(*wide_characters);
    return 1 + in_ranges((UnicodeV1Ranges){wide_characters, n}, c);
}
/* The column that a terminal goes on in after C. An escape sequence takes no
 * column, and *ESCAPE is the part of one that the characters before C reach. */
uint64_t pl_next_column(uint64_t column, uint8_t *escape, uint32_t c) {
    enum { OUTSIDE, START, MIDDLE, PARAMETERS, STRING, STRING_END };
    unsigned part = *escape;
    *escape = OUTSIDE;
    if (c == 033) {
        *escape = part == STRING ? STRING_END : START;
        return column;
    }
    switch (c < ' ' ? OUTSIDE : part) {
    case START:
        if (c == '[' || c == ']') {
            *escape = c == '[' ? PARAMETERS : STRING;
            return column;
        } /* fallthrough */
    case MIDDLE:
        if (c < '0')
            *escape = MIDDLE;
        return column;
    case PARAMETERS:
        if (c >= 0x7f)
            break;
        if (c < '@')
            *escape = PARAMETERS;
        return column;
    case STRING: *escape = STRING; return column;
    case STRING_END:
        if (c == '\\')
            return column;
        break;
    default: break;
    }
    switch (c) {
    case '\n':
    case '\r': return 0;
    case '\b': return column - (column > 0);
    case '\t': return (column | 7) + 1;
    default: return column + pl_character_width(c);
    }
}
void pl_count_character(PlPosition *at, uint32_t c) {
    at->characters++;
    at->line += c == '\n';
    at->column = pl_next_column(at->column, &at->escape, c);
}
CharClass pl_unicode_class(int c) {
    static pthread_once_t found = PTHREAD_ONCE_INIT;
    pthread_once(&found, find_unicode_classes);
    /* Raised and lowered digits can continue a name. */
    if (c == 0xb2 || c == 0xb3 || c == 0xb9 || c == 0x2070 || (c >= 0x2074 && c <= 0x2079) ||
        (c >= 0x2080 && c <= 0x2089))
        return CHAR_EXTENDER;
    /* The next line, and the marks that show the direction of a text. */
    if (c == 0x85 || c == 0x200e || c == 0x200f)
        return CHAR_LAYOUT;
    for (size_t i = 0; i < UNICODE_CLASSES; i++)
        if (in_ranges(unicode_classes[i].ranges, (uint32_t)c))
            return unicode_classes[i].class == CHAR_EXTENDER && pl_has_property(c, "P")
                       ? CHAR_CONNECTOR
                       : unicode_classes[i].class;
    return CHAR_OTHER;
}
/* The character's own capital or small form. A letter whose capital form is
 * a sequence, as that of the sharp s, has none. */
uint32_t pl_change_case(uint32_t c, bool upper) {
    uint32_t from = 0, to = c;
    size_t low = 0, high = cetta_str_case_first_count(upper);
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        cetta_str_case_first_at(upper, middle, &from, &to);
        if (from == c)
            break;
        if (from < c)
            low = middle + 1;
        else
            high = middle;
    }
    if (from != c)
        return c;
    const uint32_t *forms = NULL;
    UnicodeV1Ranges titles;
    size_t n = 0;
    if (!upper || c == 0x131)
        return to;
    unicode_v1_simple_fold_class(c, &forms, &n);
    for (size_t i = 0; i < n; i++)
        if (forms[i] == to)
            return to;
    for (size_t i = 0; i < n && unicode_v1_character_class("Lt", &titles); i++)
        if (in_ranges(titles, forms[i]))
            return forms[i];
    return c;
}
/* Characters that take no column though they are no marks, and those of
 * East_Asian_Width W or F in Unicode 16. */
static const CettaLpNativeUnicodeRange narrow[] = {{0, 0}, {0x1160, 0x11ff}}, wide[] = {
    {0x1100, 0x115f}, {0x231a, 0x231b}, {0x2329, 0x232a}, {0x23e9, 0x23ec}, {0x23f0, 0x23f0},
    {0x23f3, 0x23f3}, {0x25fd, 0x25fe}, {0x2614, 0x2615}, {0x2630, 0x2637}, {0x2648, 0x2653},
    {0x267f, 0x267f}, {0x268a, 0x268f}, {0x2693, 0x2693}, {0x26a1, 0x26a1}, {0x26aa, 0x26ab},
    {0x26bd, 0x26be}, {0x26c4, 0x26c5}, {0x26ce, 0x26ce}, {0x26d4, 0x26d4}, {0x26ea, 0x26ea},
    {0x26f2, 0x26f3}, {0x26f5, 0x26f5}, {0x26fa, 0x26fa}, {0x26fd, 0x26fd}, {0x2705, 0x2705},
    {0x270a, 0x270b}, {0x2728, 0x2728}, {0x274c, 0x274c}, {0x274e, 0x274e}, {0x2753, 0x2755},
    {0x2757, 0x2757}, {0x2795, 0x2797}, {0x27b0, 0x27b0}, {0x27bf, 0x27bf}, {0x2b1b, 0x2b1c},
    {0x2b50, 0x2b50}, {0x2b55, 0x2b55}, {0x2e80, 0x2e99}, {0x2e9b, 0x2ef3}, {0x2f00, 0x2fd5},
    {0x2ff0, 0x303e}, {0x3041, 0x3096}, {0x3099, 0x30ff}, {0x3105, 0x312f}, {0x3131, 0x318e},
    {0x3190, 0x31e5}, {0x31ef, 0x321e}, {0x3220, 0x3247}, {0x3250, 0xa48c}, {0xa490, 0xa4c6},
    {0xa960, 0xa97c}, {0xac00, 0xd7a3}, {0xf900, 0xfaff}, {0xfe10, 0xfe19}, {0xfe30, 0xfe52},
    {0xfe54, 0xfe66}, {0xfe68, 0xfe6b}, {0xff01, 0xff60}, {0xffe0, 0xffe6}, {0x16fe0, 0x16fe4},
    {0x16ff0, 0x16ff1}, {0x17000, 0x187f7}, {0x18800, 0x18cd5}, {0x18cff, 0x18d08},
    {0x1aff0, 0x1aff3}, {0x1aff5, 0x1affb}, {0x1affd, 0x1affe}, {0x1b000, 0x1b122},
    {0x1b132, 0x1b132}, {0x1b150, 0x1b152}, {0x1b155, 0x1b155}, {0x1b164, 0x1b167},
    {0x1b170, 0x1b2fb}, {0x1d300, 0x1d356}, {0x1d360, 0x1d376}, {0x1f004, 0x1f004},
    {0x1f0cf, 0x1f0cf}, {0x1f18e, 0x1f18e}, {0x1f191, 0x1f19a}, {0x1f200, 0x1f202},
    {0x1f210, 0x1f23b}, {0x1f240, 0x1f248}, {0x1f250, 0x1f251}, {0x1f260, 0x1f265},
    {0x1f300, 0x1f320}, {0x1f32d, 0x1f335}, {0x1f337, 0x1f37c}, {0x1f37e, 0x1f393},
    {0x1f3a0, 0x1f3ca}, {0x1f3cf, 0x1f3d3}, {0x1f3e0, 0x1f3f0}, {0x1f3f4, 0x1f3f4},
    {0x1f3f8, 0x1f43e}, {0x1f440, 0x1f440}, {0x1f442, 0x1f4fc}, {0x1f4ff, 0x1f53d},
    {0x1f54b, 0x1f54e}, {0x1f550, 0x1f567}, {0x1f57a, 0x1f57a}, {0x1f595, 0x1f596},
    {0x1f5a4, 0x1f5a4}, {0x1f5fb, 0x1f64f}, {0x1f680, 0x1f6c5}, {0x1f6cc, 0x1f6cc},
    {0x1f6d0, 0x1f6d2}, {0x1f6d5, 0x1f6d7}, {0x1f6dc, 0x1f6df}, {0x1f6eb, 0x1f6ec},
    {0x1f6f4, 0x1f6fc}, {0x1f7e0, 0x1f7eb}, {0x1f7f0, 0x1f7f0}, {0x1f90c, 0x1f93a},
    {0x1f93c, 0x1f945}, {0x1f947, 0x1f9ff}, {0x1fa70, 0x1fa7c}, {0x1fa80, 0x1fa89},
    {0x1fa8f, 0x1fac6}, {0x1face, 0x1fadc}, {0x1fadf, 0x1fae9}, {0x1faf0, 0x1faf8},
    {0x20000, 0x2fffd}, {0x30000, 0x3fffd},
};

/* What the argument of a type is: the capital or the small form of the
 * character, the character that closes it, its weight as a digit, its columns. */
typedef enum { NOTHING, CAPITAL, SMALL, CLOSING, WEIGHT, DECIMAL, COLUMNS } CharacterFact;
/* The characters of a type are those of its classes and ranges, or all if it
 * names nothing, less some classes, from FIRST to LAST, and the others. */
typedef struct {
    const char *name;
    CharacterFact argument;
    bool itself; /* the argument can be the character itself as well */
    const char *classes[4], *less[6], *others;
    UnicodeV1Ranges ranges;
    uint32_t first, last;
    UnicodeV1Set set; /* made at its first use */
} CharacterType;
#define RAISED "\u00b2\u00b3\u00b9\u2070\u2074\u2075\u2076\u2077\u2078\u2079"
#define LOWERED "\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089"
#define LINE_ENDS "\n\v\f\r\xc2\x85\u2028\u2029"
#define HIDDEN "Cc", "Cf", "Cn"
static CharacterType types[] = {
    /* In the order in which SWI-Prolog lists the types of a character. */
    {"alnum", .classes = {"Alphabetic", "N"}},
    {"alpha", .classes = {"Alphabetic"}},
    {"csym", .classes = {"L", "N"}, .last = 0x7f, .others = "_"},
    {"csymf", .classes = {"L"}, .last = 0x7f, .others = "_"},
    {"prolog_var_start", .classes = {"Lu"}, .others = "_"},
    {"prolog_atom_start", .classes = {"XID_Start"}, .less = {"Lu"}},
    {"prolog_identifier_continue", .classes = {"XID_Continue"}, .others = RAISED LOWERED},
    {"prolog_symbol", .others = "#$&*+-./:<=>?@\\^~"},
    {"prolog_solo", .classes = {"S", "Po", "Pd", "Pc"}, .first = 0x80, .others = "!%;"},
    {"pattern_syntax", .classes = {"Pattern_Syntax"}, .less = {"Ps", "Pe", "Pi", "Pf", "Cn"}},
    {"decimal", .classes = {"Nd"}},
    {"decimal", DECIMAL, .classes = {"Nd"}},
    {"ascii", .last = 0x7f},
    {"white", .classes = {"Zs"}, .others = "\t"},
    {"cntrl", .classes = {"Cc", "Cf"}},
    {"digit", .others = "0123456789"},
    {"print", .less = {HIDDEN}},
    {"graph", .less = {HIDDEN, "Z"}},
    {"space", .classes = {"Z"}, .others = "\t\n\v\f\r\xc2\x85"},
    {"end_of_line", .others = LINE_ENDS},
    {"prolog_end_of_line", .others = LINE_ENDS},
    {"prolog_layout", .classes = {"Pattern_White_Space"}},
    {"newline", .others = "\n"},
    {"lower", .classes = {"Lowercase"}},
    {"upper", .classes = {"Uppercase"}},
    {"punct", .less = {HIDDEN, "Z", "Alphabetic", "N"}},
    {"period", .classes = {"Sentence_Terminal"}},
    {"quote", .classes = {"Pi", "Pf"}, .others = "\"'`"},
    {"lower", CAPITAL, .classes = {"Lowercase"}},
    {"upper", SMALL, .classes = {"Uppercase"}},
    {"to_lower", CAPITAL, .itself = true},
    {"to_upper", SMALL, .itself = true},
    {"paren", CLOSING, .classes = {"Ps"}},
    {"quote", CLOSING, .classes = {"Pi"}, .others = "\"'`"},
    {"digit", WEIGHT, .others = "0123456789"},
    {"xdigit", WEIGHT, .others = "0123456789ABCDEFabcdef"},
    {"width", COLUMNS},
    /* No types: the characters that take no column, and those that take two. */
    {NULL, .classes = {"Mn", "Me", "Cf"}, .ranges = {narrow, sizeof(narrow) / sizeof(*narrow)}},
    {NULL, .ranges = {wide, sizeof(wide) / sizeof(*wide)}},
};
enum { TYPES = sizeof(types) / sizeof(*types) - 2, NARROW = TYPES, WIDE = TYPES + 1 };
/* Also in place of a character: no character, a wrong argument, no argument. */
enum { NONE = -1, FAULT = -2, ANY = -3 };

static bool combine(UnicodeV1Set *set, UnicodeV1Operation operation, UnicodeV1Ranges ranges) {
    UnicodeV1Set other = {0};
    bool ok = unicode_v1_set_project(UNICODE_V1_SCALARS, ranges, &other) == UNICODE_V1_OK &&
              unicode_v1_set_combine(operation, set, &other, set) == UNICODE_V1_OK;
    unicode_v1_set_free(&other);
    return ok;
}
static bool make_set(CharacterType *t) {
    UnicodeV1Set set = {.domain = UNICODE_V1_SCALARS};
    CettaLpNativeUnicodeRange part = {t->first, t->last ? t->last : 0x10ffff};
    UnicodeV1Ranges within = {&part, 1}, ranges = t->ranges;
    bool all = !ranges.len && !t->classes[0] && !t->others;
    bool ok = combine(&set, UNICODE_V1_UNION, all ? within : ranges);
    for (size_t i = 0; ok && i < sizeof(t->classes) / sizeof(*t->classes) && t->classes[i]; i++)
        ok = unicode_v1_character_class(t->classes[i], &ranges) &&
             combine(&set, UNICODE_V1_UNION, ranges);
    for (size_t i = 0; ok && i < sizeof(t->less) / sizeof(*t->less) && t->less[i]; i++)
        ok = unicode_v1_character_class(t->less[i], &ranges) &&
             combine(&set, UNICODE_V1_DIFFERENCE, ranges);
    ok = ok && combine(&set, UNICODE_V1_INTERSECTION, within);
    for (const char *s = t->others; ok && s && *s;) {
        part.low = part.high = (uint32_t)pl_code(&s);
        ok = combine(&set, UNICODE_V1_UNION, within);
    }
    if (ok)
        t->set = set;
    else
        unicode_v1_set_free(&set);
    return ok;
}
/* The first character of the type from C on. */
static int next_character(CharacterType *t, int c) {
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lock);
    bool made = t->set.len || make_set(t);
    pthread_mutex_unlock(&lock);
    if (!made)
        pl_exhausted();
    size_t low = 0, high = t->set.len;
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        if ((int)t->set.items[middle].high < c)
            low = middle + 1;
        else
            high = middle;
    }
    if (low == t->set.len)
        return NONE;
    int least = (int)t->set.items[low].low;
    return least > c ? least : c;
}
/* A quotation mark is closed by the next character, a bracket by one of the
 * next two. Brackets that are not mirrored in text from right to left, those
 * for vertical text and one low quotation mark, count as unpaired. */
static int closing(int c) {
    if (c == '"' || c == '\'' || c == '`')
        return c;
    if (c == 0xab)
        return 0xbb;
    if (c == 0x298d || c == 0x298f)
        return c == 0x298d ? 0x2990 : 0x298e;
    if (pl_has_property(c + 1, "Pf"))
        return c + 1;
    for (int d = c + 1; d <= c + 2 && pl_has_property(c, "Bidi_Mirrored"); d++)
        if (pl_has_property(d, "Pe"))
            return d;
    return NONE;
}
int pl_closing(int c, bool *quotes) {
    *quotes = pl_has_property(c, "Pi");
    return *quotes || pl_has_property(c, "Ps") ? closing(c) : NONE;
}
/* The argument of the type for one of its characters. */
static int argument_of(const CharacterType *t, int c) {
    uint32_t value;
    switch (t->argument) {
    case NOTHING: return 0;
    case CAPITAL: return (int)pl_change_case((uint32_t)c, true);
    case SMALL: return (int)pl_change_case((uint32_t)c, false);
    case CLOSING: return closing(c);
    case WEIGHT: return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10;
    case DECIMAL: return unicode_v1_decimal_value((uint32_t)c, &value, NULL) ? (int)value : NONE;
    case COLUMNS: break;
    }
    if (c != 0xad && next_character(&types[NARROW], c) == c)
        return 0;
    if (c < 0x20 || (c >= 0x7f && c < 0xa0))
        return NONE;
    return next_character(&types[WIDE], c) == c ? 2 : 1;
}
static bool has_type(CharacterType *t, int c) {
    return next_character(t, c) == c && argument_of(t, c) != NONE;
}

/* Restrict the same scalar set as code_type/2 to its ASCII prefix.
 * A type with an argument may also compute a value and needs the
 * ordinary relation. SIZE_MAX leaves it, or a longer set, there. */
size_t pl_ascii_intervals(Name name, PlCodeInterval *out, size_t capacity) {
    for (CharacterType *t = types; t < types + TYPES; ++t) {
        if (t->argument != NOTHING || strcmp(t->name, name))
            continue;
        (void)next_character(t, 0); /* initialize the immutable set once */
        size_t n = 0;
        while (n < t->set.len && t->set.items[n].low < 128) {
            if (n == capacity)
                return SIZE_MAX;
            uint32_t high = t->set.items[n].high;
            out[n] = (PlCodeInterval){(uint8_t)t->set.items[n].low,
                                      (uint8_t)(high < 128 ? high : 127)};
            ++n;
        }
        return n;
    }
    return SIZE_MAX;
}
/* The first character from C on that has the type with this argument. */
static int find_character(CharacterType *t, int c, int argument) {
    CharacterType *in = t;
    if (t->argument == COLUMNS && (argument == 0 || argument == 2))
        in = &types[argument ? WIDE : NARROW];
    for (; (c = next_character(in, c)) != NONE; c++) {
        int found = argument_of(t, c);
        if (found != NONE && (argument == ANY || found == argument))
            break;
    }
    return c;
}
/* A related form or a weight belongs to one character. */
static int character_with(CharacterType *t, int argument) {
    bool upper = t->argument == SMALL;
    if (t->argument != WEIGHT)
        return t->itself || pl_has_property(argument, upper ? "Lowercase" : "Uppercase")
                   ? (int)pl_change_case((uint32_t)argument, upper)
                   : NONE;
    int c = argument < 10 ? '0' + argument : 'a' + argument - 10;
    return argument < 16 && next_character(t, c) == c ? c : NONE;
}
/* A character is given by its name or its code, or by a list or a string of
 * just this one. The end of a file counts as one where END says so. */
bool pl_given_character(Pl *p, Atom *x, uint32_t *c) {
    Atom *v = pl_value(p, x);
    if (pl_is_character(p, v, c) || (pl_swi(p) && pl_is_code(v, c)))
        return true;
    if (pl_swi(p) && pl_is_int64(v))
        return pl_atom_type(p, "character_code", x);
    CettaText t;
    uint32_t width;
    return (pl_swi(p) && pl_argument_text(p, v, PL_TEXT_LIST, NULL, &t) &&
            cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, 0, c, &width) &&
            width == t.len) ||
           pl_atom_type(p, "character", x);
}
static int given_character(Pl *p, Atom *x, bool end) {
    const Atom *v = pl_scan_resolve(p, x);
    if (end && ((pl_is_int64(v) && v->ground.ival == -1) || atom_is_symbol((Atom *)v, "end_of_file")))
        return -1;
    uint32_t c;
    return pl_given_character(p, x, &c) ? (int)c : FAULT;
}
static int given_argument(Pl *p, const CharacterType *t, Atom *x) {
    x = pl_scan_resolve(p, x);
    if (x->kind == ATOM_VAR)
        return ANY;
    int c = t->argument <= WEIGHT ? given_character(p, x, false) : 0;
    if (t->argument < WEIGHT || c == FAULT)
        return c;
    return pl_is_int64(x) && x->ground.ival >= 0 && x->ground.ival < 16 ? (int)x->ground.ival : NONE;
}
static Atom *named(Pl *p, Name name) {
    Atom *a = atom_symbol(&p->run.scan->terms, name);
    if (!a)
        pl_exhausted();
    return a;
}
static Atom *character(Pl *p, int c, bool codes) {
    return codes ? pl_integer_atom(p, c) : c == -1 ? named(p, "end_of_file") : pl_character_atom(p, (uint32_t)c);
}
static Atom *shown_argument(Pl *p, const CharacterType *t, int c, bool codes) {
    int value = argument_of(t, c);
    return t->argument < WEIGHT ? character(p, value, codes) : pl_integer_atom(p, value);
}
/* char_type/2 and code_type/2. The next answer is for the next type of the
 * given character, or for the next character of the given type. */
bool pl_character_type(Pl *p, const PlCall *call) {
    Atom *x = pl_value(p, call->args[0]), *type = pl_value(p, call->args[1]);
    bool codes = call->signature->variant & PL_CODES, given = x->kind != ATOM_VAR;
    int c = given ? given_character(p, x, true) : 0, wanted = ANY;
    if (c == FAULT)
        return false;
    if (c == -1)
        return meet(p, type, character(p, c, false));
    if (atom_is_symbol(type, "end_of_file"))
        return !given && meet(p, x, character(p, -1, codes));
    CharacterType *t = types, *end = types + TYPES;
    if (type->kind == ATOM_VAR) {
        if (!given)
            return pl_instantiation(p);
        /* Every character has another form, if only itself. */
        for (t += call->position; !has_type(t, c); t++)
            ;
        CharacterType *next = t + 1;
        while (next < end && !has_type(next, c))
            next++;
        if (next < end)
            pl_further(p, call, (uint64_t)(next - types));
        Atom *name = named(p, t->name);
        if (t->argument == NOTHING)
            return meet(p, type, name);
        Atom *argument = shown_argument(p, t, c, codes);
        return meet(p, type, pl_compose(p, name, &argument, 1));
    }
    Atom *argument = type->kind == ATOM_EXPR && type->expr.len == 2 ? type->expr.elems[1] : NULL;
    Atom *name = argument ? type->expr.elems[0] : type;
    while (t < end && (!atom_is_symbol(name, t->name) || (t->argument != NOTHING) != !!argument))
        t++;
    if (t == end)
        return pl_atom_type(p, "char_type", type);
    if (given && !has_type(t, c))
        return false;
    if (argument)
        wanted = given_argument(p, t, argument);
    if (wanted == FAULT || wanted == NONE)
        return false;
    if (given && wanted != ANY)
        return wanted == argument_of(t, c) || (t->itself && wanted == c);
    if (!given && wanted != ANY && (t->argument <= SMALL || t->argument == WEIGHT)) {
        c = character_with(t, wanted);
        return c != NONE && meet(p, x, character(p, c, codes));
    }
    if (!given) {
        c = find_character(t, (int)call->position, wanted);
        int next = c == NONE ? NONE : find_character(t, c + 1, wanted);
        if (next != NONE)
            pl_further(p, call, (uint64_t)next);
        if (c == NONE || !meet(p, x, character(p, c, codes)))
            return false;
    }
    return !argument || wanted != ANY || meet(p, argument, shown_argument(p, t, c, codes));
}
