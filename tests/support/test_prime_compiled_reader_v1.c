#include "generated/prime_reader_direct_v1.generated.h"
#include "match.h"
#include "parser.h"
#include "prime_compiled_reader.h"
#include "prime_semantics.h"
#include "symbol.h"
#include "term_universe.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *label;
    const char *source;
    bool accepted;
} PrimeReaderCaseV1;

typedef struct {
    unsigned passed;
    unsigned failed;
} TestCounts;

/* Room for the plan's token rules in the mutation cases below. */
#define PRIME_READER_RULES_CAP 16u

/* A form over two long numerals, written over several lines: the product
 * of the binary numerals 2^33 + 1 and 2^31 + 1, and two 21-digit decimal
 * numerals.  The same form on one line, and the form with the close of
 * `cost:firings` missing, which is the source an earlier fixture had. */
#define LONG_BIT33 \
    "(bit1 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 " \
    "(bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 " \
    "(bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 " \
    "one)))))))))))))))))))))))))))))))))"
#define LONG_BIT31 \
    "(bit1 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 " \
    "(bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 " \
    "(bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 one)))))))))))))))))))))))))))))))"
#define LONG_FORM_HEAD "!(let ($values $n) (cost:firings\n      (pmul " LONG_BIT33 "\n            " LONG_BIT31
#define LONG_FORM_TAIL \
    "\n   (quote (product-by-equations (firings $n)\n          (decimal 123456789012345678901\n" \
    "                   -987654321098765432109))))\n"
static const char LONG_FORM_LINES[] = LONG_FORM_HEAD "))" LONG_FORM_TAIL;
static const char LONG_FORM_ONE_LINE[] =
    "!(let ($values $n) (cost:firings (pmul " LONG_BIT33 " " LONG_BIT31 ")) "
    "(quote (product-by-equations (firings $n) (decimal 123456789012345678901 "
    "-987654321098765432109))))";
static const char LONG_FORM_MISSING_CLOSE[] = LONG_FORM_HEAD ")" LONG_FORM_TAIL;

/* Rejected sources and the message each must carry: what the input ends
 * inside of, or what no rule reads, and where. */
typedef struct {
    const char *label;
    const char *source;
    const char *message;
} PrimeReaderRejectionV1;

static const PrimeReaderRejectionV1 REJECTIONS[] = {
    {"form missing a close", LONG_FORM_MISSING_CLOSE,
     "line 7, column 1: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the expression opened at line 1, column 2"},
    {"stray close after a complete form", "!(f x)\n  (g y))\n",
     "line 2, column 8: source is outside the compiled prefix S-expression LanguageDef: no rule "
     "reads ')' at line 2, column 8"},
    {"unterminated string on a later line", "(a b)\n(c \"d e\n",
     "line 3, column 1: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the string opened at line 2, column 4"},
    {"unclosed list after non-ASCII text", "(λ x [1 2\n",
     "line 2, column 1: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the list opened at line 1, column 6"},
    {"prefix without payload at the end", "(a b) @",
     "line 1, column 8: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends before the payload of the prefix at line 1, column 7"},
    {"binding mark inside a list", "(f [x := a])",
     "line 1, column 7: source is outside the compiled prefix S-expression LanguageDef: the "
     "binding mark is reserved in a list after layout at line 1, column 7"},
    {"touching bracket left open", "@(f x)[x := @a",
     "line 1, column 15: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the meta-argument opened at line 1, column 7"},
    {"touching braces left open", "(f x){$a",
     "line 1, column 9: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the meta-argument opened at line 1, column 6"},
    {"braces left open", "(g {a b",
     "line 1, column 8: source is outside the compiled prefix S-expression LanguageDef: the input "
     "ends inside the braces opened at line 1, column 4"},
};

static const PrimeReaderCaseV1 CASES[] = {
    {"empty document", "", true},
    {"comment at eof", " \t; no newline", true},
    {"quote symbol", "@doc", true},
    {"quote string", "@\"moo\"", true},
    {"quote expression", "@(agent Max Botnick)", true},
    {"quote open syntax", "@($x)", true},
    {"unquote symbol", "*@doc", true},
    {"unquote expression", "*@(agent Max Botnick)", true},
    {"unquote direct expression", "*(agent Max Botnick)", true},
    {"unquote direct string", "*\"moo\"", true},
    {"anonymous variable", "$", true},
    {"independent anonymous variables", "(P $ $)", true},
    {"ordinary variable", "$x", true},
    {"structural variable symbol", "$@foo", true},
    {"structural variable string", "$@\"moo\"", true},
    {"structural variable expression", "$@(mm-var \"ph\")", true},
    {"ordinary space", "&self", true},
    {"structural reference symbol", "&@doc", true},
    {"structural reference expression", "&@(agent Max Botnick)", true},
    {"ordinary star head", "(* a b)", true},
    {"ordinary star before space", "* (a)", true},
    {"structural lambda name",
     "(lam @(mm-var \"ph\") (wff @(mm-var \"ph\")))", true},
    {"at inside symbol", "foo@bar", true},
    {"at inside variable", "$foo@bar", true},
    {"escaped string", "\"a\\\"b\"", true},
    {"empty string", "\"\"", true},
    {"non-ASCII symbol", "λ牛", true},
    {"non-ASCII name", "@\"κόσμος\"", true},
    {"adjacent atoms", "(a(b)c)", true},
    {"canonical numbers", "42 -3 1.5 3/4", true},
    {"long numerals over several lines", LONG_FORM_LINES, true},
    {"long numerals on one line", LONG_FORM_ONE_LINE, true},
    {"long numerals with a close missing", LONG_FORM_MISSING_CLOSE, false},
    {"missing close", "(a", false},
    {"stray close", ")", false},
    {"unterminated string", "\"unterminated", false},
    {"quote without payload", "@", false},
    {"structural variable without payload", "$@", false},
    {"structural reference without payload", "&@", false},
    {"open structural variable", "$@(open $x)", false},
    {"open structural reference", "&@(open $x)", false},
    {"unquote missing quote payload", "*@", false},
    /* A bracket or brace touching a term is a meta-argument, read as the
     * wrapper (meta T [...]) or (meta T {...}); a prefix binds tighter;
     * brackets and braces end tokens; with layout before it a bracket makes
     * a list, in which the binding mark is refused, and a brace a braces
     * node.  The reader gives no head a meaning. */
    {"bindings on a quoted code", "@(foo $x)[$x := @a]", true},
    {"meta-arguments left to right", "@(f x y)[x := @a][y := @b]", true},
    {"bindings on a variable", "$c[x := @a]", true},
    {"tuple of bindings", "@(pair x y)[(x y) := (@y @a)]", true},
    {"list of bindings", "@(pair x y)[(x := @y) (y := @a)]", true},
    {"bracket ends a word", "foo[x := @a]", true},
    {"prefix binds tighter than a bracket", "@foo[x := a]", true},
    {"meta-argument in a value", "@(f x)[x := @(g y)[y := @b]]", true},
    {"meta-argument inside a list", "[a b[x := c]]", true},
    {"list after a space", "(f @(foo $x) [a b])", true},
    {"binding mark in a list after a space", "(f @(foo $x) [$x := @a])", false},
    {"binding mark in a bare list", "[x := a]", false},
    {"touching bracket without a binding mark", "@(foo $x)[a b]", true},
    {"touching bracket with another mark", "@(foo $x)[$x = @a]", true},
    {"touching bracket ending in the mark", "@(foo $x)[$x :=]", true},
    {"touching bracket starting with the mark", "@(foo $x)[:= @a]", true},
    {"touching bracket left open", "@(foo $x)[$x := @a", false},
    {"touching bracket with two values", "@(foo $x)[$x := @a b]", true},
    {"touching bracket holds no rest", "foo[a | b]", false},
    {"empty touching bracket", "foo[]", true},
    {"crossing set on a lambda", "(lam x (+ x $n)){$n}", true},
    {"crossing set on a let", "(let (pair $s $t) (pair a b) (Got $t)){$t}",
     true},
    {"crossing set on a quotation", "@(f $x $y){$y}", true},
    {"brace ends a word", "foo{a}", true},
    {"prefix binds tighter than a brace", "@foo{a}", true},
    {"braces and brackets left to right", "foo{a}[x := b]{c}", true},
    {"empty touching braces", "foo{}", true},
    {"braces after a space", "(f x) {a b}", true},
    {"braces after a comment", "foo ; note\n{a}", true},
    {"bracket after a newline", "foo\n[a b]", true},
    {"braces node", "{a $x (f y) [1 2]}", true},
    {"empty braces node", "{}", true},
    {"braces inside a list", "[{a} b]", true},
    {"stray close brace", "}", false},
    {"braces left open", "{a b", false},
    /* The query marker written alone takes no meta-argument: a bracket or
     * brace touching it opens the next term, as a parenthesis does.  A
     * longer word that starts with it is a word, and takes one. */
    {"query marker before a bracket", "![a b]", true},
    {"query marker before braces", "!{a b}", true},
    {"query marker before a parenthesis", "!(f x)", true},
    {"query marker inside an expression", "(f ![x] !{y})", true},
    {"query marker inside a list", "[a ! [b] ![c] !{d}]", true},
    {"query marker alone at the end", "(a b) !", true},
    {"words led by the marker", "!c !foo[x] != !!", true},
    {"words led by the marker in a list", "[!c != !foo[x]]", true},
};

static bool expect(TestCounts *counts, bool condition, const char *label) {
    if (condition) {
        counts->passed++;
        return true;
    }
    counts->failed++;
    fprintf(stderr, "FAIL: %s\n", label);
    return false;
}

static bool is_sha256_text(const char *text) {
    if (!text || strlen(text) != 64u)
        return false;
    for (size_t index = 0u; index < 64u; index++) {
        unsigned char byte = (unsigned char)text[index];
        if (!isdigit(byte) && !(byte >= 'a' && byte <= 'f'))
            return false;
    }
    return true;
}

static bool ids_alpha_equal(
    TermUniverse *left_universe, const AtomId *left, int left_len,
    TermUniverse *right_universe, const AtomId *right, int right_len) {
    Arena left_arena;
    Arena right_arena;
    bool equal = left_len == right_len;
    arena_init(&left_arena);
    arena_init(&right_arena);
    for (int index = 0; equal && index < left_len; index++) {
        Atom *left_atom = term_universe_copy_atom(
            left_universe, &left_arena, left[index]);
        Atom *right_atom = term_universe_copy_atom(
            right_universe, &right_arena, right[index]);
        equal = left_atom && right_atom &&
                atom_alpha_eq(left_atom, right_atom);
    }
    arena_free(&right_arena);
    arena_free(&left_arena);
    return equal;
}

static bool reader_scope_record(const Atom *atom, void *context) {
    (void)context;
    return atom_is_prime_own_list(atom);
}

static int reader_other_session_text(void *context, const char *text,
    TermUniverse *universe, AtomId **out_ids, char *error, size_t size) {
    (void)text; (void)universe; (void)error; (void)size;
    (*(unsigned *)context)++;
    *out_ids = NULL;
    return -1;
}

static void source_frontend_cases(TestCounts *counts,
    PrimeCompiledReaderV1 *reader, TermUniverse *universe) {
    const char *source =
        "(scope:profile lexical-fresh per-call reference)\n"
        "(= (embedded-match $pattern $template) "
        "(chain (context-space) $space (match $space $pattern $template){$pattern}))";
    bool names = parser_set_universal_name_syntax_enabled(false);
    bool lists = parser_set_list_syntax_enabled(false);
    bool rationals = parser_set_rational_literals_enabled(false);
    bool namespaces = parser_set_namespace_sugar_enabled(false);
    AtomId *raw = NULL, *elaborated = NULL;
    char error[512];
    unsigned other_calls = 0u;
    ParserDocumentIdsBackend other = {.context=&other_calls,
        .parse_text_ids=reader_other_session_text,.parse_file_ids=reader_other_session_text};
    bool installed = parser_set_document_ids_backend(&other);
    expect(counts, installed, "embedding installs an independent host session reader");
    int raw_count = prime_compiled_reader_v1_parse_text_ids(reader, source,
        universe, &raw, NULL, error, sizeof(error));
    int count = prime_semantics_read_source_text_ids(NULL, source, universe,
        &elaborated, error, sizeof(error));
    expect(counts, raw_count == 2 && count == 2 && !other_calls,
        "Prime embedding selects its own compiled reader without invoking the host reader");
    if (raw_count == 2 && count == 2) {
        expect(counts,
            !atom_graph_any(term_universe_get_atom(universe,raw[1]),reader_scope_record,NULL) &&
            atom_graph_any(term_universe_get_atom(universe,elaborated[1]),reader_scope_record,NULL),
            "raw grammar stays syntax-only while executable source carries elaborated scope records");
    }
    free(raw); free(elaborated); elaborated = NULL;
    size_t source_length = strlen(source);
    uint8_t *bytes = malloc(source_length);
    if (bytes) memcpy(bytes, source, source_length);
    count = bytes ? prime_semantics_read_source_bytes_ids(NULL, bytes,
        source_length, universe, &elaborated, error, sizeof(error)) : -1;
    expect(counts, count == 2 && !other_calls &&
        atom_graph_any(term_universe_get_atom(universe, elaborated[1]),
            reader_scope_record, NULL),
        "captured non-terminated bytes use the executable scope elaborator and their own reader");
    free(bytes); free(elaborated); elaborated = NULL;
    static const uint8_t bounded[] = {'(', 'x', ')', ')'};
    count = prime_semantics_read_source_bytes_ids(reader, bounded, 3u,
        universe, &elaborated, error, sizeof(error));
    Atom *bounded_form = count == 1
        ? term_universe_get_atom(universe, elaborated[0]) : NULL;
    expect(counts, bounded_form && bounded_form->kind == ATOM_EXPR &&
        bounded_form->expr.len == 1u && atom_is_symbol(bounded_form->expr.elems[0], "x"),
        "a captured source slice does not read an invalid suffix outside its length");
    free(elaborated); elaborated = NULL;
    count = prime_semantics_read_source_bytes_ids(reader, bounded, sizeof(bounded),
        universe, &elaborated, error, sizeof(error));
    expect(counts, count < 0 && !elaborated && error[0],
        "an invalid suffix inside the captured slice refuses the complete document");
    static const uint8_t embedded_zero[] = "(ok)\0(unfinished";
    count = prime_semantics_read_source_bytes_ids(reader, embedded_zero,
        sizeof(embedded_zero) - 1u, universe, &elaborated, error, sizeof(error));
    expect(counts, count < 0 && !elaborated && error[0],
        "a zero byte cannot truncate captured source into a different valid program");
    count = prime_semantics_read_source_bytes_ids(reader, (const uint8_t *)"", 0u,
        universe, &elaborated, error, sizeof(error));
    expect(counts, count == 0 && !elaborated,
        "an empty captured image is an empty document");
    const char *bad[] = {"(unfinished", "(= (bad $x) (chain 1 $v $v){7})"};
    for (size_t i = 0u; i < sizeof(bad)/sizeof(*bad); i++) {
        count = prime_semantics_read_source_text_ids(reader,bad[i],universe,
            &elaborated,error,sizeof(error));
        expect(counts,count < 0 && !elaborated && error[0],
            "executable source refuses grammar or scope failure without publishing partial forms");
    }
    expect(counts,!parser_universal_name_syntax_enabled() && !parser_list_syntax_enabled() &&
        !parser_rational_literals_enabled() && !parser_namespace_sugar_enabled(),
        "Prime source loading restores the host syntax options after acceptance and refusal");
    if (installed) {
        count = parse_metta_text_ids_diagnostic("host-source",universe,&raw,error,sizeof(error));
        expect(counts,count < 0 && other_calls == 1u,
            "Prime source loading preserves the installed host reader");
        parser_clear_document_ids_backend(&other_calls);
        free(raw);
    }
    parser_set_namespace_sugar_enabled(namespaces);
    parser_set_rational_literals_enabled(rationals);
    parser_set_list_syntax_enabled(lists);
    parser_set_universal_name_syntax_enabled(names);
}

int main(void) {
    TestCounts counts = {0};
    SymbolTable symbols;
    Arena compiled_persistent;
    Arena legacy_persistent;
    TermUniverse compiled_universe;
    TermUniverse legacy_universe;
    PrimeCompiledReaderV1 *reader;
    PrimeCompiledReaderV1Receipt receipt;
    char error[512] = {0};
    bool old_universal;
    bool old_lists;

    symbol_table_init(&symbols);
    g_symbols = &symbols;
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    arena_init(&compiled_persistent);
    arena_set_runtime_kind(
        &compiled_persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&legacy_persistent);
    arena_set_runtime_kind(
        &legacy_persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&compiled_universe);
    term_universe_set_persistent_arena(
        &compiled_universe, &compiled_persistent);
    term_universe_init(&legacy_universe);
    term_universe_set_persistent_arena(
        &legacy_universe, &legacy_persistent);
    old_universal = parser_set_universal_name_syntax_enabled(true);
    /* Prime reads lists, so the legacy reader compared with it does too. */
    old_lists = parser_set_list_syntax_enabled(true);

    reader = prime_compiled_reader_v1_new();
    expect(&counts,
           reader && prime_compiled_reader_v1_prepare(
                         reader, error, sizeof(error)),
           "generated Prime reader prepares");
    expect(&counts,
           !prime_compiled_reader_v1_prepare(
               reader, error, sizeof(error)),
           "prepared Prime reader rejects accidental replacement");
    {
        GSLTDirectPrefixReaderV1Plan mutation =
            prime_reader_direct_v1_plan;
        mutation.fragment = GSLT_DIRECT_READER_V1_FRAGMENT;
        expect(&counts,
               !gslt_direct_prefix_reader_v1_plan_validate(
                   &mutation, error, sizeof(error)),
               "Prime plan rejects the HE fragment tag");
    }
    {
        GSLTDirectPrefixReaderV1Plan mutation =
            prime_reader_direct_v1_plan;
        mutation.syntax_digest = "not-a-digest";
        expect(&counts,
               !gslt_direct_prefix_reader_v1_plan_validate(
                   &mutation, error, sizeof(error)),
               "Prime plan rejects malformed derivation identity");
    }
    {
        GSLTDirectPrefixReaderV1Plan mutation =
            prime_reader_direct_v1_plan;
        GSLTDirectPrefixRuleV1 rules[4];
        memcpy(rules, mutation.prefix_rules, sizeof(rules));
        rules[1].role = GSLT_DIRECT_PREFIX_ROLE_INVALID;
        mutation.prefix_rules = rules;
        expect(&counts,
               !gslt_direct_prefix_reader_v1_plan_validate(
                   &mutation, error, sizeof(error)),
               "Prime plan rejects a missing prefix meaning");
    }
    {
        GSLTDirectPrefixReaderV1Plan mutation =
            prime_reader_direct_v1_plan;
        GSLTDirectTokenRuleV1 rules[PRIME_READER_RULES_CAP];
        size_t rule_len = mutation.token_rule_len;
        expect(&counts, rule_len <= PRIME_READER_RULES_CAP,
               "Prime token rules fit the mutation buffer");
        if (rule_len > PRIME_READER_RULES_CAP)
            rule_len = PRIME_READER_RULES_CAP;
        memcpy(rules, mutation.token_rules, rule_len * sizeof(*rules));
        for (size_t index = 0u; index < rule_len; index++) {
            if (rules[index].literal_len == 0u)
                rules[index].first = rules[index].tail;
        }
        mutation.token_rules = rules;
        expect(&counts,
               !gslt_direct_prefix_reader_v1_plan_validate(
                   &mutation, error, sizeof(error)),
               "Prime plan rejects a generic token overlapping @ prefixes");
    }
    {
        GSLTDirectPrefixReaderV1Plan mutation =
            prime_reader_direct_v1_plan;
        GSLTDirectTokenRuleV1 rules[PRIME_READER_RULES_CAP];
        size_t rule_len = mutation.token_rule_len;
        if (rule_len > PRIME_READER_RULES_CAP)
            rule_len = PRIME_READER_RULES_CAP;
        memcpy(rules, mutation.token_rules, rule_len * sizeof(*rules));
        for (size_t index = 0u; index < rule_len; index++) {
            if (rules[index].literal_len == 1u &&
                rules[index].literal[0] == (uint32_t)'$' &&
                rules[index].first) {
                rules[index].first = rules[index].tail;
            }
        }
        mutation.token_rules = rules;
        expect(&counts,
               !gslt_direct_prefix_reader_v1_plan_validate(
                   &mutation, error, sizeof(error)),
               "Prime plan rejects a variable token overlapping $@ syntax");
    }

    for (size_t case_index = 0u;
         case_index < sizeof(CASES) / sizeof(CASES[0]); case_index++) {
        const PrimeReaderCaseV1 *test_case = &CASES[case_index];
        AtomId *compiled = NULL;
        AtomId *legacy = NULL;
        int compiled_len = prime_compiled_reader_v1_parse_text_ids(
            reader, test_case->source, &compiled_universe, &compiled,
            &receipt, error, sizeof(error));
        int legacy_len = parse_metta_text_ids(
            test_case->source, &legacy_universe, &legacy);
        char label[256];
        (void)snprintf(label, sizeof(label),
                       "%s acceptance parity (compiled %d, legacy %d)",
                       test_case->label, compiled_len, legacy_len);
        expect(&counts,
               (compiled_len >= 0) == test_case->accepted &&
                   (legacy_len >= 0) == test_case->accepted,
               label);
        (void)snprintf(label, sizeof(label), "%s canonical Atom parity",
                       test_case->label);
        expect(&counts,
               compiled_len < 0 ||
                   ids_alpha_equal(
                       &compiled_universe, compiled, compiled_len,
                       &legacy_universe, legacy, legacy_len),
               label);
        free(legacy);
        free(compiled);
    }

    /* `![a b] !{c}` reads as `! [a b] ! {c}`: the marker, then a list and
     * a braces node, each a term of its own. */
    {
        AtomId *touching = NULL;
        AtomId *spaced = NULL;
        int touching_len = prime_compiled_reader_v1_parse_text_ids(
            reader, "![a b] !{c}", &compiled_universe, &touching,
            &receipt, error, sizeof(error));
        int spaced_len = prime_compiled_reader_v1_parse_text_ids(
            reader, "! [a b] ! {c}", &compiled_universe, &spaced,
            &receipt, error, sizeof(error));
        expect(&counts,
               touching_len == 4 && spaced_len == 4 &&
                   tu_kind(&compiled_universe, touching[0]) == ATOM_SYMBOL &&
                   ids_alpha_equal(&compiled_universe, touching, touching_len,
                                   &compiled_universe, spaced, spaced_len),
               "the query marker reads a touching bracket or brace as its spaced form");
        free(touching);
        free(spaced);
    }
    /* Negative: a word led by the marker is a word, and a bracket touching
     * it is its meta-argument, (meta !f [x]). */
    {
        AtomId *ids = NULL;
        int len = prime_compiled_reader_v1_parse_text_ids(
            reader, "!f[x]", &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        expect(&counts,
               len == 1 && tu_kind(&compiled_universe, ids[0]) == ATOM_EXPR &&
                   tu_arity(&compiled_universe, ids[0]) == 3u,
               "a word led by the query marker takes its meta-argument");
        free(ids);
    }

    {
        AtomId *ids = NULL;
        int len = prime_compiled_reader_v1_parse_text_ids(
            reader, "(P $ $)", &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        AtomId form = len == 1 && ids ? ids[0] : CETTA_ATOM_ID_NONE;
        AtomId left = form == CETTA_ATOM_ID_NONE
                          ? CETTA_ATOM_ID_NONE
                          : tu_child(&compiled_universe, form, 1u);
        AtomId right = form == CETTA_ATOM_ID_NONE
                           ? CETTA_ATOM_ID_NONE
                           : tu_child(&compiled_universe, form, 2u);
        expect(&counts,
               len == 1 && tu_arity(&compiled_universe, form) == 3u &&
                   tu_kind(&compiled_universe, left) == ATOM_VAR &&
                   tu_kind(&compiled_universe, right) == ATOM_VAR &&
                   !var_id_eq(tu_var_id(&compiled_universe, left), tu_var_id(&compiled_universe, right)),
               "Prime bare dollars project to independent fresh variables");
        free(ids);
    }

    {
        AtomId *ids = NULL;
        int len = prime_compiled_reader_v1_parse_text_ids(
            reader, "@(goal x) $@(hole 0) &@(space main) *foo",
            &compiled_universe, &ids, &receipt, error, sizeof(error));
        expect(&counts,
               len == 4 && ids && receipt.source_pass_count == 1u &&
                   receipt.prefix_len == 4u && receipt.token_len > 4u &&
                   receipt.shift_len > 0u && receipt.reduce_len > 0u,
               "Prime receipt accounts for source and prefix occurrences");
        expect(&counts,
               strcmp(receipt.fragment,
                      GSLT_DIRECT_PREFIX_READER_V1_FRAGMENT) == 0 &&
                   strcmp(receipt.profile, "cetta-prime-v1") == 0 &&
                   is_sha256_text(receipt.program_digest) &&
                   is_sha256_text(receipt.syntax_digest) &&
                   is_sha256_text(receipt.scalar_class_digest) &&
                   is_sha256_text(receipt.projection_digest) &&
                   is_sha256_text(receipt.compiler_digest),
               "Prime receipt retains composed derivation identity");
        free(ids);
    }
    /* Line breaks and long numerals read as on one line. */
    {
        AtomId *lines = NULL;
        AtomId *one_line = NULL;
        int lines_len = prime_compiled_reader_v1_parse_text_ids(
            reader, LONG_FORM_LINES, &compiled_universe, &lines,
            &receipt, error, sizeof(error));
        int one_line_len = prime_compiled_reader_v1_parse_text_ids(
            reader, LONG_FORM_ONE_LINE, &compiled_universe, &one_line,
            &receipt, error, sizeof(error));
        expect(&counts,
               lines_len == 2 && one_line_len == 2 &&
                   ids_alpha_equal(&compiled_universe, lines, lines_len,
                                   &compiled_universe, one_line, one_line_len),
               "a form over several lines reads as the same form on one line");
        free(lines);
        free(one_line);
    }
    for (size_t index = 0u;
         index < sizeof(REJECTIONS) / sizeof(REJECTIONS[0]); index++) {
        const PrimeReaderRejectionV1 *rejection = &REJECTIONS[index];
        AtomId *ids = NULL;
        char label[256];
        int len = prime_compiled_reader_v1_parse_text_ids(
            reader, rejection->source, &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        (void)snprintf(label, sizeof(label), "%s is refused with its place",
                       rejection->label);
        if (!expect(&counts, len < 0 && !ids &&
                                 strcmp(error, rejection->message) == 0,
                     label))
            fprintf(stderr, "  message: %s\n", error);
        free(ids);
    }
    {
        static const char source[] = "m.foo $m.foo";
        bool old_namespace = parser_set_namespace_sugar_enabled(false);
        AtomId *ids = NULL;
        int len = prime_compiled_reader_v1_parse_bytes_ids(
            reader, (const uint8_t *)source, sizeof(source) - 1u,
            &compiled_universe, &ids, &receipt, error, sizeof(error));
        parser_set_namespace_sugar_enabled(old_namespace);
        Arena printed;
        arena_init(&printed);
        expect(&counts,
               len == 2 && ids &&
                   strcmp(term_universe_atom_to_string(
                              &printed, &compiled_universe, ids[0]), "m:foo") == 0 &&
                   strcmp(term_universe_atom_to_string(
                              &printed, &compiled_universe, ids[1]), "$m:foo") == 0,
               "nested Prime reader retains its own namespace spelling policy");
        arena_free(&printed);
        free(ids);
    }
    {
        static const uint8_t malformed[] = {0xff};
        AtomId *ids = NULL;
        int len = prime_compiled_reader_v1_parse_bytes_ids(
            reader, malformed, sizeof(malformed), &compiled_universe,
            &ids, &receipt, error, sizeof(error));
        expect(&counts, len < 0 && !ids,
               "Prime scalar boundary rejects malformed UTF-8");
    }

    /* Large chronological proof tables are ordinary source expressions.
     * Inspect the interned spine directly rather than recursively decoding it. */
    {
        const size_t depth = 16384u;
        char *source = malloc(2u * depth + 2u);
        AtomId *ids = NULL;
        memset(source, '(', depth);
        source[depth] = 'x';
        memset(source + depth + 1u, ')', depth);
        source[2u * depth + 1u] = '\0';
        int len = prime_compiled_reader_v1_parse_text_ids(
            reader, source, &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        AtomId cursor = len == 1 && ids ? ids[0] : CETTA_ATOM_ID_NONE;
        size_t walked = 0u;
        while (walked < depth && cursor != CETTA_ATOM_ID_NONE &&
               tu_kind(&compiled_universe, cursor) == ATOM_EXPR &&
               tu_arity(&compiled_universe, cursor) == 1u) {
            cursor = tu_child(&compiled_universe, cursor, 0u);
            walked++;
        }
        expect(&counts, len == 1 && walked == depth &&
                   tu_kind(&compiled_universe, cursor) == ATOM_SYMBOL &&
                   receipt.token_len == depth + 1u &&
                   receipt.reduce_len == depth + 1u,
               "deep source retains every expression and receipt occurrence");
        free(ids);
        ids = NULL;
        source[2u * depth] = '\0';
        len = prime_compiled_reader_v1_parse_text_ids(
            reader, source, &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        expect(&counts, len < 0 && !ids,
               "deep source with a missing close is rejected");
        memset(source, '@', depth);
        source[depth] = 'x';
        source[depth + 1u] = '\0';
        len = prime_compiled_reader_v1_parse_text_ids(
            reader, source, &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        expect(&counts, len == 1 && receipt.prefix_len == depth &&
                   receipt.token_len == depth + 1u,
               "deep prefix source retains every authored prefix");
        free(ids);
        ids = NULL;
        source[depth] = '\0';
        len = prime_compiled_reader_v1_parse_text_ids(
            reader, source, &compiled_universe, &ids,
            &receipt, error, sizeof(error));
        expect(&counts, len < 0 && !ids,
               "deep prefix source without a payload is rejected");
        free(source);
    }

    source_frontend_cases(&counts,reader,&compiled_universe);
    prime_compiled_reader_v1_free(reader);
    parser_set_list_syntax_enabled(old_lists);
    parser_set_universal_name_syntax_enabled(old_universal);
    term_universe_free(&legacy_universe);
    term_universe_free(&compiled_universe);
    arena_free(&legacy_persistent);
    arena_free(&compiled_persistent);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    printf("(PrimeCompiledReaderV1Summary %u %u %u cases %zu)\n",
           counts.passed + counts.failed, counts.passed, counts.failed,
           sizeof(CASES) / sizeof(CASES[0]));
    return counts.failed == 0u ? 0 : 1;
}
