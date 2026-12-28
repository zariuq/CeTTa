#include "he_compiled_reader.h"

#include "atom.h"
#include "generated/he_reader_direct_v1.generated.h"
#include "gslt_direct_reader_v1.h"
#include "parser.h"
#include "symbol.h"
#include "term_universe.h"

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    unsigned passed;
    unsigned failed;
} TestCounts;

typedef struct {
    HECompiledReaderV1 *reader;
    unsigned text_calls;
    unsigned file_calls;
    unsigned prefix_calls;
    unsigned bytes_prefix_calls;
    HECompiledReaderV1Receipt last_receipt;
} RoutedReader;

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

static bool expect_plan_rejected(
    TestCounts *counts, const GSLTDirectReaderV1Plan *plan,
    const char *label) {
    char error[256] = {0};
    return expect(counts,
                  !gslt_direct_reader_v1_plan_validate(
                      plan, error, sizeof(error)) &&
                      error[0] != '\0',
                  label);
}

static int routed_parse_text(void *context, const char *text,
                             TermUniverse *universe, AtomId **out_ids,
                             char *error_buf, size_t error_buf_size) {
    RoutedReader *route = context;
    route->text_calls++;
    return he_compiled_reader_v1_parse_text_ids(
        route->reader, text, universe, out_ids, &route->last_receipt,
        error_buf, error_buf_size);
}

static int routed_parse_file(void *context, const char *filename,
                             TermUniverse *universe, AtomId **out_ids,
                             char *error_buf, size_t error_buf_size) {
    RoutedReader *route = context;
    route->file_calls++;
    return he_compiled_reader_v1_parse_file_ids(
        route->reader, filename, universe, out_ids, &route->last_receipt,
        error_buf, error_buf_size);
}

static int routed_parse_file_prefix(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size) {
    RoutedReader *route = context;
    route->prefix_calls++;
    return he_compiled_reader_v1_parse_file_prefix_ids(
        route->reader, filename, universe, out_ids, complete_count,
        error_buf, error_buf_size);
}

static int routed_parse_bytes_prefix(
    void *context, const uint8_t *bytes, size_t length, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size) {
    RoutedReader *route = context;
    route->bytes_prefix_calls++;
    return he_compiled_reader_v1_parse_bytes_prefix_ids(
        route->reader, bytes, length, universe, out_ids, complete_count,
        error_buf, error_buf_size);
}

static bool host_projection_begin_form(void *context) {
    return parser_host_projection_v1_begin_form(context);
}

static AtomId host_projection_word(void *context, const uint8_t *bytes,
                                   size_t len) {
    return parser_host_projection_v1_word_bytes(context, bytes, len);
}

static AtomId host_projection_variable(void *context, const uint8_t *bytes,
                                       size_t len) {
    return parser_host_projection_v1_variable_bytes(context, bytes, len);
}

static AtomId host_projection_string(void *context, const uint8_t *bytes,
                                     size_t len) {
    return parser_host_projection_v1_string_bytes(context, bytes, len);
}

static AtomId host_projection_expression(void *context,
                                         const AtomId *children,
                                         size_t len) {
    return parser_host_projection_v1_expression(context, children, len);
}

static AtomId host_projection_list(void *context, const AtomId *elems,
                                   size_t elem_len, AtomId rest) {
    return parser_host_projection_v1_list(context, elems, elem_len, rest);
}

static void check_module_prefix(TestCounts *counts,
                                HECompiledReaderV1 *reader,
                                TermUniverse *universe) {
    const char source[] = "($x $x) ($x $x) !(println! effect) (broken";
    char error[256] = {0};
    AtomId *ids = NULL;
    int complete = 0;
    int result = he_compiled_reader_v1_parse_bytes_prefix_ids(
        reader, (const uint8_t *)source, strlen(source), universe,
        &ids, &complete, error, sizeof(error));
    expect(counts, result < 0 && ids && complete == 4 && error[0],
           "module prefix reports syntax failure while retaining complete forms");
    if (ids && complete == 4) {
        AtomId left = tu_child(universe, ids[0], 0u);
        AtomId right = tu_child(universe, ids[0], 1u);
        AtomId next = tu_child(universe, ids[1], 0u);
        expect(counts, tu_kind(universe, left) == ATOM_VAR &&
                       tu_kind(universe, right) == ATOM_VAR &&
                       tu_kind(universe, next) == ATOM_VAR &&
                       var_id_eq(tu_var_id(universe, left), tu_var_id(universe, right)) &&
                       !var_id_eq(tu_var_id(universe, left), tu_var_id(universe, next)),
               "prefix keeps within-form sharing and refreshes between forms");
        expect(counts, tu_kind(universe, ids[2]) == ATOM_SYMBOL &&
                       tu_sym(universe, ids[2]) == g_builtin_syms.bang,
               "prefix preserves the authored directive marker");
        expect(counts, tu_kind(universe, ids[3]) == ATOM_EXPR,
               "prefix retains the complete directive body, not the malformed suffix");
    }
    free(ids);
    const char valid[] = "first second";
    result = he_compiled_reader_v1_parse_bytes_prefix_ids(
        reader, (const uint8_t *)valid, strlen(valid), universe,
        &ids, &complete, error, sizeof(error));
    expect(counts, result == 2 && complete == 2 && ids && !error[0],
           "valid prefix parse agrees with complete document parsing");
    free(ids);
    result = he_compiled_reader_v1_parse_bytes_prefix_ids(
        reader, NULL, 0u, universe, &ids, &complete, error, sizeof(error));
    expect(counts, result == 0 && complete == 0 && !ids,
           "empty input has no invented form");
    result = he_compiled_reader_v1_parse_bytes_prefix_ids(
        reader, (const uint8_t *)"(broken", 7u, universe,
        &ids, &complete, error, sizeof(error));
    expect(counts, result < 0 && complete == 0 && !ids && error[0],
           "malformed first form cannot become a valid prefix");
    free(ids);
    HECompiledReaderV1 *unprepared = he_compiled_reader_v1_new();
    result = he_compiled_reader_v1_parse_bytes_prefix_ids(
        unprepared, (const uint8_t *)valid, strlen(valid), universe,
        &ids, &complete, error, sizeof(error));
    expect(counts, result < 0 && complete == 0 && !ids,
           "prefix parsing cannot bypass reader preparation");
    he_compiled_reader_v1_free(unprepared);
}

int main(void) {
    static const char document[] =
        "#foo ($x $x) \"A\\n\\u{03bb}\" 2/4";
    static const uint8_t invalid_utf8[] = {UINT8_C(0xff)};
    static const uint8_t projected_string[] = {
        UINT8_C('A'), UINT8_C('\n'), UINT8_C(0xce), UINT8_C(0xbb)};
    static const uint8_t embedded_nul[] = {
        UINT8_C('A'), UINT8_C(0), UINT8_C('B')};
    TestCounts counts = {0};
    SymbolTable symbols;
    TermUniverse universe;
    Arena persistent;
    HECompiledReaderV1 *reader = NULL;
    ParserHostProjectionV1 *host_projection = NULL;
    HECompiledReaderV1Receipt receipt;
    RoutedReader route = {0};
    ParserDocumentIdsBackend backend;
    AtomId *ids = NULL;
    char error[512] = {0};
    int atom_len;
    bool old_rationals;
    AtomId host_word = CETTA_ATOM_ID_NONE;
    AtomId host_var_left = CETTA_ATOM_ID_NONE;
    AtomId host_var_right = CETTA_ATOM_ID_NONE;
    AtomId host_expr = CETTA_ATOM_ID_NONE;
    AtomId host_string = CETTA_ATOM_ID_NONE;
    AtomId host_next_var = CETTA_ATOM_ID_NONE;
    bool host_next_form = false;

    symbol_table_init(&symbols);
    g_symbols = &symbols;
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent,
                           CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    reader = he_compiled_reader_v1_new();
    expect(&counts,
           reader && he_compiled_reader_v1_prepare(
                         reader, error, sizeof(error)),
           "generated HE reader prepares");
    expect(&counts,
           !he_compiled_reader_v1_prepare(reader, error, sizeof(error)),
           "prepared reader rejects accidental replacement");
    check_module_prefix(&counts, reader, &universe);
    {
        GSLTDirectAtomProjectionV1 incomplete_projection = {
            .context = reader,
        };
        atom_len = he_reader_direct_v1_parse_bytes_ids(
            (const uint8_t *)"#foo", 4u, &incomplete_projection,
            &ids, NULL, error, sizeof(error));
        expect(&counts, atom_len < 0 && !ids,
               "shared runtime rejects an incomplete language projection");
    }

    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        mutation.syntax_digest = "not-a-sha256-digest";
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects malformed derivation digests");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        mutation.fragment = "general-gll-v1";
        expect_plan_rejected(
            &counts, &mutation,
            "direct runtime rejects a mismatched fragment classifier");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        mutation.word_boundary.literals = NULL;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects absent boundary storage");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        GSLTDirectScalarClassV1 word_start = *mutation.word_start;
        uint8_t ascii[256];
        memcpy(ascii, word_start.ascii, sizeof(ascii));
        ascii[(uint8_t)'#'] = ascii[(uint8_t)'#'] ? 0u : 1u;
        word_start.ascii = ascii;
        mutation.word_start = &word_start;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects stale scalar-class caches");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        GSLTDirectCodepointMapV1 duplicate_map[2] = {
            mutation.simple_map[0], mutation.simple_map[0]};
        mutation.simple_map = duplicate_map;
        mutation.simple_map_len = 2u;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects duplicate escape projections");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        uint8_t *accepting = malloc(mutation.unicode_state_len);
        if (!accepting) {
            fprintf(stderr, "FAIL: allocate Unicode acceptance mutation\n");
            return 1;
        }
        memcpy(accepting, mutation.unicode_accepting,
               mutation.unicode_state_len);
        accepting[0] = 2u;
        mutation.unicode_accepting = accepting;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects non-Boolean DFA acceptance markers");
        free(accepting);
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        uint8_t *accepting = calloc(mutation.unicode_state_len, 1u);
        if (!accepting) {
            fprintf(stderr, "FAIL: allocate empty Unicode language mutation\n");
            return 1;
        }
        mutation.unicode_accepting = accepting;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects an empty Unicode escape language");
        free(accepting);
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        size_t transition_len =
            (size_t)mutation.unicode_state_len * 256u;
        int16_t *transitions =
            malloc(transition_len * sizeof(*transitions));
        if (!transitions) {
            fprintf(stderr, "FAIL: allocate Unicode transition mutation\n");
            return 1;
        }
        memcpy(transitions, mutation.unicode_transitions,
               transition_len * sizeof(*transitions));
        transitions[0] = (int16_t)mutation.unicode_state_len;
        mutation.unicode_transitions = transitions;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects out-of-range DFA transitions");
        free(transitions);
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        const uint32_t surrogate_prefix[] = {UINT32_C(0xd800)};
        mutation.simple_prefix = surrogate_prefix;
        mutation.simple_prefix_len = 1u;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects non-scalar escape prefixes");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        GSLTDirectCodepointMapV1 colliding_map = {
            mutation.byte_prefix[mutation.simple_prefix_len],
            (uint32_t)'x'};
        mutation.simple_map = &colliding_map;
        mutation.simple_map_len = 1u;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects fallback escape ambiguity");
    }
    {
        GSLTDirectReaderV1Plan mutation = he_reader_direct_v1_plan;
        const uint32_t overlapping_boundaries[] = {
            (uint32_t)'!', (uint32_t)')', (uint32_t)';'};
        mutation.word_boundary.literals = overlapping_boundaries;
        expect_plan_rejected(
            &counts, &mutation,
            "plan validation rejects consumed boundary characters");
    }

    host_projection = parser_host_projection_v1_new(&universe);
    expect(&counts, host_projection != NULL,
           "compiled readers can bind one host-projection context");
    {
        GSLTDirectAtomProjectionV1 projection = {
            .context = host_projection,
            .begin_form = host_projection_begin_form,
            .word_bytes = host_projection_word,
            .variable_bytes = host_projection_variable,
            .string_bytes = host_projection_string,
            .expression = host_projection_expression,
            .list = host_projection_list,
        };
        GSLTDirectReaderV1Plan mutable_plan = he_reader_direct_v1_plan;
        GSLTDirectReaderV1Receipt direct_receipt;

        atom_len = gslt_direct_reader_v1_parse_bytes_ids(
            &mutable_plan, (const uint8_t *)"\"x\"", 3u, &projection,
            &ids, &direct_receipt, error, sizeof(error));
        expect(&counts,
               atom_len == 1 && ids &&
                   tu_kind(&universe, ids[0]) == ATOM_GROUNDED &&
                   tu_ground_kind(&universe, ids[0]) == GV_STRING,
               "direct reader derives ASCII dispatch from a caller-owned plan");
        free(ids);
        ids = NULL;

        /* Reuse the exact plan address with different delimiters.  A
           pointer-keyed dispatch cache misclassifies this second parse. */
        mutable_plan.string_open = (uint32_t)'\'';
        mutable_plan.string_close = (uint32_t)'\'';
        atom_len = gslt_direct_reader_v1_parse_bytes_ids(
            &mutable_plan, (const uint8_t *)"'x'", 3u, &projection,
            &ids, &direct_receipt, error, sizeof(error));
        expect(&counts,
               atom_len == 1 && ids &&
                   tu_kind(&universe, ids[0]) == ATOM_GROUNDED &&
                   tu_ground_kind(&universe, ids[0]) == GV_STRING,
               "direct reader does not reuse dispatch across plan mutation");
        free(ids);
        ids = NULL;
    }
    expect(&counts,
           parser_host_projection_v1_begin_form(host_projection),
           "host projection starts an explicit top-level variable scope");
    host_word = parser_host_projection_v1_word_bytes(
        host_projection, (const uint8_t *)"42", 2u);
    expect(&counts,
           host_word != CETTA_ATOM_ID_NONE &&
               tu_kind(&universe, host_word) == ATOM_GROUNDED &&
               tu_ground_kind(&universe, host_word) == GV_INT &&
               tu_int(&universe, host_word) == 42,
           "direct word projection reuses CeTTa token grounding");
    host_var_left = parser_host_projection_v1_variable_bytes(
        host_projection, (const uint8_t *)"x", 1u);
    host_var_right = parser_host_projection_v1_variable_bytes(
        host_projection, (const uint8_t *)"x", 1u);
    expect(&counts,
           host_var_left != CETTA_ATOM_ID_NONE &&
               host_var_right != CETTA_ATOM_ID_NONE &&
               var_id_eq(tu_var_id(&universe, host_var_left), tu_var_id(&universe, host_var_right)),
           "direct variable projection shares identity within one form");
    {
        AtomId children[2] = {host_var_left, host_var_right};
        host_expr = parser_host_projection_v1_expression(
            host_projection, children, 2u);
    }
    expect(&counts,
           host_expr != CETTA_ATOM_ID_NONE &&
               tu_kind(&universe, host_expr) == ATOM_EXPR &&
               tu_arity(&universe, host_expr) == 2u,
           "direct expression projection constructs canonical AtomIds");
    host_string = parser_host_projection_v1_string_bytes(
        host_projection, projected_string, sizeof(projected_string));
    expect(&counts,
           host_string != CETTA_ATOM_ID_NONE &&
               tu_kind(&universe, host_string) == ATOM_GROUNDED &&
               tu_ground_kind(&universe, host_string) == GV_STRING &&
               strcmp(tu_string_cstr(&universe, host_string),
                      "A\n\xce\xbb") == 0,
           "direct string projection is byte-length aware");
    {
        AtomId nul_string = parser_host_projection_v1_string_bytes(
            host_projection, embedded_nul, sizeof(embedded_nul));
        expect(&counts,
               nul_string != CETTA_ATOM_ID_NONE &&
                   tu_kind(&universe, nul_string) == ATOM_GROUNDED &&
                   tu_ground_kind(&universe, nul_string) == GV_STRING &&
                   tu_string_len(&universe, nul_string) ==
                       sizeof(embedded_nul) &&
                   memcmp(tu_string_cstr(&universe, nul_string),
                          embedded_nul, sizeof(embedded_nul)) == 0 &&
                   nul_string != tu_intern_string(&universe, "A"),
               "direct string projection preserves NUL and its suffix");
    }
    expect(&counts,
           parser_host_projection_v1_variable_bytes(
               host_projection, NULL, 0u) == CETTA_ATOM_ID_NONE,
           "direct variable projection rejects an empty spelling");
    host_next_form = parser_host_projection_v1_begin_form(host_projection);
    if (host_next_form) {
        host_next_var = parser_host_projection_v1_variable_bytes(
            host_projection, (const uint8_t *)"x", 1u);
    }
    expect(&counts,
           host_next_form && host_next_var != CETTA_ATOM_ID_NONE &&
               host_var_left != CETTA_ATOM_ID_NONE &&
               !var_id_eq(tu_var_id(&universe, host_next_var), tu_var_id(&universe, host_var_left)),
           "top-level form boundaries refresh variable identity");

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, document, &universe, &ids, &receipt,
        error, sizeof(error));
    if (atom_len < 0)
        fprintf(stderr, "positive parse error: %s\n", error);
    expect(&counts, atom_len == 4 && ids,
           "compiled LanguageDef parses the positive document");
    expect(&counts,
           receipt.source_pass_count == 1u &&
               receipt.input_byte_len == strlen(document) &&
               receipt.token_len > 0u && receipt.shift_len > 0u &&
               receipt.reduce_len > 0u &&
               is_sha256_text(receipt.program_digest),
           "compiled reader emits a one-pass program receipt");
    expect(&counts,
           strcmp(receipt.profile, "cetta-he-v1") == 0,
           "host projection profile remains distinct and explicit");
    expect(&counts,
           strcmp(receipt.fragment, GSLT_DIRECT_READER_V1_FRAGMENT) == 0,
           "receipt records the selected parser fragment");
    expect(&counts,
           is_sha256_text(receipt.syntax_digest) &&
               is_sha256_text(receipt.scalar_class_digest) &&
               is_sha256_text(receipt.projection_digest) &&
               is_sha256_text(receipt.compiler_digest),
           "compiled reader receipt retains its derivation digests");
    if (atom_len == 4 && ids) {
        AtomId expression = ids[1];
        AtomId left = tu_kind(&universe, expression) == ATOM_EXPR &&
                              tu_arity(&universe, expression) == 2u
                          ? tu_child(&universe, expression, 0u)
                          : CETTA_ATOM_ID_NONE;
        AtomId right = tu_kind(&universe, expression) == ATOM_EXPR &&
                               tu_arity(&universe, expression) == 2u
                           ? tu_child(&universe, expression, 1u)
                           : CETTA_ATOM_ID_NONE;
        expect(&counts,
               tu_kind(&universe, ids[0]) == ATOM_SYMBOL &&
                   symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[0]),
                                  "#foo"),
               "hash-leading word comes from the ratified GSLT");
        expect(&counts,
               left != CETTA_ATOM_ID_NONE &&
                   right != CETTA_ATOM_ID_NONE &&
                   tu_kind(&universe, left) == ATOM_VAR &&
                   tu_kind(&universe, right) == ATOM_VAR &&
                   var_id_eq(tu_var_id(&universe, left), tu_var_id(&universe, right)),
               "variable identity is shared within one top-level form");
        expect(&counts,
               tu_kind(&universe, ids[2]) == ATOM_GROUNDED &&
                   tu_ground_kind(&universe, ids[2]) == GV_STRING &&
                   strcmp(tu_string_cstr(&universe, ids[2]),
                          "A\n\xce\xbb") == 0,
               "simple and Unicode escapes reach the host string projection");
        expect(&counts,
#if CETTA_BUILD_WITH_GMP
               tu_kind(&universe, ids[3]) == ATOM_GROUNDED &&
                   tu_ground_kind(&universe, ids[3]) == GV_RATIONAL &&
                   strcmp(tu_rational_cstr(&universe, ids[3]), "1/2") == 0,
#else
               tu_kind(&universe, ids[3]) == ATOM_SYMBOL &&
                   symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[3]), "2/4"),
#endif
               "formal HE host projection preserves rational build policy");
    } else {
        expect(&counts, false, "hash-leading word comes from the ratified GSLT");
        expect(&counts, false,
               "variable identity is shared within one top-level form");
        expect(&counts, false,
               "simple and Unicode escapes reach the host string projection");
        expect(&counts, false,
               "formal HE host projection preserves rational build policy");
    }
    free(ids);
    ids = NULL;

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "{\"query\":\"Write_Hello_World_in_C#\"}",
        &universe, &ids, &receipt, error, sizeof(error));
    expect(&counts,
           atom_len == 1 && ids &&
               tu_kind(&universe, ids[0]) == ATOM_SYMBOL &&
               symbol_eq_cstr(
                   g_symbols, tu_sym(&universe, ids[0]),
                   "{\"query\":\"Write_Hello_World_in_C#\"}"),
           "quotes and hash remain valid after a word has started");
    free(ids);
    ids = NULL;

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "\"\\x1b\"", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts,
           atom_len == 1 && ids &&
               tu_kind(&universe, ids[0]) == ATOM_GROUNDED &&
               tu_ground_kind(&universe, ids[0]) == GV_STRING &&
               strcmp(tu_string_cstr(&universe, ids[0]), "\x1b") == 0,
           "byte escapes follow the ratified HE string projection");
    free(ids);
    ids = NULL;

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "\"\\q\"", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts, atom_len < 0 && !ids,
           "unknown string escapes fail closed");

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "\"\\u{d800}\"", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts, atom_len < 0 && !ids,
           "Unicode surrogate escapes fail closed");

    old_rationals = parser_set_rational_literals_enabled(false);
    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "2/4", &universe, &ids, &receipt,
        error, sizeof(error));
    if (atom_len < 0)
        fprintf(stderr, "he-compat projection error: %s\n", error);
    expect(&counts,
           atom_len == 1 && ids &&
               tu_kind(&universe, ids[0]) == ATOM_SYMBOL &&
               symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[0]), "2/4"),
           "he-compat host policy leaves rational spelling symbolic");
    parser_set_rational_literals_enabled(old_rationals);
    free(ids);
    ids = NULL;

    {
        bool old_namespaces = parser_set_namespace_sugar_enabled(true);
        atom_len = he_compiled_reader_v1_parse_text_ids(
            reader, "np.pi np:pi ($a.b $a:b)", &universe, &ids, &receipt,
            error, sizeof(error));
        expect(&counts, atom_len == 3 && ids &&
            symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[0]), "np.pi") &&
            symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[1]), "np:pi") &&
            ids[0] != ids[1], "HE preserves distinct dotted and colon symbols");
        AtomId variables = atom_len == 3 && ids ? ids[2] : CETTA_ATOM_ID_NONE;
        expect(&counts, variables != CETTA_ATOM_ID_NONE &&
            tu_arity(&universe, variables) == 2u &&
            !var_id_eq(tu_var_id(&universe, tu_child(&universe, variables, 0u)), tu_var_id(&universe, tu_child(&universe, variables, 1u))),
            "HE preserves distinct dotted and colon variable identities");
        expect(&counts, parser_namespace_sugar_enabled(),
            "a compiled HE projection does not alter another reader's policy");
        free(ids);
        ids = NULL;

        Arena legacy;
        arena_init(&legacy);
        size_t pos = 0u;
        Atom *qualified = parse_sexpr(&legacy, "np.pi", &pos);
        expect(&counts, qualified && atom_is_symbol(qualified, "np:pi"),
            "non-HE legacy readers retain their namespace sugar");
        parser_set_namespace_sugar_enabled(false);
        pos = 0u;
        Atom *literal = parse_sexpr(&legacy, "np.pi", &pos);
        expect(&counts, literal && atom_is_symbol(literal, "np.pi"),
            "HE legacy parsing and host publication preserve dotted spellings");
        arena_free(&legacy);
        parser_set_namespace_sugar_enabled(old_namespaces);

        int complete_count = 0;
        static const char partial[] = "np.pi (";
        atom_len = he_compiled_reader_v1_parse_bytes_prefix_ids(
            reader, (const uint8_t *)partial, sizeof(partial) - 1u,
            &universe, &ids, &complete_count, error, sizeof(error));
        expect(&counts, atom_len < 0 && complete_count == 1 && ids &&
            symbol_eq_cstr(g_symbols, tu_sym(&universe, ids[0]), "np.pi"),
            "a retained HE prefix uses the same literal spelling policy");
        free(ids);
        ids = NULL;
    }

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "$", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts,
           atom_len < 0 && !ids && strstr(error, "LanguageDef"),
           "ratified GSLT rejects a bare variable marker");

    {
        /* A text of the language that is too deep for the reader is told as
         * that, not as a text outside the language. */
        enum { LEVELS = 5000 };
        static uint8_t nested[2 * LEVELS + 1];
        memset(nested, '(', LEVELS);
        nested[LEVELS] = 'a';
        memset(nested + LEVELS + 1, ')', LEVELS);
        atom_len = he_compiled_reader_v1_parse_bytes_ids(
            reader, nested, sizeof(nested), &universe, &ids,
            &receipt, error, sizeof(error));
        expect(&counts,
               atom_len < 0 && !ids && strstr(error, "nested deeper than") &&
                   !strstr(error, "LanguageDef"),
               "the limit on nesting is told as a limit");
    }

    atom_len = he_compiled_reader_v1_parse_bytes_ids(
        reader, invalid_utf8, sizeof(invalid_utf8), &universe, &ids,
        &receipt, error, sizeof(error));
    expect(&counts, atom_len < 0 && !ids,
           "compiled scalar boundary rejects malformed UTF-8");

    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "\"A\\x00B\"", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts,
           atom_len == 1 && ids &&
               tu_kind(&universe, ids[0]) == ATOM_GROUNDED &&
               tu_ground_kind(&universe, ids[0]) == GV_STRING &&
               tu_string_len(&universe, ids[0]) == sizeof(embedded_nul) &&
               memcmp(tu_string_cstr(&universe, ids[0]), embedded_nul,
                      sizeof(embedded_nul)) == 0 &&
               ids[0] != tu_intern_string(&universe, "A"),
           "host projection preserves escaped NUL and its suffix");
    free(ids);
    ids = NULL;

    route.reader = reader;
    backend = (ParserDocumentIdsBackend){
        .context = &route,
        .parse_text_ids = routed_parse_text,
        .parse_file_ids = routed_parse_file,
        .parse_file_prefix_ids = routed_parse_file_prefix,
        .parse_bytes_prefix_ids = routed_parse_bytes_prefix,
    };
    expect(&counts, parser_set_document_ids_backend(&backend),
           "compiled reader installs at the document-reader boundary");
    expect(&counts, !parser_set_document_ids_backend(&backend),
           "document-reader boundary has one active authority");

    atom_len = parse_metta_text_ids("#foo", &universe, &ids);
    expect(&counts,
           atom_len == 1 && ids && route.text_calls == 1u &&
               route.last_receipt.source_pass_count == 1u,
           "ordinary text API routes through the compiled reader");
    free(ids);
    ids = NULL;

    atom_len = parse_metta_file_ids(
        "tests/he_a1_symbols.metta", &universe, &ids);
    expect(&counts,
           atom_len > 0 && ids && route.file_calls == 1u &&
               route.last_receipt.source_pass_count == 1u,
           "ordinary file API routes through the compiled reader");
    free(ids);
    ids = NULL;

    int complete_count = 0;
    char prefix_error[256] = {0};
    atom_len = parse_metta_file_prefix_ids(
        "tests/he/module_operations_v1/ordered_bad.metta", &universe,
        &ids, &complete_count, prefix_error, sizeof(prefix_error));
    expect(&counts, atom_len < 0 && complete_count == 3 && ids &&
                       prefix_error[0] && route.prefix_calls == 1u &&
                       route.file_calls == 1u,
           "module failure retains complete forms through the active reader");
    free(ids);
    ids = NULL;
    atom_len = parse_metta_file_ids(
        "tests/he/module_operations_v1/ordered_bad.metta", &universe, &ids);
    expect(&counts, atom_len < 0 && !ids && route.file_calls == 2u,
           "ordinary file failure remains atomic with the same reader");
    const uint8_t captured_bad[] = "(captured 7)\n(unclosed";
    atom_len = parse_metta_bytes_prefix_ids(
        captured_bad, sizeof(captured_bad) - 1u, &universe,
        &ids, &complete_count, prefix_error, sizeof(prefix_error));
    expect(&counts, atom_len < 0 && complete_count == 1 && ids &&
                       prefix_error[0] && route.bytes_prefix_calls == 1u,
           "captured source keeps its complete prefix through the active reader");
    free(ids);
    ids = NULL;
    const uint8_t captured_good[] = "(captured 7)\n";
    atom_len = parse_metta_bytes_prefix_ids(
        captured_good, sizeof(captured_good) - 1u, &universe,
        &ids, &complete_count, prefix_error, sizeof(prefix_error));
    expect(&counts, atom_len == 1 && complete_count == 1 && ids &&
                       !prefix_error[0] && route.bytes_prefix_calls == 2u,
           "valid captured source retains complete-document behavior");
    free(ids);
    ids = NULL;
    parser_clear_document_ids_backend(&route);
    atom_len = parse_metta_bytes_prefix_ids(
        captured_bad, sizeof(captured_bad) - 1u, &universe,
        &ids, &complete_count, prefix_error, sizeof(prefix_error));
    expect(&counts, atom_len < 0 && !ids && complete_count == 0,
           "a reader without prefix capability remains atomic for captured source");
    parser_host_projection_v1_free(host_projection);
    term_universe_free(&universe);
    arena_free(&persistent);
    symbol_table_free(&symbols);

    /* Reuse the exact SymbolTable address with shifted ids.  A prepared reader
       belongs to one table lifetime, not merely one pointer value. */
    symbol_table_init(&symbols);
    (void)symbol_intern_cstr(&symbols, "__reader_lifetime_offset");
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent,
                           CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    atom_len = he_compiled_reader_v1_parse_text_ids(
        reader, "#foo", &universe, &ids, &receipt,
        error, sizeof(error));
    expect(&counts, atom_len < 0 && !ids,
           "prepared reader rejects same-address symbol-table reuse");

    he_compiled_reader_v1_free(reader);
    term_universe_free(&universe);
    arena_free(&persistent);
    g_symbols = NULL;
    symbol_table_free(&symbols);

    printf("(HECompiledReaderV1Summary %u %u %u routed-text %u "
           "routed-file %u)\n",
           counts.passed + counts.failed, counts.passed, counts.failed,
           route.text_calls, route.file_calls);
    return counts.failed == 0u ? 0 : 1;
}
