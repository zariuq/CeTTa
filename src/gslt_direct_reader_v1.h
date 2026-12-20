#ifndef CETTA_GSLT_DIRECT_READER_V1_H
#define CETTA_GSLT_DIRECT_READER_V1_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "term_universe.h"

#define GSLT_DIRECT_READER_V1_FRAGMENT \
    "deterministic-sexpr-direct-v1"
#define GSLT_DIRECT_PETTA_READER_V1_FRAGMENT \
    "petta-two-stage-direct-v1"
#define GSLT_DIRECT_PREFIX_READER_V1_FRAGMENT \
    "deterministic-prefix-sexpr-direct-v1"

/* A sentinel, not a numeric syntax bound. Zero retains its invalid-plan meaning. */
#define GSLT_DIRECT_PETTA_DEPTH_UNBOUNDED_V1 UINT32_MAX

typedef struct {
    const uint8_t *ascii;
    const uint32_t *points;
    uint32_t point_len;
    bool complement;
} GSLTDirectScalarClassV1;

typedef struct {
    bool allow_eof;
    const uint32_t *literals;
    uint32_t literal_len;
    const GSLTDirectScalarClassV1 *const *classes;
    uint32_t class_len;
} GSLTDirectBoundaryV1;

typedef struct {
    uint32_t source;
    uint32_t target;
} GSLTDirectCodepointMapV1;

typedef struct {
    const char *presentation_name;
    const char *fragment;
    const char *syntax_digest;
    const char *class_digest;
    const char *projection_digest;
    const char *compiler_digest;
    const char *composition_digest;
    const char *profile;

    const GSLTDirectScalarClassV1 *whitespace;
    uint32_t comment_marker;
    const GSLTDirectScalarClassV1 *comment_body;
    GSLTDirectBoundaryV1 comment_boundary;

    uint32_t expression_open;
    uint32_t expression_close;
    uint32_t string_open;
    uint32_t string_close;
    uint32_t variable_marker;

    const GSLTDirectScalarClassV1 *word_start;
    const GSLTDirectScalarClassV1 *word_tail;
    GSLTDirectBoundaryV1 word_boundary;
    const GSLTDirectScalarClassV1 *variable_tail;
    GSLTDirectBoundaryV1 variable_boundary;
    const GSLTDirectScalarClassV1 *string_plain;

    const uint32_t *simple_prefix;
    uint32_t simple_prefix_len;
    const GSLTDirectCodepointMapV1 *simple_map;
    uint32_t simple_map_len;

    const uint32_t *byte_prefix;
    uint32_t byte_prefix_len;
    const GSLTDirectScalarClassV1 *const *byte_digit_classes;
    uint32_t byte_digit_class_len;
    uint32_t byte_hex_min;
    uint32_t byte_hex_max;
    uint32_t byte_value_max;
    uint32_t byte_radix;

    const uint32_t *unicode_prefix;
    uint32_t unicode_prefix_len;
    uint32_t unicode_suffix;
    const int16_t *unicode_transitions;
    const uint8_t *unicode_accepting;
    uint32_t unicode_state_len;
    uint32_t unicode_hex_min;
    uint32_t unicode_hex_max;
    uint32_t unicode_value_max;
    uint32_t unicode_radix;

    /* [x y] and [x y | rest]; list_open is 0 when the language has no lists.
     * Elements are separated by layout.  Inside a list, words and variables
     * use the list classes and end at list_boundary, which holds both
     * brackets; the bar alone marks the rest, and a word may start with the
     * bar when more follows. */
    uint32_t list_open;
    uint32_t list_close;
    uint32_t list_rest;
    const GSLTDirectScalarClassV1 *list_word_start;
    const GSLTDirectScalarClassV1 *list_word_tail;
    GSLTDirectBoundaryV1 list_boundary;
    const GSLTDirectScalarClassV1 *list_variable_tail;

    uint32_t depth_limit;
    /* Independently admitted counted-fence lexical service. */
    bool raw_source_regions;
} GSLTDirectReaderV1Plan;

typedef struct {
    uint32_t source_pass_count;
    uint32_t input_byte_len;
    uint32_t token_len;
    uint32_t shift_len;
    uint32_t reduce_len;
} GSLTDirectReaderV1Receipt;

typedef struct {
    void *context;
    bool (*begin_form)(void *context);
    AtomId (*word_bytes)(void *context, const uint8_t *bytes,
                         size_t byte_len);
    AtomId (*variable_bytes)(void *context, const uint8_t *bytes,
                             size_t byte_len);
    AtomId (*string_bytes)(void *context, const uint8_t *bytes,
                           size_t byte_len);
    AtomId (*expression)(void *context, const AtomId *children,
                         size_t child_len);
    /* The list of the elements, or the list pattern they begin when rest is
     * not CETTA_ATOM_ID_NONE.  Required when the plan has lists. */
    AtomId (*list)(void *context, const AtomId *elems, size_t elem_len,
                   AtomId rest);
    /* Optional failure receiver. Returning true transfers ownership of
     * the complete-prefix vector; the parse itself still fails. */
    void *retain_context;
    bool (*retain_prefix)(void *context, AtomId *forms, uint32_t count);
} GSLTDirectAtomProjectionV1;

/*
 * A deterministic prefix S-expression fragment.  Prefix and token rules are
 * generated from the authored syntax rather than embedded in the runtime.
 * This is deliberately separate from the HE plan: languages may share the
 * cursor/runtime implementation without inheriting one another's syntax or
 * projection policy.
 */
typedef enum {
    GSLT_DIRECT_TOKEN_PROJECTION_INVALID = 0,
    GSLT_DIRECT_TOKEN_PROJECTION_WORD,
    GSLT_DIRECT_TOKEN_PROJECTION_VARIABLE,
    GSLT_DIRECT_TOKEN_PROJECTION_ANONYMOUS_VARIABLE,
} GSLTDirectTokenProjectionV1;

typedef enum {
    GSLT_DIRECT_PREFIX_ROLE_INVALID = 0,
    GSLT_DIRECT_PREFIX_ROLE_QUOTE,
    GSLT_DIRECT_PREFIX_ROLE_UNQUOTE,
    GSLT_DIRECT_PREFIX_ROLE_NAMED_VARIABLE,
    GSLT_DIRECT_PREFIX_ROLE_RESOLVE_NAME,
} GSLTDirectPrefixRoleV1;

typedef struct {
    const uint32_t *literal;
    uint32_t literal_len;
    const GSLTDirectScalarClassV1 *first;
    const GSLTDirectScalarClassV1 *tail;
    GSLTDirectBoundaryV1 boundary;
    GSLTDirectTokenProjectionV1 projection;
    bool strip_literal;
    /* The query marker written alone: a term that takes no meta-argument,
     * so a bracket or brace touching it opens the next term.  Only a word
     * of one literal can be one. */
    bool meta_free;
} GSLTDirectTokenRuleV1;

typedef struct {
    const uint32_t *literal;
    uint32_t literal_len;
    const GSLTDirectScalarClassV1 *payload_start;
    GSLTDirectPrefixRoleV1 role;
    bool skip_before_payload;
} GSLTDirectPrefixRuleV1;

typedef struct {
    const char *presentation_name;
    const char *fragment;
    const char *syntax_digest;
    const char *class_digest;
    const char *projection_digest;
    const char *compiler_digest;
    const char *composition_digest;
    const char *profile;

    const GSLTDirectScalarClassV1 *whitespace;
    uint32_t comment_marker;
    const GSLTDirectScalarClassV1 *comment_body;
    GSLTDirectBoundaryV1 comment_boundary;

    uint32_t expression_open;
    uint32_t expression_close;
    uint32_t string_open;
    uint32_t string_close;
    const GSLTDirectScalarClassV1 *string_plain;
    const uint32_t *string_escape_prefix;
    uint32_t string_escape_prefix_len;
    const GSLTDirectScalarClassV1 *string_escape_source;
    const GSLTDirectCodepointMapV1 *string_escape_map;
    uint32_t string_escape_map_len;
    bool string_escape_identity_fallback;

    const GSLTDirectPrefixRuleV1 *prefix_rules;
    uint32_t prefix_rule_len;
    const GSLTDirectTokenRuleV1 *token_rules;
    uint32_t token_rule_len;
    /* Lists [x y] and list patterns [x y | rest]; list_token_rules is NULL
     * when the presentation has no lists.  Elements are separated by layout,
     * and the bar alone, ending at list_bar_boundary, marks the rest.  Inside
     * a list the tokens are the token_rules, in the same order, with list
     * classes and boundaries, followed by the word led by the bar. */
    uint32_t list_open;
    uint32_t list_close;
    uint32_t list_rest;
    GSLTDirectBoundaryV1 list_bar_boundary;
    const GSLTDirectTokenRuleV1 *list_token_rules;
    uint32_t list_token_rule_len;
    /* The prefix forms inside a list, in the order of prefix_rules. */
    const GSLTDirectPrefixRuleV1 *list_prefix_rules;
    /* Meta-arguments, a bracket list or a braces node TOUCHING a term's
     * end, T[...] and T{...}: the brackets (the braces are braces_open and
     * braces_close), the binding mark and where the mark ends; binding_mark
     * is NULL when the presentation has no meta-arguments.  The elements of
     * a touching bracket are read as list elements, among which the mark is
     * a word; in a list after layout a word that is the mark is refused.  A
     * prefix form takes no meta-argument of its own (the prefix binds
     * tighter). */
    uint32_t meta_open;
    uint32_t meta_close;
    const uint32_t *binding_mark;
    uint32_t binding_mark_len;
    GSLTDirectBoundaryV1 binding_mark_boundary;
    /* {x y}, a braces node: its elements are read as an expression's;
     * braces_open is 0 when the presentation has no braces.  Every token
     * ends at either brace and none starts with one. */
    uint32_t braces_open;
    uint32_t braces_close;
    /* Explicit nesting budget, not a C recursion bound. Generated readers
     * use the representable source-size bound; callers may choose less. */
    uint32_t depth_limit;
} GSLTDirectPrefixReaderV1Plan;

typedef struct {
    uint32_t source_pass_count;
    uint32_t input_byte_len;
    uint32_t token_len;
    uint32_t prefix_len;
    uint32_t shift_len;
    uint32_t reduce_len;
} GSLTDirectPrefixReaderV1Receipt;

typedef struct {
    void *context;
    bool (*begin_form)(void *context);
    AtomId (*word_bytes)(void *context, const uint8_t *bytes,
                         size_t byte_len);
    AtomId (*variable_bytes)(void *context, const uint8_t *bytes,
                             size_t byte_len);
    AtomId (*anonymous_variable)(void *context);
    AtomId (*string_bytes)(void *context, const uint8_t *bytes,
                           size_t byte_len);
    AtomId (*expression)(void *context, const AtomId *children,
                         size_t child_len);
    AtomId (*prefix)(void *context, GSLTDirectPrefixRoleV1 role,
                     AtomId payload);
    /* The list of the elements, or the list pattern they begin when rest is
     * not CETTA_ATOM_ID_NONE.  Required when the plan has lists. */
    AtomId (*list)(void *context, const AtomId *elems, size_t elem_len,
                   AtomId rest);
    /* The meta-argument wrapper of a term and the list or braces node
     * touching it.  Required when the plan has meta-arguments. */
    AtomId (*meta)(void *context, AtomId term, AtomId argument);
    /* The braces node of the elements.  Required when the plan has
     * braces. */
    AtomId (*braces)(void *context, const AtomId *children,
                     size_t child_len);
} GSLTDirectPrefixProjectionV1;

/*
 * PeTTa's source language is a composition of two independently authored
 * readers: a document splitter (which keeps escaped scalars inside strings)
 * followed by a per-form S-expression reader.  This plan keeps the two class families distinct so
 * specialization cannot accidentally replace either LanguageDef with HE's
 * one-stage delimiter policy.
 */
typedef struct {
    const char *presentation_name;
    const char *fragment;
    const char *splitter_syntax_digest;
    const char *splitter_class_digest;
    const char *form_syntax_digest;
    const char *form_class_digest;
    const char *projection_digest;
    const char *compiler_digest;
    const char *composition_digest;
    const char *profile;

    const GSLTDirectScalarClassV1 *splitter_blank;
    const GSLTDirectScalarClassV1 *splitter_string_plain;
    const GSLTDirectScalarClassV1 *splitter_comment_body;
    const GSLTDirectScalarClassV1 *splitter_ordinary;

    const GSLTDirectScalarClassV1 *form_blank;
    const GSLTDirectScalarClassV1 *token_boundary;
    const GSLTDirectScalarClassV1 *token;
    const GSLTDirectScalarClassV1 *token_first;
    const GSLTDirectScalarClassV1 *string_plain;
    const GSLTDirectScalarClassV1 *quoted_token_plain;

    uint32_t comment_marker;
    uint32_t comment_line_end;
    uint32_t expression_open;
    uint32_t expression_close;
    uint32_t string_quote;
    uint32_t escape_marker;
    uint32_t splitter_string_escape;
    uint32_t variable_marker;
    uint32_t runnable_marker;

    const GSLTDirectCodepointMapV1 *string_escape_map;
    uint32_t string_escape_map_len;
    bool string_escape_identity_fallback;
    /* Explicit body projection; other authored profiles retain their maps. */
    bool string_body_metta;
    /* [x y] and [x y | rest]; list_open is 0 without lists.  Elements are
     * separated by layout; inside a list a token uses the list classes and
     * ends at list_token_boundary, which holds both brackets; the bar alone
     * marks the rest. */
    uint32_t list_open;
    uint32_t list_close;
    uint32_t list_rest;
    const GSLTDirectScalarClassV1 *list_token_first;
    const GSLTDirectScalarClassV1 *list_token;
    const GSLTDirectScalarClassV1 *list_token_boundary;
    /* Explicit caller allowance, or GSLT_DIRECT_PETTA_DEPTH_UNBOUNDED_V1. */
    uint32_t depth_limit;
    bool raw_source_regions;
} GSLTDirectPeTTaReaderV1Plan;

typedef struct {
    uint32_t source_pass_count;
    uint32_t form_replay_count;
    uint32_t input_byte_len;
    uint32_t form_len;
    uint32_t token_len;
    uint32_t shift_len;
    uint32_t reduce_len;
} GSLTDirectPeTTaReaderV1Receipt;

typedef struct {
    void *context;
    bool (*begin_form)(void *context);
    AtomId (*token_bytes)(void *context, const uint8_t *bytes,
                          size_t byte_len);
    AtomId (*variable_bytes)(void *context, const uint8_t *bytes,
                             size_t byte_len, bool anonymous);
    AtomId (*string_bytes)(void *context, const uint8_t *bytes,
                           size_t byte_len);
    AtomId (*dollar_symbol)(void *context);
    AtomId (*expression)(void *context, const AtomId *children,
                         size_t child_len);
    bool (*finish_form)(void *context, bool runnable, AtomId value,
                        AtomId output[2], uint32_t *output_len);
    /* As for GSLTDirectAtomProjectionV1.list. */
    AtomId (*list)(void *context, const AtomId *elems, size_t elem_len,
                   AtomId rest);
} GSLTDirectPeTTaProjectionV1;

bool gslt_direct_reader_v1_plan_validate(
    const GSLTDirectReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size);

int gslt_direct_reader_v1_parse_bytes_ids(
    const GSLTDirectReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectAtomProjectionV1 *projection,
    AtomId **out_ids,
    GSLTDirectReaderV1Receipt *receipt, char *error_buf,
    size_t error_buf_size);

bool gslt_direct_prefix_reader_v1_plan_validate(
    const GSLTDirectPrefixReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size);

int gslt_direct_prefix_reader_v1_parse_bytes_ids(
    const GSLTDirectPrefixReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPrefixProjectionV1 *projection,
    AtomId **out_ids, GSLTDirectPrefixReaderV1Receipt *receipt,
    char *error_buf, size_t error_buf_size);

bool gslt_direct_petta_reader_v1_plan_validate(
    const GSLTDirectPeTTaReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size);

int gslt_direct_petta_reader_v1_parse_bytes_ids(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPeTTaProjectionV1 *projection,
    AtomId **out_ids, GSLTDirectPeTTaReaderV1Receipt *receipt,
    char *error_buf, size_t error_buf_size);
/* The forms of INPUT from byte offset START, at most MAX_FORMS of them
 * (UINT32_MAX: every one), with *END_OUT set to where the next form would
 * start: INPUT_LEN once the input is read through.  The ids are those the
 * whole-input entry gives for the same forms. MAX_TOKENS bounds the parsed
 * nodes between forms (0: unlimited); an individual form remains whole. */
int gslt_direct_petta_reader_v1_parse_bytes_ids_from(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, size_t start, uint32_t max_forms, uint32_t max_tokens,
    const GSLTDirectPeTTaProjectionV1 *projection, AtomId **out_ids,
    GSLTDirectPeTTaReaderV1Receipt *receipt, size_t *end_out,
    char *error_buf, size_t error_buf_size);

/* One term of the form LanguageDef, from input that holds exactly that term
 * between the form's separators.  The document layer takes no part: there is
 * no comment, runnable marker or splitter.  The projection sees one form that
 * is not runnable.  0 on success, -1 otherwise. */
int gslt_direct_petta_reader_v1_parse_term_bytes_id(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPeTTaProjectionV1 *projection,
    AtomId *out_id, char *error_buf, size_t error_buf_size);

#endif /* CETTA_GSLT_DIRECT_READER_V1_H */
