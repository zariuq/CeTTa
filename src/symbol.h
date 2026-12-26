#ifndef CETTA_SYMBOL_H
#define CETTA_SYMBOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include "scalar_trie.h"
#include "text_places.h"

typedef uint32_t SymbolId;

#define SYMBOL_ID_NONE ((SymbolId)0)

enum {
    CETTA_SYMBOL_FLAG_STATIC_GROUNDED_OP = 1u << 0,
    CETTA_SYMBOL_FLAG_TYPE_PURE_GROUNDED_OP = 1u << 1,
    CETTA_SYMBOL_FLAG_LIBRARY_NATIVE_OP = 1u << 2,
    CETTA_SYMBOL_FLAG_CORE_GROUNDED_OP = 1u << 3,
    /* Negative result of the transform-name classifier, owned by this table. */
    CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME = 1u << 4,
};

/* Imported evaluation forms only acquire a coordinate when their
 * spelling is interned. An unused library must not renumber user terms. */
typedef enum {
    CETTA_LIBRARY_FORM_NONE,
    CETTA_WORK_THEN,
    CETTA_WORK_VIEW,
    CETTA_WORK_SELECT,
    CETTA_WORK_REPLACE,
} CettaLibraryForm;

typedef struct {
    const char *bytes;
    uint32_t len;
    CettaLibraryForm form;
    uint64_t hash;
    uint32_t flags;
    /* The builtin policy of the name, resolved on first use: zero until
     * then, otherwise the policy's position plus one (position zero: none).
     * Read and written only through the accessors below. */
    uint32_t builtin_policy;
    /* The symbol's canonical atom, owned by the table rather than an arena:
     * made on first request (atom_symbol_canonical), freed with the table. */
    _Atomic(void *) canonical_atom;
} SymbolEntry;

typedef struct {
    uint64_t hash;
    uint32_t len;
    SymbolId id;
} SymbolSlot;

#define SYMBOL_ENTRY_CHUNK_BITS 14u
#define SYMBOL_ENTRY_CHUNK_SIZE (1u << SYMBOL_ENTRY_CHUNK_BITS)
#define SYMBOL_ENTRY_CHUNK_MASK (SYMBOL_ENTRY_CHUNK_SIZE - 1u)
#define SYMBOL_ENTRY_CHUNK_COUNT (1u << (32u - SYMBOL_ENTRY_CHUNK_BITS))

typedef struct {
    SymbolSlot *slots;
    uint32_t slot_cap;
    uint32_t slot_used;
    uint64_t instance_id;
    /* Mixed with a spelling's hash to place it, drawn when the table is
     * made: spellings crafted to share their hash's low bits do not share a
     * slot.  The hash itself, which others read, carries no key. */
    uint64_t placement_key;

    SymbolEntry **entry_chunks;
    _Atomic uint32_t entry_len;
    _Atomic uint32_t first_library_form;
    pthread_mutex_t write_mutex;
    /* Lazily populated spelling index, protected by write_mutex. Entries are
     * immutable scalar sequences; opaque non-UTF-8 spellings are counted. */
    CettaScalarTrie *name_trie;
    uint32_t name_trie_count, name_trie_invalid;
    /* The spellings, packed into chunks freed with the table: a symbol lives
     * as long as its table, so its spelling costs its bytes and no more.
     * Protected by write_mutex. */
    struct SymbolSpellingChunk *spelling_chunks;
    char *spelling_free;
    size_t spelling_left;
} SymbolTable;

static inline uint64_t symbol_table_instance_id(const SymbolTable *st) {
    return st ? st->instance_id : 0u;
}

typedef struct {
    const char *bytes;
    uint32_t len;
} SymbolSpelling;

typedef struct {
    SymbolId *ids;
    size_t len;
    /* Exclusive upper bound on the captured table: IDs 1..count-1. */
    uint32_t snapshot_count, invalid_utf8_count;
    CettaTrieWalkStats stats;
} SymbolNameQueryResult;
/* NULL automaton obtains the valid-text snapshot for an independently
 * interpreted fallback. Product callbacks must not intern into this table.
 * IDs are returned once each in interning order. Invalid UTF-8 names remain
 * in the symbol table and are reported, not interpreted as absent matches.
 * Replacement is atomic; initialize result to zero before first use. */
bool symbol_table_query_names(SymbolTable *, const CettaTrieAutomaton *,
                             const void *initial, SymbolNameQueryResult *);
void symbol_name_query_free(SymbolNameQueryResult *);

/* One publication check for both parts of a spelling. Interned bytes and
 * lengths never change; the bytes remain borrowed from the table until it
 * is freed. The length includes bytes following an embedded zero. */
static inline SymbolSpelling symbol_spelling(
    const SymbolTable *st, SymbolId id) {
    SymbolSpelling spelling = { .bytes = "", .len = 0u };
    if (!st || id == SYMBOL_ID_NONE)
        return spelling;
    uint32_t count = atomic_load_explicit(
        &st->entry_len, memory_order_acquire);
    if (id >= count || !st->entry_chunks)
        return spelling;
    const SymbolEntry *chunk =
        st->entry_chunks[id >> SYMBOL_ENTRY_CHUNK_BITS];
    if (!chunk)
        return spelling;
    const SymbolEntry *entry = &chunk[id & SYMBOL_ENTRY_CHUNK_MASK];
    spelling.bytes = entry->bytes ? entry->bytes : "";
    spelling.len = entry->len;
    return spelling;
}

/* The same as a text to find positions in. */
static inline CettaText symbol_text(const SymbolTable *st, SymbolId id) {
    SymbolSpelling spelling = symbol_spelling(st, id);
    return (CettaText){spelling.bytes, spelling.len,
                       spelling.len < CETTA_TEXT_LONG
                           ? NULL : cetta_text_places(spelling.bytes, spelling.len)};
}

#define CETTA_BUILTIN_SYMBOLS(X) \
    X(empty, "Empty") \
    X(not_reducible, "NotReducible") \
    X(error, "Error") \
    X(equals, "=") \
    X(atom, "Atom") \
    X(symbol, "Symbol") \
    X(variable, "Variable") \
    X(expression, "Expression") \
    X(grounded, "Grounded") \
    X(list_type, "List") \
    X(undefined_type, "%Undefined%") \
    X(true_text, "True") \
    X(false_text, "False") \
    X(bindings, "Bindings") \
    X(bang, "!") \
    X(quote, "quote") \
    X(capture, "capture") \
    X(function, "function") \
    X(colon, ":") \
    X(arrow, "->") \
    X(self, "&self") \
    X(search_policy, "search-policy") \
    X(order, "order") \
    X(native, "native") \
    X(mork_text, "mork") \
    X(mork_get_atoms_syntax, "mork:get-atoms") \
    X(mork_match_syntax, "mork:match") \
    X(reverse, "reverse") \
    X(lex, "lex") \
    X(shortlex, "shortlex") \
    X(recursive_dependent_proof, "recursive-dependent-proof") \
    X(atp_guided_inhabitation, "atp-guided-inhabitation") \
    X(atp_saturation, "atp-saturation") \
    X(solver_oracle, "solver-oracle") \
    X(comma, ",") \
    X(pipe, "|") \
    X(match, "match") \
    X(superpose, "superpose") \
    X(hyperpose, "hyperpose") \
    X(collapse, "collapse") \
    X(reify, "reify") \
    X(cons_atom, "cons-atom") \
    X(union_atom, "union-atom") \
    X(decons_atom, "decons-atom") \
    X(car_atom, "car-atom") \
    X(cdr_atom, "cdr-atom") \
    X(unify, "unify") \
    X(case_text, "case") \
    X(case_value_text, "%case-value%") \
    X(switch_text, "switch") \
    X(switch_minimal, "switch-minimal") \
    X(let_star, "let*") \
    X(let, "let") \
    X(chain, "chain") \
    X(abt_chain_v1, "ABTChainV1") \
    X(abt_pattern_var_v1, "ABTPatternVarV1") \
    X(abt_let_scope_v1, "ABTLetScopeV1") \
    X(abt_let_v1, "ABTLetV1") \
    X(abt_default_signatures, "__cetta_abt_default_signatures") \
    X(abt_signature_admitted, "__cetta_abt_signature_admitted") \
    X(abt_shift, "__cetta_abt_shift") \
    X(abt_subst, "__cetta_abt_subst") \
    X(abt_close, "__cetta_abt_close") \
    X(abt_open, "__cetta_abt_open") \
    X(abt_bind, "__cetta_abt_bind") \
    X(abt_print, "__cetta_abt_print") \
    X(abt_parse, "__cetta_abt_parse") \
    X(abt_scope_check, "__cetta_abt_scope_check") \
    X(abt_alpha_eq, "__cetta_abt_alpha_eq")     X(abt_free_names, "__cetta_abt_free_names")     X(abt_substitute, "__cetta_abt_substitute")     X(abt_rename_bound, "__cetta_abt_rename_bound")     X(abt_named_alpha_eq, "__cetta_abt_named_alpha_eq") \
    X(collect, "collect") \
    X(fold, "fold") \
    X(fold_by_key, "fold-by-key") \
    X(reduce, "reduce") \
    X(select, "select") \
    X(once, "once") \
    X(assert_text, "assert") \
    X(return_text, "return") \
    X(eval, "eval") \
    X(foldl_atom_in_space, "foldl-atom-in-space") \
    X(new_space, "new-space") \
    X(space_union, "space-union") \
    X(space_intersection, "space-intersection") \
    X(context_space, "context-space") \
    X(call_native, "call-native") \
    X(git_module_bang, "git-module!") \
    X(git_import_bang, "git-import!") \
    X(register_module_bang, "register-module!") \
    X(import_bang, "import!") \
    X(import_as_bang, "import-as!") \
    X(include, "include") \
    X(module_parse_failed, "ModuleParseFailed") \
    X(mod_space_bang, "mod-space!") \
    X(print_mods_bang, "print-mods!") \
    X(module_inventory_bang, "module-inventory!") \
    X(reset_runtime_stats_bang, "reset-runtime-stats!") \
    X(runtime_stats_bang, "runtime-stats!") \
    X(with_space_snapshot, "with-space-snapshot") \
    X(match_at_point, "__match-at-point") \
    X(match_datum_at_point, "__match-datum-at-point") \
    X(space_set_backend_bang, "space-set-backend!") \
    X(space_set_match_backend_bang, "space-set-match-backend!") \
    X(space_len, "space-len") \
    X(space_stack_peek, "space:stack:peek") \
    X(space_stack_pop, "space:stack:pop") \
    X(space_stack_get, "space:stack:get") \
    X(space_stack_truncate, "space:stack:truncate") \
    X(space_queue_peek, "space:queue:peek") \
    X(space_queue_pop, "space:queue:pop") \
    X(space_queue_get, "space:queue:get") \
    X(space_queue_truncate, "space:queue:truncate") \
    X(space_priority_peek, "space:priority:peek") \
    X(space_priority_pop, "space:priority:pop") \
    X(space_priority_get, "space:priority:get") \
    X(space_priority_truncate, "space:priority:truncate") \
    X(space_map_shape, "space:map:shape") \
    X(step_bang, "step!") \
    X(bind_bang, "bind!") \
    X(add_reduct, "add-reduct") \
    X(add_atom, "add-atom") \
    X(add_atoms, "add-atoms") \
    X(add_atom_nodup, "add-atom-nodup") \
    X(exec_saturate, "exec:saturate") \
    X(mork_add_atoms, "mork:add-atoms") \
    X(mork_add_atom, "mork:add-atom") \
    X(mork_remove_atom, "mork:remove-atom") \
    X(remove_atom, "remove-atom") \
    X(get_atoms, "get-atoms") \
    X(count_atoms, "count-atoms") \
    X(collapse_bind, "collapse-bind") \
    X(singleton_visible_witness, "singleton-visible-witness") \
    X(superpose_bind, "superpose-bind") \
    X(metta, "metta") \
    X(evalc, "evalc") \
    X(new_state, "new-state") \
    X(get_state, "get-state") \
    X(change_state_bang, "change-state!") \
    X(pragma_bang, "pragma!") \
    X(nop, "nop") \
    X(get_metatype, "get-metatype") \
    X(get_type, "get-type") \
    X(get_type_space, "get-type-space") \
    X(prime_package, "prime-package") \
    X(nik_colon_check, "nik:check") \
    X(assertEqual, "assertEqual") \
    X(assertEqualToResult, "assertEqualToResult") \
    X(assertEqualMsg, "assertEqualMsg") \
    X(assertEqualToResultMsg, "assertEqualToResultMsg") \
    X(assertAlphaEqual, "assertAlphaEqual") \
    X(assertAlphaEqualMsg, "assertAlphaEqualMsg") \
    X(assertAlphaEqualToResult, "assertAlphaEqualToResult") \
    X(assertAlphaEqualToResultMsg, "assertAlphaEqualToResultMsg") \
    X(assertIncludes, "assertIncludes") \
    X(type_check, "type-check") \
    X(type_level_function, "type-level-function") \
    X(chaining_rule, "chaining-rule") \
    X(type_scheme, "type-scheme") \
    X(auto_text, "auto") \
    X(interpreter, "interpreter") \
    X(bare_minimal, "bare-minimal") \
    X(max_stack_depth, "max-stack-depth") \
    /* ── Grounded arithmetic/comparison operators ── */ \
    X(op_plus, "+") \
    X(op_minus, "-") \
    X(op_mul, "*") \
    X(op_div, "/") \
    X(op_floor_div, "//") \
    X(op_mod, "%") \
    X(op_lt, "<") \
    X(op_gt, ">") \
    X(op_le, "<=") \
    X(op_ge, ">=") \
    X(op_eq, "==") \
    X(numeric_eq, "numeric-eq") \
    X(alpha_eq, "=alpha") \
    X(if_equal, "if-equal") \
    X(sealed_text, "sealed") \
    X(op_and, "and") \
    X(op_or, "or") \
    X(op_not, "not") \
    X(op_xor, "xor") \
    /* ── Grounded I/O and formatting ── */ \
    X(println_bang, "println!") \
    X(readln_bang, "readln!") \
    X(flush_output_bang, "flush-output!") \
    X(trace_bang, "trace!") \
    X(format_args, "format-args") \
    X(repr, "repr") \
    X(sha256, "sha256") \
    X(parse, "parse") \
    X(parse_first, "parse-first") \
    X(print_alternatives_bang, "print-alternatives!") \
    /* ── Grounded collection/list operations ── */ \
    X(size, "size") \
    X(size_atom, "size-atom") \
    X(index_atom, "index-atom") \
    X(range_atom, "range-atom") \
    X(repeat_atom, "repeat-atom") \
    X(map_atom, "map-atom") \
    X(filter_atom, "filter-atom") \
    X(foldl_atom, "foldl-atom") \
    X(unique_atom, "unique-atom") \
    X(intersection_atom, "intersection-atom") \
    X(subtraction_atom, "subtraction-atom") \
    X(max_atom, "max-atom") \
    X(min_atom, "min-atom") \
    X(sort_atom, "sort-atom") \
    X(retain_top_k_keyed_atom, "retain-top-k-keyed-atom") \
    X(unkey_atom, "unkey-atom") \
    X(sort_strings, "sort-strings") \
    /* ── Grounded math functions ── */ \
    X(pow_math, "pow-math") \
    X(sqrt_math, "sqrt-math") \
    X(abs_math, "abs-math") \
    X(log_math, "log-math") \
    X(ceil_math, "ceil-math") \
    X(floor_math, "floor-math") \
    X(round_math, "round-math") \
    X(trunc_math, "trunc-math") \
    X(sin_math, "sin-math") \
    X(cos_math, "cos-math") \
    X(tan_math, "tan-math") \
    X(asin_math, "asin-math") \
    X(acos_math, "acos-math") \
    X(atan_math, "atan-math") \
    X(isnan_math, "isnan-math") \
    X(isinf_math, "isinf-math") \
    X(lib_math_quot, "__cetta_lib_math_quot") \
    X(lib_math_rem, "__cetta_lib_math_rem") \
    X(lib_math_div, "__cetta_lib_math_div") \
    X(lib_math_mod, "__cetta_lib_math_mod") \
    X(lib_math_floor_div, "__cetta_lib_math_floor_div") \
    X(lib_math_floor_mod, "__cetta_lib_math_floor_mod") \
    X(lib_math_exp, "__cetta_lib_math_exp") \
    X(lib_math_ln, "__cetta_lib_math_ln") \
    X(lib_math_min, "__cetta_lib_math_min") \
    X(lib_math_max, "__cetta_lib_math_max") \
    X(lib_math_clamp, "__cetta_lib_math_clamp") \
    /* ── Grounded internal helpers ── */ \
    X(grounded_placeholder, "__grounded__") \
    X(llist_nil, "LNil") \
    X(llist_cons, "LCons") \
    X(minimal_map_atom, "_minimal-map-atom") \
    X(minimal_retain_top_k_by_number, "_minimal-retain-top-k-by-number") \
    X(minimal_sum_by, "_minimal-sum-by") \
    X(minimal_foldl_atom, "_minimal-foldl-atom") \
    X(minimal_foldl_llist, "_minimal-foldl-llist") \
    X(minimal_space_contains_exact, "_minimal-space-contains-exact") \
    X(minimal_space_revision, "_minimal-space-revision") \
    X(collapse_add_next, "_collapse-add-next-atom-from-collapse-bind-result") \
    X(cetta_builtin_available, "__cetta_builtin-available") \
    /* ── Python FFI ── */ \
    X(py_atom, "py-atom") \
    X(py_call, "py-call") \
    X(py_dot, "py-dot") \
    /* ── Library extension hooks ── */ \
    X(lib_list_from_expression, "__cetta_lib_list_from_expression") \
    X(lib_list_to_expression, "__cetta_lib_list_to_expression") \
    X(lib_list_range, "__cetta_lib_list_range") \
    X(lib_list_repeat, "__cetta_lib_list_repeat") \
    X(lib_list_group_sums, "__cetta_lib_list_group_sums") \
    X(lib_list_group_sums_blocks, "__cetta_lib_list_group_sums_blocks") \
    X(lib_list_factorize, "__cetta_lib_list_factorize") \
    X(lib_postings_prepare, "__cetta_lib_postings_prepare") \
    X(lib_postings_own, "__cetta_lib_postings_own") \
    X(lib_postings_counts, "__cetta_lib_postings_counts") \
    X(lib_postings_sources_current, "__cetta_lib_postings_sources_current") \
    X(lib_postings_inspect, "__cetta_lib_postings_inspect") \
    X(lib_postings_close, "__cetta_lib_postings_close") \
    X(binary_pack_fields, "binary:pack-fields") \
    X(binary_unpack_fields, "binary:unpack-fields") \
    X(binary_packed_length, "binary:packed-length") \
    X(binary_utf8, "binary:utf8") \
    X(binary_from_utf8, "binary:from-utf8") \
    X(binary_unsigned, "binary:unsigned") \
    X(binary_from_unsigned, "binary:from-unsigned") \
    X(binary_symbol_utf8, "binary:symbol-utf8") \
    X(binary_from_symbol_utf8, "binary:from-symbol-utf8") \
    X(binary_value_kind, "binary:value-kind") \
    X(binary_portable_kind, "binary:portable-kind") \
    X(binary_is_unsigned, "binary:unsigned?") \
    X(heap_empty, "heap:empty") \
    X(heap_insert, "heap:insert") \
    X(heap_take, "heap:take") \
    X(heap_size_public, "heap:size") \
    X(heap_valid, "heap:valid?") \
    X(work_epoch, "work:epoch") \
    X(work_source_epoch, "work:source-epoch") \
    X(work_source_status, "work:source-status") \
    X(work_source_after_commit, "work:source-after-commit") \
    X(work_committed_epoch, "work:committed-epoch") \
    X(dag_from_forest, "dag:from-forest") \
    X(dag_from_records, "dag:from-records") \
    X(dag_export, "dag:export") \
    X(dag_roots, "dag:roots") \
    X(dag_node, "dag:node") \
    X(dag_unfold, "dag:unfold") \
    X(dag_stats, "dag:stats") \
    X(dag_close, "dag:close") \
    X(syntax_read, "syntax:read") \
    X(syntax_read_in, "syntax:read-in") \
    X(syntax_restore, "syntax:restore") \
    X(syntax_freeze, "syntax:freeze") \
    X(syntax_write, "syntax:write") \
    X(syntax_intrinsic_head, "syntax:intrinsic-head?") \
    X(tensor_from_values, "tensor:from-values") \
    X(tensor_from_json, "tensor:from-json") \
    X(tensor_from_coo, "tensor:from-coo") \
    X(tensor_from_coordinates, "tensor:from-coordinates") \
    X(tensor_inspect, "tensor:inspect") \
    X(tensor_is_tensor, "tensor:is-tensor") \
    X(tensor_entries, "tensor:entries") \
    X(tensor_gather, "tensor:gather") \
    X(tensor_gather_rows, "tensor:gather-rows") \
    X(tensor_where, "tensor:where") \
    X(tensor_scan_sum, "tensor:scan-sum") \
    X(tensor_concatenate, "tensor:concatenate") \
    X(tensor_permute, "tensor:permute") \
    X(tensor_merge, "tensor:merge") \
    X(tensor_zip_map, "tensor:zip-map") \
    X(lib_tensor_try_zip_map, "__cetta_lib_tensor_try_zip_map") \
    X(tensor_shape, "tensor:shape") \
    X(tensor_dtype, "tensor:dtype") \
    X(tensor_layout, "tensor:layout") \
    X(tensor_at, "tensor:at") \
    X(tensor_copy, "tensor:copy") \
    X(tensor_convert, "tensor:convert") \
    X(tensor_cast, "tensor:cast") \
    X(tensor_promote, "tensor:promote") \
    X(tensor_view, "tensor:view") \
    X(tensor_reshape, "tensor:reshape") \
    X(tensor_sum, "tensor:sum") \
    X(tensor_matvec, "tensor:matvec") \
    X(tensor_top_k, "tensor:top-k") \
    X(tensor_encode, "tensor:encode") \
    X(tensor_decode, "tensor:decode") \
    X(tensor_encode_bytes, "tensor:encode-bytes") \
    X(tensor_decode_bytes, "tensor:decode-bytes") \
    X(tensor_builder, "tensor:builder") \
    X(tensor_put, "tensor:put") \
    X(tensor_freeze, "tensor:freeze") \
    X(tensor_freeze_log, "tensor:freeze-log") \
    X(tensor_close, "tensor:close") \
    X(tensor_all_finite, "tensor:all-finite") \
    X(tensor_normalize, "tensor:normalize") \
    X(tensor_cosine_index, "tensor:cosine-index") \
    X(tensor_cosine_scores, "tensor:cosine-scores") \
    X(tensor_cosine_retrieve, "tensor:cosine-retrieve") \
    X(tensor_index_source, "tensor:index-source") \
    X(tensor_screen_index, "tensor:screen-index") \
    X(tensor_screen, "tensor:screen") \
    X(tensor_screen_candidates, "tensor:screen-candidates") \
    X(tensor_screen_info, "tensor:screen-info") \
    X(tensor_rerank, "tensor:rerank") \
    X(lib_system_args, "__cetta_lib_system_args") \
    X(lib_system_arg, "__cetta_lib_system_arg") \
    X(lib_system_arg_count, "__cetta_lib_system_arg_count") \
    X(lib_system_has_args, "__cetta_lib_system_has_args") \
    X(lib_system_getenv_or_default, "__cetta_lib_system_getenv_or_default") \
    X(lib_system_is_flag_arg, "__cetta_lib_system_is_flag_arg") \
    X(lib_system_exit_with_code, "__cetta_lib_system_exit_with_code") \
    X(lib_system_write, "__cetta_lib_system_write") \
    X(lib_system_cwd, "__cetta_lib_system_cwd") \
    X(lib_system_entry_directory, "__cetta_lib_system_entry_directory") \
    X(lib_system_monotonic_ns, "__cetta_lib_system_monotonic_ns") \
    X(lib_proc_spawn, "__cetta_lib_proc_spawn") \
    X(lib_proc_poll, "__cetta_lib_proc_poll") \
    X(lib_proc_wait, "__cetta_lib_proc_wait") \
    X(lib_proc_status, "__cetta_lib_proc_status") \
    X(lib_proc_cancel, "__cetta_lib_proc_cancel") \
    X(lib_proc_close, "__cetta_lib_proc_close") \
    X(lib_proc_abort_signal, "__cetta_lib_proc_abort_signal") \
    X(lib_proc_await, "__cetta_lib_proc_await") \
    X(lib_proc_run, "__cetta_lib_proc_run") \
    X(lib_prolog_available, "__cetta_lib_prolog_available") \
    X(lib_prolog_query, "__cetta_lib_prolog_query") \
    X(lib_fs_exists, "__cetta_lib_fs_exists") \
    X(lib_fs_canonical_path, "__cetta_lib_fs_canonical_path") \
    X(lib_fs_try_canonical_path, "__cetta_lib_fs_try_canonical_path") \
    X(lib_fs_try_canonical_from_file, "__cetta_lib_fs_try_canonical_from_file") \
    X(lib_fs_try_canonical_under, "__cetta_lib_fs_try_canonical_under") \
    X(lib_fs_read_text, "__cetta_lib_fs_read_text") \
    X(lib_fs_read_text_result, "__cetta_lib_fs_read_text_result") \
    X(lib_fs_write, "__cetta_lib_fs_write") \
    X(lib_fs_rename, "__cetta_lib_fs_rename") \
    X(lib_fs_append_text, "__cetta_lib_fs_append_text") \
    X(lib_fs_read_lines, "__cetta_lib_fs_read_lines") \
    X(lib_fs_metadata, "__cetta_lib_fs_metadata") \
    X(lib_fs_walk_open, "__cetta_lib_fs_walk_open") \
    X(lib_fs_walk_current, "__cetta_lib_fs_walk_current") \
    X(lib_fs_walk_step, "__cetta_lib_fs_walk_step") \
    X(lib_fs_walk_metadata, "__cetta_lib_fs_walk_metadata") \
    X(lib_fs_open_directory, "__cetta_lib_fs_open_directory") \
    X(lib_fs_next_entry, "__cetta_lib_fs_next_entry") \
    X(lib_fs_open_read, "__cetta_lib_fs_open_read") \
    X(lib_fs_read_chunk, "__cetta_lib_fs_read_chunk") \
    X(lib_fs_read_until, "__cetta_lib_fs_read_until") \
    X(lib_fs_with_open_read, "__cetta_lib_fs_with_open_read") \
    X(lib_fs_close, "__cetta_lib_fs_close") \
    X(lib_fs_stat, "__cetta_lib_fs_stat") \
    X(lib_fs_remove, "__cetta_lib_fs_remove") \
    X(lib_fs_make_directory, "__cetta_lib_fs_make_directory") \
    X(lib_fs_remove_directory, "__cetta_lib_fs_remove_directory") \
    X(lib_io_capabilities, "__cetta_lib_io_capabilities") \
    X(lib_io_submit, "__cetta_lib_io_submit") \
    X(lib_io_poll, "__cetta_lib_io_poll") \
    X(lib_io_cancel, "__cetta_lib_io_cancel") \
    X(lib_json_capabilities_v1, "__cetta_lib_json_capabilities_v1") \
    X(lib_json_parse_v1, "__cetta_lib_json_parse_v1") \
    X(lib_json_from_inspection_v1, "__cetta_lib_json_from_inspection_v1") \
    X(lib_json_parse, "__cetta_lib_json_parse") \
    X(lib_json_project_v1, "__cetta_lib_json_project_v1") \
    X(lib_json_stringify_v1, "__cetta_lib_json_stringify_v1") \
    X(lib_json_stringify, "__cetta_lib_json_stringify") \
    X(lib_json_members_v1, "__cetta_lib_json_members_v1") \
    X(lib_json_get_all_v1, "__cetta_lib_json_get_all_v1") \
    X(lib_json_get_first_v1, "__cetta_lib_json_get_first_v1") \
    X(lib_json_get_last_v1, "__cetta_lib_json_get_last_v1") \
    X(lib_json_object_get, "__cetta_lib_json_object_get") \
    X(lib_str, "__cetta_lib_str") \
    X(lib_str_value, "__cetta_lib_str_value") \
    X(lib_float, "__cetta_lib_float") \
    X(lib_integer, "__cetta_lib_integer") \
    X(lib_re, "__cetta_lib_re") \
    X(lib_lts_he_transitions, "__cetta_lib_lts_he_transitions") \
    X(lib_lts_he_step_rules, "__cetta_lib_lts_he_step_rules") \
    X(lib_lts_rho_transitions, "__cetta_lib_lts_rho_transitions") \
    X(lib_lts_rho_cost_steps, "__cetta_lib_lts_rho_cost_steps") \
    X(lib_lts_rho_cost_causal_trace, "__cetta_lib_lts_rho_cost_causal_trace") \
    X(lib_lts_rho_cost_causal_prefix, "__cetta_lib_lts_rho_cost_causal_prefix") \
    X(lib_gparse_inference_presentation, "__cetta_lib_gparse_inference_presentation") \
    X(lib_gparse_inference_dag, "__cetta_lib_gparse_inference_dag") \
    X(lib_gparse_inference_dag_presentation, "__cetta_lib_gparse_inference_dag_presentation") \
    X(lib_gparse_inference_dag_proof, "__cetta_lib_gparse_inference_dag_proof") \
    X(lib_rhometta_run, "__cetta_lib_rhometta_run") \
    X(lib_rhometta_run_canonical, "__cetta_lib_rhometta_run_canonical") \
    X(lib_rhometta_transitions, "__cetta_lib_rhometta_transitions") \
    X(lib_rhometta_values, "__cetta_lib_rhometta_values") \
    X(lib_mork_space_new, "__cetta_lib_mork_space_new") \
    X(lib_mork_space_include, "__cetta_lib_mork_space_include") \
    X(lib_mork_space_open_act, "__cetta_lib_mork_space_open_act") \
    X(lib_mork_space_dump_act, "__cetta_lib_mork_space_dump_act") \
    X(lib_mork_space_import_act, "__cetta_lib_mork_space_import_act") \
    X(lib_mork_space_step, "__cetta_lib_mork_space_step") \
    X(lib_mork_space_add_atoms, "__cetta_lib_mork_space_add_atoms") \
    X(lib_mork_space_add_stream, "__cetta_lib_mork_space_add_stream") \
    X(lib_mork_space_add_atom, "__cetta_lib_mork_space_add_atom") \
    X(lib_mork_space_remove_atom, "__cetta_lib_mork_space_remove_atom") \
    X(lib_mork_space_atoms, "__cetta_lib_mork_space_atoms") \
    X(lib_mork_space_size, "__cetta_lib_mork_space_size") \
    X(lib_mork_space_count_atoms, "__cetta_lib_mork_space_count_atoms") \
    X(lib_mork_space_match, "__cetta_lib_mork_space_match") \
    X(lib_mork_clone, "__cetta_lib_mork_clone") \
    X(lib_mork_join, "__cetta_lib_mork_join") \
    X(lib_mork_meet, "__cetta_lib_mork_meet") \
    X(lib_mork_subtract, "__cetta_lib_mork_subtract") \
    X(lib_mork_restrict, "__cetta_lib_mork_restrict") \
    X(lib_mork_zipper_new, "__cetta_lib_mork_zipper_new") \
    X(lib_mork_zipper_close, "__cetta_lib_mork_zipper_close") \
    X(lib_mork_zipper_path_exists, "__cetta_lib_mork_zipper_path_exists") \
    X(lib_mork_zipper_is_val, "__cetta_lib_mork_zipper_is_val") \
    X(lib_mork_zipper_child_count, "__cetta_lib_mork_zipper_child_count") \
    X(lib_mork_path_of_atom, "__cetta_lib_mork_path_of_atom") \
    X(lib_mork_zipper_path_bytes, "__cetta_lib_mork_zipper_path_bytes") \
    X(lib_mork_zipper_child_bytes, "__cetta_lib_mork_zipper_child_bytes") \
    X(lib_mork_zipper_val_count, "__cetta_lib_mork_zipper_val_count") \
    X(lib_mork_zipper_depth, "__cetta_lib_mork_zipper_depth") \
    X(lib_mork_zipper_reset, "__cetta_lib_mork_zipper_reset") \
    X(lib_mork_zipper_ascend, "__cetta_lib_mork_zipper_ascend") \
    X(lib_mork_zipper_descend_byte, "__cetta_lib_mork_zipper_descend_byte") \
    X(lib_mork_zipper_descend_index, "__cetta_lib_mork_zipper_descend_index") \
    X(lib_mork_zipper_descend_first, "__cetta_lib_mork_zipper_descend_first") \
    X(lib_mork_zipper_descend_last, "__cetta_lib_mork_zipper_descend_last") \
    X(lib_mork_zipper_descend_until, "__cetta_lib_mork_zipper_descend_until") \
    X(lib_mork_zipper_descend_until_max_bytes, "__cetta_lib_mork_zipper_descend_until_max_bytes") \
    X(lib_mork_zipper_ascend_until, "__cetta_lib_mork_zipper_ascend_until") \
    X(lib_mork_zipper_ascend_until_branch, "__cetta_lib_mork_zipper_ascend_until_branch") \
    X(lib_mork_zipper_next_sibling_byte, "__cetta_lib_mork_zipper_next_sibling_byte") \
    X(lib_mork_zipper_prev_sibling_byte, "__cetta_lib_mork_zipper_prev_sibling_byte") \
    X(lib_mork_zipper_next_step, "__cetta_lib_mork_zipper_next_step") \
    X(lib_mork_zipper_next_val, "__cetta_lib_mork_zipper_next_val") \
    X(lib_mork_zipper_fork, "__cetta_lib_mork_zipper_fork") \
    X(lib_mork_zipper_make_map, "__cetta_lib_mork_zipper_make_map") \
    X(lib_mork_zipper_make_snapshot_map, "__cetta_lib_mork_zipper_make_snapshot_map") \
    X(lib_mork_product_zipper_new, "__cetta_lib_mork_product_zipper_new") \
    X(lib_mork_product_zipper_close, "__cetta_lib_mork_product_zipper_close") \
    X(lib_mork_product_zipper_path_exists, "__cetta_lib_mork_product_zipper_path_exists") \
    X(lib_mork_product_zipper_is_val, "__cetta_lib_mork_product_zipper_is_val") \
    X(lib_mork_product_zipper_child_count, "__cetta_lib_mork_product_zipper_child_count") \
    X(lib_mork_product_zipper_path_bytes, "__cetta_lib_mork_product_zipper_path_bytes") \
    X(lib_mork_product_zipper_child_bytes, "__cetta_lib_mork_product_zipper_child_bytes") \
    X(lib_mork_product_zipper_val_count, "__cetta_lib_mork_product_zipper_val_count") \
    X(lib_mork_product_zipper_depth, "__cetta_lib_mork_product_zipper_depth") \
    X(lib_mork_product_zipper_factor_count, "__cetta_lib_mork_product_zipper_factor_count") \
    X(lib_mork_product_zipper_focus_factor, "__cetta_lib_mork_product_zipper_focus_factor") \
    X(lib_mork_product_zipper_path_indices, "__cetta_lib_mork_product_zipper_path_indices") \
    X(lib_mork_product_zipper_reset, "__cetta_lib_mork_product_zipper_reset") \
    X(lib_mork_product_zipper_ascend, "__cetta_lib_mork_product_zipper_ascend") \
    X(lib_mork_product_zipper_descend_byte, "__cetta_lib_mork_product_zipper_descend_byte") \
    X(lib_mork_product_zipper_descend_index, "__cetta_lib_mork_product_zipper_descend_index") \
    X(lib_mork_product_zipper_descend_first, "__cetta_lib_mork_product_zipper_descend_first") \
    X(lib_mork_product_zipper_descend_last, "__cetta_lib_mork_product_zipper_descend_last") \
    X(lib_mork_product_zipper_descend_until, "__cetta_lib_mork_product_zipper_descend_until") \
    X(lib_mork_product_zipper_descend_until_max_bytes, "__cetta_lib_mork_product_zipper_descend_until_max_bytes") \
    X(lib_mork_product_zipper_ascend_until, "__cetta_lib_mork_product_zipper_ascend_until") \
    X(lib_mork_product_zipper_ascend_until_branch, "__cetta_lib_mork_product_zipper_ascend_until_branch") \
    X(lib_mork_product_zipper_next_sibling_byte, "__cetta_lib_mork_product_zipper_next_sibling_byte") \
    X(lib_mork_product_zipper_prev_sibling_byte, "__cetta_lib_mork_product_zipper_prev_sibling_byte") \
    X(lib_mork_product_zipper_next_step, "__cetta_lib_mork_product_zipper_next_step") \
    X(lib_mork_product_zipper_next_val, "__cetta_lib_mork_product_zipper_next_val") \
    X(lib_mork_overlay_zipper_new, "__cetta_lib_mork_overlay_zipper_new") \
    X(lib_mork_overlay_zipper_close, "__cetta_lib_mork_overlay_zipper_close") \
    X(lib_mork_overlay_zipper_path_exists, "__cetta_lib_mork_overlay_zipper_path_exists") \
    X(lib_mork_overlay_zipper_is_val, "__cetta_lib_mork_overlay_zipper_is_val") \
    X(lib_mork_overlay_zipper_child_count, "__cetta_lib_mork_overlay_zipper_child_count") \
    X(lib_mork_overlay_zipper_path_bytes, "__cetta_lib_mork_overlay_zipper_path_bytes") \
    X(lib_mork_overlay_zipper_child_bytes, "__cetta_lib_mork_overlay_zipper_child_bytes") \
    X(lib_mork_overlay_zipper_depth, "__cetta_lib_mork_overlay_zipper_depth") \
    X(lib_mork_overlay_zipper_reset, "__cetta_lib_mork_overlay_zipper_reset") \
    X(lib_mork_overlay_zipper_ascend, "__cetta_lib_mork_overlay_zipper_ascend") \
    X(lib_mork_overlay_zipper_descend_byte, "__cetta_lib_mork_overlay_zipper_descend_byte") \
    X(lib_mork_overlay_zipper_descend_index, "__cetta_lib_mork_overlay_zipper_descend_index") \
    X(lib_mork_overlay_zipper_descend_first, "__cetta_lib_mork_overlay_zipper_descend_first") \
    X(lib_mork_overlay_zipper_descend_last, "__cetta_lib_mork_overlay_zipper_descend_last") \
    X(lib_mork_overlay_zipper_descend_until, "__cetta_lib_mork_overlay_zipper_descend_until") \
    X(lib_mork_overlay_zipper_descend_until_max_bytes, "__cetta_lib_mork_overlay_zipper_descend_until_max_bytes") \
    X(lib_mork_overlay_zipper_ascend_until, "__cetta_lib_mork_overlay_zipper_ascend_until") \
    X(lib_mork_overlay_zipper_ascend_until_branch, "__cetta_lib_mork_overlay_zipper_ascend_until_branch") \
    X(lib_mork_overlay_zipper_next_sibling_byte, "__cetta_lib_mork_overlay_zipper_next_sibling_byte") \
    X(lib_mork_overlay_zipper_prev_sibling_byte, "__cetta_lib_mork_overlay_zipper_prev_sibling_byte") \
    X(lib_mork_overlay_zipper_next_step, "__cetta_lib_mork_overlay_zipper_next_step") \
    X(lib_mm2_program_new, "__cetta_lib_mm2_program_new") \
    X(lib_mm2_program_clear, "__cetta_lib_mm2_program_clear") \
    X(lib_mm2_program_add, "__cetta_lib_mm2_program_add") \
    X(lib_mm2_load_file, "__cetta_lib_mm2_load_file") \
    X(lib_mm2_program_size, "__cetta_lib_mm2_program_size") \
    X(lib_mm2_program_atoms, "__cetta_lib_mm2_program_atoms") \
    X(lib_mm2_context_new, "__cetta_lib_mm2_context_new") \
    X(lib_mm2_context_clear, "__cetta_lib_mm2_context_clear") \
    X(lib_mm2_context_load_program, "__cetta_lib_mm2_context_load_program") \
    X(lib_mm2_context_add, "__cetta_lib_mm2_context_add") \
    X(lib_mm2_context_remove, "__cetta_lib_mm2_context_remove") \
    X(lib_mm2_context_run, "__cetta_lib_mm2_context_run") \
    X(lib_mm2_context_step, "__cetta_lib_mm2_context_step") \
    X(lib_mm2_context_size, "__cetta_lib_mm2_context_size") \
    X(lib_mm2_context_atoms, "__cetta_lib_mm2_context_atoms") \
    /* ── Bounded RuleMachineCoreV1 compilation syntax ── */ \
    X(compile_rule_package, "compile:rule-package") \
    X(compile_link_rule, "compile:link-rule") \
    X(compile_run, "compile:run") \
    X(compile_artifact_info, "compile:artifact-info") \
    X(compile_rule_program, "compile:rule-program") \
    X(compile_rule_program_info, "compile:rule-program-info") \
    X(compile_rule_program_link, "compile:rule-program-link") \
    X(compile_rule_program_run, "compile:rule-program-run") \
    X(compile_rule_program_run_native, "compile:rule-program-run-native") \
    /* ── Native handle; final member of the legacy contiguous ID interval ── */ \
    X(native_handle, "NativeHandle") \
    /* Append-only builtin extension: preserve every established SymbolId. */ \
    X(if_text, "if") \
    X(empty_form, "empty") \
    X(petta_member, "member") \
    X(petta_last, "last") \
    X(petta_msort, "msort") \
    X(petta_transaction, "transaction") \
    X(petta_with_mutex, "with_mutex") \
    X(petta_min, "min") \
    X(petta_max, "max") \
    X(petta_exp, "exp") \
    X(petta_implies, "implies") \
    X(petta_unifiable, "=?") \
    X(petta_atom_concat, "atom_concat") \
    X(petta_atom_chars, "atom_chars") \
    X(petta_copy_term, "copy_term") \
    X(petta_term_hash, "term_hash") \
    X(petta_sort, "sort") \
    X(type_colon_of, "type:of") \
    X(type_colon_check, "type:check") \
    X(type_colon_analyze, "type:analyze") \
    X(type_colon_eq, "type:eq") \
    X(type_colon_formed, "type:formed") \
    X(type_colon_refine, "type:refine") \
    X(type_colon_may, "type:may") \
    X(type_colon_must, "type:must") \
    X(type_colon_theorem, "type:theorem") \
    X(type_colon_prove, "type:prove") \
    X(compile_link_package, "compile:link-package") \
    X(unquote, "unquote") \
    X(remove_all_atom, "remove-all-atom") \
    X(sort_numbers_atom, "sort-numbers-atom") \
    X(petta_decons, "decons") \
    X(term_lt, "@<") \
    X(term_gt, "@>") \
    X(term_le, "@<=") \
    X(term_ge, "@>=") \
    X(equals_percent, "=%") \
    X(pat_solve, "pat:solve") \
    X(pat_apply, "pat:apply") \
    X(pat_view, "pat:view") \
    X(pat_query, "pat:query") \
    X(pat_match_forward, "pat:match%") \
    X(pat_match_reverse, "pat:%match") \
    X(pat_unify_forward, "pat:unify%") \
    X(pat_let_forward, "pat:let%") \
    X(pat_case_forward, "pat:case%") \
    X(pat_is_instance, "pat:is-instance") \
    X(pat_is_variant, "pat:is-variant") \
    X(subtype, ":<") \
    X(work_new, "work-new") \
    X(work_take, "work-take") \
    X(work_budget, "work-budget") \
    X(work_cancel, "work-cancel") \
    X(work_record, "work-record") \
    X(work_route, "work-route") \
    X(work_count, "work-count") \
    X(work_exists, "work-exists") \
    X(op_neq, "!=") \
    X(tensor_dot_bounds, "tensor:dot-bounds") \
    X(tensor_matvec_bounds, "tensor:matvec-bounds") \
    X(petta_machine_spelling, "__petta_machine") \
    X(lib_asp_solve, "__cetta_lib_asp_solve") \
    X(lib_asp_models, "__cetta_lib_asp_models") \
    X(lib_asp_well_founded, "__cetta_lib_asp_well_founded") \
    X(lib_clingo_ground, "__cetta_lib_clingo_ground") \
    X(lib_clingo_models, "__cetta_lib_clingo_models") \
    X(lib_clingo_solve, "__cetta_lib_clingo_solve") \
    X(lib_asp_trace, "__cetta_lib_asp_trace") \
    X(lib_asp_distinct, "__cetta_lib_asp_distinct") \
    X(lib_csp_distinct, "__cetta_lib_csp_distinct") \
    X(lib_csp_why, "__cetta_lib_csp_why") \
    X(lib_asp_start, "__cetta_lib_asp_start") \
    X(lib_asp_step, "__cetta_lib_asp_step") \
    X(lib_asp_state, "__cetta_lib_asp_state") \
    X(lib_asp_close, "__cetta_lib_asp_close") \
    X(lib_asp_next, "__cetta_lib_asp_next") \
    X(lib_asp_constrain, "__cetta_lib_asp_constrain") \
    X(lib_asp_injections, "__cetta_lib_asp_injections") \
    X(lib_asp_decide, "__cetta_lib_asp_decide") \
    X(lib_asp_nogoods, "__cetta_lib_asp_nogoods") \
    X(lib_sat_solve, "__cetta_lib_sat_solve") \
    X(lib_sat_models, "__cetta_lib_sat_models") \
    X(lib_ipasir_solve, "__cetta_lib_ipasir_solve") \
    X(lib_ipasir_models, "__cetta_lib_ipasir_models") \
    X(lib_provenance_supports, "__cetta_lib_provenance_supports") \
    X(lib_provenance_supports_each, "__cetta_lib_provenance_supports_each") \
    X(equals_e, "=e") \
    X(equals_e_right, "=e>") \
    X(equals_e_left, "=e<") \
    X(eq_norm, "eq:norm") \
    X(eq_same, "eq:same") \
    X(eq_class, "eq:class") \
    X(eq_match, "eq:match") \
    X(prime_structural_eq, "prime-structural-eq") \
    X(syntax_inert, "syntax:inert?") \
    X(lang_hole_v1, "LangHoleV1") \
    X(lang_term_v1, "LangTermV1") \
    X(lang_text_refused_v1, "LangTextRefusedV1")

/* Libraries may publish native primitives under their public names. The
 * shared registry supplies dispatch and operand-observation capability;
 * no evaluator needs to recognize a library's spelling or value type. */
#define CETTA_PUBLIC_LIBRARY_NATIVE_SYMBOL_FIELDS(X) \
    X(binary_pack_fields) X(binary_unpack_fields) X(binary_packed_length) \
    X(binary_unsigned) X(binary_from_unsigned) \
    X(binary_symbol_utf8) X(binary_from_symbol_utf8) \
    X(binary_value_kind) \
    X(binary_portable_kind) \
    X(binary_is_unsigned) \
    X(binary_utf8) X(binary_from_utf8) \
    X(heap_empty) X(heap_insert) X(heap_take) X(heap_size_public) X(heap_valid) \
    X(work_epoch) X(work_source_epoch) X(work_source_status) \
    X(work_source_after_commit) X(work_committed_epoch) \
    X(dag_from_forest) X(dag_from_records) X(dag_export) X(dag_roots) \
    X(dag_node) X(dag_unfold) X(dag_stats) X(dag_close) \
    X(syntax_read) X(syntax_read_in) X(syntax_restore) X(syntax_freeze) X(syntax_write) X(syntax_intrinsic_head) X(syntax_inert) \
    X(tensor_from_values) X(tensor_from_json) X(tensor_from_coo) X(tensor_from_coordinates) X(tensor_inspect) \
    X(tensor_shape) X(tensor_dtype) X(tensor_layout) X(tensor_at) X(tensor_is_tensor) \
    X(tensor_entries) X(tensor_gather) X(tensor_gather_rows) X(tensor_where) X(tensor_merge) \
    X(tensor_scan_sum) X(tensor_concatenate) X(tensor_permute) \
    X(tensor_copy) X(tensor_convert) X(tensor_cast) X(tensor_promote) X(tensor_view) X(tensor_reshape) X(tensor_sum) \
    X(tensor_matvec) X(tensor_dot_bounds) X(tensor_matvec_bounds) \
    X(tensor_top_k) X(tensor_encode) X(tensor_decode) \
    X(tensor_encode_bytes) X(tensor_decode_bytes) \
    X(tensor_builder) X(tensor_put) X(tensor_freeze) X(tensor_freeze_log) X(tensor_close) \
    X(tensor_all_finite) X(tensor_normalize) X(tensor_cosine_index) \
    X(tensor_cosine_scores) X(tensor_cosine_retrieve) X(tensor_index_source) \
    X(tensor_screen_index) X(tensor_screen) X(tensor_screen_candidates) \
    X(tensor_screen_info) X(tensor_rerank)

/* Builtins whose grounded-operation capability is independent of language
   and profile.  symbol_table_init_builtins compiles this declaration into
   SymbolEntry flags, so evaluator dispatch reads one capability bit instead
   of reclassifying an interned opcode by name. */
#define CETTA_STATIC_GROUNDED_SYMBOL_FIELDS(X) \
    X(abt_default_signatures) \
    X(abt_signature_admitted) \
    X(abt_shift) \
    X(abt_subst) \
    X(abt_close) \
    X(abt_open) \
    X(abt_bind) \
    X(abt_print) \
    X(abt_parse) \
    X(abt_scope_check) \
    X(abt_alpha_eq)     X(abt_free_names)     X(abt_substitute)     X(abt_rename_bound)     X(abt_named_alpha_eq) \
    X(mork_add_atoms) \
    X(mork_add_atom) \
    X(mork_remove_atom) \
    X(compile_rule_package) \
    X(compile_link_rule) \
    X(compile_link_package) \
    X(compile_run) \
    X(compile_artifact_info) \
    X(compile_rule_program) \
    X(compile_rule_program_info) \
    X(compile_rule_program_link) \
    X(compile_rule_program_run) \
    X(compile_rule_program_run_native) \
    X(add_atom) \
    X(remove_atom) \
    X(op_plus) \
    X(op_minus) \
    X(op_mul) \
    X(op_div) \
    X(op_floor_div) \
    X(op_mod) \
    X(op_lt) \
    X(op_gt) \
    X(op_le) \
    X(op_ge) \
    X(op_eq) \
    X(numeric_eq) \
    X(alpha_eq) \
    X(if_equal) \
    X(sealed_text) \
    X(minimal_retain_top_k_by_number) \
    X(minimal_sum_by) \
    X(minimal_foldl_atom) \
    X(minimal_foldl_llist) \
    X(minimal_space_contains_exact) \
    X(minimal_space_revision) \
    X(collapse_add_next) \
    X(foldl_atom_in_space) \
    X(op_and) \
    X(op_or) \
    X(op_not) \
    X(op_xor) \
    X(println_bang) \
    X(readln_bang) \
    X(flush_output_bang) \
    X(trace_bang) \
    X(format_args) \
    X(repr) \
    X(sha256) \
    X(parse) \
    X(parse_first) \
    X(py_atom) \
    X(py_dot) \
    X(py_call) \
    X(sort_atom) \
    X(sort_numbers_atom) \
    X(retain_top_k_keyed_atom) \
    X(unkey_atom) \
    X(sort_strings) \
    X(print_alternatives_bang) \
    X(unique_atom) \
    X(remove_all_atom) \
    X(intersection_atom) \
    X(subtraction_atom) \
    X(max_atom) \
    X(min_atom) \
    X(pow_math) \
    X(sqrt_math) \
    X(abs_math) \
    X(log_math) \
    X(trunc_math) \
    X(ceil_math) \
    X(floor_math) \
    X(round_math) \
    X(sin_math) \
    X(asin_math) \
    X(cos_math) \
    X(acos_math) \
    X(tan_math) \
    X(atan_math) \
    X(isnan_math) \
    X(isinf_math) \
    X(lib_math_quot) \
    X(lib_math_rem) \
    X(lib_math_div) \
    X(lib_math_mod) \
    X(lib_math_floor_div) \
    X(lib_math_floor_mod) \
    X(lib_math_exp) \
    X(lib_math_ln) \
    X(lib_math_min) \
    X(lib_math_max) \
    X(lib_math_clamp) \
    X(size) \
    X(size_atom) \
    X(index_atom) \
    X(range_atom) \
    X(repeat_atom) \
    X(lib_list_range) \
    X(lib_list_repeat) \
    X(lib_list_from_expression) \
    X(lib_list_to_expression)

/* Builtin grounded operations whose result type is a pure function of their
   argument atoms.  Compile this effect/type license into SymbolEntry flags
   during builtin initialization, before the table is exposed, so admission
   paths do not repeatedly reclassify opcodes. */
#define CETTA_TYPE_PURE_GROUNDED_SYMBOL_FIELDS(X) \
    X(abt_default_signatures) \
    X(abt_signature_admitted) \
    X(abt_shift) \
    X(abt_subst) \
    X(abt_close) \
    X(abt_open) \
    X(abt_bind) \
    X(abt_print) \
    X(abt_parse) \
    X(abt_scope_check) \
    X(abt_alpha_eq)     X(abt_free_names)     X(abt_substitute)     X(abt_rename_bound)     X(abt_named_alpha_eq) \
    X(op_plus) \
    X(op_minus) \
    X(op_mul) \
    X(op_div) \
    X(op_floor_div) \
    X(op_mod) \
    X(op_lt) \
    X(op_gt) \
    X(op_le) \
    X(op_ge) \
    X(op_eq) \
    X(numeric_eq) \
    X(alpha_eq) \
    X(if_equal) \
    X(repr) \
    X(op_and) \
    X(op_or) \
    X(op_not) \
    X(op_xor) \
    X(sha256) \
    X(sort_atom) \
    X(sort_numbers_atom) \
    X(retain_top_k_keyed_atom) \
    X(unkey_atom) \
    X(max_atom) \
    X(min_atom) \
    X(pow_math) \
    X(sqrt_math) \
    X(abs_math) \
    X(log_math) \
    X(trunc_math) \
    X(ceil_math) \
    X(floor_math) \
    X(round_math) \
    X(sin_math) \
    X(asin_math) \
    X(cos_math) \
    X(acos_math) \
    X(tan_math) \
    X(atan_math) \
    X(isnan_math) \
    X(isinf_math) \
    X(lib_math_quot) \
    X(lib_math_rem) \
    X(lib_math_div) \
    X(lib_math_mod) \
    X(lib_math_floor_div) \
    X(lib_math_floor_mod) \
    X(lib_math_exp) \
    X(lib_math_ln) \
    X(lib_math_min) \
    X(lib_math_max) \
    X(lib_math_clamp) \
    X(car_atom) \
    X(cdr_atom) \
    X(size_atom) \
    X(index_atom) \
    X(range_atom) \
    X(repeat_atom) \
    X(unique_atom) \
    X(remove_all_atom) \
    X(intersection_atom) \
    X(subtraction_atom)

typedef struct {
#define CETTA_BUILTIN_SYMBOL_FIELD(field, text) SymbolId field;
    CETTA_BUILTIN_SYMBOLS(CETTA_BUILTIN_SYMBOL_FIELD)
#undef CETTA_BUILTIN_SYMBOL_FIELD
} BuiltinSyms;

extern _Thread_local SymbolTable *g_symbols;
extern _Thread_local BuiltinSyms g_builtin_syms;

static inline CettaLibraryForm symbol_library_form(SymbolId id) {
    const SymbolTable *st = g_symbols;
    if (!st || id < atomic_load_explicit(&st->first_library_form, memory_order_relaxed) ||
        id >= atomic_load_explicit(&st->entry_len, memory_order_acquire))
        return CETTA_LIBRARY_FORM_NONE;
    return st->entry_chunks[id >> SYMBOL_ENTRY_CHUNK_BITS][id & SYMBOL_ENTRY_CHUNK_MASK].form;
}

/* Core syntax occupies the initial interval. Imported forms use the
 * symbol's own immutable classification and the session's import policy. */
static inline bool symbol_id_is_builtin(SymbolId id) {
    if (id == SYMBOL_ID_NONE) return false;
    if (id > g_builtin_syms.eq_match)
        return symbol_library_form(id) != CETTA_LIBRARY_FORM_NONE;
    return id <= g_builtin_syms.native_handle ||
           id == g_builtin_syms.empty_form ||
           (id >= g_builtin_syms.work_new &&
            id <= g_builtin_syms.work_exists) ||
           id >= g_builtin_syms.eq_norm;
}

/* The next key of the sequence every table that places untrusted content
 * draws its placement key from: seeded once a process, by
 * CETTA_PLACEMENT_KEY when it is set (reproducible runs), otherwise at
 * random.  A key moves where entries sit, never what a table answers. */
uint64_t cetta_placement_key_next(void);

void symbol_table_init(SymbolTable *st);
/* Failed initialization releases acquired storage. No free is needed on
 * failure; a successful table requires symbol_table_free. errno retains
 * the allocation, mutex or identity-capacity cause. */
bool symbol_table_try_init(SymbolTable *st);
void symbol_table_free(SymbolTable *st);
void symbol_table_init_builtins(SymbolTable *st, BuiltinSyms *builtins);
/* On failure, builtins is zero and the table retains its interned prefix. */
bool symbol_table_try_init_builtins(SymbolTable *st, BuiltinSyms *builtins);

/* A span of bytes names a symbol, the empty span included: the empty name is
 * the symbol of name concatenation's identity (bytes may be NULL when len is
 * 0).  The C-string entry points below name symbols from C literals and
 * refuse "". */
SymbolId symbol_intern_bytes(SymbolTable *st, const uint8_t *bytes, uint32_t len);
SymbolId symbol_intern_span_hashed(SymbolTable *st, const uint8_t *bytes,
                                   uint32_t len, uint64_t hash);
/* Return NONE with errno describing allocation/identity refusal. */
SymbolId symbol_try_intern_span_hashed(SymbolTable *st, const uint8_t *, uint32_t, uint64_t);
SymbolId symbol_try_intern_bytes(SymbolTable *st, const uint8_t *bytes, size_t length);
SymbolId symbol_try_intern_cstr(SymbolTable *st, const char *text);
SymbolId symbol_intern_cstr(SymbolTable *st, const char *text);
/* The symbol already interned for text, or SYMBOL_ID_NONE.  Never interns. */
SymbolId symbol_lookup_cstr(SymbolTable *st, const char *text);

const char *symbol_bytes(const SymbolTable *st, SymbolId id);
uint32_t symbol_len(const SymbolTable *st, SymbolId id);
/* Bytewise spelling order, including bytes after embedded NUL. Equal IDs
 * require no spelling read; no table entry address escapes to the caller. */
int symbol_compare(const SymbolTable *st, SymbolId left, SymbolId right);
uint64_t symbol_hash_value(const SymbolTable *st, SymbolId id);
uint32_t symbol_flags(const SymbolTable *st, SymbolId id);
/* Classification flags are monotonic within a table incarnation. */
void symbol_table_add_flags(SymbolTable *st, SymbolId id, uint32_t flags);
uint32_t symbol_builtin_policy(const SymbolTable *st, SymbolId id);
/* The value depends only on the name, so concurrent callers record the same. */
void symbol_set_builtin_policy(SymbolTable *st, SymbolId id, uint32_t value);
/* The symbol's canonical atom, or NULL until one is published. */
void *symbol_canonical_atom(const SymbolTable *st, SymbolId id);
/* Publish `atom` as the symbol's canonical atom unless one is already:
 * the published atom, which is `atom` only when it won; NULL for an id the
 * table does not hold.  The table frees the published atom. */
void *symbol_publish_canonical_atom(SymbolTable *st, SymbolId id, void *atom);
/* Whether text is the symbol's spelling. Inline, so that the length of a
 * literal is a constant and most comparisons end at the length. */
static inline bool symbol_eq_cstr(const SymbolTable *st, SymbolId id, const char *text) {
    if (!text || !st || id == SYMBOL_ID_NONE || !st->entry_chunks ||
        id >= atomic_load_explicit(&st->entry_len, memory_order_acquire))
        return false;
    const SymbolEntry *chunk = st->entry_chunks[id >> SYMBOL_ENTRY_CHUNK_BITS];
    if (!chunk) return false;
    const SymbolEntry *entry = &chunk[id & SYMBOL_ENTRY_CHUNK_MASK];
    size_t len = strlen(text);
    return entry->len == len && memcmp(entry->bytes, text, len) == 0;
}

#include "native_memory.h"
#endif /* CETTA_SYMBOL_H */
