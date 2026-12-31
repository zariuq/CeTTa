#define _GNU_SOURCE
#include "binding/frame_identity.h"
#include "binding/frame_identity_diag.h"
#include "atom.h"
#include "checked.h"
#include "state_cell.h"
#include "u64_index.h"
#include "run_cli.h"
#include "../native/oslf/oslf.h"
#include "../native/oslf/evidence.h"
#include "run_guard.h"
#include "parser.h"
#include "he_compiled_reader.h"
#include "gslt_language_runtime.h"
#include "gslt_abt_provider_v1.h"
#include "gslt_revisioned_space_provider_v1.h"
#include "gslt_support_transform_runtime.h"
#include "generated/gslt_il_language_v1.generated.h"
#include "generated/metta_interact_language_v1.generated.h"
#include "generated/mm2_gslt_profile_v1.generated.h"
#include "generated/subzero_language_v1.generated.h"
#include "generated/zero_language_v1.generated.h"
#include "generated/zero_exp_language_v1.generated.h"
#include "generated/zero_emit_language_v1.generated.h"
#include "generated/zero_interact_language_v1.generated.h"
#include "generated/zero_interact_provider_catalog_v1.generated.h"
#include "generated/zerouv_language_v1.generated.h"
#include "petta_compiled_reader.h"
#include "lib_prolog.h"
#include "parallel_executor.h"
#include "prime_compiled_reader.h"
#include "prime_semantics.h"
#include "prime_arith_oracle.h"
#include "space.h"
#include "deep_call.h"
#include "thread_signals.h"
#include "eval.h"
#ifdef __GLIBC__
#include <malloc.h>
#endif
#include "he_type_policy.h"
#include "library.h"
#include "petta_semantics.h"
#include "petta_specializer.h"
#include "text_source.h"
#include "term_domain.h"
#include "native_handle.h"
#include "native/dedukti/dk_cli.h"
#include "native/hol_light/hol_cli.h"
#include "native/lean/lean_cli.h"
#if CETTA_BUILD_WITH_JSON_GSLT
#include "native/lean/lean_kernel.h"
#endif
#include "native/mm0/mm0_cetta_module.h"
#include "native/megalodon/mg_cli.h"
#include "native/tcalc/tcalc_cli.h"
#include "native/tcalc/tcalc_cetta_module.h"
#include "native/prolog/prolog.h"
#include "native/tcalc/tcalc_space.h"
#include "native/kernel/kernel.h"
#include "lang.h"
#include "compile.h"
#include "cetta_stdlib.h"
#include "runtime_prelude.h"
#include "relay.h"
#include "tmetta.h"
#include "runtime_session.h"
#include "runtime_names.h"
#include "foreign.h"
#include "mm2_lower.h"
#include "mork_space_bridge_runtime.h"
#include "rhocalc_core.h"
#include "runner.h"
#include "rhocalc_syntax.h"
#include "stats.h"
#include "native/langdef_module.h"
#include "gslt_presentation_v1.h"
#include "../native/open_memstream_v1.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <fcntl.h>
#include <signal.h>
#include <errno.h>
#include <unistd.h>
#include <errno.h>
#include <sys/wait.h>

static char alt_stack_buf[16384];  /* alternate signal stack for SIGSEGV handler */

/* The process ends with the status that a shell gives for the signal. The small
 * numbers are answers of the languages and checkers: 2 says of a document that
 * it was refused or is malformed, which a fault must never say. */
static void handle_sigsegv(int sig) {
    const char msg[] = "\nFatal memory fault (SIGSEGV); stack overflow is one possible cause.\n";
    ssize_t r = write(STDERR_FILENO, msg, sizeof(msg) - 1);
    (void)r;
    _exit(128 + sig);
}

static bool g_count_only = false;
static bool g_durable_admin = false;
static bool g_quiet_results = false;
static bool g_no_results = false;
static uint64_t g_prime_need_trace_form = 0u;
static const uint64_t CETTA_MM2_DEFAULT_RUN_STEPS = 1000000000000000ULL;
static const uint32_t CETTA_RHOCALC_DEFAULT_REDUCTION_LIMIT = 100000u;
static const int CETTA_MM2_GSLT_EXIT_EXPIRED = 3;
static const int CETTA_RHOCALC_EXIT_REDUCTION_LIMIT_EXHAUSTED = 3;

static const CettaGsltEmbeddedLanguageV1 *
embedded_gslt_descriptor(CettaLanguageId language_id,
                         const CettaProfile *profile) {
    switch (language_id) {
    case CETTA_LANGUAGE_SUBZERO:
        return &cetta_subzero_language_v1;
    case CETTA_LANGUAGE_ZERO:
        if (profile && profile->id == CETTA_PROFILE_ZERO_EXP)
            return &cetta_zero_exp_language_v1;
        if (profile && profile->id == CETTA_PROFILE_ZERO_EMIT)
            return &cetta_zero_emit_language_v1;
        if (profile && profile->id == CETTA_PROFILE_ZERO_INTERACT)
            return &cetta_zero_interact_language_v1;
        return &cetta_zero_language_v1;
    case CETTA_LANGUAGE_GSLT_IL:
        return &cetta_gslt_il_language_v1;
    case CETTA_LANGUAGE_ZEROUV:
        return &cetta_zerouv_language_v1;
    case CETTA_LANGUAGE_METTA_INTERACT:
        return &cetta_metta_interact_language_v1;
    default:
        return NULL;
    }
}

static const CettaGsltRevisionedSpaceSchemaV1
    CETTA_ZERO_INTERACT_SPACE_SCHEMA_V1 = {
        .open_relation = "zero-space-open",
        .open_semantic_id = "zero.revisioned-space.open.v1",
        .member_relation = "zero-space-member",
        .member_semantic_id = "zero.revisioned-space.member.v1",
        .candidate_relation = "zero-space-candidate",
        .candidate_semantic_id = "zero.revisioned-space.candidate.v1",
        .emit_relation = "zero-space-emit",
        .emit_semantic_id = "zero.revisioned-space.emit.v1",
        .program_nil_constructor = "zero-program-nil",
        .program_cons_constructor = "zero-program-cons",
        .world_token_constructor = "zero-world-token",
        .stored_occurrence_constructor = "zero-space-stored-occurrence",
        .emitted_occurrence_constructor = "zero-space-emitted-occurrence",
        .open_receipt_constructor = "zero-space-open-receipt",
        .emit_receipt_constructor = "zero-space-emit-receipt",
};

static const CettaGsltAbtProviderSchemaV1
    CETTA_ZERO_INTERACT_ABT_SCHEMA_V1 = {
        .field_depth_relation = "qabt-field-depth",
        .field_depth_semantic_id = "abt.default-signature.field-depth.v1",
        .transport_relation = "qabt-transport",
        .transport_semantic_id = "abt.default-signature.transport.v1",
};

typedef enum {
    CETTA_MM2_GSLT_REALIZATION_AUTO = 0,
    CETTA_MM2_GSLT_REALIZATION_NATIVE_C,
    CETTA_MM2_GSLT_REALIZATION_RUST_PATHMAP_ABI,
} CettaMm2GsltRealization;

typedef enum {
    CETTA_DISPLAY_VARS_AUTO = 0,
    CETTA_DISPLAY_VARS_PRETTY,
    CETTA_DISPLAY_VARS_RAW
} CettaDisplayVarsMode;

typedef enum {
    CETTA_DISPLAY_NAMESPACES_AUTO = 0,
    CETTA_DISPLAY_NAMESPACES_PRETTY,
    CETTA_DISPLAY_NAMESPACES_RAW
} CettaDisplayNamespacesMode;

typedef struct {
    VarId var_id;
    const char *base_name;
    const char *preferred_name;
    const char *display_name;
} CettaDisplayVarEntry;

typedef struct {
    StateCell *source;
    StateCell *copy;
    StateCellSnapshot snapshot;
} CettaDisplayStateEntry;

typedef struct {
    CettaDisplayVarEntry *entries;
    uint32_t len;
    uint32_t cap;
    CettaDisplayStateEntry *states;
    uint32_t state_len, state_cap;
    CettaU64Index state_index;
    Arena *state_observations;
    bool state_index_live;
} CettaDisplayVarMap;

static CettaDisplayVarsMode g_display_vars_mode = CETTA_DISPLAY_VARS_AUTO;
static CettaDisplayNamespacesMode g_display_namespaces_mode =
    CETTA_DISPLAY_NAMESPACES_AUTO;

static bool result_set_has_error(ResultSet *rs) {
    for (uint32_t i = 0; i < rs->len; i++) {
        if (atom_is_error(rs->items[i])) return true;
    }
    return false;
}

static bool result_set_all_empty(ResultSet *rs,
                                 CettaLanguageId language_id) {
    if (rs->len == 0) return false;
    for (uint32_t i = 0; i < rs->len; i++) {
        Atom *item = rs->items[i];
        if (!(language_id != CETTA_LANGUAGE_PRIME &&
              !cetta_language_uses_embedded_gslt(language_id) &&
              atom_is_empty(item)) &&
            !(item->kind == ATOM_EXPR && item->expr.len == 0)) {
            return false;
        }
    }
    return true;
}

static bool result_set_all_rhocalc_domain(ResultSet *rs) {
    if (rs->len == 0) return false;
    for (uint32_t i = 0; i < rs->len; i++) {
        if (!rhocalc_is_domain_atom(rs->items[i])) return false;
    }
    return true;
}

typedef struct {
    uint64_t raw;
    uint64_t local;
} PrimeNeedTraceId;

typedef struct {
    uint64_t session;
    uint64_t thunk;
    uint64_t local;
} PrimeNeedTraceCell;

typedef struct {
    StateCell *raw;
    uint64_t local;
} PrimeNeedTraceState;

typedef struct {
    FILE *out;
    uint64_t form;
    uint64_t answer;
    PrimeNeedTraceId *events;
    size_t events_len;
    PrimeNeedTraceId *state_events;
    size_t state_events_len;
    PrimeNeedTraceId *sessions;
    size_t sessions_len;
    PrimeNeedTraceId *sources;
    size_t sources_len;
    PrimeNeedTraceId *rules;
    size_t rules_len;
    PrimeNeedTraceId *receipts;
    size_t receipts_len;
    PrimeNeedTraceId *producers;
    size_t producers_len;
    PrimeNeedTraceCell *cells;
    size_t cells_len;
    PrimeNeedTraceState *states;
    size_t states_len;
    bool allocation_failed;
    bool graph_incomplete;
} PrimeNeedTracePrinter;

#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
static uint64_t prime_need_trace_id(
    PrimeNeedTraceId **items, size_t *len, uint64_t raw) {
    if (!items || !len || raw == 0u)
        return 0u;
    for (size_t i = 0u; i < *len; i++)
        if ((*items)[i].raw == raw)
            return (*items)[i].local;
    if (*len == SIZE_MAX / sizeof(**items))
        return 0u;
    PrimeNeedTraceId *next = realloc(
        *items, sizeof(**items) * (*len + 1u));
    if (!next)
        return 0u;
    *items = next;
    uint64_t local = (uint64_t)(*len + 1u);
    next[*len] = (PrimeNeedTraceId){.raw = raw, .local = local};
    (*len)++;
    return local;
}

static uint64_t prime_need_trace_cell(
    PrimeNeedTracePrinter *trace, uint64_t session, uint64_t thunk) {
    if (!trace || session == 0u || thunk == 0u)
        return 0u;
    for (size_t i = 0u; i < trace->cells_len; i++)
        if (trace->cells[i].session == session &&
            trace->cells[i].thunk == thunk)
            return trace->cells[i].local;
    if (trace->cells_len == SIZE_MAX / sizeof(*trace->cells))
        return 0u;
    PrimeNeedTraceCell *next = realloc(
        trace->cells,
        sizeof(*trace->cells) * (trace->cells_len + 1u));
    if (!next)
        return 0u;
    trace->cells = next;
    uint64_t local = (uint64_t)(trace->cells_len + 1u);
    next[trace->cells_len++] = (PrimeNeedTraceCell){
        .session = session, .thunk = thunk, .local = local,
    };
    return local;
}

static uint64_t prime_need_trace_state(
    PrimeNeedTracePrinter *trace, StateCell *state) {
    if (!trace || !state)
        return 0u;
    for (size_t i = 0u; i < trace->states_len; i++)
        if (trace->states[i].raw == state)
            return trace->states[i].local;
    if (trace->states_len == SIZE_MAX / sizeof(*trace->states))
        return 0u;
    PrimeNeedTraceState *next = realloc(
        trace->states,
        sizeof(*trace->states) * (trace->states_len + 1u));
    if (!next)
        return 0u;
    trace->states = next;
    uint64_t local = (uint64_t)(trace->states_len + 1u);
    next[trace->states_len++] = (PrimeNeedTraceState){
        .raw = state, .local = local,
    };
    return local;
}

static const char *prime_need_trace_event_name(
    PrimeNeedReceiptEventKind kind) {
    switch (kind) {
    case PRIME_NEED_RECEIPT_OBSERVE_CELL:
        return "observe-cell";
    case PRIME_NEED_RECEIPT_INSPECT_ORIGIN:
        return "inspect-origin";
    case PRIME_NEED_RECEIPT_READ_STATE:
        return "read-state";
    case PRIME_NEED_RECEIPT_WRITE_STATE:
        return "write-state";
    case PRIME_NEED_RECEIPT_USE_EQUATION:
        return "use-equation";
    case PRIME_NEED_RECEIPT_RESAMPLE:
        return "resample";
    case PRIME_NEED_RECEIPT_ADMISSION_TRUE:
        return "admission-true";
    case PRIME_NEED_RECEIPT_ADMISSION_FALSE:
        return "admission-false";
    case PRIME_NEED_RECEIPT_ADMISSION_PENDING:
        return "admission-pending";
    }
    return "unknown";
}

static void prime_need_trace_answer(
    Atom *answer, const PrimeNeedReceipt *receipt, void *context) {
    PrimeNeedTracePrinter *trace = context;
    if (!trace || !trace->out || !answer)
        return;
    trace->answer++;
    uint64_t receipt_id = receipt
        ? prime_need_trace_id(
              &trace->receipts, &trace->receipts_len,
              receipt->session_id)
        : 0u;
    if (receipt && receipt->session_id != 0u && receipt_id == 0u)
        trace->allocation_failed = true;
    PrimeNeedReceiptGraph graph = {0};
    PrimeNeedReceiptGraphStatus graph_status = receipt
        ? prime_need_receipt_graph_collect(receipt, &graph)
        : PRIME_NEED_RECEIPT_GRAPH_ABSENT;
    if (graph_status == PRIME_NEED_RECEIPT_GRAPH_REFUSED ||
        graph_status == PRIME_NEED_RECEIPT_GRAPH_INVALID)
        trace->graph_incomplete = true;
    fprintf(trace->out,
            "(prime-need:answer %" PRIu64 " %" PRIu64 " (value ",
            trace->form, trace->answer);
    atom_print(answer, trace->out);
    fprintf(trace->out, ") (receipt %" PRIu64,
            receipt_id);
    if (graph_status == PRIME_NEED_RECEIPT_GRAPH_REFUSED ||
        graph_status == PRIME_NEED_RECEIPT_GRAPH_INVALID)
        fputs(" (unavailable graph-collection)", trace->out);
    for (size_t i = 0u; i < graph.length; i++) {
        if (!graph.nodes[i].has_event)
            continue;
        PrimeNeedReceiptEvent event = graph.nodes[i].event;
        uint64_t event_id = prime_need_trace_id(
            &trace->events, &trace->events_len, event.event_id);
        if (event.event_id != 0u && event_id == 0u)
            trace->allocation_failed = true;
        fprintf(trace->out, " (event %" PRIu64 " %s",
                event_id, prime_need_trace_event_name(event.kind));
        if (event.need_session_id != 0u) {
            uint64_t session_id = prime_need_trace_id(
                &trace->sessions, &trace->sessions_len,
                event.need_session_id);
            if (session_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (need-session %" PRIu64 ")",
                    session_id);
        }
        if (event.source_occurrence_id != 0u) {
            uint64_t source_id = prime_need_trace_id(
                &trace->sources, &trace->sources_len,
                event.source_occurrence_id);
            if (source_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (application %" PRIu64 ")", source_id);
        }
        if (event.kind == PRIME_NEED_RECEIPT_OBSERVE_CELL &&
            event.source_occurrence_id != 0u)
            fprintf(trace->out, " (argument %" PRIu64 ")",
                    event.source_argument_index + 1u);
        if (event.need_session_id != 0u && event.thunk_id != 0u) {
            uint64_t cell_id = prime_need_trace_cell(
                trace, event.need_session_id, event.thunk_id);
            if (cell_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (cell %" PRIu64 ")", cell_id);
        }
        if (event.producer_update_id != 0u) {
            uint64_t producer_id = prime_need_trace_id(
                &trace->producers, &trace->producers_len,
                event.producer_update_id);
            if (producer_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (producer %" PRIu64 ") (production %s)",
                    producer_id, event.producer_completed ? "True" : "False");
        }
        if (event.rule_occurrence_id != 0u) {
            uint64_t rule_id = prime_need_trace_id(
                &trace->rules, &trace->rules_len,
                event.rule_occurrence_id);
            if (rule_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (rule %" PRIu64 ")", rule_id);
        }
        if (event.state_event_id) {
            uint64_t operation_id=prime_need_trace_id(
                &trace->state_events,&trace->state_events_len,event.state_event_id);
            if (!operation_id)trace->allocation_failed=true;
            fprintf(trace->out," (state-event %" PRIu64 ")",operation_id);
        }
        if (event.state_cell) {
            uint64_t state_id = prime_need_trace_state(
                trace, event.state_cell);
            if (state_id == 0u)
                trace->allocation_failed = true;
            fprintf(trace->out, " (state %" PRIu64 ")", state_id);
        }
        if (event.before) {
            fputs(" (before ", trace->out);
            atom_print(event.before, trace->out);
            fputc(')', trace->out);
        }
        if (event.after) {
            fputs(" (after ", trace->out);
            atom_print(event.after, trace->out);
            fputc(')', trace->out);
        }
        fputc(')', trace->out);
    }
    fputs("))\n", trace->out);
    prime_need_receipt_graph_free(&graph);
}
#else
static void prime_need_trace_answer(
    Atom *answer, const PrimeNeedReceipt *receipt, void *context) {
    (void)answer;
    (void)receipt;
    (void)context;
}
#endif

static void prime_need_trace_printer_free(PrimeNeedTracePrinter *trace) {
    if (!trace || !trace->out)
        return;
    free(trace->events);
    free(trace->state_events);
    free(trace->sessions);
    free(trace->sources);
    free(trace->rules);
    free(trace->receipts);
    free(trace->producers);
    free(trace->cells);
    free(trace->states);
    memset(trace, 0, sizeof(*trace));
}

static bool path_has_suffix(const char *path, const char *suffix) {
    size_t path_len;
    size_t suffix_len;
    if (!path || !suffix) return false;
    path_len = strlen(path);
    suffix_len = strlen(suffix);
    if (suffix_len > path_len) return false;
    return strcmp(path + (path_len - suffix_len), suffix) == 0;
}

static uint8_t *read_file_bytes(const char *path, size_t *len_out) {
    uint8_t *buf = NULL;
    size_t length = 0u;
    int system_error = 0;
    CettaTextReadStatus status = cetta_text_read_file(path, &buf, &length, &system_error);
    if (len_out) *len_out = length;
    return status == CETTA_TEXT_READ_OK ? buf : NULL;
}

static void display_var_map_free(CettaDisplayVarMap *map) {
    free(map->entries);
    map->entries = NULL;
    map->len = 0;
    map->cap = 0;
    free(map->states);
    map->states = NULL;
    map->state_len = map->state_cap = 0u;
    if (map->state_index_live)
        cetta_u64_index_free(&map->state_index);
    map->state_index_live = false;
    if (map->state_observations) {
        arena_free(map->state_observations);
        free(map->state_observations);
        map->state_observations = NULL;
    }
}

static bool display_state_observe(CettaDisplayVarMap *map, StateCell *cell,
                                   uint32_t *index, bool *fresh) {
    if (!map->state_index_live) {
        cetta_u64_index_init(&map->state_index);
        map->state_index_live = true;
    }
    if (cetta_u64_index_find(&map->state_index, (uintptr_t)cell, index)) {
        *fresh = false;
        return true;
    }
    if (map->state_len == UINT32_MAX)
        return false;
    if (map->state_len == map->state_cap) {
        uint32_t next = map->state_cap > UINT32_MAX / 2u ? UINT32_MAX
            : map->state_cap ? 2u * map->state_cap : 16u;
        if ((size_t)next > SIZE_MAX / sizeof(*map->states))
            return false;
        CettaDisplayStateEntry *grown = realloc(map->states,
                                                (size_t)next * sizeof(*grown));
        if (!grown)
            return false;
        map->states = grown;
        map->state_cap = next;
    }
    if (!map->state_observations) {
        map->state_observations = malloc(sizeof(*map->state_observations));
        if (!map->state_observations)
            return false;
        arena_init_detached(map->state_observations);
    }
    StateCellSnapshot snapshot = {0};
    StateCellLease lease = state_cell_snapshot_into(map->state_observations, cell, &snapshot);
    if (lease == STATE_CELL_CAPACITY)
        return false;
    if (lease == STATE_CELL_UNMANAGED)
        snapshot = (StateCellSnapshot){.value = cell->value,
                                      .content_type = cell->content_type};
    *index = map->state_len;
    if (cetta_u64_index_insert(&map->state_index, (uintptr_t)cell, *index) !=
        CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return false;
    map->states[map->state_len++] = (CettaDisplayStateEntry){
        .source = cell, .snapshot = snapshot};
    *fresh = true;
    return true;
}

static bool display_var_map_push(CettaDisplayVarMap *map, VarId var_id,
                                 const char *base_name) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (var_id_eq(map->entries[i].var_id, var_id)) {
            return true;
        }
    }
    if (map->len == map->cap) {
        uint32_t next_cap = map->cap ? map->cap * 2u : 16u;
        CettaDisplayVarEntry *next =
            realloc(map->entries, sizeof(CettaDisplayVarEntry) * next_cap);
        if (!next) {
            return false;
        }
        map->entries = next;
        map->cap = next_cap;
    }
    map->entries[map->len].var_id = var_id;
    map->entries[map->len].base_name = base_name;
    map->entries[map->len].preferred_name = NULL;
    map->entries[map->len].display_name = NULL;
    map->len++;
    return true;
}

static bool display_var_collect_atom(CettaDisplayVarMap *map, Atom *atom) {
    if (!atom) return true;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return true;
    case ATOM_VAR:
        if (atom->name_key) return true;
        return display_var_map_push(map, atom->var_id, atom_name_cstr(atom));
    case ATOM_GROUNDED:
        if (atom->ground.gkind == GV_STATE) {
            StateCell *cell = (StateCell *)atom->ground.ptr;
            if (!cell) return true;
            uint32_t index;
            bool fresh;
            if (!display_state_observe(map, cell, &index, &fresh)) return false;
            if (!fresh) return true;
            StateCellSnapshot snapshot = map->states[index].snapshot;
            if (!display_var_collect_atom(map, snapshot.value)) return false;
            return display_var_collect_atom(map, snapshot.content_type);
        }
        return true;
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            if (!display_var_collect_atom(map, atom->expr.elems[i])) return false;
        }
        return true;
    }
    return true;
}

static bool namespace_display_segment_start_char(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static bool namespace_display_segment_char(char c) {
    return isalnum((unsigned char)c) || c == '-' || c == '_' || c == '!' || c == '?';
}

static bool namespace_display_looks_qualified(const char *name) {
    if (!name || !*name || !strchr(name, ':') || name[0] == ':') {
        return false;
    }

    bool at_segment_start = true;
    for (const char *p = name; *p; p++) {
        if (*p == ':') {
            if (at_segment_start || p[1] == '\0' || p[1] == ':') {
                return false;
            }
            at_segment_start = true;
            continue;
        }
        if (at_segment_start) {
            if (!namespace_display_segment_start_char(*p)) {
                return false;
            }
            at_segment_start = false;
            continue;
        }
        if (!namespace_display_segment_char(*p)) {
            return false;
        }
    }
    return !at_segment_start;
}

static const char *display_namespace_name(Arena *arena, const char *name,
                                          bool pretty_namespaces) {
    if (!pretty_namespaces || !name || !*name || !strchr(name, ':')) {
        return name;
    }
    if (!namespace_display_looks_qualified(name)) {
        return name;
    }

    size_t len = strlen(name);
    char *pretty = arena_alloc(arena, len + 1);
    if (!pretty) return name;
    for (size_t i = 0; i < len; i++) {
        pretty[i] = (name[i] == ':') ? '.' : name[i];
    }
    pretty[len] = '\0';
    return pretty;
}

static bool display_var_name_is_assigned(const CettaDisplayVarMap *map,
                                         const char *name) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (map->entries[i].display_name &&
            strcmp(map->entries[i].display_name, name) == 0) {
            return true;
        }
    }
    return false;
}

static bool display_var_name_is_preferred(const CettaDisplayVarMap *map,
                                          const char *name) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (map->entries[i].preferred_name &&
            strcmp(map->entries[i].preferred_name, name) == 0) {
            return true;
        }
    }
    return false;
}

static char *display_var_suffixed_name(Arena *arena, const char *base,
                                       uint32_t suffix) {
    char suffix_text[32];
    int suffix_len = snprintf(suffix_text, sizeof(suffix_text), "_%u", suffix);
    if (suffix_len < 0 || (size_t)suffix_len >= sizeof(suffix_text)) return NULL;
    size_t base_len = strlen(base);
    if (base_len > SIZE_MAX - (size_t)suffix_len - 1u) return NULL;
    char *name = arena_alloc(arena, base_len + (size_t)suffix_len + 1u);
    if (!name) return NULL;
    memcpy(name, base, base_len);
    memcpy(name + base_len, suffix_text, (size_t)suffix_len + 1u);
    return name;
}

static bool display_var_finalize(CettaDisplayVarMap *map, Arena *arena,
                                 bool pretty_namespaces) {
    for (uint32_t i = 0; i < map->len; i++) {
        map->entries[i].preferred_name = display_namespace_name(
            arena, map->entries[i].base_name, pretty_namespaces);
    }
    for (uint32_t i = 0; i < map->len; i++) {
        const char *base = map->entries[i].base_name;
        const char *display_base = map->entries[i].preferred_name;
        uint32_t group_size = 0;
        uint32_t rank = 0;
        for (uint32_t j = 0; j < map->len; j++) {
            if (strcmp(map->entries[j].base_name, base) != 0) continue;
            group_size++;
            if (var_id_lt(map->entries[j].var_id, map->entries[i].var_id)) {
                rank++;
            }
        }
        if ((group_size <= 1 || rank == 0) &&
            !display_var_name_is_assigned(map, display_base)) {
            map->entries[i].display_name = display_base;
            continue;
        }
        uint32_t suffix = rank ? rank : 1u;
        char *candidate = NULL;
        do {
            candidate = display_var_suffixed_name(arena, display_base, suffix);
            if (!candidate) return false;
            if (suffix == UINT32_MAX &&
                (display_var_name_is_preferred(map, candidate) ||
                 display_var_name_is_assigned(map, candidate))) {
                return false;
            }
            suffix++;
        } while (display_var_name_is_preferred(map, candidate) ||
                 display_var_name_is_assigned(map, candidate));
        map->entries[i].display_name = candidate;
    }
    return true;
}

static const char *display_var_lookup(const CettaDisplayVarMap *map, VarId var_id) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (var_id_eq(map->entries[i].var_id, var_id)) {
            return map->entries[i].display_name ?
                map->entries[i].display_name : map->entries[i].base_name;
        }
    }
    return NULL;
}

static Atom *display_atom_copy(Arena *dst, Atom *src, CettaDisplayVarMap *map,
                               bool pretty_namespaces) {
    if (!src) return NULL;
    switch (src->kind) {
    case ATOM_SYMBOL: {
        const char *name =
            display_namespace_name(dst, atom_name_cstr(src), pretty_namespaces);
        return atom_symbol(dst, name);
    }
    case ATOM_VAR: {
        if (src->name_key)
            return atom_var_with_presentation(
                dst, SYMBOL_ID_NONE, src->name_key, src->var_id);
        const char *name = display_var_lookup(map, src->var_id);
        if (!name) name = atom_name_cstr(src);
        name = display_namespace_name(dst, name, pretty_namespaces);
        return atom_var(dst, name);
    }
    case ATOM_GROUNDED:
        switch (src->ground.gkind) {
        case GV_INT:
            return atom_int_copy(dst, src);
        case GV_FLOAT:
            return atom_float(dst, src->ground.fval);
        case GV_BOOL:
            return atom_bool(dst, src->ground.bval);
        case GV_STRING:
            return atom_string_n(dst, src->ground.sval, src->ground.slen);
        case GV_BIGINT:
            return atom_bigint_copy(dst, src);
        case GV_RATIONAL:
            return atom_rational(dst, atom_rational_cstr(src));
        case GV_SPACE:
            return atom_space(dst, src->ground.ptr);
        case GV_CAPTURE:
            return atom_capture(dst, (CaptureClosure *)src->ground.ptr);
        case GV_BINDINGS:
            return atom_bindings_value(dst, src->ground.ptr);
        case GV_FOREIGN:
            return atom_foreign(dst, (CettaForeignValue *)src->ground.ptr);
        case GV_TENSOR:
            return atom_tensor(dst, src->ground.ptr);
        case GV_STRUCTURAL:
            return atom_structural(dst, src->ground.ptr);
        case GV_SEAL:
            return atom_seal(dst, src->ground.ptr);
        case GV_TERM_GRAPH: {
            const CettaTermGraphRef *ref = src->ground.ptr;
            return atom_term_graph(dst, ref->graph, ref->node);
        }
        case GV_PRIME_NEED_CAPABILITY: {
            const CettaPrimeNeedCapability *capability =
                atom_prime_need_capability_value(src);
            return capability
                       ? atom_prime_need_capability_with_rights(
                             dst, capability->session_id,
                             capability->thunk_id, capability->authority_id,
                             capability->rights)
                       : NULL;
        }
        case GV_PRIME_CONTEXT:
            return atom_deep_copy(dst, src);
        case GV_INTERNAL_TAG:
            return atom_internal_tag(
                dst, (CettaInternalTag)src->ground.ival);
        case GV_STATE: {
            StateCell *src_cell = (StateCell *)src->ground.ptr;
            if (!src_cell)
                return atom_state(dst, NULL);
            uint32_t index;
            bool fresh;
            if (!display_state_observe(map, src_cell, &index, &fresh))
                return NULL;
            (void)fresh;
            if (map->states[index].copy)
                return atom_state(dst, map->states[index].copy);
            StateCellSnapshot snapshot = map->states[index].snapshot;
            StateCell *dst_cell = arena_alloc(dst, sizeof(StateCell));
            *dst_cell = (StateCell){0};
            map->states[index].copy = dst_cell;
            dst_cell->value = display_atom_copy(dst, snapshot.value, map,
                                                 pretty_namespaces);
            if (snapshot.value && !dst_cell->value)
                return NULL;
            dst_cell->content_type = display_atom_copy(dst,
                snapshot.content_type, map, pretty_namespaces);
            if (snapshot.content_type && !dst_cell->content_type)
                return NULL;
            return atom_state(dst, dst_cell);
        }
        }
        break;
    case ATOM_EXPR: {
        Atom **elems = arena_alloc(dst, sizeof(Atom *) * src->expr.len);
        for (CettaExprIndex i = 0; i < src->expr.len; i++) {
            elems[i] = display_atom_copy(dst, src->expr.elems[i], map,
                                         pretty_namespaces);
            if (!elems[i])
                return NULL;
        }
        return atom_expr(dst, elems, src->expr.len);
    }
    }
    return NULL;
}

static bool display_vars_pretty_enabled_for(FILE *logical_dest) {
    if (g_display_vars_mode == CETTA_DISPLAY_VARS_PRETTY) return true;
    if (g_display_vars_mode == CETTA_DISPLAY_VARS_RAW) return false;
    int fd = fileno(logical_dest);
    return fd >= 0 && isatty(fd);
}

static bool display_namespaces_pretty_enabled_for(FILE *logical_dest) {
    if (g_display_namespaces_mode == CETTA_DISPLAY_NAMESPACES_PRETTY) return true;
    if (g_display_namespaces_mode == CETTA_DISPLAY_NAMESPACES_RAW) return false;
    int fd = fileno(logical_dest);
    return fd >= 0 && isatty(fd);
}

static bool write_pretty_results(FILE *out, ResultSet *rs, bool pretty_vars,
                                 bool pretty_namespaces) {
    Arena pretty_arena;
    CettaDisplayVarMap map = {0};
    arena_init(&pretty_arena);
    arena_set_hashcons(&pretty_arena, NULL);

    if (pretty_vars) {
        for (uint32_t i = 0; i < rs->len; i++) {
            if (!display_var_collect_atom(&map, rs->items[i])) {
                display_var_map_free(&map);
                arena_free(&pretty_arena);
                return false;
            }
        }
        if (!display_var_finalize(&map, &pretty_arena, pretty_namespaces)) {
            display_var_map_free(&map);
            arena_free(&pretty_arena);
            return false;
        }
    }

    Atom **copies = arena_alloc(&pretty_arena, sizeof(*copies) * rs->len);
    for (uint32_t i = 0; i < rs->len; i++) {
        copies[i] = display_atom_copy(&pretty_arena, rs->items[i], &map,
                                       pretty_namespaces);
        if (!copies[i]) {
            display_var_map_free(&map);
            arena_free(&pretty_arena);
            return false;
        }
    }
    fprintf(out, "[");
    for (uint32_t i = 0; i < rs->len; i++) {
        if (i > 0) fprintf(out, ", ");
        atom_print(copies[i], out);
    }
    fprintf(out, "]\n");

    display_var_map_free(&map);
    arena_free(&pretty_arena);
    return true;
}

static bool mm2_read_u32_be(const uint8_t *packet, size_t packet_len,
                            size_t *offset, uint32_t *out_value) {
    if (!packet || !offset || !out_value || *offset > packet_len ||
        packet_len - *offset < 4u) {
        return false;
    }
    *out_value = ((uint32_t)packet[*offset] << 24) |
                 ((uint32_t)packet[*offset + 1u] << 16) |
                 ((uint32_t)packet[*offset + 2u] << 8) |
                 (uint32_t)packet[*offset + 3u];
    *offset += 4u;
    return true;
}

static bool mm2_decode_expr_atoms(Arena *arena,
                                 const uint8_t *packet,
                                 size_t packet_len,
                                 uint64_t atom_count,
                                 Atom ***out_atoms,
                                 const char **out_error) {
    if (out_atoms)
        *out_atoms = NULL;
    if (out_error)
        *out_error = NULL;
    if (!arena || (!packet && packet_len != 0u) || !out_atoms ||
        atom_count > SIZE_MAX / sizeof(Atom *)) {
        if (out_error)
            *out_error = "invalid MM2 bridge observation packet";
        return false;
    }

    Atom **atoms = atom_count
        ? cetta_malloc(sizeof(Atom *) * (size_t)atom_count)
        : NULL;
    size_t offset = 0u;
    for (uint64_t atom_index = 0u; atom_index < atom_count; atom_index++) {
        uint32_t expr_len = 0u;
        if (!mm2_read_u32_be(packet, packet_len, &offset, &expr_len) ||
            expr_len == 0u || offset > packet_len ||
            (size_t)expr_len > packet_len - offset ||
            !cetta_mm2_bridge_expr_packet_to_atom(
                arena, packet + offset, expr_len,
                &atoms[(size_t)atom_index], out_error)) {
            free(atoms);
            if (out_error && !*out_error)
                *out_error = "malformed MM2 bridge observation atom";
            return false;
        }
        offset += expr_len;
    }
    if (offset != packet_len) {
        free(atoms);
        if (out_error)
            *out_error = "MM2 bridge observation has trailing atoms";
        return false;
    }
    *out_atoms = atoms;
    return true;
}

static bool mm2_print_alpha_canonical_atoms(Arena *arena,
                                            Atom *const *atoms,
                                            size_t atom_count,
                                            FILE *out,
                                            const char **out_error) {
    if (out_error)
        *out_error = NULL;
    if (!arena || (!atoms && atom_count != 0u) || !out) {
        if (out_error)
            *out_error = "invalid MM2 canonical observation arguments";
        return false;
    }
    Atom **canonical = atom_count
        ? cetta_malloc(sizeof(Atom *) * atom_count)
        : NULL;
    for (size_t index = 0u; index < atom_count; index++) {
        canonical[index] = cetta_mm2_canonical_syntax_atom(
            arena, atoms[index], out_error);
        if (!canonical[index]) {
            free(canonical);
            return false;
        }
    }
    for (size_t index = 0u; index < atom_count; index++) {
        atom_print(canonical[index], out);
        fputc('\n', out);
    }
    free(canonical);
    return true;
}

static int run_mm2_program_via_mork(Arena *arena, Atom **atoms, int n,
                                    bool count_only, uint64_t step_limit) {
    CettaMorkSpaceHandle *space = NULL;
    uint64_t ignored = 0;
    uint64_t size = 0;
    uint8_t *dump = NULL;
    size_t dump_len = 0;
    uint64_t dump_atoms = 0;
    int rc = 0;

    if (!cetta_mork_bridge_is_available()) {
        fprintf(stderr, "error: MM2 runtime requires MORK bridge support: %s\n",
                cetta_mork_bridge_last_error());
        return 2;
    }

    space = cetta_mork_bridge_space_new();
    if (!space) {
        fprintf(stderr, "error: could not allocate MM2 space: %s\n",
                cetta_mork_bridge_last_error());
        return 1;
    }

    for (int i = 0; i < n; i++) {
        char *syntax = cetta_mm2_atom_to_syntax_string(arena, atoms[i]);
        bool ok = cetta_mork_bridge_space_add_text(space, syntax, &ignored);
        if (!ok) {
            fprintf(stderr, "error: MM2 runtime could not load atom into live space: %s\n",
                    cetta_mork_bridge_last_error());
            rc = 1;
            goto done;
        }
    }

    if (!cetta_mork_bridge_space_step(space, step_limit, &ignored)) {
        fprintf(stderr, "error: MM2 runtime execution failed: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }

    if (count_only) {
        if (!cetta_mork_bridge_space_size(space, &size)) {
            fprintf(stderr, "error: MM2 runtime could not measure final space: %s\n",
                    cetta_mork_bridge_last_error());
            rc = 1;
            goto done;
        }
        fprintf(stdout, "%llu\n", (unsigned long long)size);
        goto done;
    }

    if (!cetta_mork_bridge_space_dump(space, &dump, &dump_len, &dump_atoms)) {
        fprintf(stderr, "error: MM2 runtime could not dump final space: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }
    if (dump_len > 0 && fwrite(dump, 1, dump_len, stdout) != dump_len) {
        fprintf(stderr, "error: could not write MM2 runtime output\n");
        rc = 1;
        goto done;
    }
    (void)dump_atoms;

done:
    cetta_mork_bridge_bytes_free(dump, dump_len);
    cetta_mork_bridge_space_free(space);
    return rc;
}

static int run_mm2_program_via_gslt(
    Arena *arena, Atom **atoms, int n, bool count_only, uint64_t step_limit,
    CettaMm2GsltRealization realization) {
    bool physical_supported = false;
    if (realization != CETTA_MM2_GSLT_REALIZATION_NATIVE_C &&
        cetta_mork_bridge_is_available() &&
        cetta_mork_bridge_support_transform_profile_supported_v1(
            cetta_mm2_gslt_profile_v1.physical_profile_packet,
            cetta_mm2_gslt_profile_v1.physical_profile_packet_size,
            &physical_supported) &&
        physical_supported) {
        CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new();
        if (!space) {
            fprintf(stderr,
                    "error: MM2 GSLT physical space allocation failed: %s\n",
                    cetta_mork_bridge_last_error());
            return 1;
        }
        uint64_t ignored = 0u;
        uint64_t performed = 0u;
        uint64_t final_size = 0u;
        uint8_t *atoms_packet = NULL;
        size_t atoms_packet_len = 0u;
        uint64_t dump_atoms = 0u;
        bool has_work = false;
        int physical_rc = 0;
        for (int index = 0; index < n; index++) {
            char *syntax = cetta_mm2_atom_to_syntax_string(
                arena, atoms[index]);
            if (!cetta_mork_bridge_space_add_text(
                    space, syntax, &ignored)) {
                fprintf(stderr,
                        "error: MM2 GSLT physical load failed: %s\n",
                        cetta_mork_bridge_last_error());
                physical_rc = 1;
                goto physical_done;
            }
        }
        if (!cetta_mork_bridge_space_step_support_transform_v1(
                space,
                cetta_mm2_gslt_profile_v1.physical_profile_packet,
                cetta_mm2_gslt_profile_v1.physical_profile_packet_size,
                step_limit, &performed) ||
            !cetta_mork_bridge_space_has_support_transform_work_v1(
                space,
                cetta_mm2_gslt_profile_v1.physical_profile_packet,
                cetta_mm2_gslt_profile_v1.physical_profile_packet_size,
                &has_work) ||
            !cetta_mork_bridge_space_size(space, &final_size)) {
            fprintf(stderr,
                    "error: MM2 GSLT physical execution failed: %s\n",
                    cetta_mork_bridge_last_error());
            physical_rc = 1;
            goto physical_done;
        }
        if (count_only) {
            fprintf(stdout, "%" PRIu64 "\n", final_size);
        } else {
            Atom **observed = NULL;
            const char *decode_error = NULL;
            if (!cetta_mork_bridge_space_dump_expr_atoms(
                    space, &atoms_packet, &atoms_packet_len, &dump_atoms)) {
                fprintf(stderr,
                        "error: MM2 GSLT physical observation failed: %s\n",
                        cetta_mork_bridge_last_error());
                physical_rc = 1;
                goto physical_done;
            }
            if (dump_atoms != final_size ||
                !mm2_decode_expr_atoms(
                    arena, atoms_packet, atoms_packet_len, dump_atoms,
                    &observed, &decode_error)) {
                fprintf(stderr,
                        "error: MM2 GSLT physical observation decode failed: %s\n",
                        decode_error ? decode_error : "atom count mismatch");
                physical_rc = 1;
                goto physical_done;
            }
            for (uint64_t atom_index = 0u; atom_index < dump_atoms; atom_index++) {
                Atom *syntax = cetta_mm2_canonical_syntax_atom(
                    arena, observed[(size_t)atom_index], &decode_error);
                if (!syntax) {
                    fprintf(stderr,
                            "error: MM2 GSLT physical observation could not "
                            "be projected: %s\n",
                            decode_error ? decode_error : "unknown bridge error");
                    free(observed);
                    physical_rc = 1;
                    goto physical_done;
                }
                atom_print(syntax, stdout);
                fputc('\n', stdout);
            }
            free(observed);
        }
        if (has_work) {
            fprintf(stderr,
                    "(Mm2GsltStatus expired steps=%" PRIu64
                    " residual-atoms=%" PRIu64 ")\n",
                    performed, final_size);
            physical_rc = CETTA_MM2_GSLT_EXIT_EXPIRED;
        }

physical_done:
        cetta_mork_bridge_bytes_free(atoms_packet, atoms_packet_len);
        cetta_mork_bridge_space_free(space);
        return physical_rc;
    }
    if (realization == CETTA_MM2_GSLT_REALIZATION_RUST_PATHMAP_ABI) {
        fprintf(stderr,
                "error: requested MM2 GSLT Rust/PathMap via C ABI "
                "realization is unavailable: %s\n",
                cetta_mork_bridge_last_error());
        return 2;
    }

    CettaGsltSupportTransformResultV1 result = {0};
    char error[512] = {0};
    if (!cetta_gslt_support_transform_run_v1(
            &cetta_mm2_gslt_profile_v1, arena, atoms, (size_t)n,
            step_limit, &result, error, sizeof(error))) {
        fprintf(stderr, "error: MM2 GSLT execution failed: %s\n",
                error[0] ? error : "unknown support-transform fault");
        cetta_gslt_support_transform_result_free_v1(&result);
        return 1;
    }

    int rc = 0;
    const char *canonical_error = NULL;
    if (count_only) {
        fprintf(stdout, "%zu\n", result.atom_count);
    } else if (!mm2_print_alpha_canonical_atoms(
                   arena, result.atoms, result.atom_count,
                   stdout, &canonical_error)) {
        fprintf(stderr,
                "error: MM2 GSLT reference observation could not be "
                "canonicalized: %s\n",
                canonical_error ? canonical_error : "unknown bridge error");
        rc = 1;
    }
    if (rc == 0 && result.outcome == CETTA_GSLT_SUPPORT_EXPIRED) {
        fprintf(stderr,
                "(Mm2GsltStatus expired steps=%" PRIu64
                " residual-atoms=%zu)\n",
                result.steps, result.atom_count);
        rc = CETTA_MM2_GSLT_EXIT_EXPIRED;
    }
    cetta_gslt_support_transform_result_free_v1(&result);
    return rc;
}

static int run_mm2_file_via_mork(const char *filepath, bool count_only,
                                 uint64_t step_limit) {
    CettaMorkSpaceHandle *space = NULL;
    uint8_t *text = NULL;
    size_t text_len = 0;
    uint64_t ignored = 0;
    uint64_t size = 0;
    uint8_t *dump = NULL;
    size_t dump_len = 0;
    uint64_t dump_atoms = 0;
    int rc = 0;

    if (!cetta_mork_bridge_is_available()) {
        fprintf(stderr, "error: MM2 runtime requires MORK bridge support: %s\n",
                cetta_mork_bridge_last_error());
        return 2;
    }

    text = read_file_bytes(filepath, &text_len);
    if (!text) {
        fprintf(stderr, "error: could not read %s\n", filepath);
        return 1;
    }

    space = cetta_mork_bridge_space_new();
    if (!space) {
        fprintf(stderr, "error: could not allocate MM2 space: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }

    if (!cetta_mork_bridge_space_add_sexpr(space, text, text_len, &ignored)) {
        fprintf(stderr, "error: MM2 runtime could not load raw file into live space: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }

    if (!cetta_mork_bridge_space_step(space, step_limit, &ignored)) {
        fprintf(stderr, "error: MM2 runtime execution failed: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }

    if (count_only) {
        if (!cetta_mork_bridge_space_size(space, &size)) {
            fprintf(stderr, "error: MM2 runtime could not measure final space: %s\n",
                    cetta_mork_bridge_last_error());
            rc = 1;
            goto done;
        }
        fprintf(stdout, "%llu\n", (unsigned long long)size);
        goto done;
    }

    if (!cetta_mork_bridge_space_dump(space, &dump, &dump_len, &dump_atoms)) {
        fprintf(stderr, "error: MM2 runtime could not dump final space: %s\n",
                cetta_mork_bridge_last_error());
        rc = 1;
        goto done;
    }
    if (dump_len > 0 && fwrite(dump, 1, dump_len, stdout) != dump_len) {
        fprintf(stderr, "error: could not write MM2 runtime output\n");
        rc = 1;
        goto done;
    }
    (void)dump_atoms;

done:
    cetta_mork_bridge_bytes_free(dump, dump_len);
    cetta_mork_bridge_space_free(space);
    free(text);
    return rc;
}

/* Whether the spool has all that was written to it. A write that has failed within an answer leaves its mark on the
 * stream only: the next one can find room again. */
static bool output_spool_whole(FILE *spool) {
    return !spool || (fflush(spool) == 0 && !ferror(spool));
}

/* PeTTa's runnable driver exposes the answer stream one result per line.
 * The surrounding result vector is CeTTa's host API container, not part
 * of PeTTa syntax, so do not print the HE-style square-bracket envelope. */
static void write_petta_results(FILE *out, const ResultSet *rs) {
    for (uint32_t index = 0u; index < rs->len; index++) {
        if (atom_is_petta_no_result(rs->items[index])) continue;
        atom_print_petta(rs->items[index], out);
        fputc('\n', out);
    }
}

static void write_results(FILE *out, ResultSet *rs,
                          CettaLanguageId language_id,
                          const CettaProfile *profile) {
    if (g_no_results) return;
    FILE *logical_dest = stdout;
    ResultSet visible = {0};
    Atom **visible_items = NULL;
    uint32_t visible_len = 0;
    bool rust_compat =
        cetta_language_uses_rust_he_compat_semantics(language_id, profile);
    if (rs->len == 0) {
        if (g_count_only)
            fprintf(out, "0\n");
        else if (rust_compat)
            fprintf(out, "[]\n");
        return;
    }

    /* `Empty` is HE's no-result symbol.  PeTTa gives it a meaning only as a
     * `case` default, so a PeTTa result `Empty` is data and is printed. */
    bool hide_legacy_empty = language_id != CETTA_LANGUAGE_PRIME &&
        language_id != CETTA_LANGUAGE_RELAY &&
        language_id != CETTA_LANGUAGE_PETTA &&
        !cetta_language_uses_embedded_gslt(language_id);
    for (uint32_t i = 0; i < rs->len; i++) {
        if ((!hide_legacy_empty || !atom_is_empty(rs->items[i])) &&
            !atom_is_petta_no_result(rs->items[i]))
            visible_len++;
    }
    if (visible_len == 0) {
        if (g_count_only)
            fprintf(out, "0\n");
        else if (rust_compat)
            fprintf(out, "[]\n");
        return;
    }
    if (visible_len != rs->len) {
        visible_items = cetta_malloc(sizeof(Atom *) * visible_len);
        uint32_t out_i = 0;
        for (uint32_t i = 0; i < rs->len; i++) {
            if ((!hide_legacy_empty || !atom_is_empty(rs->items[i])) &&
                !atom_is_petta_no_result(rs->items[i]))
                visible_items[out_i++] = rs->items[i];
        }
        visible.items = visible_items;
        visible.len = visible_len;
        visible.cap = visible_len;
        rs = &visible;
    }

    if (g_count_only) {
        /* Preserve the established aggregate protocol: an in-language
         * reducer may return its computed integer count directly; otherwise
         * this observer reports the cardinality of the visible occurrence
         * bag.  Completion is checked by the caller before either result is
         * published. */
        if (rs->len == 1 &&
            rs->items[0]->kind == ATOM_GROUNDED &&
            rs->items[0]->ground.gkind == GV_INT) {
            fprintf(out, "%lld\n", (long long)rs->items[0]->ground.ival);
            goto done;
        }
        fprintf(out, "%" PRIu64 "\n", rs->len);
        goto done;
    }

    if (language_id == CETTA_LANGUAGE_PETTA) {
        write_petta_results(out, rs);
        goto done;
    }
    if (g_quiet_results && !result_set_has_error(rs) &&
        result_set_all_empty(rs, language_id)) {
        goto done;
    }
    if (result_set_all_rhocalc_domain(rs)) {
        fprintf(out, "[");
        for (uint32_t i = 0; i < rs->len; i++) {
            if (i > 0) fprintf(out, ", ");
            rhocalc_print_atom_syntax(rs->items[i], CETTA_SYNTAX_MRHO, out);
        }
        fprintf(out, "]\n");
        goto done;
    }
    bool pretty_vars = display_vars_pretty_enabled_for(logical_dest);
    bool pretty_namespaces = display_namespaces_pretty_enabled_for(logical_dest);
    if (pretty_vars || pretty_namespaces) {
        if (write_pretty_results(out, rs, pretty_vars, pretty_namespaces)) {
            goto done;
        }
    }
    fprintf(out, "[");
    for (uint32_t i = 0; i < rs->len; i++) {
        if (i > 0) fprintf(out, ", ");
        if (rhocalc_is_domain_atom(rs->items[i])) {
            rhocalc_print_atom_syntax(rs->items[i], CETTA_SYNTAX_MRHO, out);
        } else {
            atom_print(rs->items[i], out);
        }
    }
    fprintf(out, "]\n");

done:
    free(visible_items);
}

typedef struct {
    const char *lang_name;
    /* `lang_name` without its `@version`, and that version's name. */
    char lang_base[64];
    const char *version_name;
    const char *profile_name;
    bool ai_profile;
    CettaSyntaxId syntax;
    const CettaLanguageSpec *lang;
    const CettaProfile *profile;
    char langdef_manifest_path[PATH_MAX];
} CettaCliEndpoint;

static void endpoint_init(CettaCliEndpoint *endpoint, const char *lang_name) {
    endpoint->lang_name = lang_name;
    endpoint->lang_base[0] = '\0';
    endpoint->version_name = NULL;
    endpoint->profile_name = NULL;
    endpoint->ai_profile = false;
    endpoint->syntax = CETTA_SYNTAX_AUTO;
    endpoint->lang = NULL;
    endpoint->profile = NULL;
    endpoint->langdef_manifest_path[0] = '\0';
}

/* The one place a language's spelling is read: `language@version` names a
 * language and one of its contracts (`petta@stable-fixed`, `petta@1.1`). */
static bool endpoint_split_version(CettaCliEndpoint *endpoint,
                                   const char *role) {
    endpoint->version_name = NULL;
    const char *at = endpoint->lang_name
        ? strchr(endpoint->lang_name, '@') : NULL;
    if (!at)
        return true;
    size_t length = (size_t)(at - endpoint->lang_name);
    if (length == 0u || length >= sizeof endpoint->lang_base || !at[1]) {
        fprintf(stderr, "error: %s language '%s' is not language@version\n",
                role, endpoint->lang_name);
        return false;
    }
    memcpy(endpoint->lang_base, endpoint->lang_name, length);
    endpoint->lang_base[length] = '\0';
    endpoint->version_name = at + 1;
    return true;
}

/* A named version selects its default profile when none is named, and
 * admits only profiles of that version. */
static bool endpoint_resolve_version(CettaCliEndpoint *endpoint,
                                     const char *role) {
    if (!endpoint->version_name)
        return true;
    const CettaLanguageVersion *version = cetta_language_version_from_name(
        endpoint->lang->id, endpoint->version_name);
    if (!version) {
        fprintf(stderr, "error: unknown %s version '%s' of language '%s'\n",
                role, endpoint->version_name, endpoint->lang->canonical);
        cetta_language_print_versions(stderr, endpoint->lang->id);
        return false;
    }
    if (!endpoint->profile && version->default_profile) {
        endpoint->profile = cetta_profile_from_name_for_language(
            endpoint->lang->id, version->default_profile);
        if (!endpoint->profile) {
            fprintf(stderr,
                    "error: %s language %s@%s needs profile '%s', which this build lacks\n",
                    role, endpoint->lang->canonical, version->name,
                    version->default_profile);
            return false;
        }
    }
    if (cetta_language_version_of(endpoint->lang->id, endpoint->profile) !=
        version) {
        fprintf(stderr, "error: %s profile '%s' is not a profile of %s@%s\n",
                role, endpoint->profile ? endpoint->profile->name : "default",
                endpoint->lang->canonical, version->name);
        return false;
    }
    return true;
}

/* The languages whose profiles include this name. */
static void endpoint_note_profile_languages(const char *profile_name) {
    static const char *const names[] = {
        "petta", "he", "prime", "hol-light", "lean", "rhocalc", "mm2"};
    for (size_t i = 0u; i < sizeof names / sizeof names[0]; i++) {
        const CettaLanguageSpec *lang = cetta_language_lookup(names[i]);
        if (lang && cetta_language_has_named_profiles(lang->id) &&
            cetta_profile_from_name_for_language(lang->id, profile_name))
            fprintf(stderr, "note: profile '%s' is a profile of --lang %s\n",
                    profile_name, lang->canonical);
    }
}

static bool endpoint_resolve(CettaCliEndpoint *endpoint, const char *role,
                             const char *exec_path) {
    char langdef_error[256] = {0};

    if (!endpoint_split_version(endpoint, role))
        return false;
    const char *lang_name = endpoint->version_name
        ? endpoint->lang_base : endpoint->lang_name;
    endpoint->lang = cetta_language_lookup(lang_name);
    /* A catalog name without a built-in driver can still be resolved
     * by a language definition. Try both before diagnosing the CLI. */
    if (!endpoint->lang || !endpoint->lang->implemented) {
        endpoint->lang = NULL;
        if (!endpoint->version_name &&
            cetta_langdef_resolve_named_manifest_v1(
                exec_path, endpoint->lang_name,
                endpoint->langdef_manifest_path,
                sizeof(endpoint->langdef_manifest_path),
                langdef_error, sizeof(langdef_error))) {
            if (endpoint->profile_name) {
                fprintf(stderr,
                        "error: %s language definition '%s' has no named profiles\n",
                        role, endpoint->lang_name);
                return false;
            }
            return true;
        }
        fprintf(stderr, "error: unknown %s language '%s'\n",
                role, endpoint->lang_name);
        cetta_language_print_inventory(stderr);
        return false;
    }
    /* tcalc reads its own profile, a tuple of axis settings (see
     * native/tcalc/tcalc_cli.h). */
    if (endpoint->lang->id == CETTA_LANGUAGE_TCALC)
        return endpoint_resolve_version(endpoint, role);
    if (endpoint->ai_profile) {
        if (strcmp(endpoint->profile_name, "ai") &&
            strcmp(endpoint->profile_name, "extended")) {
            fprintf(stderr, "error: ai currently composes with the default or extended profile\n");
            return false;
        }
        endpoint->profile_name = "ai";
    }
    if (endpoint->lang->id == CETTA_LANGUAGE_AI && endpoint->profile_name &&
        strcmp(endpoint->profile_name, "ai") &&
        strcmp(endpoint->profile_name, "extended")) {
        fputs("error: ai currently composes with the default or extended profile\n", stderr);
        return false;
    }
    if (endpoint->profile_name) {
        if (!cetta_language_has_named_profiles(endpoint->lang->id)) {
            fprintf(stderr, "error: %s language '%s' has no named profiles\n",
                    role, endpoint->lang->canonical);
            return false;
        }
        endpoint->profile =
            cetta_profile_from_name_for_language(endpoint->lang->id,
                                                 endpoint->profile_name);
        if (!endpoint->profile) {
            fprintf(stderr, "error: unknown %s profile '%s' for language '%s'\n",
                    role, endpoint->profile_name, endpoint->lang->canonical);
            cetta_profile_print_inventory_for_language(stderr, endpoint->lang->id);
            endpoint_note_profile_languages(endpoint->profile_name);
            return false;
        }
    }
    if (!endpoint_resolve_version(endpoint, role))
        return false;
    endpoint->profile = cetta_resolve_he_default(endpoint->lang->id, endpoint->profile);
#if !CETTA_BUILD_WITH_LANG_PRIME
    /* Check every spelling after resolving the language and profile. */
    if (endpoint->lang->id == CETTA_LANGUAGE_PRIME) {
        fprintf(stderr, "error: Prime is not built into this binary (it is built with ENABLE_LANG_PRIME=1)\n");
        return false;
    }
#endif
    if (!endpoint->profile && endpoint->lang->id == CETTA_LANGUAGE_PRIME)
        endpoint->profile = cetta_profile_prime_default();
    if (!endpoint->profile && endpoint->lang->id == CETTA_LANGUAGE_AI)
        endpoint->profile = cetta_profile_petta_extended();
    if (!endpoint->profile && endpoint->lang->id == CETTA_LANGUAGE_HOL_LIGHT)
        endpoint->profile = cetta_profile_from_name_for_language(CETTA_LANGUAGE_HOL_LIGHT, "standard");
    if (!endpoint->profile && endpoint->lang->id == CETTA_LANGUAGE_PROLOG)
        endpoint->profile = cetta_profile_from_name_for_language(CETTA_LANGUAGE_PROLOG, "iso");
    if (!endpoint->profile && endpoint->lang->id == CETTA_LANGUAGE_LEAN)
        endpoint->profile = cetta_profile_from_name_for_language(CETTA_LANGUAGE_LEAN, "standard");
    return true;
}

static CettaSyntaxId endpoint_effective_syntax(const CettaCliEndpoint *endpoint,
                                               const char *filename) {
    if (endpoint->syntax != CETTA_SYNTAX_AUTO) {
        return endpoint->syntax;
    }
    return cetta_syntax_infer_for_path(endpoint->lang->id, filename);
}

static bool endpoint_supports_syntax(const CettaCliEndpoint *endpoint,
                                     CettaSyntaxId syntax,
                                     const char *role) {
    if (cetta_language_supports_syntax(endpoint->lang->id, syntax)) {
        return true;
    }
    fprintf(stderr, "error: %s syntax '%s' is not supported for --lang %s\n",
            role, cetta_syntax_name(syntax), endpoint->lang->canonical);
    return false;
}

static RhocalcSemanticProfileId
rhocalc_semantic_profile_for_endpoint(const CettaCliEndpoint *endpoint) {
    if (!endpoint || !endpoint->profile) {
        return RHOCALC_SEMANTIC_PROFILE_STRICT_CORE;
    }
    switch (endpoint->profile->id) {
    case CETTA_PROFILE_RHOCALC_COST:
        return RHOCALC_SEMANTIC_PROFILE_COST;
    case CETTA_PROFILE_RHOCALC_RHOMETTA:
        return RHOCALC_SEMANTIC_PROFILE_RHOMETTA;
    case CETTA_PROFILE_RHOCALC_STRICT_CORE:
    default:
        return RHOCALC_SEMANTIC_PROFILE_STRICT_CORE;
    }
}

/* The schedules are the runner's, shared with tcalc (lib/runner_axes.data). */
static bool rho_scheduler_policy_from_name(const char *name, RunSchedule *out) {
    return name && out && run_schedule_from_name(name, strlen(name), out);
}

static bool main_rhometta_form_named(Atom *atom, const char *name,
                                     uint32_t arity) {
    return atom && atom->kind == ATOM_EXPR &&
           atom->expr.len == arity + 1u &&
           atom->expr.elems[0]->kind == ATOM_SYMBOL &&
           strcmp(atom_name_cstr(atom->expr.elems[0]), name) == 0;
}

static bool main_rhometta_print_eval_results(const ResultSet *results,
                                             CettaSyntaxId syntax,
                                             FILE *out) {
    if (!results || !out) return false;
    for (uint32_t index = 0u; index < results->len; index++) {
        /* HE's symbol for no result is not an answer. */
        if (atom_is_empty(results->items[index])) continue;
        rhocalc_print_atom_syntax(results->items[index], syntax, out);
        fputc('\n', out);
    }
    return fflush(out) == 0;
}

static int run_rhocalc_cli(const char *filename,
                           const char *inline_text,
                           RhocalcSemanticProfileId semantic_profile,
                           CettaSyntaxId syntax,
                           const RhoRuntimeProfile *profile,
                           int argc,
                           char **argv,
                           int script_arg_start, size_t value_bytes) {
    int rc = 0;
    int n = 0;
    Atom **atoms = NULL;
    Arena arena;
    SymbolTable symbol_table;
    VarInternTable var_intern_table;
    HashConsTable hashcons_table;
    CettaLibraryContext libraries;
    Space space;
    Registry registry;
    RhocalcEvalContext eval_context = {0};
    const RhocalcEvalContext *eval_context_ptr = NULL;
    bool libraries_initialized = false;
    bool space_initialized = false;
    bool registry_initialized = false;

    arena_init(&arena);
    symbol_table_init(&symbol_table);
    symbol_table_init_builtins(&symbol_table, &g_builtin_syms);
    var_intern_init(&var_intern_table);
    hashcons_init(&hashcons_table);
    g_symbols = &symbol_table;
    g_var_intern = &var_intern_table;
    g_hashcons = &hashcons_table;
    arena_set_hashcons(&arena, &hashcons_table);

    if (semantic_profile == RHOCALC_SEMANTIC_PROFILE_RHOMETTA) {
        cetta_library_context_init_for_language_profile(
            &libraries, CETTA_LANGUAGE_RHOCALC, NULL);
        if (value_bytes) libraries.value_byte_limit = value_bytes;
        libraries_initialized = true;
        if (argv && argc > 0)
            cetta_library_context_set_exec_path(&libraries, argv[0]);
        cetta_library_context_set_script_path(
            &libraries, filename ? filename : "<expr>");
        cetta_library_context_set_cli_args(
            &libraries, argc, argv, script_arg_start);
        term_universe_set_persistent_arena(cetta_library_context_universe(&libraries), &arena);
        eval_set_library_context(&libraries);
        space_init_with_universe(&space, cetta_library_context_universe(&libraries));
        space_initialized = true;
        registry_init(&registry);
        registry_initialized = true;
        Atom *self_value = atom_space(&arena, &space);
        registry_bind_id(&registry, g_builtin_syms.self, self_value);
        eval_context = (RhocalcEvalContext){
            .space = &space,
            .registry = &registry,
            .persistent_arena = &arena,
            .library_context = &libraries,
        };
        eval_context_ptr = &eval_context;
    }

    n = inline_text
        ? rhocalc_parse_text(inline_text, semantic_profile, syntax, &arena, &atoms)
        : rhocalc_parse_file(filename, semantic_profile, syntax, &arena, &atoms);
    if (n < 0) {
        const char *detail = rhocalc_last_parse_error();
        fprintf(stderr, "error: could not parse %s as rhocalc/%s\n",
                inline_text ? "inline input" : filename,
                cetta_syntax_name(syntax));
        if (detail) fprintf(stderr, "note: %s\n", detail);
        rc = 1;
        goto done;
    }

    for (int i = 0; i < n; i++) {
        Atom *process = atoms[i];
        ResultSet evaluated = {0};
        bool evaluated_process = false;
        bool observe_values = false;

        if (semantic_profile == RHOCALC_SEMANTIC_PROFILE_RHOMETTA &&
            atom_is_symbol_id(process, g_builtin_syms.bang) && i + 1 < n) {
            result_set_init(&evaluated);
            Atom *command=atoms[++i];
            Atom *administrative = g_durable_admin
                ? cetta_library_durable_admin(&libraries, &arena, command) : NULL;
            if (administrative) result_set_add(&evaluated,administrative);
            else eval_top_with_registry(
                &space, &arena, &arena, &registry, command, &evaluated);
            if (!main_rhometta_print_eval_results(
                    &evaluated, syntax, stdout) ||
                result_set_has_error(&evaluated)) {
                if (!result_set_has_error(&evaluated)) {
                    fputs("error: could not write rhometta command result\n",
                          stderr);
                }
                result_set_free(&evaluated);
                rc = 1;
                goto done;
            }
            result_set_free(&evaluated);
            continue;
        }
        if (semantic_profile == RHOCALC_SEMANTIC_PROFILE_RHOMETTA &&
            main_rhometta_form_named(process, "=", 2u)) {
            space_add(&space, process);
            continue;
        }
        if (semantic_profile == RHOCALC_SEMANTIC_PROFILE_RHOMETTA &&
            (main_rhometta_form_named(process, "rhometta:run", 1u) ||
             main_rhometta_form_named(
                 process, "rhometta:run-values", 1u))) {
            observe_values = main_rhometta_form_named(
                process, "rhometta:run-values", 1u);
            result_set_init(&evaluated);
            eval_top_with_registry(
                &space, &arena, &arena, &registry,
                process->expr.elems[1], &evaluated);
            if (evaluated.len == 0u || result_set_has_error(&evaluated)) {
                fputs("error: rhometta:run did not elaborate a process\n",
                      stderr);
                (void)main_rhometta_print_eval_results(
                    &evaluated, syntax, stderr);
                result_set_free(&evaluated);
                rc = 1;
                goto done;
            }
            evaluated_process = true;
        }

        uint32_t process_count = evaluated_process ? evaluated.len : 1u;
        for (uint32_t process_index = 0u;
             process_index < process_count; process_index++) {
            Atom *candidate = evaluated_process
                ? evaluated.items[process_index] : process;
        RhoReductionResult reduction = {0};
        if (!rhocalc_reduce_to_quiescence(
                &arena, candidate, semantic_profile, profile,
                eval_context_ptr, &reduction)) {
            const char *detail = rhocalc_last_validation_error();
            if (semantic_profile == RHOCALC_SEMANTIC_PROFILE_STRICT_CORE) {
                fprintf(stderr, "error: invalid rhocalc core process");
            } else {
                fprintf(stderr, "error: invalid rhocalc %s term",
                        rhocalc_semantic_profile_name(semantic_profile));
            }
            if (detail) fprintf(stderr, ": %s", detail);
            fputc('\n', stderr);
            rc = 1;
            if (evaluated_process) result_set_free(&evaluated);
            goto done;
        }
        Atom *observed = observe_values
            ? rhocalc_observe_top_level_values(&arena, reduction.residual)
            : reduction.residual;
        if (!observed) {
            fputs("error: could not observe rhometta residual values\n",
                  stderr);
            rc = 1;
            if (evaluated_process) result_set_free(&evaluated);
            goto done;
        }
        rhocalc_print_atom_syntax(observed, syntax, stdout);
        fputc('\n', stdout);
        if (reduction.status == RHOCALC_REDUCTION_LIMIT_EXHAUSTED) {
            fflush(stdout);
            fprintf(stderr,
                    "warning: rhocalc reduction limit exhausted after %u COMM %s\n",
                    reduction.reductions_taken,
                    reduction.reductions_taken == 1 ? "reduction" : "reductions");
            rc = CETTA_RHOCALC_EXIT_REDUCTION_LIMIT_EXHAUSTED;
            if (evaluated_process) result_set_free(&evaluated);
            goto done;
        }
        }
        if (evaluated_process) result_set_free(&evaluated);
    }

done:
    free(atoms);
    if (libraries_initialized)
        cetta_native_handle_cleanup_all(&libraries);
    if (registry_initialized) {
        eval_cleanup_owned_new_spaces(&registry, &space);
        registry_free(&registry);
    }
    if (libraries_initialized) {
        eval_set_library_context(NULL);
        cetta_library_context_free(&libraries);
    }
    if (space_initialized) {
        space_free(&space);
    }
    g_hashcons = NULL;
    g_var_intern = NULL;
    g_symbols = NULL;
    hashcons_free(&hashcons_table);
    var_intern_free(&var_intern_table);
    symbol_table_free(&symbol_table);
    arena_free(&arena);
    return rc;
}

static int run_rhocalc_translation(const char *filename,
                                   const char *inline_text,
                                   RhocalcSemanticProfileId input_profile,
                                   RhocalcSemanticProfileId output_profile,
                                   CettaSyntaxId input_syntax,
                                   CettaSyntaxId output_syntax) {
    int rc = 0;
    int n = 0;
    Atom **atoms = NULL;
    Arena arena;
    SymbolTable symbol_table;
    VarInternTable var_intern_table;
    HashConsTable hashcons_table;

    arena_init(&arena);
    symbol_table_init(&symbol_table);
    symbol_table_init_builtins(&symbol_table, &g_builtin_syms);
    var_intern_init(&var_intern_table);
    hashcons_init(&hashcons_table);
    g_symbols = &symbol_table;
    g_var_intern = &var_intern_table;
    g_hashcons = &hashcons_table;
    arena_set_hashcons(&arena, &hashcons_table);

    n = inline_text
        ? rhocalc_parse_text(inline_text, input_profile, input_syntax, &arena, &atoms)
        : rhocalc_parse_file(filename, input_profile, input_syntax, &arena, &atoms);
    if (n < 0) {
        const char *detail = rhocalc_last_parse_error();
        fprintf(stderr, "error: could not parse %s as rhocalc/%s\n",
                inline_text ? "inline input" : filename,
                cetta_syntax_name(input_syntax));
        if (detail) fprintf(stderr, "note: %s\n", detail);
        rc = 1;
        goto done;
    }
    /* The syntax printer already handles both core and cost terms.
     * Check both endpoint languages before writing any of the file. */
    for (int i = 0; i < n; i++) {
        if (!rhocalc_process_well_formed(atoms[i], input_profile)) {
            const char *detail = rhocalc_last_validation_error();
            if (input_profile == RHOCALC_SEMANTIC_PROFILE_STRICT_CORE) {
                fprintf(stderr, "error: invalid rhocalc core process");
            } else {
                fprintf(stderr, "error: invalid rhocalc %s term",
                        rhocalc_semantic_profile_name(input_profile));
            }
            if (detail) fprintf(stderr, ": %s", detail);
            fputc('\n', stderr);
            rc = 1;
            goto done;
        }
        RhocalcSemanticProfileId target = output_profile;
        if (target == RHOCALC_SEMANTIC_PROFILE_RHOMETTA && output_syntax == CETTA_SYNTAX_RHO)
            target = RHOCALC_SEMANTIC_PROFILE_STRICT_CORE;
        if (target != input_profile && !rhocalc_process_well_formed(atoms[i], target)) {
            const char *why = rhocalc_last_validation_error();
            fprintf(stderr, "error: term %d is outside rhocalc/%s in %s syntax\n", i + 1,
                    rhocalc_semantic_profile_name(output_profile), cetta_syntax_name(output_syntax));
            if (why) fprintf(stderr, "note: %s\n", why);
            rc = 1;
            goto done;
        }
    }
    for (int i = 0; i < n; i++) {
        rhocalc_print_atom_syntax(atoms[i], output_syntax, stdout);
        fputc('\n', stdout);
    }

done:
    free(atoms);
    g_hashcons = NULL;
    g_var_intern = NULL;
    g_symbols = NULL;
    hashcons_free(&hashcons_table);
    var_intern_free(&var_intern_table);
    symbol_table_free(&symbol_table);
    arena_free(&arena);
    return rc;
}

static void print_usage(FILE *out) {
    fputs("usage: cetta [--lang <name>] [--syntax <metta|mrho|rho|holr|tcalc|chr|ndjson|mmb|mg|prolog|dk>] <file>\n", out);
    fputs("       note: without --lang, cetta runs corrected stable petta\n", out);
    fputs("       cetta [options] -- <file>           # filenames beginning with a dash\n", out);
    fputs("       cetta -e|--expr '<expr>' [-e '<expr>' ...]  # inline expressions (multiple -e concatenate)\n", out);
    fputs("       cetta --repl [--lang petta --profile extended] # multiline source; :cancel / :quit\n", out);
    fputs("       cetta --translate --lang A [--syntax S] --lang B [--syntax T] <file>\n", out);
    fputs("       cetta --oslf [--ntt] LANGUAGE.module[#Theory] [FORMULA TERM [BUDGET ...]]\n", out);
    fputs("       cetta --lang relay [--syntax sexpr|indent|spoken|atoms|metta] [--print-syntax T] <file>\n", out);
    fputs("       cetta --lang relay [--relay-vault DIR | --relay-vault-ro DIR] <file> # bind &vault\n", out);
    fputs("       cetta --lang relay [--relay-input NAME FILE]... <file> # bind &NAME to a document\n", out);
    fputs("                          [--relay-text NAME FILE]...        # also grant UTF-8 text access\n", out);
    fputs("                          [--relay-fs NAME FILE]...          # grant live reads of one file\n", out);
    fputs("       cetta --lang petta --profile extended --syntax <cstyle|indent|rhostyle|sexpr> <file> # read by a GSLT presentation compiled at build time\n", out);
    fputs("       cetta --lang petta --syntax <cstyle-gll|indent-gll> <file>   # the same presentation by run-time GLL in lib/presentation\n", out);
    fputs("       cetta --lang petta [--syntax S] --print-syntax T <file> # print the document's atoms in presentation T (metta, cstyle, indent, rhostyle, sexpr)\n", out);
    fputs("       cetta --lang petta --syntax S --print-tokens <file> # every token of the file as presentation S lexes it (JSON, one a line)\n", out);
    fputs("       cetta --lang petta --print-syntax T --print-hard-keywords <file> # backquote every keyword-spelled symbol, as the run-time route reads it\n", out);
    fputs("       cetta --presentations                           # the compiled presentations: name, version, source digest, certificate\n", out);
    fputs("       cetta --lang petta --syntax S --check-looks <file> # report data looks written where code runs (and calls where data is held)\n", out);
    fputs("       cetta ... --syntax cstyle@1.0 ...               # a presentation at a version: same MAJOR, MINOR at least as high\n", out);
    fputs("       cetta [--lang he[@0.2.10] --profile <he|he-compat|extended|he-dtt|ai>] <file.metta>\n", out);
    fputs("       note: HE is CeTTa's fork of Hyperon Experimental 0.2.10; he-compat keeps Rust's behavior where he differs\n", out);
    fputs("       cetta --lang prime [--profile <prime-default|identity-j|identity-scoped|identity-uip|identity-univalence>] <file.metta>\n", out);
    fputs("       cetta --lang prime@0.0.1 <file.metta> # Prime runtime\n", out);
    fputs("       cetta --lang mm0 [--steps N] FILE.mmb FILE.mm0\n", out);
    fputs("       cetta --lang megalodon [-hf|-mizar|-hoas|-setmm] [-I SIG.mgs]... FILE.mg\n", out);
    fputs("       cetta --lang dedukti [OPTIONS] FILE.dk... # its options follow the name, see docs/dedukti_check.txt\n", out);
    fputs("       --emit-leanb FILE.leanb writes a Lean export in its compact form, which is read like the export itself\n", out);
    fputs("       cetta --lang hol-light [--profile <standard|open|sealed>] [--hol-max-depth N] <proof.holr>\n", out);
    fputs("       note: hol aliases hol-light; HOLR is a checked proof stream, not OCaml source\n", out);
    fputs("       cetta --lang prolog [--profile <iso|iso-strict|swi>] [--query 'goal.'] [program.pl [--] args...]\n", out);
    fputs("       cetta --lang prolog --repl [program.pl]\n", out);
    fputs("       cetta --lang lean [--profile <standard|open|sealed>] [--explain] [--root <name>] [--steps N] <export.ndjson|export.leanb>\n", out);
    fputs("       note: lean4 aliases lean and reads lean4export NDJSON v3.1.0 and v3.2.0, or its compact form\n", out);
    fputs("       cetta --lang lean <--emit-mmb|--check-mmb> <receipt.mmb> <export.ndjson> # write the check's evidence as an MM0 proof, or check the export against one\n", out);
    fputs("       cetta --lang tcalc [--profile 'step=one;ask=after-tells;space=multiset;matches=symmetric;budget=N'] <file.tcalc>\n", out);
    fputs("       cetta --lang tcalc [--syntax <tcalc|rho|chr>] <file.tcalc|file.rho|file.chr> # tcalc's own, f1r3lang or CHR notation\n", out);
    fputs("       cetta --lang tcalc [--oslf-schedule | --no-oslf-schedule] [--num-threads N] <file.tcalc> # report automatic scheduling or use reference search\n", out);
    fputs("       cetta --lang tcalc --space-engine native <file> # the states' atoms in a native CeTTa space where it holds the run (step one, multiset store), else tcalc's own store\n", out);
    fputs("       cetta --translate --lang tcalc [--syntax S] --lang tcalc --syntax <tcalc|rho|chr> <file> # the program in another notation\n", out);
    fputs("       note: tcalc is a moving target, a family of transform steps that differ in a few choices; a run prints\n"
          "             the point of the family it computed (its interpretation) before its outcomes, and with no step\n"
          "             named runs every step\n", out);
    fputs("       cetta --lang petta <file.metta> # corrected stable PeTTa\n", out);
    fputs("       cetta --lang petta --profile ai <file.metta> # extended syntax, sealed sorts; experiments opt in\n", out);
    fputs("       cetta --lang ai <file.metta> # PeTTa extended; enable named experiments with !(ai:experiment failure-values)\n", out);
    fputs("       cetta [--lang rhocalc --profile <strict-core|cost|rhometta>] [--syntax <metta|mrho|rho>] <file>\n", out);
    fputs("       cetta [--lang <name>] [--import-mode <upstream|relative|ancestor-walk>] <file.metta>\n", out);
    fputs("       cetta --lang petta [--petta-linked-import|--no-petta-linked-import] <file.metta>"
          " # import! loads each module once in its own linked space, or copies its atoms into the importer\n", out);
#if CETTA_BUILD_WITH_LANGDEF_DIAGNOSTIC_BACKENDS
    fputs("       cetta --lang <langdef> --langdef-proof-backend <authority|generated-relational-audit-v1|frame-cache-diagnostic-v1> <file>\n", out);
#else
    fputs("       cetta --lang <langdef> --langdef-proof-backend <authority|generated-relational-audit-v1> <file>\n", out);
#endif
    fputs("       cetta --lang <langdef> --stage <name> <file> # print what one stage of a pipeline language gives, without running the program\n", out);
    fputs("       note: repeated --lang under --translate means source then target endpoint\n", out);
    fputs("       note: --lang petta consumes consecutive .metta files in order\n", out);
    fputs("       --source-origin N PATH gives input document N its logical origin (zero based)\n", out);
    fputs("       note: other languages run one file; remaining arguments are available through system:args\n", out);
    fputs("       cetta --help | -h                    # print this usage summary\n", out);
    fputs("       cetta --version | -v                 # print binary version and build mode\n", out);
    fputs("       cetta --compile <file.metta>           # emit LLVM IR to stdout\n", out);
    fputs("       cetta --compile-stdlib <file.metta>     # emit precompiled stdlib blob to stdout\n", out);
    fputs("       cetta --count-only <file.metta>        # print result counts only\n", out);
    fputs("       cetta --durable-admin <file.metta>     # enable literal durable repair commands (default: off)\n", out);
    fputs("       cetta --run-report <path> <file>      # native query report as JSON\n", out);
    fputs("       cetta --run-observation <path> <file> # typed answers and host effects as JSONL\n", out);
    fputs("       cetta --diagnostic-details           # include bounded private exception text in run reports\n", out);
    fputs("       cetta --run-contract <file>           # require completed queries and passing tests\n", out);
    fputs("       cetta --quiet <file.metta>              # hide pure [()] success clutter\n", out);
    fputs("       cetta --no-results <file.metta>         # suppress answer display, not explicit output\n", out);
    fputs("       cetta --emit-runtime-stats <file.metta> # dump runtime counters to stderr after execution\n", out);
    fputs("       cetta --emit-prime-need-trace <file.metta> # emit exact Prime occurrences, receipts, and completion to stderr\n", out);
    fputs("       cetta --lang prime --prime-rewrite-frontier <monolithic|candidate-local|demand-cohort> <file.metta>\n", out);
    fputs("       cetta --lang prime --prime-eval-residuals <answered|completed|carried> <file.metta> # experimental: how eval treats a returned residual\n", out);
    fputs("       cetta --lang prime --prime-held-text <runs|stays> <file.metta> # experimental: whether held text runs by itself\n", out);
    fputs("       cetta --lang prime --oracle-audit <file.metta>    # replay every oracle answer through the declared equations; stop on a mismatch\n", out);
    fputs("       cetta --lang prime --oracle-residues <file.metta> # check oracle sums and products modulo three primes; stop on a mismatch\n", out);
    fputs("       cetta --eval-hashcons <file.metta>      # experimental: hash-cons eval-arena atoms\n", out);
    fputs("       cetta --pretty-vars <file.metta>       # pretty-print result vars for humans\n", out);
    fputs("       cetta --raw-vars <file.metta>          # print raw internal var epochs\n", out);
    fputs("       cetta --pretty-namespaces <file.metta> # pretty-print mork./runtime. namespace sugar\n", out);
    fputs("       cetta --raw-namespaces <file.metta>    # print canonical mork:/runtime: names\n", out);
    fputs("       cetta --prefer-rationals <file.metta>  # exact rational division for exact numbers\n", out);
    fputs("       cetta --curried-arrows <file.metta>    # HE he/extended: read function types curried (partial and over-application)\n", out);
    fputs("       cetta --fuel <-1|n> <file.metta>       # -1 unlimited, n positive\n", out);
    fputs("       cetta --num-threads <n> <file>             # set OS-thread budget for parallel-capable execution\n", out);
    fputs("       cetta --value-bytes <n> <file>             # portable-value byte allowance\n", out);
    fputs("       cetta --name-supply=<counter|unforgeable> <file> # generated names (&space(N), lambda_N): numbered (default) or hashed; env CETTA_NAME_SUPPLY\n", out);
    fputs("       cetta --name-seed=<hex> <file>                   # seed of unforgeable names, 1 to 32 hex digits; without one a random seed is reported on stderr; env CETTA_NAME_SEED\n", out);
    fputs("       cetta --rho-reduction-limit <n> <file>            # run at most n strict-core rho COMM reductions (default 100000)\n", out);
    fputs("       cetta --rho-scheduler <canonical|rotating> <file> # select strict-core rho reduction policy\n", out);
    fputs("       cetta --lang mm2 [--steps <n>] <file.mm2> # upstream MORK ABI\n", out);
    fputs("       cetta --lang mm2 --profile gslt [--space-engine <native|pathmap>] [--steps <n>] <file.mm2>\n", out);
    fputs("       cetta --space-engine <name> <file.metta>\n", out);
    fputs("       cetta --lang petta|he [--space-file NAME FILE]... <file.metta> # bind &NAME over immutable CETTASF1 or flat MORK facts\n", out);
    fputs("       cetta --kernel <c|x86|hybrid> [--kernel-stats] <file>\n", out);
    fputs("       cetta --check <SPEC> <file>      # run checked execution: SPEC = SETTING{,SETTING}, SETTING = MODE | ENTRY=MODE (also CETTA_CHECK)\n", out);
    fputs("       cetta --space-match-backend <name> <file.metta>   # alias for --space-engine\n", out);
    fputs("       cetta --lang <zero|subzero|gslt-il|zerouv|metta-interact> --gslt-realization <compiled-worklist|horn-oracle> <file.metta>\n", out);
    fputs("       cetta --lang zero <file.metta> # direct (eval subject) and (zero-query pattern template) requests; ! is not Zero syntax\n", out);
    fputs("       cetta --lang zero --profile emit <file.metta> # revision-threaded match/let/eval/emit; add-atom aliases persistent emit\n", out);
    fputs("       cetta --lang zero --profile interact [--space-engine <native|pathmap>] <file.metta> # authenticated immutable revisions; native C or Rust/PathMap via C ABI\n", out);
    fputs("       cetta --lang gslt-il <file.metta> # finite indexed command prototype for spaces, routes and one-step ! requests\n", out);
    fputs("       cetta --lang zerouv <file.metta> # productive step, finite paths, authored control, and recurrence articles\n", out);
    fputs("       cetta --lang metta-interact <file.metta> # revisioned events, continuations, and inspectable cost\n", out);
    fputs("       cetta [--lang <name>] --list-profiles\n", out);
    fputs("       cetta --list-space-engines\n", out);
    fputs("       cetta --list-space-match-backends                 # alias for --list-space-engines\n", out);
    fputs("       cetta --list-languages\n", out);
    fputs("\nMM2 execution contracts:\n", out);
    fputs("  default      upstream support-valued MORK ABI; least serialized exec atom first\n", out);
    fputs("  gslt         authored support-transform profile; native C or Rust/PathMap via C ABI\n", out);
    fputs("  gslt input   comma patterns, or I factors BTM / == / !=\n", out);
    fputs("  gslt output  comma additions, or O sinks + / - / head / tail / count / pure-f64\n", out);
    fputs("  gslt unknown unsupported exec directives remain inert in the final support\n", out);
    fputs("  gslt order   least full directive by MORK compact-expression byte order\n", out);
    fputs("  gslt plans   generated exec is decoded at runtime and cached by alpha-normalized structure\n", out);
    fputs("  gslt engine  native selects native C; pathmap selects Rust/PathMap via the C ABI\n", out);
    fputs("  gslt auto    without --space-engine, prefer Rust/PathMap when present, otherwise native C\n", out);
    fprintf(out,
            "  --steps n    exact external upper bound (default %" PRIu64 "); zero executes nothing\n",
            CETTA_MM2_DEFAULT_RUN_STEPS);
    fputs("  observation  final support dump; GSLT expiration is explicit and exits with status 3\n", out);
    fputs("  profiles     plain mm2 retains upstream MORK through its C ABI; gslt selects authored semantics\n", out);
    fputs("\nGSLT-IL authoring (finite indexed command prototype)\n", out);
    fputs("  (in &space (= left right))       directed rule in a named semantic space\n", out);
    fputs("  (route name &source &target)     forward operational route declaration\n", out);
    fputs("  (= (name left) right)            finite route action\n", out);
    fputs("  (! (in &space state)) | (! (name state))  one generating step; chaining is a runner layer\n", out);
    fputs("  route laws   identity/composition belong to the admitted diagram; exactness requires evidence\n", out);
}

static void print_version(FILE *out) {
    fprintf(out, "cetta %s (%s)\n", CETTA_VERSION_STRING, CETTA_BUILD_MODE_STRING);
}

static __attribute__((unused)) bool
compile_profile_guard_ok(CettaLanguageId language_id,
                         const CettaProfile *profile,
                         Atom **atoms,
                         int n) {
    (void)language_id;
    (void)profile;
    (void)atoms;
    (void)n;
    return true;
}

static __attribute__((unused)) bool
compile_profile_guard_ok_ids(CettaLanguageId language_id,
                             const CettaProfile *profile,
                             TermUniverse *universe,
                             const AtomId *atom_ids,
                             int n) {
    (void)language_id;
    (void)profile;
    (void)universe;
    (void)atom_ids;
    (void)n;
    return true;
}

static bool atom_id_is_symbol_id(const TermUniverse *universe, AtomId atom_id,
                                 SymbolId sym_id) {
    return universe && atom_id != CETTA_ATOM_ID_NONE &&
           tu_kind(universe, atom_id) == ATOM_SYMBOL &&
           tu_sym(universe, atom_id) == sym_id;
}

static int main_he_compiled_text_backend(
    void *context, const char *text, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size) {
    HECompiledReaderV1Receipt receipt;
    return he_compiled_reader_v1_parse_text_ids(
        context, text, universe, out_ids, &receipt,
        error_buf, error_buf_size);
}

static int main_he_compiled_file_backend(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size) {
    HECompiledReaderV1Receipt receipt;
    return he_compiled_reader_v1_parse_file_ids(
        context, filename, universe, out_ids, &receipt,
        error_buf, error_buf_size);
}

static int main_he_compiled_file_prefix_backend(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size) {
    return he_compiled_reader_v1_parse_file_prefix_ids(
        context, filename, universe, out_ids, complete_count,
        error_buf, error_buf_size);
}

static int main_he_compiled_bytes_prefix_backend(
    void *context, const uint8_t *bytes, size_t length, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size) {
    return he_compiled_reader_v1_parse_bytes_prefix_ids(
        context, bytes, length, universe, out_ids, complete_count,
        error_buf, error_buf_size);
}

static int main_prime_compiled_text_backend(
    void *context, const char *text, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size) {
    return prime_semantics_read_source_text_ids(context, text, universe,
        out_ids, error_buf, error_buf_size);
}

static int main_prime_compiled_file_backend(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size) {
    return prime_semantics_read_source_file_ids(context, filename, universe,
        out_ids, error_buf, error_buf_size);
}

static int main_prime_compiled_bytes_backend(
    void *context, const uint8_t *bytes, size_t length, TermUniverse *universe,
    AtomId **out_ids, int *complete_count, char *error_buf, size_t error_buf_size) {
    PrimeCompiledReaderV1Receipt receipt;
    int count = prime_compiled_reader_v1_parse_bytes_ids(context, bytes, length, universe,
        out_ids, &receipt, error_buf, error_buf_size);
    *complete_count = count >= 0 ? count : 0;
    return count;
}



static void main_he_compiled_reader_free(void *context) {
    he_compiled_reader_v1_free(context);
}

static void main_petta_compiled_reader_free(void *context) {
    petta_compiled_reader_v1_free(context);
}

static void main_prime_compiled_reader_free(void *context) {
    prime_compiled_reader_v1_free(context);
}

typedef struct {
    char *inline_buf;
    Atom **atoms;
    AtomId *atom_ids;
    int atom_count;
    /* The first form the run has yet to finish: forms before it ran, or
     * were loaded into a space, which holds them as atoms. */
    int atom_first;
    FILE *output_spool;
    Arena *arena;
    bool arena_initialized;
    Arena *eval_arena;
    bool eval_arena_initialized;
    CettaTermDomain *term_domain;
    CettaTermDomainScope *term_domain_scope;
    CettaRuntimeSession *runtime;
    bool execution_selected;
    CettaEvalResources *previous_eval_resources;
    CettaEvalGc *previous_collector;
    bool parser_rational_literals_set;
    bool parser_rational_literals_old;
    bool parser_he_fixed_numbers_set;
    bool parser_he_fixed_numbers_old;
    bool parser_he_numbers_set;
    bool parser_he_numbers_old;
    bool parser_he_exponents_set;
    bool parser_he_exponents_old;
    bool parser_universal_names_set;
    bool parser_universal_names_old;
    bool parser_list_syntax_set;
    bool parser_list_syntax_old;
    const CettaRawSourceReader *parser_raw_source_old;
    bool parser_raw_source_set;
    bool parser_namespace_sugar_set;
    bool parser_namespace_sugar_old;
    void *document_reader_context;
    void (*document_reader_free)(void *context);
    CettaGsltLanguage *gslt_language;
    CettaGsltRevisionedSpaceProviderV1 *gslt_revisioned_space_provider;
    CettaGsltAbtProviderV1 *gslt_abt_provider;
    CettaGsltOwnedProviderRegistryV1 gslt_physical_providers;
    /* A PeTTa document read a slice of forms at a time, and its reader. */
    PeTTaCompiledReaderV1 *petta_reader;
    PeTTaCompiledDocumentV1 petta_document;
    bool petta_document_open;
    /* The foreign or Prolog runtime refused its final shutdown. */
    bool shutdown_failed;
} CettaMainCleanup;

/* The document's forms the run has yet to finish stay in the universe. */
static void cetta_main_document_roots(const TermUniverse *universe,
                                      TermUniverseRootVisit visit,
                                      void *visit_context, void *ctx) {
    const CettaMainCleanup *cleanup = ctx;
    (void)universe;
    int first = cleanup->atom_first > 0 ? cleanup->atom_first : 0;
    for (int i = first; cleanup->atom_ids && i < cleanup->atom_count; i++)
        visit(visit_context, cleanup->atom_ids[i]);
}

/* Escaped values may keep a private library context alive until the last
 * arena root is released. Foreign contexts are finalized only after those
 * owners have detached, while symbol identities still live: a domain runs
 * this after freeing its storage and before its identity tables. */
static void cetta_main_cleanup_retire(void *context) {
    CettaMainCleanup *cleanup = context;
    cetta_foreign_global_shutdown();
    if (!cetta_lib_prolog_global_shutdown()) cleanup->shutdown_failed = true;
}

static void cetta_main_cleanup_tail(void *context) {
    CettaMainCleanup *cleanup = context;
    free(cleanup->inline_buf);
    cleanup->inline_buf = NULL;
    if (cleanup->eval_arena_initialized) {
        arena_free(cleanup->eval_arena);
        cleanup->eval_arena_initialized = false;
    }
    while (state_cell_reclamation_due())
        (void)state_cell_reclaim_bounded(4096u);

    if (!cleanup->term_domain)
        cetta_main_cleanup_retire(cleanup);
}

static bool cetta_main_cleanup(CettaMainCleanup *cleanup) {
    if (!cleanup) return true;
    bool ok = true;
    /* Worker thread-local foreign attachments outlive their last episode.
     * Join them before retiring the contexts and resources they borrowed. A
     * busy refusal keeps those roots intact for the still-live execution. */
    if (!cetta_parallel_executor_shutdown()) return false;
    if (cleanup->runtime)
        cetta_runtime_session_stop(cleanup->runtime);

    if (cleanup->parser_rational_literals_set) {
        parser_set_rational_literals_enabled(cleanup->parser_rational_literals_old);
        cleanup->parser_rational_literals_set = false;
    }
    if (cleanup->parser_he_fixed_numbers_set) {
        parser_set_he_fixed_numbers(cleanup->parser_he_fixed_numbers_old);
        cleanup->parser_he_fixed_numbers_set = false;
    }
    if (cleanup->parser_he_numbers_set) {
        parser_set_he_number_grammar(cleanup->parser_he_numbers_old);
        cleanup->parser_he_numbers_set = false;
    }
    if (cleanup->parser_he_exponents_set) {
        parser_set_he_exponent_floats(cleanup->parser_he_exponents_old);
        cleanup->parser_he_exponents_set = false;
    }
    if (cleanup->parser_universal_names_set) {
        parser_set_universal_name_syntax_enabled(
            cleanup->parser_universal_names_old);
        cleanup->parser_universal_names_set = false;
    }
    if (cleanup->parser_list_syntax_set) {
        parser_set_list_syntax_enabled(cleanup->parser_list_syntax_old);
        cleanup->parser_list_syntax_set = false;
    }
    if (cleanup->parser_raw_source_set) {
        parser_set_raw_source_reader(cleanup->parser_raw_source_old);
        cleanup->parser_raw_source_set = false;
    }
    if (cleanup->parser_namespace_sugar_set) {
        parser_set_namespace_sugar_enabled(cleanup->parser_namespace_sugar_old);
        cleanup->parser_namespace_sugar_set = false;
    }

    if (cleanup->output_spool) {
        if (fclose(cleanup->output_spool) != 0) ok = false;
        cleanup->output_spool = NULL;
    }

    /* Handles may retain computations over registry-owned spaces and
     * document providers. Close them before either dependency is released. */
    cetta_runtime_session_stop(cleanup->runtime);

    free(cleanup->atoms);
    cleanup->atoms = NULL;
    free(cleanup->atom_ids);
    cleanup->atom_ids = NULL;
    if (cleanup->petta_document_open)
        petta_compiled_document_v1_close(&cleanup->petta_document);
    cleanup->petta_document_open = false;
    parser_clear_document_ids_backend(cleanup->document_reader_context);
    if (cleanup->document_reader_free)
        cleanup->document_reader_free(cleanup->document_reader_context);
    cleanup->document_reader_context = NULL;
    cleanup->document_reader_free = NULL;
    cetta_gslt_owned_provider_registry_free_v1(
        &cleanup->gslt_physical_providers);
    cetta_gslt_revisioned_space_provider_free_v1(
        cleanup->gslt_revisioned_space_provider);
    cleanup->gslt_revisioned_space_provider = NULL;
    cetta_gslt_abt_provider_free_v1(cleanup->gslt_abt_provider);
    cleanup->gslt_abt_provider = NULL;
    cetta_gslt_language_free(cleanup->gslt_language);
    cleanup->gslt_language = NULL;

    if (cleanup->runtime && cleanup->runtime->libraries_ready)
        term_universe_remove_root_provider(cetta_library_context_universe(&cleanup->runtime->libraries),
            cetta_main_document_roots, cleanup);
    else eval_cleanup_owned_new_spaces(NULL, NULL);
    cetta_runtime_session_dispose(cleanup->runtime);
    if (cleanup->execution_selected) {
        eval_resources_exchange(cleanup->previous_eval_resources);
        eval_collector_exchange(cleanup->previous_collector);
        cleanup->execution_selected = false;
    }
    eval_match_decision_cache_free_for_current_thread();
    eval_profiled_type_cache_free_for_current_thread();
    space_execution_analysis_cache_free_for_current_thread();

    if (cleanup->term_domain && cleanup->term_domain_scope &&
        cetta_term_domain_close_if_last(cleanup->term_domain_scope,
            cleanup->term_domain, cetta_main_cleanup_tail,
            cetta_main_cleanup_retire, cleanup)) {
        cleanup->term_domain_scope = NULL;
        cleanup->term_domain = NULL;
        return ok && !cleanup->shutdown_failed;
    }
    cetta_main_cleanup_tail(cleanup);
    /* A domain other holders keep: its storage outlives this run. */
    if (cleanup->term_domain)
        cetta_main_cleanup_retire(cleanup);
    if (cleanup->term_domain_scope) {
        cetta_term_domain_leave(cleanup->term_domain_scope);
        cleanup->term_domain_scope = NULL;
    }
    if (cleanup->shutdown_failed) ok = false;
    if (cleanup->term_domain) {
        cetta_term_domain_release(cleanup->term_domain);
        cleanup->term_domain = NULL;
    }
    return ok;
}

/* Large documents are parsed, run and collected in slices. A first pass
 * checks the complete document and predeclares its equations before any
 * effects run. Both source bytes and constructor count can demand slices:
 * deep facts can make many temporary records from relatively few bytes.
 * Slices are bounded by parsed nodes as well as forms, so extra nesting
 * reduces their atom count rather than increasing their temporary heap. */
enum {
    MAIN_PETTA_SLICE_FORMS = 1u << 18,
    MAIN_PETTA_SLICE_TOKENS = 1u << 16,
    MAIN_PETTA_DOCUMENT_CONSTRUCTORS = 1u << 19,
};
#define MAIN_PETTA_SLICE_BYTES (UINT64_C(32) << 20)

static uint64_t main_petta_slice_setting(const char *name, uint64_t value) {
    const char *text = getenv(name);
    if (!text || !*text)
        return value;
    char *end = NULL;
    unsigned long long parsed = strtoull(text, &end, 10);
    return end && *end == '\0' && parsed > 0u ? (uint64_t)parsed : value;
}

static bool main_document_exec_at(
    const TermUniverse *universe, const AtomId *atom_ids,
    int atom_count, int index, AtomId *payload, int *width);

/* The predeclarations of the equations among IDS; false when one cannot be
 * made. */
static bool main_petta_predeclare_forms(CettaLibraryContext *libraries,
                                        Space *space, AtomId *ids, int n) {
    int index = 0;
    while (index < n) {
        int width = 0;
        if (main_document_exec_at(cetta_library_context_universe(libraries), ids, n, index,
                                  NULL, &width)) {
            index += width;
            continue;
        }
        if (!petta_program_form_id_may_affect_metadata(
                cetta_library_context_universe(libraries), ids[index])) {
            index++;
            continue;
        }
        Atom *declaration =
            term_universe_get_pinned_atom(cetta_library_context_universe(libraries), ids[index]);
        if (petta_program_admits_equation(libraries->petta_program,
                                          declaration) &&
            !petta_program_predeclare_equation(libraries->petta_program,
                                               space, declaration))
            return false;
        index++;
    }
    return true;
}

/* Whether to read FILENAME a slice at a time, with its document open. */
static bool main_petta_open_slices(CettaMainCleanup *cleanup,
                                   const char *filename) {
    if (!cleanup->petta_reader || !filename ||
        !petta_compiled_document_v1_open(&cleanup->petta_document, filename))
        return false;
    uint64_t len = cleanup->petta_document.len;
    const char *slice_bytes = getenv("CETTA_PETTA_SLICE_BYTES");
    bool sliced = len >= main_petta_slice_setting("CETTA_PETTA_SLICE_BYTES",
                                                  MAIN_PETTA_SLICE_BYTES);
    if (!sliced && (!slice_bytes || !*slice_bytes) &&
        len >= (UINT64_C(1) << 20) && len <= UINT32_MAX) {
        /* Raw delimiters are a conservative upper estimate: quoted or
         * commented delimiters may request slicing but cannot hide a real
         * constructor. The authoritative reader still validates every form. */
        const uint8_t *next = cleanup->petta_document.bytes;
        const uint8_t *end = next + len;
        uint32_t constructors = 0u;
        while (next < end) {
            next = memchr(next, '(', (size_t)(end - next));
            if (!next)
                break;
            if (++constructors >= MAIN_PETTA_DOCUMENT_CONSTRUCTORS) {
                sliced = true;
                break;
            }
            ++next;
        }
    }
    if (!sliced || len > UINT32_MAX) {
        petta_compiled_document_v1_close(&cleanup->petta_document);
        return false;
    }
    cleanup->petta_document.slice_tokens = MAIN_PETTA_SLICE_TOKENS;
    cleanup->petta_document_open = true;
    return true;
}

/* The next slice of the document, in place of the last: its count of
 * forms, 0 once the document is read through, -1 on a fault (reported).
 * The last slice is dropped and collected first.  CHECK reads it for the
 * first pass, which builds only the forms the predeclaration reads
 * (petta_compiled_document_v1_check_next). */
static int main_petta_next_slice(CettaMainCleanup *cleanup,
                                 TermUniverse *universe, AtomId **atom_ids,
                                 bool check) {
    free(*atom_ids);
    *atom_ids = NULL;
    cleanup->atom_ids = NULL;
    cleanup->atom_count = 0;
    cleanup->atom_first = 0;
    petta_compiled_document_v1_release_read(&cleanup->petta_document);
    (void)term_universe_collect_at_safe_point(universe, NULL);
    char error[512] = {0};
    uint32_t forms = (uint32_t)main_petta_slice_setting(
        "CETTA_PETTA_SLICE_FORMS", MAIN_PETTA_SLICE_FORMS);
    int n = check
        ? petta_compiled_document_v1_check_next(
              cleanup->petta_reader, &cleanup->petta_document, forms,
              universe, atom_ids, error, sizeof(error))
        : petta_compiled_document_v1_next(
              cleanup->petta_reader, &cleanup->petta_document, forms,
              universe, atom_ids, error, sizeof(error));
    if (n < 0) {
        fprintf(stderr, "error: compiled PeTTa reader: %s\n",
                error[0] ? error : "unreadable document");
        return -1;
    }
    cleanup->atom_ids = *atom_ids;
    cleanup->atom_count = n;
    return n;
}

/* The first pass: every form checked and every equation predeclared, a
 * slice at a time; then the document is read again from its start. */
static bool main_petta_check_slices(CettaMainCleanup *cleanup,
                                    CettaLibraryContext *libraries,
                                    Space *space, AtomId **atom_ids) {
    for (;;) {
        int n = main_petta_next_slice(cleanup, cetta_library_context_universe(libraries),
                                      atom_ids, true);
        if (n < 0)
            return false;
        if (n == 0)
            break;
        if (!main_petta_predeclare_forms(libraries, space, *atom_ids, n)) {
            fprintf(stderr,
                    "error: could not predeclare PeTTa equation head\n");
            return false;
        }
    }
    petta_compiled_document_v1_rewind(&cleanup->petta_document);
    return true;
}

static bool main_document_exec_at(
    const TermUniverse *universe, const AtomId *atom_ids,
    int atom_count, int index, AtomId *payload, int *width) {
    if (payload)
        *payload = CETTA_ATOM_ID_NONE;
    if (width)
        *width = 0;
    if (!universe || !atom_ids || index < 0 ||
        index >= atom_count) {
        return false;
    }
    if (atom_id_is_symbol_id(
            universe, atom_ids[index], g_builtin_syms.bang) &&
        index + 1 < atom_count) {
        if (payload)
            *payload = atom_ids[index + 1];
        if (width)
            *width = 2;
        return true;
    }
    AtomId expanded_payload = CETTA_ATOM_ID_NONE;
    if (parser_universal_name_syntax_enabled() &&
        parser_syn_exec_payload_id(
            universe, atom_ids[index], &expanded_payload)) {
        if (payload)
            *payload = expanded_payload;
        if (width)
            *width = 1;
        return true;
    }
    return false;
}

typedef enum {
    MAIN_PETTA_BLOCK_LOAD_FAILED = 0,
    MAIN_PETTA_BLOCK_LOAD_OK,
    MAIN_PETTA_BLOCK_LOAD_DEFINITION_REJECTED,
} MainPettaBlockLoadResult;

static bool main_check_declaration_block_head_seals(
        const Space *space, TermUniverse *universe,
        const AtomId *atom_ids, int atom_count);

static MainPettaBlockLoadResult main_petta_load_declaration_block(
    CettaLibraryContext *libraries, Space *space, Registry *registry,
    TermUniverse *universe, AtomId *atom_ids, int atom_count) {
    Arena diagnostic_arena;
    arena_init(&diagnostic_arena);
    AtomId *code = cetta_petta_prepare_declarations(
        space, universe, atom_ids, atom_count, &diagnostic_arena);
    PettaDeclarationBlock *block = petta_program_declaration_block_new(
        libraries ? libraries->petta_program : NULL, universe, code, atom_count);
    if (!block) {
        arena_free(&diagnostic_arena);
        return MAIN_PETTA_BLOCK_LOAD_FAILED;
    }
    bool ok = true;
    if (atom_count > 0)
        space_dense_prepare_adds(space, atom_ids, (CettaCount)atom_count);
    if (!main_check_declaration_block_head_seals(
            space, universe, atom_ids, atom_count)) {
        arena_free(&diagnostic_arena);
        petta_program_declaration_block_free(block);
        return MAIN_PETTA_BLOCK_LOAD_DEFINITION_REJECTED;
    }
    for (int index = 0; ok && index < atom_count; index++) {
        /* A fact is only stored: the program reads equations and type
         * declarations, so nothing else is decoded for it. */
        if (libraries && libraries->petta_program &&
            !petta_program_form_id_may_affect_metadata(universe,
                                                       atom_ids[index])) {
            space_add_atom_id(space, atom_ids[index]);
            continue;
        }
        Atom *source =
            term_universe_get_pinned_atom(universe, atom_ids[index]);
        Atom *definition_error = eval_petta_builtin_definition_error(
            &diagnostic_arena, registry, space, source);
        if (definition_error) {
            fprintf(stderr, "error: ");
            atom_print(definition_error, stderr);
            fputc('\n', stderr);
            arena_free(&diagnostic_arena);
            petta_program_declaration_block_free(block);
            return MAIN_PETTA_BLOCK_LOAD_DEFINITION_REJECTED;
        }
        const PettaPlanNode *plan =
            petta_program_declaration_block_plan_at(
                block, index);
        if (!source) {
            ok = false;
            break;
        }
        space_add_atom_id(space, atom_ids[index]);
        petta_specializer_note_mutation(space, source);
        ok = cetta_library_petta_publish(
            libraries, space, registry, NULL, source,
            code[index] == atom_ids[index] ? CETTA_ATOM_ID_NONE : code[index], plan);
    }
    arena_free(&diagnostic_arena);
    petta_program_declaration_block_free(block);
    return ok ? MAIN_PETTA_BLOCK_LOAD_OK
              : MAIN_PETTA_BLOCK_LOAD_FAILED;
}

/* A declaration that would spell, in a space import-as! linked a view
 * into, a name the view gives a module's definition is refused as such a
 * write is (cetta_library_import_as_collision): the block is not loaded. */
static bool main_check_declaration_block_import_as(
        const Space *space, TermUniverse *universe,
        const AtomId *atom_ids, int atom_count) {
    if (!space || !space->links_import_as_views)
        return true;
    bool petta = eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    Arena diag;
    arena_init(&diag);
    for (int i = 0; i < atom_count; i++) {
        Atom *source = term_universe_get_atom(universe, atom_ids[i]);
        SymbolId name = SYMBOL_ID_NONE;
        CettaExprLen arity = 0u;
        if (!source ||
            !cetta_library_import_as_collision(space, source, &name, &arity))
            continue;
        Atom *err = petta
            ? petta_semantics_static_procedure_error(
                  &diag, name, (int64_t)arity, "assertz")
            : atom_error(&diag, source,
                         petta_semantics_static_procedure_formal(
                             &diag, name, (int64_t)arity));
        fprintf(stderr, "error: ");
        if (err)
            atom_print(err, stderr);
        fputc('\n', stderr);
        arena_free(&diag);
        return false;
    }
    arena_free(&diag);
    return true;
}

/* STATEMENT, read with the words the Relay program's imports gave it. */
static bool main_relay_read(CettaLibraryContext *ctx, Arena *scratch, AtomId *statement,
                            bool directive) {
    Atom *error = NULL;
    AtomId read = cetta_relay_read_statement(ctx, cetta_library_context_universe(ctx), scratch,
                                             *statement, directive, &error);
    if (!error) {
        *statement = read;
        return true;
    }
    fputs("error: ", stderr);
    atom_print(error, stderr);
    fputc('\n', stderr);
    return false;
}

static bool main_check_declaration_block_head_seals(
        const Space *space, TermUniverse *universe,
        const AtomId *atom_ids, int atom_count) {
    if (!main_check_declaration_block_import_as(space, universe, atom_ids,
                                                atom_count))
        return false;
    if (!space_theory_any_head_authority_seals_active())
        return true;
    Arena diag;
    arena_init(&diag);
    for (int i = 0; i < atom_count; i++) {
        Atom *source = term_universe_get_atom(universe, atom_ids[i]);
        const char *reason = NULL;
        if (source &&
            !space_theory_atom_check_head_seal(space, source, NULL, &reason)) {
            Atom *tag = atom_symbol(&diag, "SealFault");
            Atom *detail = atom_symbol(&diag, reason ? reason : "head-sealed");
            Atom *fault = (tag && detail) ? atom_expr2(&diag, tag, detail) : NULL;
            Atom *err = fault ? atom_error(&diag, source, fault) : NULL;
            fprintf(stderr, "error: ");
            if (err)
                atom_print(err, stderr);
            else
                fprintf(stderr, "(SealFault %s)", reason ? reason : "head-sealed");
            fputc('\n', stderr);
            arena_free(&diag);
            return false;
        }
    }
    arena_free(&diag);
    return true;
}

static bool main_load_planned_declaration_block(
    PettaProgram *program, Space *space,
    TermUniverse *universe, AtomId *atom_ids, int atom_count) {
    if (!program || !space || !universe || atom_count < 0 ||
        (atom_count > 0 && !atom_ids)) {
        return false;
    }
    if (!main_check_declaration_block_head_seals(
            space, universe, atom_ids, atom_count))
        return false;
    PettaDeclarationBlock *block =
        petta_program_declaration_block_new(
            program, universe, atom_ids, atom_count);
    if (!block) return false;
    bool ok = space_add_atom_ids_batch(
        space, atom_ids, (CettaCount)atom_count);
    /* A fact is only stored: the program reads equations and type
     * declarations, so nothing else is decoded for it. */
    for (int index = 0; ok && index < atom_count; index++) {
        if (!petta_program_form_id_may_affect_metadata(universe,
                                                       atom_ids[index]))
            continue;
        Atom *source = term_universe_get_pinned_atom(
            universe, atom_ids[index]);
        const PettaPlanNode *plan =
            petta_program_declaration_block_plan_at(block, index);
        ok = source &&
             petta_program_note_add(program, space, source, plan);
    }
    petta_program_declaration_block_free(block);
    return ok;
}

/* Under type-check auto, one valid typing admits a form. Otherwise
 * report the errors in derivation order, without running the form. */
static bool main_he_check_form(Space *space, Arena *arena, Atom *form,
                               const CettaProfile *profile, bool adding,
                               ResultSet *errors) {
    result_set_init(errors);
    if (profile->id == CETTA_PROFILE_HE_DTT) {
        if (adding) eval_he_dtt_added_errors(space, arena, form, errors);
        else eval_he_dtt_query_errors(space, arena, form, errors);
        return true;
    }
    SpaceHeTypings read;
    space_he_observed_typings(space, arena, form, &read);
    bool ok = !read.exhausted;
    if (!ok) {
        fputs("error: out of memory checking HE form\n", stderr);
    } else if (!read.type_count) {
        if (read.limited)
            result_set_add(errors, he_type_search_limit_error(arena, form));
        else
            for (uint32_t j = 0; j < read.error_count; j++)
                result_set_add(errors, read.errors[j]);
    }
    space_he_typings_free(&read);
    return ok;
}

/* A form of the program is done, and what it made for itself goes. */
static void main_form_ends(CettaRuntimeSession *runtime, Arena *eval_arena,
                           HashConsTable *hashcons) {
    eval_release_temporary_spaces();
    eval_reset_form_gc_survivor();
    arena_free(eval_arena);
    cetta_foreign_drain_releases();
    (void)term_universe_collect_at_safe_point(
        cetta_library_context_universe(&runtime->libraries), NULL);
    arena_init(eval_arena);
    arena_set_runtime_kind(eval_arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    arena_set_hashcons(eval_arena, hashcons);
}

static EvalTurnsThen main_keep_failure(void *context, const EvalOutcome *outcome) {
    EvalOutcome *kept = context;
    *kept = *outcome;
    result_set_init(&kept->results);
    for (CettaCount i = 0u; i < outcome->results.len; i++)
        result_set_add(&kept->results, outcome->results.items[i]);
    return EVAL_TURNS_END;
}

/* The rules that are ready have their turns, each as a form of the program.
 * False where one has failed, and FAILED is what that form gave. */
static bool main_give_turns(CettaRuntimeSession *runtime, RunCli *run_cli,
                            Arena *eval_arena, Arena *persistent,
                            HashConsTable *hashcons, EvalOutcome *failed) {
    CettaEvalSession *session = &runtime->libraries.session;
    EvalTurnGiven given;
    session->test_verdict = run_cli ? run_cli_test_verdict : NULL;
    session->test_verdict_context = run_cli;
    while ((given = eval_waiting_turn(&runtime->space, &runtime->registry, eval_arena,
                                      persistent, main_keep_failure, failed)) ==
           EVAL_TURN_GIVEN)
        main_form_ends(runtime, eval_arena, hashcons);
    session->test_verdict = NULL;
    session->test_verdict_context = NULL;
    return given == EVAL_TURN_NONE;
}

/* Whether a language definition's manifest is a pipeline of stages: its root
 * is (gslt-language-pipeline-v1 ...). */
static bool main_langdef_manifest_is_pipeline(const char *path) {
    static const char root[] = "gslt-language-pipeline-v1";
    FILE *in = fopen(path, "rb");
    if (!in) return false;
    char text[256];
    size_t n = fread(text, 1, sizeof text - 1u, in);
    fclose(in);
    text[n] = '\0';
    size_t i = 0;
    for (;;) {
        while (i < n && (text[i] == ' ' || text[i] == '\t' || text[i] == '\r' || text[i] == '\n')) i++;
        if (i < n && text[i] == ';') { while (i < n && text[i] != '\n') i++; continue; }
        break;
    }
    if (i >= n || text[i] != '(') return false;
    i++;
    size_t len = strlen(root);
    return n - i >= len && memcmp(text + i, root, len) == 0 &&
           (i + len == n || strchr(" \t\r\n()", text[i + len]) != NULL);
}

#include "native/compiled_pipeline.h"

/* A language defined by a pipeline of stages runs with its stages' programs compiled when it is a
 * compiled language (native/compiled_pipeline.c), else on the PeTTa lane by
 * lib/language_pipeline.metta. */
static int main_run_language_pipeline(const char *argv0, const char *manifest_path,
                                      const char *source_path, const char *stage,
                                      int prog_argc, char *const *prog_argv) {
    int compiled = cetta_compiled_pipeline_run(manifest_path, source_path, stage,
                                               prog_argc, prog_argv);
    if (compiled >= 0) return compiled;
    char root[PATH_MAX], runner[PATH_MAX];
    if (!cetta_library_root_for_exec_path(argv0, root, sizeof root)) {
        fputs("error: cannot locate the CeTTa library for the language pipeline\n", stderr);
        return 1;
    }
    int written = snprintf(runner, sizeof runner, "%s/lib/language_pipeline.metta", root);
    if (written < 0 || (size_t)written >= sizeof runner) {
        fputs("error: language pipeline path is too long\n", stderr);
        return 1;
    }
    size_t extra = prog_argc > 0 && prog_argv ? (size_t)prog_argc + 1u : 0u;
    const char **args = malloc((11u + extra) * sizeof(*args));
    if (!args) {
        fputs("error: out of memory running language pipeline\n", stderr);
        return 1;
    }
    size_t k = 0;
    args[k++] = argv0;
    args[k++] = "--lang";
    args[k++] = "petta";
    args[k++] = "--no-results";
    args[k++] = runner;
    args[k++] = "--";   /* the manifest is data, not one more program */
    args[k++] = manifest_path;
    args[k++] = source_path;
    if (stage) args[k++] = stage;
    if (prog_argc > 0 && prog_argv) {
        args[k++] = "--";
        for (int i = 0; i < prog_argc; i++) args[k++] = prog_argv[i];
    }
    args[k] = NULL;
    fflush(stdout);
    fflush(stderr);
    execv("/proc/self/exe", (char *const *)args);
    execvp(argv0, (char *const *)args);
    fprintf(stderr, "error: cannot run the language pipeline: %s\n", strerror(errno));
    free(args);
    return 1;
}

static int main_run_langdef_source(const char *manifest_path,
                                   const char *filename,
                                   const char *inline_text,
                                   CettaLangDefProofExecutionV1 proof_execution,
                                   bool emit_runtime_stats) {
    Arena arena;
    SymbolTable symbol_table;
    VarInternTable var_intern_table;
    HashConsTable hashcons_table;
    CettaLangDefRunReceiptV1 receipt = {
        .status = CETTA_LANGDEF_RUN_V1_ERROR,
        .result = NULL,
    };
    char error[512] = {0};
    bool ok;
    int rc;

    arena_init(&arena);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    symbol_table_init(&symbol_table);
    symbol_table_init_builtins(&symbol_table, &g_builtin_syms);
    g_symbols = &symbol_table;
    var_intern_init(&var_intern_table);
    g_var_intern = &var_intern_table;
    hashcons_init(&hashcons_table);
    g_hashcons = &hashcons_table;
    arena_set_hashcons(&arena, &hashcons_table);

    if (emit_runtime_stats) {
        cetta_runtime_stats_reset();
        cetta_runtime_stats_enable();
    }
    ok = inline_text
        ? cetta_langdef_run_bytes_with_proof_execution_v1(
              manifest_path, (const uint8_t *)inline_text,
              strlen(inline_text), NULL, proof_execution,
              &arena, &receipt,
              error, sizeof(error))
        : cetta_langdef_run_file_with_proof_execution_v1(
              manifest_path, filename, proof_execution,
              &arena, &receipt,
              error, sizeof(error));
    if (!ok) {
        fprintf(stderr, "error: %s\n",
                error[0] ? error : "language-definition execution failed");
        rc = 1;
    } else {
        FILE *output =
            receipt.status == CETTA_LANGDEF_RUN_V1_ACCEPTED ||
                    receipt.status ==
                        CETTA_LANGDEF_RUN_V1_ACCEPTED_INCOMPLETE
            ? stdout : stderr;
        atom_print(receipt.result, output);
        fputc('\n', output);
        switch (receipt.status) {
        case CETTA_LANGDEF_RUN_V1_ACCEPTED:
        case CETTA_LANGDEF_RUN_V1_ACCEPTED_INCOMPLETE:
            rc = 0;
            break;
        case CETTA_LANGDEF_RUN_V1_REJECTED:
            rc = 2;
            break;
        case CETTA_LANGDEF_RUN_V1_INCOMPLETE:
            rc = 3;
            break;
        case CETTA_LANGDEF_RUN_V1_UNSUPPORTED:
            rc = 4;
            break;
        case CETTA_LANGDEF_RUN_V1_ERROR:
        default:
            rc = 1;
            break;
        }
    }
    if (emit_runtime_stats) {
        CettaRuntimeStats stats;
        cetta_runtime_stats_snapshot(&stats);
        cetta_runtime_stats_print(stderr, &stats);
    }

    g_hashcons = NULL;
    g_var_intern = NULL;
    g_symbols = NULL;
    hashcons_free(&hashcons_table);
    var_intern_free(&var_intern_table);
    symbol_table_free(&symbol_table);
    arena_free(&arena);
    return rc;
}

/* --syntax NAME for a MeTTa document: the program is read by a GSLT
 * presentation module in lib/presentation. CeTTa compiles that module's parser
 * (GLL/GLR) and the module's forms give each production its atom; this reading
 * runs as MeTTa in a child of this executable, which writes the standard text
 * of the atoms. The document is then read from that text as usual. */
static char *main_presentation_read(const char *presentation, const char *filename,
                                    const char *inline_text,
                                    char *error, size_t error_size) {
    char self[4096], dir[4096], lib[4200], reader[4300];
    ssize_t len = readlink("/proc/self/exe", self, sizeof(self) - 1);
    if (len <= 0) {
        snprintf(error, error_size, "cannot locate the cetta executable");
        return NULL;
    }
    self[len] = '\0';
    snprintf(dir, sizeof(dir), "%s", self);
    char *slash = strrchr(dir, '/');
    if (slash) *slash = '\0';
    snprintf(lib, sizeof(lib), "%s/lib/presentation", dir);
    snprintf(reader, sizeof(reader), "%s/read_presentation.metta", lib);
    if (access(reader, R_OK) != 0) {
        snprintf(lib, sizeof(lib), "%s/../lib/presentation", dir);
        snprintf(reader, sizeof(reader), "%s/read_presentation.metta", lib);
    }
    if (access(reader, R_OK) != 0) {
        snprintf(error, error_size, "no lib/presentation reader beside the cetta executable");
        return NULL;
    }
    /* The run-time reader takes a file. Supply one anonymous input for
     * the complete document, including all -e arguments. */
    FILE *input = NULL;
    if (inline_text) {
        input = tmpfile();
        if (!input || fputs(inline_text, input) == EOF || fseek(input, 0, SEEK_SET) != 0) {
            if (input) fclose(input);
            snprintf(error, error_size, "cannot supply text to the presentation reader");
            return NULL;
        }
        filename = "/dev/stdin";
    }
    int fds[2];
    if (pipe(fds) != 0) {
        if (input) fclose(input);
        snprintf(error, error_size, "cannot open a pipe for the presentation reader");
        return NULL;
    }
    pid_t pid = fork();
    if (pid < 0) {
        if (input) fclose(input);
        close(fds[0]);
        close(fds[1]);
        snprintf(error, error_size, "cannot start the presentation reader");
        return NULL;
    }
    if (pid == 0) {
        if (input && fileno(input) != STDIN_FILENO) {
            if (dup2(fileno(input), STDIN_FILENO) < 0) _exit(127);
            close(fileno(input));
        }
        dup2(fds[1], STDOUT_FILENO);
        close(fds[0]);
        close(fds[1]);
        execl(self, self, "--lang", "petta", "--profile", "extended", "--no-results",
              reader, lib, presentation, filename, (char *)NULL);
        _exit(127);
    }
    if (input) fclose(input);
    close(fds[1]);
    size_t cap = 65536, used = 0;
    char *text = malloc(cap);
    for (;;) {
        if (!text) break;
        if (cap - used < 4096) {
            char *grown = realloc(text, cap * 2);
            if (!grown) { free(text); text = NULL; break; }
            text = grown;
            cap *= 2;
        }
        ssize_t got = read(fds[0], text + used, cap - used - 1);
        if (got > 0) used += (size_t)got;
        else if (got < 0 && errno == EINTR) continue;
        else break;
    }
    close(fds[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    static const char marker[] = "; presentation ";
    if (!text) {
        snprintf(error, error_size, "out of memory reading the %s presentation", presentation);
        return NULL;
    }
    text[used] = '\0';
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
        strncmp(text, marker, sizeof(marker) - 1) != 0) {
        snprintf(error, error_size, "the %s presentation did not read %s", presentation, filename);
        free(text);
        return NULL;
    }
    return text;
}

/* Render the complete standard document before publishing any part of
 * it. Some other presentations can spell symbols that this reader
 * would interpret as variables, numbers or multiple atoms. */
static char *main_metta_document(TermUniverse *universe, const AtomId *ids, size_t count,
                                 const GSLTPresentationCommentV1 *comments, size_t n_comments) {
    char *text = NULL;
    size_t length = 0, next = 0;
    FILE *stream = cetta_open_memstream_v1(&text, &length, NULL);
    if (!stream) return NULL;
    Arena arena;
    arena_init(&arena);
    bool ok = true;
    for (size_t i = 0; i < count; ++i) {
        while (next < n_comments && comments[next].before <= i)
            gslt_presentation_v1_put_metta_comment(comments[next++].text, stream);
        bool run = i + 1 < count && tu_kind(universe, ids[i]) == ATOM_SYMBOL &&
                   tu_sym(universe, ids[i]) == g_builtin_syms.bang;
        if (run) ++i;
        const char *s = term_universe_atom_to_parseable_string(&arena, universe, ids[i]);
        if (!s) {
            ok = false;
            break;
        }
        /* !7 is one symbol. ! 7 is a directive with a numeric subject. */
        if (run) fputs(*s == '(' ? "!" : "! ", stream);
        fputs(s, stream);
        fputc('\n', stream);
    }
    while (next < n_comments)
        gslt_presentation_v1_put_metta_comment(comments[next++].text, stream);
    arena_free(&arena);
    if (fclose(stream) != 0 || !ok) {
        free(text);
        return NULL;
    }
    return text;
}

/* NAME[@MAJOR[.MINOR]] for --syntax and --print-syntax: the compiled
 * presentation NAME, which must read every text of the version asked for:
 * the same MAJOR and a MINOR at least as high (docs/presentations.txt).
 * NULL when NAME is no compiled presentation; *refused when it is one at a
 * version that does not read the texts asked for. */
static const GSLTPresentationTablesV1 *main_presentation_select(const char *spec, bool *refused) {
    char name[64];
    const char *at = strchr(spec, '@');
    size_t n = at ? (size_t)(at - spec) : strlen(spec);
    *refused = false;
    if (n == 0 || n >= sizeof name)
        return NULL;
    memcpy(name, spec, n);
    name[n] = '\0';
    /* the current version is registered first; earlier ones follow, frozen */
    const GSLTPresentationTablesV1 *t = gslt_presentation_v1_find(name);
    if (!t || !at)
        return t;
    char *end = NULL;
    unsigned long want_major = strtoul(at + 1, &end, 10), want_minor = 0;
    bool ok = end != at + 1;
    if (ok && *end == '.') {
        const char *minor = end + 1;
        want_minor = strtoul(minor, &end, 10);
        ok = end != minor;
    }
    ok = ok && *end == '\0';
    for (size_t i = 0; ok; i++) {
        const GSLTPresentationTablesV1 *v = gslt_presentation_v1_at(i);
        if (!v)
            break;
        if (strcmp(v->name, name) != 0)
            continue;
        unsigned long have_major = strtoul(v->version, &end, 10), have_minor = 0;
        if (*end == '.')
            have_minor = strtoul(end + 1, NULL, 10);
        if (want_major == have_major && want_minor <= have_minor)
            return v;
    }
    {
        char versions[256] = "";
        size_t used = 0;
        for (size_t i = 0;; i++) {
            const GSLTPresentationTablesV1 *v = gslt_presentation_v1_at(i);
            if (!v)
                break;
            if (strcmp(v->name, name) == 0 && used + strlen(v->version) + 3 < sizeof versions)
                used += (size_t)snprintf(versions + used, sizeof versions - used, "%s%s",
                                         used ? ", " : "", v->version);
        }
        fprintf(stderr, "error: this cetta has the %s presentation at versions %s, none of which reads "
                        "the texts of %s\n", t->name, versions, spec);
    }
    *refused = true;
    return NULL;
}


/* A physical document can retain the origin of the source it realizes.
 * The input ordinal names a code document, never a later script argument. */
typedef struct { const char **paths; size_t len; } MainSourceOrigins;
typedef enum {
    MAIN_SOURCE_ORIGIN_ADDED, MAIN_SOURCE_ORIGIN_INVALID, MAIN_SOURCE_ORIGIN_CAPACITY
} MainSourceOriginStatus;
static void main_source_origins_free(MainSourceOrigins *origins) {
    free(origins->paths);
}
static MainSourceOriginStatus main_source_origin_add(MainSourceOrigins *origins, int argc,
    const char *index, const char *path) {
    if (!index || !*index || *index == '-' || !path || !*path)
        return MAIN_SOURCE_ORIGIN_INVALID;
    char *end = NULL;
    errno = 0;
    unsigned long long ordinal = strtoull(index, &end, 10);
    if (errno || !end || *end || ordinal >= (unsigned long long)argc)
        return MAIN_SOURCE_ORIGIN_INVALID;
    if (!origins->paths) {
        origins->paths = calloc((size_t)argc, sizeof(*origins->paths));
        if (!origins->paths) return MAIN_SOURCE_ORIGIN_CAPACITY;
        origins->len = (size_t)argc;
    }
    origins->paths[(size_t)ordinal] = path;
    return MAIN_SOURCE_ORIGIN_ADDED;
}
static const char *main_source_origin(const MainSourceOrigins *origins,
    size_t ordinal, const char *physical) {
    return ordinal < origins->len && origins->paths[ordinal]
        ? origins->paths[ordinal] : physical;
}

#include "relay_repl.inc"

typedef struct { const char *name, *path; bool text, live, facts; } NamedInput;
static void free_named_inputs(NamedInput **inputs) { free(*inputs); }

const TcalcPlanner *cetta_tcalc_host_planner(void) {
    if (cetta_runtime_stats_is_enabled() || (cetta_kernel_stats_enabled && cetta_kernel_stats_enabled()))
        return NULL;
    return cetta_oslf_transform_default();
}

static int cetta_main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--oslf") == 0)
        return cetta_oslf_main(argc - 1, argv + 1);
    __attribute__((cleanup(main_source_origins_free))) MainSourceOrigins source_origins = {0};
    /* Frame identity diagnostics: a bound on live identities, to reach their
     * exhaustion without holding millions of them, and a refusal point, to
     * meet a refusal wherever one is minted. */
    {
        const char *limit = getenv("CETTA_DIAG_FRAME_IDENTITY_LIMIT");
        if (limit && *limit) {
            char *end = NULL;
            unsigned long count = strtoul(limit, &end, 10);
            if (end && *end == '\0' && count > 0ul && count <= UINT32_MAX)
                cetta_frame_identity_limit_handles((uint32_t)count);
        }
        const char *refuse = getenv("CETTA_DIAG_FRAME_IDENTITY_REFUSE_FROM");
        if (refuse && *refuse) {
            char *end = NULL;
            unsigned long long from = strtoull(refuse, &end, 10);
            if (end && *end == '\0' && from > 0ull)
                cetta_frame_identity_refuse_from((uint64_t)from);
        }
    }
    /* Install SIGSEGV handler on alternate stack so it works during stack overflow */
    {
        stack_t ss;
        ss.ss_sp = alt_stack_buf;
        ss.ss_size = sizeof(alt_stack_buf);
        ss.ss_flags = 0;
        sigaltstack(&ss, NULL);

        struct sigaction sa;
        sa.sa_handler = handle_sigsegv;
        sa.sa_flags = SA_ONSTACK;
        sigemptyset(&sa.sa_mask);
        sigaction(SIGSEGV, &sa, NULL);
    }

    const CettaProfile *profile = NULL;
    CettaCliEndpoint source_endpoint;
    CettaCliEndpoint target_endpoint;
    CettaCliEndpoint *current_endpoint = NULL;
    bool import_mode_overridden = false;
    CettaRelativeModulePolicy import_mode = CETTA_RELATIVE_MODULE_POLICY_CURRENT_DIR_ONLY;
    int petta_linked_import_override = -1;
    const char *filename = NULL;
    const char *inline_text = NULL;
    const char *presentation_syntax = NULL;
    /* --stage NAME: a pipeline language stops after its stage NAME */
    const char *pipeline_stage = NULL;
    /* the compiled presentation read, at the version asked for */
    const GSLTPresentationTablesV1 *presentation_tables = NULL;
    /* the run-time GLL route of a presentation (--syntax NAME-gll) */
    bool presentation_gll = false;
    /* --print-syntax NAME: print the document's atoms in a presentation */
    const char *print_syntax = NULL;
    const GSLTPresentationTablesV1 *print_tables = NULL;
    /* --check-looks: report data written where code runs, and calls
       written where data is held, in a presentation text; run nothing */
    bool check_looks = false;
    /* --print-tokens: every token of a presentation text, as its reader
       lexes it and resolves its layout; run nothing */
    bool print_tokens = false;
    char *inline_buf = NULL;
    size_t inline_len = 0;
    size_t inline_cap = 0;
    const char *script_path = NULL;
    int script_arg_start = -1;
    int prolog_arg_start = argc;
    int filename_arg_index = -1;
    int petta_file_arg_cursor = -1;
    int petta_file_arg_end = -1;
    bool compile_mode = false;
    bool repl_mode = false;
    const char *prolog_query = NULL;
    bool compile_stdlib_mode = false;
    const char *relay_vault_path = NULL;
    __attribute__((cleanup(free_named_inputs))) NamedInput *named_inputs = NULL;
    size_t named_count = 0;
    bool relay_writable = false;
    const char *run_report_path = NULL;
    const char *run_observation_path = NULL;
    bool run_contract = false;
    bool diagnostic_details = false;
    RunCli *run_cli = NULL;
    bool count_only = false;
    bool emit_runtime_stats = false;
    CettaLangDefProofExecutionV1 langdef_proof_execution =
        CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY;
    bool langdef_proof_execution_requested = false;
    bool emit_prime_need_trace = false;
    bool prime_need_trace_failed = false;
    const char *prime_rewrite_frontier = NULL;
    const char *prime_eval_residuals = NULL;
    const char *prime_held_text = NULL;
    bool eval_hashcons = false;
    bool list_profiles = false;
    bool kernel_selected = false;
    bool kernel_stats_requested = false;
    CettaKernelMode explicit_kernel = CETTA_KERNEL_C;
    bool translate_mode = false;
    uint32_t lang_occurrences = 0;
    bool prefer_rationals_cli = false;
    bool curried_arrows_cli = false;
    int fuel_override = -1;
    bool fuel_override_requested = false;
    uint32_t hol_max_depth = 0;
    uint32_t num_threads = 1u;
    bool num_threads_requested = false;
    size_t value_bytes = 0;
    bool oslf_schedule = false, oslf_reference = false;
    uint32_t rho_reduction_limit = CETTA_RHOCALC_DEFAULT_REDUCTION_LIMIT;
    bool rho_reduction_limit_requested = false;
    RunSchedule rho_scheduler = RUN_SCHEDULE_CANONICAL;
    bool rho_scheduler_requested = false;
    uint64_t mm2_step_limit = CETTA_MM2_DEFAULT_RUN_STEPS;
    SpaceEngine space_engine = SPACE_ENGINE_NATIVE;
    bool space_engine_requested = false;
    CettaGsltRealization gslt_realization =
        CETTA_GSLT_REALIZATION_COMPILED_WORKLIST;
    bool gslt_realization_requested = false;
    const char *name_supply_mode = NULL;
    const char *name_supply_seed = NULL;
    const char *lean_root_name = NULL;
    const char *lean_emit_mmb = NULL, *lean_check_mmb = NULL, *lean_emit_leanb = NULL;
    bool lean_explain = false;
    bool mm2_steps_requested = false;

    /* PeTTa is the most widely used dialect: a program names another. */
    endpoint_init(&source_endpoint, "petta");
    endpoint_init(&target_endpoint, NULL);
    current_endpoint = &source_endpoint;

    for (int i = 1; i < argc; i++) {
        /* An informational exit cannot bypass validation of a preceding
         * invalid budget. Zero-work execution belongs to an AI host. */
        if (fuel_override_requested && fuel_override == 0 &&
            (!strcmp(argv[i], "--help") || !strcmp(argv[i], "-h") ||
             !strcmp(argv[i], "--version") || !strcmp(argv[i], "-v") ||
             !strcmp(argv[i], "--list-languages") ||
             !strcmp(argv[i], "--list-space-engines") ||
             !strcmp(argv[i], "--list-space-match-backends") ||
             !strcmp(argv[i], "--list-profiles"))) {
            fputs("error: invalid fuel '0'\n", stderr);
            return 2;
        }
        if (strcmp(argv[i], "--source-origin") == 0) {
            MainSourceOriginStatus added = argc - i <= 2 ? MAIN_SOURCE_ORIGIN_INVALID
                : main_source_origin_add(&source_origins, argc, argv[i + 1], argv[i + 2]);
            if (added != MAIN_SOURCE_ORIGIN_ADDED) {
                fprintf(stderr, added == MAIN_SOURCE_ORIGIN_CAPACITY
                    ? "error: could not allocate source origin metadata\n"
                    : "error: --source-origin expects a document index and an origin\n");
                free(inline_buf);
                return added == MAIN_SOURCE_ORIGIN_CAPACITY ? 1 : 2;
            }
            i += 2;
            continue;
        }
        if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            print_usage(stdout);
            return 0;
        }
        if (strcmp(argv[i], "--version") == 0 || strcmp(argv[i], "-v") == 0) {
            print_version(stdout);
            return 0;
        }
        if (strcmp(argv[i], "--list-languages") == 0) {
            cetta_language_print_inventory(stdout);
            return 0;
        }
        if (strcmp(argv[i], "--list-space-engines") == 0 ||
            strcmp(argv[i], "--list-space-match-backends") == 0) {
            space_match_backend_print_inventory(stdout);
            return 0;
        }
        if (strcmp(argv[i], "--kernel") == 0 || strncmp(argv[i], "--kernel=", 9u) == 0) {
            const char *name = argv[i] + 9;
            if (strcmp(argv[i], "--kernel") == 0) {
                if (++i >= argc) { fputs("error: --kernel needs c, x86 or hybrid\n", stderr); return 2; }
                name = argv[i];
            }
            CettaKernelMode mode;
            char why[256] = {0};
            if (!cetta_kernel_mode(name, &mode)) {
                fprintf(stderr, "error: kernel '%s': expected c, x86 or hybrid\n", name);
                return 2;
            }
            if (kernel_selected && explicit_kernel != mode) {
                fputs("error: conflicting explicit kernel selections\n", stderr);
                return 2;
            }
            if (!cetta_kernel_select(mode, why, sizeof why)) {
                fprintf(stderr, "error: kernel '%s': %s\n", name, why);
                return 2;
            }
            kernel_selected = true;
            explicit_kernel = mode;
            continue;
        }
        if (strcmp(argv[i], "--check") == 0 || strncmp(argv[i], "--check=", 8u) == 0) {
            const char *spec = argv[i] + 8;
            if (strcmp(argv[i], "--check") == 0) {
                if (++i >= argc) { fputs("error: --check needs a specification, such as checked or tcalc.shortcuts=reference\n", stderr); return 2; }
                spec = argv[i];
            }
            if (!cetta_check_configure(spec, "--check", stderr)) return 2;
            continue;
        }
        if (strncmp(argv[i], "--name-s", 8u) == 0 &&
            (strcmp(argv[i], "--name-supply") == 0 ||
             strncmp(argv[i], "--name-supply=", 14u) == 0 ||
             strcmp(argv[i], "--name-seed") == 0 ||
             strncmp(argv[i], "--name-seed=", 12u) == 0)) {
            bool supply = strncmp(argv[i], "--name-supply", 13u) == 0;
            size_t option_length = supply ? 13u : 11u;
            const char *value = argv[i] + option_length;
            if (*value == '=') {
                value++;
            } else {
                if (++i >= argc) {
                    fputs(supply
                              ? "error: --name-supply needs counter or unforgeable\n"
                              : "error: --name-seed needs 1 to 32 hexadecimal digits\n",
                          stderr);
                    free(inline_buf);
                    return 2;
                }
                value = argv[i];
            }
            if (supply)
                name_supply_mode = value;
            else
                name_supply_seed = value;
            continue;
        }
        if (strcmp(argv[i], "--kernel-stats") == 0) {
            if (!kernel_stats_requested) {
                cetta_kernel_enable_stats();
                if (atexit(cetta_kernel_print_stats) != 0) return 1;
                kernel_stats_requested = true;
            }
            continue;
        }
        if (strcmp(argv[i], "--list-profiles") == 0) {
            list_profiles = true;
            continue;
        }
        if (strcmp(argv[i], "--query") == 0) {
            if (++i >= argc || prolog_query) {
                fputs("error: --query takes a single Prolog goal\n", stderr);
                free(inline_buf);
                return 2;
            }
            prolog_query = argv[i];
            continue;
        }
        if (strcmp(argv[i], "--repl") == 0) {
            repl_mode = true;
            continue;
        }
        if (strcmp(argv[i], "--translate") == 0 || strcmp(argv[i], "-t") == 0) {
            translate_mode = true;
            continue;
        }
        if (strcmp(argv[i], "--compile") == 0) {
            compile_mode = true;
            continue;
        }
        if (strcmp(argv[i], "--compile-stdlib") == 0) {
            compile_stdlib_mode = true;
            continue;
        }
        if (!strcmp(argv[i], "--space-file") ||
            !strcmp(argv[i], "--relay-input") || !strcmp(argv[i], "--relay-text") ||
            !strcmp(argv[i], "--relay-fs")) {
            const char *name = i + 2 < argc ? argv[i+1] : NULL;
            if (!name || !*name || !argv[i+2][0] || !strcmp(name, "self") ||
                (!strcmp(name, "vault") && strcmp(argv[i], "--space-file")) ||
                strspn(name,
                    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-") != strlen(name)) {
                fprintf(stderr, "error: %s needs a fresh NAME and a readable FILE\n", argv[i]);
                free(inline_buf);
                return 2;
            }
            for (size_t j = 0; j < named_count; ++j) {
                if (!strcmp(named_inputs[j].name, name)) {
                    fputs(!strcmp(argv[i], "--space-file")
                        ? "error: duplicate space name\n" : "error: duplicate Relay input name\n", stderr);
                    free(inline_buf);
                    return 2;
                }
            }
            if (!named_inputs) named_inputs = calloc((size_t)argc, sizeof *named_inputs);
            if (!named_inputs) { free(inline_buf); return 1; }
            named_inputs[named_count++] = (NamedInput){name, argv[i+2],
                .text = !strcmp(argv[i], "--relay-text"), .live = !strcmp(argv[i], "--relay-fs"),
                .facts = !strcmp(argv[i], "--space-file")};
            i += 2;
            continue;
        }
        if (!strcmp(argv[i], "--relay-vault") || !strcmp(argv[i], "--relay-vault-ro")) {
            if (relay_vault_path || i + 1 >= argc || !argv[i+1][0]) {
                fputs("error: supply exactly one Relay vault directory\n", stderr);
                free(inline_buf);
                return 2;
            }
            relay_writable = !strcmp(argv[i], "--relay-vault");
            relay_vault_path = argv[++i];
            continue;
        }
        if (strcmp(argv[i], "--run-report") == 0) {
            if (++i >= argc) { fputs("error: --run-report requires a path\n", stderr); return 1; }
            run_report_path = argv[i];
            continue;
        }
        if (strcmp(argv[i], "--run-observation") == 0) {
            if (++i >= argc) { fputs("error: --run-observation requires a path\n", stderr); return 1; }
            run_observation_path = argv[i];
            continue;
        }
        if (strcmp(argv[i], "--diagnostic-details") == 0) {
            diagnostic_details = true;
            continue;
        }
        if (strcmp(argv[i], "--run-contract") == 0) {
            run_contract = true;
            continue;
        }
        if (strcmp(argv[i], "--count-only") == 0) {
            count_only = true;
            continue;
        }
        if (strcmp(argv[i], "--durable-admin") == 0) {
            g_durable_admin = true;
            continue;
        }
        if (strcmp(argv[i], "--quiet") == 0) {
            g_quiet_results = true;
            continue;
        }
        if (strcmp(argv[i], "--no-results") == 0) {
            g_no_results = true;
            continue;
        }
        if (strcmp(argv[i], "--print-hard-keywords") == 0) {
            /* keyword-spelled symbols always backquoted, as the run-time
               route reads them */
            gslt_presentation_v1_set_soft_keywords(false);
            continue;
        }
        if (strcmp(argv[i], "--presentations") == 0) {
            /* the compiled presentations: name, version, certificate */
            for (size_t k = 0; gslt_presentation_v1_at(k); k++) {
                const GSLTPresentationTablesV1 *t = gslt_presentation_v1_at(k);
                printf("%s %s %s; %s\n", t->name, t->version, t->source_digest, t->certificate);
            }
            return 0;
        }
        if (strcmp(argv[i], "--print-syntax") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            print_syntax = argv[++i];
            if (strcmp(print_syntax, "metta") != 0 && strcmp(print_syntax, "atoms") != 0) {
                bool refused = false;
                const GSLTPresentationTablesV1 *chosen = main_presentation_select(print_syntax, &refused);
                if (refused)
                    return 2;
                if (!chosen) {
                    fprintf(stderr, "error: unknown presentation '%s' (compiled: metta, atoms, %s)\n",
                            print_syntax, gslt_presentation_v1_names());
                    return 2;
                }
                print_syntax = chosen->name;
                print_tables = chosen;
            }
            continue;
        }
        if (strcmp(argv[i], "--check-looks") == 0) {
            check_looks = true;
            continue;
        }
        if (strcmp(argv[i], "--print-tokens") == 0) {
            print_tokens = true;
            continue;
        }
        if (strcmp(argv[i], "--emit-runtime-stats") == 0) {
            emit_runtime_stats = true;
            continue;
        }
        if (strcmp(argv[i], "--stage") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            pipeline_stage = argv[++i];
            continue;
        }
        if (strcmp(argv[i], "--langdef-proof-backend") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *value = argv[++i];
            if (strcmp(value, "authority") == 0) {
                langdef_proof_execution =
                    CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY;
#if CETTA_BUILD_WITH_LANGDEF_DIAGNOSTIC_BACKENDS
            } else if (strcmp(
                           value, "frame-cache-diagnostic-v1") == 0) {
                langdef_proof_execution =
                    CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC;
#endif
            } else if (strcmp(
                           value, "generated-relational-audit-v1") == 0) {
                langdef_proof_execution =
                    CETTA_LANGDEF_PROOF_EXECUTION_V1_GENERATED_RELATIONAL_AUDIT;
            } else {
                fprintf(stderr,
                        "error: unknown langdef proof backend '%s'\n",
                        value);
                return 2;
            }
            langdef_proof_execution_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--emit-prime-need-trace") == 0) {
            emit_prime_need_trace = true;
            continue;
        }
        if (strcmp(argv[i], "--oracle-audit") == 0) {
            prime_arith_oracle_set_audit(true);
            continue;
        }
        if (strcmp(argv[i], "--oracle-residues") == 0) {
            prime_arith_oracle_set_residues(true);
            continue;
        }
        if (strcmp(argv[i], "--prime-rewrite-frontier") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *value = argv[++i];
            if (strcmp(value, "monolithic") != 0 &&
                strcmp(value, "candidate-local") != 0 &&
                strcmp(value, "demand-cohort") != 0) {
                fprintf(stderr,
                        "error: invalid Prime rewrite frontier '%s'\n",
                        value);
                return 2;
            }
            prime_rewrite_frontier = value;
            continue;
        }
        if (strcmp(argv[i], "--prime-eval-residuals") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *value = argv[++i];
            if (strcmp(value, "answered") != 0 &&
                strcmp(value, "completed") != 0 &&
                strcmp(value, "carried") != 0) {
                fprintf(stderr,
                        "error: invalid Prime eval residuals '%s'\n",
                        value);
                return 2;
            }
            prime_eval_residuals = value;
            continue;
        }
        if (strcmp(argv[i], "--prime-held-text") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *value = argv[++i];
            if (strcmp(value, "runs") != 0 &&
                strcmp(value, "stays") != 0) {
                fprintf(stderr,
                        "error: invalid Prime held text reading '%s'\n",
                        value);
                return 2;
            }
            prime_held_text = value;
            continue;
        }
        if (strcmp(argv[i], "--eval-hashcons") == 0) {
            eval_hashcons = true;
            continue;
        }
        if (strcmp(argv[i], "--pretty-vars") == 0) {
            g_display_vars_mode = CETTA_DISPLAY_VARS_PRETTY;
            continue;
        }
        if (strcmp(argv[i], "--raw-vars") == 0) {
            g_display_vars_mode = CETTA_DISPLAY_VARS_RAW;
            continue;
        }
        if (strcmp(argv[i], "--pretty-namespaces") == 0) {
            g_display_namespaces_mode = CETTA_DISPLAY_NAMESPACES_PRETTY;
            continue;
        }
        if (strcmp(argv[i], "--raw-namespaces") == 0) {
            g_display_namespaces_mode = CETTA_DISPLAY_NAMESPACES_RAW;
            continue;
        }
        if (strcmp(argv[i], "--prefer-rationals") == 0) {
            prefer_rationals_cli = true;
            continue;
        }
        if (strcmp(argv[i], "--curried-arrows") == 0) {
            curried_arrows_cli = true;
            continue;
        }
        if (strcmp(argv[i], "--fuel") == 0) {
            char *endp = NULL;
            long parsed;
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            parsed = strtol(argv[++i], &endp, 10);
            if (!endp || *endp != '\0' ||
                (parsed != -1 &&
                 (parsed < 0 || parsed > 100000000L))) {
                fprintf(stderr, "error: invalid fuel '%s'\n", argv[i]);
                return 2;
            }
            fuel_override = (int)parsed;
            fuel_override_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--value-bytes") == 0) {
            if (i + 1 >= argc) { print_usage(stderr); return 2; }
            const char *value = argv[++i]; char *endp = NULL;
            errno = 0;
            unsigned long long parsed = strtoull(value, &endp, 10);
            if (!*value || strspn(value, "0123456789") != strlen(value) ||
                errno || !endp || *endp || parsed < 4 || parsed > INT64_MAX || parsed > SIZE_MAX) {
                fprintf(stderr, "error: invalid portable-value byte allowance '%s'\n", value);
                return 2;
            }
            value_bytes = (size_t)parsed;
            continue;
        }
        if (strcmp(argv[i], "--hol-max-depth") == 0) {
            if (i + 1 >= argc) { print_usage(stderr); return 1; }
            const char *value = argv[++i];
            char *end;
            errno = 0;
            unsigned long long parsed = strtoull(value, &end, 10);
            if (!isdigit((unsigned char)value[0]) || *end != '\0' ||
                errno == ERANGE || parsed == 0 || parsed > UINT32_MAX) {
                fprintf(stderr, "error: invalid HOL term depth '%s'\n", value);
                return 2;
            }
            hol_max_depth = (uint32_t)parsed;
            continue;
        }
        if (strcmp(argv[i], "--oslf-schedule") == 0 || strcmp(argv[i], "--no-oslf-schedule") == 0) {
            if (strcmp(argv[i], "--oslf-schedule") == 0) oslf_schedule = true;
            else oslf_reference = true;
            if (oslf_schedule && oslf_reference) {
                fputs("error: conflicting Transform schedule choices\n", stderr);
                free(inline_buf);
                return 2;
            }
            continue;
        }
        if (strcmp(argv[i], "--num-threads") == 0 || strcmp(argv[i], "-j") == 0) {
            char *endp = NULL;
            unsigned long long parsed;
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            parsed = strtoull(argv[++i], &endp, 10);
            if (!endp || *endp != '\0' || parsed > 1024ULL) {
                fprintf(stderr, "error: invalid thread count '%s'\n", argv[i]);
                return 2;
            }
            num_threads = (uint32_t)parsed;
            num_threads_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--rho-reduction-limit") == 0) {
            char *endp = NULL;
            unsigned long long parsed;
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            parsed = strtoull(argv[++i], &endp, 10);
            if (!endp || *endp != '\0' || parsed == 0 ||
                parsed > 100000000ULL) {
                fprintf(stderr, "error: invalid rhocalc reduction limit '%s'\n", argv[i]);
                return 2;
            }
            rho_reduction_limit = (uint32_t)parsed;
            rho_reduction_limit_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--rho-scheduler") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            if (!rho_scheduler_policy_from_name(argv[++i], &rho_scheduler)) {
                fprintf(stderr, "error: unknown rho scheduler '%s'\n", argv[i]);
                return 2;
            }
            rho_scheduler_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--steps") == 0) {
            char *endp = NULL;
            unsigned long long parsed;
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            parsed = strtoull(argv[++i], &endp, 10);
            if (!endp || *endp != '\0') {
                fprintf(stderr, "error: invalid MM2 step count '%s'\n", argv[i]);
                return 2;
            }
            mm2_step_limit = (uint64_t)parsed;
            mm2_steps_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--emit-mmb") == 0 || strcmp(argv[i], "--check-mmb") == 0) {
            if (i + 1 == argc || lean_emit_mmb || lean_check_mmb) {
                fputs("error: select --emit-mmb FILE.mmb or --check-mmb FILE.mmb once\n", stderr);
                return 2;
            }
            if (!strcmp(argv[i], "--emit-mmb")) lean_emit_mmb = argv[++i];
            else lean_check_mmb = argv[++i];
            continue;
        }
        if (strcmp(argv[i], "--emit-leanb") == 0) {
            if (i + 1 == argc || lean_emit_leanb) {
                fputs("error: select --emit-leanb FILE.leanb once\n", stderr);
                return 2;
            }
            lean_emit_leanb = argv[++i];
            continue;
        }
        if (strcmp(argv[i], "--explain") == 0) {
            lean_explain = true;
            continue;
        }
        if (strcmp(argv[i], "--root") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            lean_root_name = argv[++i];
            continue;
        }
        if (strcmp(argv[i], "--space-engine") == 0 ||
            strcmp(argv[i], "--space-match-backend") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            if (!space_match_backend_kind_from_name(argv[++i], &space_engine)) {
                fprintf(stderr, "error: unknown space engine '%s'\n", argv[i]);
                space_match_backend_print_inventory(stderr);
                return 2;
            }
            space_engine_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--gslt-realization") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            if (!cetta_gslt_realization_parse(
                    argv[++i], &gslt_realization)) {
                fprintf(stderr, "error: unknown GSLT realization '%s'\n",
                        argv[i]);
                return 2;
            }
            gslt_realization_requested = true;
            continue;
        }
        if (strcmp(argv[i], "--lang") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            if (translate_mode && lang_occurrences >= 1) {
                target_endpoint.lang_name = argv[++i];
                current_endpoint = &target_endpoint;
            } else {
                source_endpoint.lang_name = argv[++i];
                current_endpoint = &source_endpoint;
            }
            lang_occurrences++;
            if (translate_mode && lang_occurrences > 2) {
                fprintf(stderr, "error: --translate accepts at most two --lang endpoints\n");
                return 2;
            }
            if (!translate_mode && lang_occurrences > 1) {
                fprintf(stderr, "error: repeated --lang requires --translate\n");
                return 2;
            }
            /* Dedukti's kernel reads its own options and any number of files. */
            const CettaLanguageSpec *named = translate_mode ? NULL : cetta_language_lookup(argv[i]);
            if (named && named->id == CETTA_LANGUAGE_DEDUKTI && i + 1 < argc) {
                filename_arg_index = ++i;
                filename = script_path = argv[i];
                break;
            }
            continue;
        }
        if (strcmp(argv[i], "--syntax") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            {
                bool refused = false;
                const GSLTPresentationTablesV1 *chosen = main_presentation_select(argv[i + 1], &refused);
                if (refused)
                    return 2;
                if (chosen) {
                    presentation_syntax = chosen->name;
                    presentation_tables = chosen;
                    presentation_gll = false;
                    i++;
                    continue;
                }
            }
            if (!strcmp(argv[i + 1], "atoms")) {
                presentation_syntax = argv[++i];
                presentation_tables = NULL;
                presentation_gll = false;
                continue;
            }
            if (strcmp(argv[i + 1], "cstyle-gll") == 0 || strcmp(argv[i + 1], "indent-gll") == 0) {
                presentation_syntax = argv[i + 1][0] == 'c' ? "cstyle" : "indent";
                presentation_gll = true;
                i++;
                continue;
            }
            if (!cetta_syntax_from_name(argv[++i], &current_endpoint->syntax)) {
                fprintf(stderr, "error: unknown syntax '%s'\n", argv[i]);
                return 2;
            }
            continue;
        }
        if (strcmp(argv[i], "--profile") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *requested = argv[++i];
            const char *previous = current_endpoint->profile_name;
            if ((current_endpoint->ai_profile && strcmp(requested, "ai") &&
                    strcmp(requested, "extended")) ||
                (!strcmp(requested, "ai") && previous &&
                    strcmp(previous, "ai") && strcmp(previous, "extended"))) {
                fputs("error: ai currently composes with the default or extended profile\n", stderr);
                free(inline_buf);
                return 2;
            }
            current_endpoint->profile_name = requested;
            if (!strcmp(current_endpoint->profile_name, "ai"))
                current_endpoint->ai_profile = true;
            continue;
        }
        if (strcmp(argv[i], "--import-mode") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            if (!cetta_relative_module_policy_from_name(argv[++i], &import_mode)) {
                fprintf(stderr, "error: unknown import mode '%s'\n", argv[i]);
                return 2;
            }
            import_mode_overridden = true;
            continue;
        }
        if (strcmp(argv[i], "--petta-linked-import") == 0) {
            petta_linked_import_override = 1;
            continue;
        }
        if (strcmp(argv[i], "--no-petta-linked-import") == 0) {
            petta_linked_import_override = 0;
            continue;
        }
        if (strcmp(argv[i], "-e") == 0 || strcmp(argv[i], "--expr") == 0) {
            if (i + 1 >= argc) {
                print_usage(stderr);
                return 1;
            }
            const char *arg = argv[++i];
            size_t arg_len = strlen(arg);
            size_t needed = inline_len + (inline_len > 0 ? 1 : 0) + arg_len + 1;
            if (needed > inline_cap) {
                inline_cap = needed > inline_cap * 2 ? needed : inline_cap * 2;
                inline_buf = realloc(inline_buf, inline_cap);
            }
            /* The presentation can be selected after the expressions. */
            if (inline_len > 0) inline_buf[inline_len++] = '\0';
            memcpy(inline_buf + inline_len, arg, arg_len);
            inline_len += arg_len;
            inline_buf[inline_len] = '\0';
            script_path = "<expr>";
            script_arg_start = i + 1;
            continue;
        }
        if (strcmp(argv[i], "--") == 0) {
            if (inline_buf) {
                script_arg_start = i + 1;
                prolog_arg_start = i + 1;
                break;
            }
            if (i + 1 >= argc) {
                fputs("error: expected a source filename after --\n", stderr);
                free(inline_buf);
                return 2;
            }
            filename = argv[++i];
            filename_arg_index = i;
            script_path = filename;
            script_arg_start = i + 1;
            break;
        }
        /* Megalodon's option parser owns signature imports and axiom
         * policy. Keep their order, including repeated -I arguments. */
        const CettaLanguageSpec *input = cetta_language_lookup(source_endpoint.lang_name);
        if (input && input->id == CETTA_LANGUAGE_MEGALODON) {
            filename_arg_index = i;
            filename = script_path = argv[i];
            break;
        }
        if (argv[i][0] == '-' && argv[i][1] != '\0') {
            fprintf(stderr, "error: unknown option '%s'; use --help for usage\n", argv[i]);
            free(inline_buf);
            return 2;
        }
        if (!filename) {
            filename = argv[i];
            filename_arg_index = i;
            script_path = filename;
            script_arg_start = i + 1;
            break;
        }
    }

    if (inline_buf) {
        bool layout = presentation_tables ? presentation_tables->has_layout :
            presentation_gll && !strcmp(presentation_syntax, "indent");
        for (size_t j = 0; j < inline_len; ++j)
            if (!inline_buf[j]) inline_buf[j] = layout ? '\n' : ' ';
        inline_text = inline_buf;
    }

    /* Name options, and the variable that selects the mode, take effect
       before any name is drawn, and a bad value stops the run here, so no
       draw can meet one.  Without them names are counted, which the first
       draw sets up: a run that draws none pays one look at the
       environment. */
    if (name_supply_mode || name_supply_seed || getenv("CETTA_NAME_SUPPLY")) {
        char name_supply_error[256];
        if (!cetta_name_supply_configure(name_supply_mode, name_supply_seed,
                                         name_supply_error,
                                         sizeof(name_supply_error))) {
            fprintf(stderr, "error: %s\n", name_supply_error);
            free(inline_buf);
            return 2;
        }
    }

    const CettaLanguageSpec *requested_language = cetta_language_lookup(source_endpoint.lang_name);
    bool prolog_mode = requested_language && requested_language->id == CETTA_LANGUAGE_PROLOG;
    if (prolog_query && !prolog_mode) {
        fputs("error: --query requires --lang prolog\n", stderr);
        free(inline_buf);
        return 2;
    }
    if (repl_mode && !prolog_mode) {
        if (filename || inline_text || translate_mode || compile_mode || compile_stdlib_mode) {
            fputs("error: --repl requires an interactive document session without another source\n",stderr);
            free(inline_buf);return 2;
        }
        const CettaLanguageSpec *requested = cetta_language_lookup(source_endpoint.lang_name);
        if (requested && requested->id == CETTA_LANGUAGE_RELAY) {
            if (print_syntax || print_tokens || check_looks || presentation_gll) {
                fputs("error: --repl requires an execution reader\n", stderr);
                return 2;
            }
            inline_text = "";
        } else {
            if (!source_endpoint.profile_name) source_endpoint.profile_name="extended";
            inline_text="!(import! &self lang)\n!(lang:repl)\n";
            g_no_results=true;
        }
    }

    if (translate_mode && !target_endpoint.lang_name) {
        target_endpoint = source_endpoint;
    }
    if (fuel_override_requested && fuel_override == 0 &&
        strcmp(source_endpoint.lang_name, "ai") && !source_endpoint.ai_profile) {
        fputs("error: invalid fuel '0'\n", stderr);
        free(inline_buf);
        return 2;
    }
    if (!endpoint_resolve(&source_endpoint, "source", argv[0])) {
        free(inline_buf);
        return 2;
    }
    const CettaLanguageSpec *lang = source_endpoint.lang;
    if ((oslf_schedule || oslf_reference) && (!lang || lang->id != CETTA_LANGUAGE_TCALC)) {
        fprintf(stderr, "error: %s requires --lang tcalc\n",
                oslf_schedule ? "--oslf-schedule" : "--no-oslf-schedule");
        free(inline_buf);
        return 2;
    }
    for (size_t j = 0; j < named_count; ++j) {
        if (named_inputs[j].facts) {
            if (lang->id == CETTA_LANGUAGE_PETTA || lang->id == CETTA_LANGUAGE_HE) continue;
            fputs("error: --space-file requires --lang petta or he\n", stderr);
        } else {
            if (lang->id == CETTA_LANGUAGE_RELAY) continue;
            fputs("error: document grants require --lang relay\n", stderr);
        }
        free(inline_buf);
        return 2;
    }
    if (relay_vault_path && lang->id != CETTA_LANGUAGE_RELAY) {
        fputs("error: a Relay vault requires --lang relay\n", stderr);
        free(inline_buf);
        return 2;
    }
    if (translate_mode &&
        !endpoint_resolve(&target_endpoint, "target", argv[0])) {
        free(inline_buf);
        return 2;
    }
    if (translate_mode && target_endpoint.langdef_manifest_path[0]) {
        fprintf(stderr,
                "error: language-definition endpoints do not support translation yet\n");
        free(inline_buf);
        return 2;
    }

    if (diagnostic_details && !run_contract && !run_report_path && !run_observation_path) {
        fputs("error: --diagnostic-details requires --run-report or --run-contract\n", stderr);
        free(inline_buf); return 1;
    }
    if ((run_contract || run_report_path || run_observation_path) &&
        (translate_mode || compile_mode || compile_stdlib_mode ||
         source_endpoint.langdef_manifest_path[0] ||
         (source_endpoint.lang && source_endpoint.lang->id != CETTA_LANGUAGE_HE &&
          source_endpoint.lang->id != CETTA_LANGUAGE_PETTA))) {
        fputs("error: run reporting requires direct document execution\n", stderr);
        free(inline_buf); return 1;
    }
    if (run_contract || run_report_path || run_observation_path) {
        int parent_status = 1;
        if (!cetta_run_guard_launch(run_report_path, &parent_status)) {
            free(inline_buf);
            return parent_status;
        }
    }
    if (source_endpoint.langdef_manifest_path[0]) {
        bool unsupported_option =
            translate_mode || compile_mode || compile_stdlib_mode ||
            list_profiles || source_endpoint.syntax != CETTA_SYNTAX_AUTO ||
            import_mode_overridden ||
            emit_prime_need_trace || prime_rewrite_frontier ||
            prime_eval_residuals || prime_held_text ||
            prefer_rationals_cli || curried_arrows_cli || eval_hashcons ||
            fuel_override_requested ||
            num_threads_requested || value_bytes || hol_max_depth || rho_reduction_limit_requested ||
            rho_scheduler_requested ||
            mm2_step_limit != CETTA_MM2_DEFAULT_RUN_STEPS ||
            space_engine != SPACE_ENGINE_NATIVE;
        if (unsupported_option) {
            fprintf(stderr,
                    "error: selected language definition supports direct source execution only\n");
            free(inline_buf);
            return 2;
        }
        if (!filename && !inline_text) {
            print_usage(stderr);
            free(inline_buf);
            return 1;
        }
        if (main_langdef_manifest_is_pipeline(source_endpoint.langdef_manifest_path)) {
            if (!filename) {
                fputs("error: a pipeline language reads its source from a file\n", stderr);
                free(inline_buf);
                return 2;
            }
            free(inline_buf);
            int prog_argc = (script_arg_start >= 0 && script_arg_start < argc)
                ? (argc - script_arg_start) : 0;
            char *const *prog_argv = prog_argc > 0 ? (argv + script_arg_start) : NULL;
            return main_run_language_pipeline(argv[0], source_endpoint.langdef_manifest_path,
                                              filename, pipeline_stage, prog_argc, prog_argv);
        }
        if (pipeline_stage) {
            fputs("error: --stage selects a stage of a pipeline language\n", stderr);
            free(inline_buf);
            return 2;
        }
        int langdef_rc = main_run_langdef_source(
            source_endpoint.langdef_manifest_path,
            filename, inline_text, langdef_proof_execution,
            emit_runtime_stats);
        free(inline_buf);
        return langdef_rc;
    }

    if (langdef_proof_execution_requested) {
        fprintf(stderr,
                "error: --langdef-proof-backend requires a loaded language definition\n");
        free(inline_buf);
        return 2;
    }

    bool ai_dialect = lang->id == CETTA_LANGUAGE_AI;
    if (ai_dialect)
        lang = cetta_language_from_id(CETTA_LANGUAGE_PETTA);
    if (hol_max_depth && (!lang || lang->id != CETTA_LANGUAGE_HOL_LIGHT)) {
        fputs("error: --hol-max-depth requires --lang hol-light\n", stderr);
        free(inline_buf);
        return 2;
    }
    profile = source_endpoint.profile;
    if (fuel_override_requested && fuel_override == 0 && !ai_dialect &&
        !(profile && (profile->id == CETTA_PROFILE_PETTA_AI ||
                      profile->id == CETTA_PROFILE_HE_AI))) {
        fputs("error: invalid fuel '0'\n", stderr);
        free(inline_buf);
        return 2;
    }
    if (lang->id == CETTA_LANGUAGE_PETTA && filename && !inline_text) {
        petta_file_arg_cursor = filename_arg_index;
        petta_file_arg_end = filename_arg_index + 1;
        while (petta_file_arg_end < argc &&
               path_has_suffix(argv[petta_file_arg_end], ".metta")) {
            petta_file_arg_end++;
        }
        script_arg_start = petta_file_arg_end;
    }

    size_t origin_documents = filename ?
        (petta_file_arg_cursor >= 0 ? (size_t)(petta_file_arg_end - filename_arg_index) : 1u) : 0u;
    for (size_t ordinal = origin_documents; ordinal < source_origins.len; ++ordinal) {
        if (source_origins.paths[ordinal]) {
            fprintf(stderr, "error: source origin index %zu has no input document\n", ordinal);
            free(inline_buf);
            return 2;
        }
    }
    script_path = main_source_origin(&source_origins, 0u, script_path);
    if (gslt_realization_requested &&
        !cetta_language_uses_embedded_gslt(source_endpoint.lang->id)) {
        fprintf(stderr,
                "error: --gslt-realization requires an embedded generated "
                "GSLT language (zero, subzero, gslt-il, zerouv, or metta-interact)\n");
        return 2;
    }

    atom_print_set_raw_string_bytes(lang->id == CETTA_LANGUAGE_PRIME);

    if (emit_prime_need_trace && lang->id != CETTA_LANGUAGE_PRIME) {
        fprintf(stderr,
                "error: --emit-prime-need-trace requires --lang prime\n");
        free(inline_buf);
        return 2;
    }
#if !CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    if (emit_prime_need_trace) {
        fprintf(stderr,
                "error: --emit-prime-need-trace requires a causal-receipt build\n");
        free(inline_buf);
        return 2;
    }
#endif
    if (prime_rewrite_frontier && lang->id != CETTA_LANGUAGE_PRIME) {
        fprintf(stderr,
                "error: --prime-rewrite-frontier requires --lang prime\n");
        free(inline_buf);
        return 2;
    }
    if (prime_eval_residuals && lang->id != CETTA_LANGUAGE_PRIME) {
        fprintf(stderr,
                "error: --prime-eval-residuals requires --lang prime\n");
        free(inline_buf);
        return 2;
    }
    if (prime_held_text && lang->id != CETTA_LANGUAGE_PRIME) {
        fprintf(stderr,
                "error: --prime-held-text requires --lang prime\n");
        free(inline_buf);
        return 2;
    }

    if (list_profiles) {
        cetta_profile_print_inventory_for_language(stdout, lang->id);
        free(inline_buf);
        return 0;
    }

    if (!filename && !inline_text && !(prolog_mode && (prolog_query || repl_mode))) {
        print_usage(stderr);
        free(inline_buf);
        return 1;
    }

    CettaSyntaxId syntax = endpoint_effective_syntax(&source_endpoint, filename);
    if (!endpoint_supports_syntax(&source_endpoint, syntax, "source")) {
        free(inline_buf);
        return 2;
    }

    if (translate_mode) {
        RhocalcSemanticProfileId input_profile =
            rhocalc_semantic_profile_for_endpoint(&source_endpoint);
        RhocalcSemanticProfileId output_profile =
            rhocalc_semantic_profile_for_endpoint(&target_endpoint);
        if (rho_reduction_limit_requested || rho_scheduler_requested ||
            num_threads_requested || value_bytes) {
            fprintf(stderr, "error: runtime thread/reduction flags do not combine with --translate\n");
            free(inline_buf);
            return 2;
        }
        CettaSyntaxId output_syntax =
            endpoint_effective_syntax(&target_endpoint, NULL);
        if (!endpoint_supports_syntax(&target_endpoint, output_syntax, "target")) {
            free(inline_buf);
            return 2;
        }
        if (compile_mode || compile_stdlib_mode) {
            fprintf(stderr, "error: --translate does not combine with compile modes\n");
            free(inline_buf);
            return 2;
        }
        if (source_endpoint.lang->id == CETTA_LANGUAGE_TCALC &&
            target_endpoint.lang->id == CETTA_LANGUAGE_TCALC) {
            int tcalc_rc = cetta_tcalc_translate_file(filename, cetta_syntax_name(syntax),
                                                      cetta_syntax_name(output_syntax));
            free(inline_buf);
            return tcalc_rc;
        }
        if (source_endpoint.lang->id != CETTA_LANGUAGE_RHOCALC ||
            target_endpoint.lang->id != CETTA_LANGUAGE_RHOCALC) {
            fprintf(stderr, "error: --translate requires two rhocalc endpoints or two tcalc endpoints\n");
            free(inline_buf);
            return 2;
        }
        int translate_rc =
            run_rhocalc_translation(filename, inline_text,
                                    input_profile, output_profile,
                                    syntax, output_syntax);
        free(inline_buf);
        return translate_rc;
    }

    if (lean_emit_mmb || lean_check_mmb || lean_emit_leanb) {
        if (lang->id != CETTA_LANGUAGE_LEAN) {
            fputs("error: Lean receipts and compact exports require --lang lean\n", stderr);
            free(inline_buf);
            return 2;
        }
        if (lean_emit_leanb && (lean_emit_mmb || lean_check_mmb || lean_explain || lean_root_name)) {
            fputs("error: --emit-leanb only writes the compact form; check the export or its compact form in a run of its own\n", stderr);
            free(inline_buf);
            return 2;
        }
    }
    if (lang->id == CETTA_LANGUAGE_TCALC) {
        if (inline_text || compile_mode || compile_stdlib_mode || value_bytes ||
            rho_reduction_limit_requested || rho_scheduler_requested ||
            import_mode_overridden || eval_hashcons || prefer_rationals_cli ||
            gslt_realization_requested || langdef_proof_execution_requested ||
            mm2_step_limit != CETTA_MM2_DEFAULT_RUN_STEPS) {
            fputs("error: tcalc reads a program file; evaluator-specific options do not apply\n", stderr);
            free(inline_buf);
            return 2;
        }
        /* --space-engine: the atoms of the run's states live in a CeTTa space
         * of that engine (native/tcalc/tcalc_space.c), not in tcalc's own
         * store. */
        if (space_engine_requested && space_engine != SPACE_ENGINE_NATIVE &&
            space_engine != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) {
            fprintf(stderr, "error: tcalc keeps its atoms in a native CeTTa space; the %s engine is not one\n",
                    space_match_backend_kind_name(space_engine));
            free(inline_buf);
            return 2;
        }
        if (space_engine_requested && num_threads_requested && num_threads > 1u) {
            fputs("error: tcalc --space-engine does not support multi-threaded execution\n", stderr);
            free(inline_buf);
            return 2;
        }
        if (emit_runtime_stats) {
            cetta_runtime_stats_reset();
            cetta_runtime_stats_enable();
        }
        int tcalc_rc = space_engine_requested
            ? cetta_tcalc_space_run_file(filename, source_endpoint.profile_name,
                                         cetta_syntax_name(syntax),
                                         space_engine)
            : cetta_tcalc_default_run_file_planned(filename, source_endpoint.profile_name,
                    cetta_syntax_name(syntax),
                    num_threads_requested ? num_threads : 1, eval_native_interrupted,
                    oslf_reference || emit_runtime_stats || kernel_stats_requested ? NULL :
                        oslf_schedule ? cetta_oslf_transform_planner() : cetta_tcalc_host_planner());
        if (emit_runtime_stats) {
            CettaRuntimeStats stats;
            cetta_runtime_stats_snapshot(&stats);
            cetta_runtime_stats_print(stderr, &stats);
        }
        free(inline_buf);
        return tcalc_rc;
    }

    if (lang->id == CETTA_LANGUAGE_MM0 || lang->id == CETTA_LANGUAGE_MEGALODON || lang->id == CETTA_LANGUAGE_DEDUKTI) {
        if (inline_text || compile_mode || compile_stdlib_mode || num_threads_requested || value_bytes ||
            rho_reduction_limit_requested || rho_scheduler_requested ||
            import_mode_overridden || eval_hashcons || prefer_rationals_cli || space_engine_requested ||
            gslt_realization_requested || langdef_proof_execution_requested ||
            lean_root_name || lean_explain ||
            fuel_override_requested || filename_arg_index < 0) {
            fprintf(stderr, "error: %s reads proof documents\n", lang->canonical);
            free(inline_buf);
            return 2;
        }
        if (lang->id == CETTA_LANGUAGE_MEGALODON) {
            if (mm2_steps_requested || count_only || g_no_results) {
                fputs("error: megalodon reports theorem status and takes --theorem-work for a budget\n", stderr);
                return 2;
            }
            return cetta_mg_run_files(argc - filename_arg_index, argv + filename_arg_index);
        }
        if (lang->id == CETTA_LANGUAGE_DEDUKTI) {
            if (mm2_steps_requested || count_only || g_no_results) {
                fputs("error: dedukti takes its options after --lang dedukti\n", stderr);
                return 2;
            }
            return cetta_dk_run_files(argc - filename_arg_index, argv + filename_arg_index);
        }
        if (argc != filename_arg_index + 2) {
            fputs("error: mm0 requires FILE.mmb and FILE.mm0\n", stderr);
            return 2;
        }
        return cetta_mm0_run_files(filename, argv[filename_arg_index + 1],
            mm2_steps_requested ? mm2_step_limit : UINT64_MAX, count_only, g_no_results);
    }

    if (lang->id == CETTA_LANGUAGE_HOL_LIGHT) {
        if (filename_arg_index < 0 || argc != filename_arg_index + 1 ||
            inline_text || compile_mode || compile_stdlib_mode || num_threads_requested || value_bytes ||
            lean_root_name || lean_explain ||
            rho_reduction_limit_requested || rho_scheduler_requested ||
            import_mode_overridden || eval_hashcons || prefer_rationals_cli || space_engine_requested ||
            gslt_realization_requested || langdef_proof_execution_requested ||
            mm2_step_limit != CETTA_MM2_DEFAULT_RUN_STEPS) {
            fputs("error: hol-light reads a HOLR proof file; evaluator-specific options do not apply\n", stderr);
            free(inline_buf);
            return 2;
        }
        HolAxiomPolicy policy = profile && profile->id == CETTA_PROFILE_HOL_OPEN ? HOL_AXIOMS_OPEN :
            profile && profile->id == CETTA_PROFILE_HOL_SEALED ? HOL_AXIOMS_SEALED : HOL_AXIOMS_STANDARD;
        uint64_t fuel = fuel_override_requested ? (fuel_override < 0 ? 0 : (uint64_t)fuel_override) : 0;
        int hol_rc = cetta_hol_run_file(filename, policy, fuel, hol_max_depth, count_only, g_no_results,
                                        emit_runtime_stats);
        free(inline_buf);
        return hol_rc;
    }

    if (lang->id == CETTA_LANGUAGE_LEAN) {
        if (inline_text || compile_mode || compile_stdlib_mode || value_bytes ||
            rho_reduction_limit_requested || rho_scheduler_requested ||
            import_mode_overridden || eval_hashcons || prefer_rationals_cli || space_engine_requested ||
            gslt_realization_requested || langdef_proof_execution_requested) {
            fputs("error: lean reads a lean4export proof stream; evaluator-specific options do not apply\n", stderr);
            free(inline_buf);
            return 2;
        }
        if (filename_arg_index < 0 || argc != filename_arg_index + 1) {
            fputs("error: lean checks one lean4export file, as NDJSON or in its compact form\n", stderr);
            free(inline_buf);
            return 2;
        }
        int lean_rc = 2;
#if CETTA_BUILD_WITH_JSON_GSLT
        CettaLeanCliOpts lopts = {
            .profile = profile && profile->id == CETTA_PROFILE_LEAN_OPEN ? CETTA_LEAN_PROFILE_OPEN :
                       profile && profile->id == CETTA_PROFILE_LEAN_SEALED ? CETTA_LEAN_PROFILE_SEALED :
                                                                             CETTA_LEAN_PROFILE_STANDARD,
            .root_name = lean_root_name,
            .emit_mmb = lean_emit_mmb,
            .check_mmb = lean_check_mmb,
            .emit_leanb = lean_emit_leanb,
            .num_threads = num_threads_requested ? num_threads : 0u,
            .explain = lean_explain,
            .count_only = count_only,
            .no_results = g_no_results,
            .statistics = emit_runtime_stats,
        };
        if (!mm2_steps_requested && !fuel_override_requested) {
            lopts.max_steps = CETTA_LEAN_DECLARATION_WORK;
            lopts.per_declaration = true;
        } else if (mm2_steps_requested && mm2_step_limit > 0) lopts.max_steps = mm2_step_limit;
        else if (fuel_override_requested && fuel_override > 0) lopts.max_steps = (uint64_t)fuel_override;
        lean_rc = cetta_lean_check_export(filename, &lopts);
#else
        fputs("(lean:declined \"NDJSON reader\")\n", stderr);
#endif
        free(inline_buf);
        return lean_rc;
    }

    if (lean_explain || lean_root_name) {
        fputs("error: --explain and --root require --lang lean\n", stderr);
        free(inline_buf);
        return 2;
    }

    if (lang->id == CETTA_LANGUAGE_PROLOG) {
        if (compile_mode || compile_stdlib_mode || num_threads_requested ||
            rho_reduction_limit_requested || rho_scheduler_requested ||
            import_mode_overridden || eval_hashcons || prefer_rationals_cli ||
            space_engine_requested || mm2_steps_requested || gslt_realization_requested ||
            langdef_proof_execution_requested || (repl_mode && prolog_query)) {
            fputs("error: incompatible Prolog execution options\n", stderr);
            free(inline_buf);
            return 2;
        }
        if (filename && script_arg_start >= 0) {
            prolog_arg_start = script_arg_start;
            if (prolog_arg_start < argc && !strcmp(argv[prolog_arg_start], "--"))
                ++prolog_arg_start;
        }
        int rc = cetta_prolog_cli(argc, argv, prolog_arg_start, filename, inline_text,
                                  prolog_query, repl_mode, fuel_override, profile->id);
        free(inline_buf);
        return rc;
    }

    if (lang->id == CETTA_LANGUAGE_RHOCALC) {
        RhocalcSemanticProfileId semantic_profile =
            rhocalc_semantic_profile_for_endpoint(&source_endpoint);
        bool rho_threaded = num_threads_requested && num_threads > 1u;
        if (rho_threaded && rho_scheduler_requested) {
            fprintf(stderr,
                    "error: --rho-scheduler does not combine with --num-threads > 1\n");
            free(inline_buf);
            return 2;
        }
        RhoRuntimeProfile rho_profile = {
            .scheduler_policy = rho_scheduler,
            .reduction_limit = rho_reduction_limit,
            .thread_count = rho_threaded ? num_threads : 1u,
            .threaded = rho_threaded,
        };
        if (compile_mode || compile_stdlib_mode) {
            fprintf(stderr, "error: compile modes are not supported with --lang rhocalc\n");
            free(inline_buf);
            return 2;
        }
        if (count_only) {
            fprintf(stderr,
                    "error: --count-only is not supported with --lang rhocalc\n");
            free(inline_buf);
            return 2;
        }
        if (emit_runtime_stats) {
            cetta_runtime_stats_reset();
            cetta_runtime_stats_enable();
        }
        int rho_rc = run_rhocalc_cli(
            filename, inline_text, semantic_profile, syntax, &rho_profile,
            argc, argv, script_arg_start, value_bytes);
        if (emit_runtime_stats) {
            CettaRuntimeStats stats;
            cetta_runtime_stats_snapshot(&stats);
            cetta_runtime_stats_print(stderr, &stats);
        }
        free(inline_buf);
        return rho_rc;
    }

    if (rho_reduction_limit_requested || rho_scheduler_requested) {
        fprintf(stderr, "error: rhocalc runtime flags require --lang rhocalc\n");
        free(inline_buf);
        return 2;
    }

    bool mm2_gslt_profile =
        profile && profile->id == CETTA_PROFILE_MM2_GSLT;
    if (mm2_gslt_profile && (compile_mode || compile_stdlib_mode)) {
        fprintf(stderr,
                "error: compile modes are not declared observations of "
                "--lang mm2 --profile gslt\n");
        free(inline_buf);
        return 2;
    }

    /* --compile-stdlib: parse .metta file, emit C blob header, exit */
    if (compile_stdlib_mode) {
        Arena tmp_arena;
        arena_init(&tmp_arena);
        SymbolTable tmp_symbols;
        symbol_table_init(&tmp_symbols);
        symbol_table_init_builtins(&tmp_symbols, &g_builtin_syms);
        VarInternTable tmp_var_intern;
        var_intern_init(&tmp_var_intern);
        g_symbols = &tmp_symbols;
        g_var_intern = &tmp_var_intern;
        int rc = stdlib_compile(filename, &tmp_arena, stdout);
        arena_free(&tmp_arena);
        g_symbols = NULL;
        g_var_intern = NULL;
        var_intern_free(&tmp_var_intern);
        symbol_table_free(&tmp_symbols);
        return rc < 0 ? 1 : 0;
    }

    if (strcmp(lang->canonical, "mm2") != 0 &&
        mm2_step_limit != CETTA_MM2_DEFAULT_RUN_STEPS) {
        fprintf(stderr, "error: --steps is currently only supported with --lang mm2\n");
        return 2;
    }

    if (!compile_mode && strcmp(lang->canonical, "mm2") == 0 &&
        !mm2_gslt_profile &&
        filename && !inline_text && path_has_suffix(filename, ".mm2")) {
        int mm2_rc = run_mm2_file_via_mork(filename, count_only, mm2_step_limit);
        free(inline_buf);
        return mm2_rc;
    }

    int rc = 0;
    Arena *arena = NULL; /* persistent storage belongs to term_domain */
    Arena eval_arena;  /* ephemeral: intermediate eval results, reset per ! */
    HashConsTable *hashcons_table = NULL;
    CettaTermDomain *term_domain = NULL;
    CettaTermDomainScope term_domain_scope = {0};
    Atom **atoms = NULL;
    AtomId *atom_ids = NULL;
    CettaRuntimeSession runtime = {0};
    HECompiledReaderV1 *he_compiled_reader = NULL;
    PeTTaCompiledReaderV1 *petta_compiled_reader = NULL;
    PrimeCompiledReaderV1 *prime_compiled_reader = NULL;
    CettaGsltLanguage *gslt_language = NULL;
    CettaMainCleanup cleanup = {0};
    bool lang_is_mm2 = strcmp(lang->canonical, "mm2") == 0;
    if (run_contract || run_report_path || run_observation_path) {
        run_cli = run_cli_begin();
        if (!run_cli) { fputs("error: could not allocate run report\n", stderr); free(inline_buf); return 1; }
        if (run_observation_path && !run_cli_open_observation(run_cli, run_observation_path)) {
            fputs("error: could not open run observation\n", stderr);
            run_cli_free(run_cli); free(inline_buf); return 1;
        }
    }
    char document_reader_error[512] = {0};
    bool he_source_fault = false;
    int n = 0;

    g_count_only = count_only;
    if (fuel_override_requested)
        eval_set_default_fuel(fuel_override);

    cleanup.inline_buf = inline_buf;
    cleanup.arena = arena;
    cleanup.eval_arena = &eval_arena;
    cleanup.document_reader_context = NULL;
    cleanup.document_reader_free = NULL;
    cleanup.gslt_language = NULL;
    cleanup.gslt_revisioned_space_provider = NULL;
    cleanup.gslt_abt_provider = NULL;
    cleanup.runtime = &runtime;

    term_domain = cetta_term_domain_new_default(true);
    if (!term_domain) { rc = 1; goto cleanup; }
    cleanup.term_domain = term_domain;
    cleanup.term_domain_scope = &term_domain_scope;
    if (!cetta_term_domain_enter(term_domain, &term_domain_scope)) {
        rc = 1; goto cleanup;
    }
    arena = cetta_term_domain_persistent(term_domain);
    hashcons_table = cetta_term_domain_hashcons(term_domain);
    cleanup.arena = arena;
    arena_init(&eval_arena);
    arena_set_runtime_kind(&eval_arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    cleanup.eval_arena_initialized = true;

    arena_set_hashcons(&eval_arena, eval_hashcons ? hashcons_table : NULL);

    if (lang_is_mm2) {
        n = inline_text
            ? parse_metta_text(inline_text, arena, &atoms)
            : parse_metta_file(filename, arena, &atoms);
        cleanup.atoms = atoms;
        if (n < 0) {
            if (inline_text) {
                fprintf(stderr, "error: could not parse inline MeTTa text\n");
            } else {
                fprintf(stderr, "error: could not read %s\n", filename);
            }
            rc = 1;
            goto cleanup;
        }
        if (!mm2_gslt_profile)
            cetta_mm2_lower_atoms(arena, atoms, n);
    }
    if (emit_runtime_stats) {
        cetta_runtime_stats_reset();
        cetta_runtime_stats_enable();
    }
    if (lang_is_mm2 && mm2_gslt_profile) {
        CettaMm2GsltRealization mm2_realization =
            CETTA_MM2_GSLT_REALIZATION_AUTO;
        if (space_engine_requested) {
            if (space_engine == SPACE_ENGINE_NATIVE) {
                mm2_realization = CETTA_MM2_GSLT_REALIZATION_NATIVE_C;
            } else if (space_engine == SPACE_ENGINE_PATHMAP) {
                mm2_realization =
                    CETTA_MM2_GSLT_REALIZATION_RUST_PATHMAP_ABI;
            } else {
                fprintf(stderr,
                        "error: MM2 GSLT supports only native or pathmap "
                        "space engines\n");
                rc = 2;
                goto cleanup;
            }
        }
        int mm2_rc = run_mm2_program_via_gslt(
            arena, atoms, n, count_only, mm2_step_limit,
            mm2_realization);
        if (emit_runtime_stats) {
            CettaRuntimeStats stats;
            cetta_runtime_stats_snapshot(&stats);
            cetta_runtime_stats_print(stderr, &stats);
        }
        rc = mm2_rc;
        goto cleanup;
    }
    if (lang_is_mm2 &&
        !cetta_mm2_atoms_have_top_level_eval(atoms, n)) {
        int mm2_rc = run_mm2_program_via_mork(arena, atoms, n, count_only,
                                              mm2_step_limit);
        if (emit_runtime_stats) {
            CettaRuntimeStats stats;
            cetta_runtime_stats_snapshot(&stats);
            cetta_runtime_stats_print(stderr, &stats);
        }
        rc = mm2_rc;
        goto cleanup;
    }

    if (!cetta_runtime_session_init_in_domain(&runtime, arena,
            ai_dialect ? CETTA_LANGUAGE_AI : lang->id, profile, term_domain)) {
        fprintf(stderr, "error: could not allocate execution resources\n");
        rc = 1;
        goto cleanup;
    }
    cleanup.previous_eval_resources = eval_resources_exchange(runtime.resources);
    cleanup.previous_collector = eval_collector_exchange(eval_resources_collector(runtime.resources));
    cleanup.execution_selected = true;
    if (value_bytes) runtime.libraries.value_byte_limit = value_bytes;
    (void)term_universe_add_root_provider(
        cetta_library_context_universe(&runtime.libraries), cetta_main_document_roots, &cleanup);
    cetta_library_context_set_exec_path(&runtime.libraries, argv[0]);
    cetta_library_context_set_script_path(&runtime.libraries, script_path);
    cetta_library_context_set_cli_args(&runtime.libraries, argc, argv, script_arg_start);
    if (import_mode_overridden) {
        cetta_eval_session_set_relative_module_policy(&runtime.libraries.session, import_mode);
    }
    if (petta_linked_import_override >= 0) {
        runtime.libraries.petta_linked_import = (petta_linked_import_override != 0);
    }
    if (prefer_rationals_cli) {
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "prefer-rationals",
            CETTA_EVAL_OPTION_VALUE_SYMBOL, "true", 0);
    }
    if (curried_arrows_cli) {
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "curried-arrows",
            CETTA_EVAL_OPTION_VALUE_SYMBOL, "on", 0);
    }
    if (value_bytes) {
        char repr[32];
        snprintf(repr, sizeof(repr), "%llu", (unsigned long long)value_bytes);
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "value-bytes", CETTA_EVAL_OPTION_VALUE_INT,
            repr, (int64_t)value_bytes);
    }
    if (num_threads_requested) {
        char repr[32];
        snprintf(repr, sizeof(repr), "%u", num_threads);
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "num-threads",
            CETTA_EVAL_OPTION_VALUE_INT, repr, (int64_t)num_threads);
    }
    if (prime_rewrite_frontier) {
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "prime-rewrite-frontier",
            CETTA_EVAL_OPTION_VALUE_SYMBOL, prime_rewrite_frontier, 0);
    }
    if (prime_eval_residuals) {
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "prime-eval-residuals",
            CETTA_EVAL_OPTION_VALUE_SYMBOL, prime_eval_residuals, 0);
    }
    if (prime_held_text) {
        cetta_eval_session_record_generic_setting(
            &runtime.libraries.session, "prime-held-text",
            CETTA_EVAL_OPTION_VALUE_SYMBOL, prime_held_text, 0);
    }
    eval_set_library_context(&runtime.libraries);
    if (fuel_override_requested && fuel_override == 0)
        cetta_eval_session_set_fuel_limit(&runtime.libraries.session, 0);
    cleanup.parser_rational_literals_old =
        parser_set_rational_literals_enabled(
            cetta_language_reads_rational_literals(lang->id, profile));
    cleanup.parser_rational_literals_set = true;
    /* he-dtt reads number tokens as HE-fixed does: digits of any script,
     * integers of any size. */
    cleanup.parser_he_fixed_numbers_old = parser_set_he_fixed_numbers(
        lang->id == CETTA_LANGUAGE_HE && profile == cetta_profile_he_dtt());
    cleanup.parser_he_fixed_numbers_set = true;
    /* HE's profiles that follow Rust HE read numbers by its grammar. */
    cleanup.parser_he_numbers_old = parser_set_he_number_grammar(
        cetta_language_uses_rust_he_compat_semantics(lang->id, profile));
    cleanup.parser_he_numbers_set = true;
    /* Every HE profile reads 1e300 as a float. */
    cleanup.parser_he_exponents_old = parser_set_he_exponent_floats(
        lang->id == CETTA_LANGUAGE_HE);
    cleanup.parser_he_exponents_set = true;
    cleanup.parser_universal_names_old =
        parser_set_universal_name_syntax_enabled(
            lang->id == CETTA_LANGUAGE_PRIME);
    cleanup.parser_universal_names_set = true;
    bool list_syntax = cetta_language_reads_lists(lang->id, profile);
    cleanup.parser_list_syntax_old =
        parser_set_list_syntax_enabled(list_syntax);
    cleanup.parser_list_syntax_set = true;
    cleanup.parser_raw_source_old = parser_set_raw_source_reader(
        cetta_language_reads_raw_source(lang->id, profile) ? &cetta_raw_source_reader : NULL);
    cleanup.parser_raw_source_set = true;
    cleanup.parser_namespace_sugar_old =
        parser_set_namespace_sugar_enabled(lang->id != CETTA_LANGUAGE_HE &&
                                            lang->id != CETTA_LANGUAGE_RELAY);
    cleanup.parser_namespace_sugar_set = true;

    const char *document_reader_capability = NULL;
    if (lang->id == CETTA_LANGUAGE_HE)
        document_reader_capability = "he-reader-direct-v1";
    else if (lang->id == CETTA_LANGUAGE_PETTA)
        document_reader_capability = "petta-reader-direct-v1";
    else if (lang->id == CETTA_LANGUAGE_PRIME)
        document_reader_capability = "prime-reader-direct-v1";
    else if (cetta_language_uses_embedded_gslt(lang->id)) {
        char language_error[512] = {0};
        const CettaGsltEmbeddedLanguageV1 *descriptor =
            embedded_gslt_descriptor(lang->id, profile);
        if (!descriptor ||
            !cetta_gslt_language_load_embedded_for_realization(
                descriptor, gslt_realization,
                &gslt_language,
                language_error, sizeof(language_error)) ||
            strcmp(cetta_gslt_language_name(gslt_language),
                   lang->canonical) != 0) {
            fprintf(stderr,
                    "error: could not load generated language pack: %s\n",
                    language_error[0] ? language_error
                                      : "language identity mismatch");
            rc = 1;
            goto cleanup;
        }
        cleanup.gslt_language = gslt_language;
        document_reader_capability =
            cetta_gslt_language_syntax_backend(gslt_language);
    }

    if (document_reader_capability &&
        strcmp(document_reader_capability, "he-reader-direct-v1") == 0) {
        char reader_error[512] = {0};
        ParserDocumentIdsBackend reader_backend;
        he_compiled_reader = list_syntax
            ? he_compiled_reader_v1_new_with_lists()
            : he_compiled_reader_v1_new();
        cleanup.document_reader_context = he_compiled_reader;
        cleanup.document_reader_free = main_he_compiled_reader_free;
        if (!he_compiled_reader ||
            !he_compiled_reader_v1_prepare(
                he_compiled_reader, reader_error, sizeof(reader_error))) {
            fprintf(stderr, "error: could not prepare compiled HE reader: %s\n",
                    reader_error[0] ? reader_error : "unknown failure");
            rc = 1;
            goto cleanup;
        }
        reader_backend = (ParserDocumentIdsBackend){
            .context = he_compiled_reader,
            .parse_text_ids = main_he_compiled_text_backend,
            .parse_file_ids = main_he_compiled_file_backend,
            .parse_file_prefix_ids = main_he_compiled_file_prefix_backend,
            .parse_bytes_prefix_ids = main_he_compiled_bytes_prefix_backend,
        };
        if (!parser_set_document_ids_backend(&reader_backend)) {
            fprintf(stderr,
                    "error: could not install compiled HE document reader\n");
            rc = 1;
            goto cleanup;
        }
    } else if (document_reader_capability &&
               strcmp(document_reader_capability,
                      "petta-reader-direct-v1") == 0) {
        char reader_error[512] = {0};
        petta_compiled_reader = list_syntax
            ? petta_compiled_reader_v1_new_with_lists()
            : petta_compiled_reader_v1_new();
        cleanup.document_reader_context = petta_compiled_reader;
        cleanup.document_reader_free = main_petta_compiled_reader_free;
        cleanup.petta_reader = petta_compiled_reader;
        if (!petta_compiled_reader ||
            !petta_compiled_reader_v1_prepare(
                petta_compiled_reader, reader_error,
                sizeof(reader_error))) {
            fprintf(stderr,
                    "error: could not prepare compiled PeTTa reader: %s\n",
                    reader_error[0] ? reader_error : "unknown failure");
            rc = 1;
            goto cleanup;
        }
        if (!petta_compiled_reader_v1_install(petta_compiled_reader)) {
            fprintf(stderr,
                    "error: could not install compiled PeTTa document reader\n");
            rc = 1;
            goto cleanup;
        }
    } else if (document_reader_capability &&
               strcmp(document_reader_capability,
                      "prime-reader-direct-v1") == 0) {
        char reader_error[512] = {0};
        ParserDocumentIdsBackend reader_backend;
        prime_compiled_reader = prime_compiled_reader_v1_new();
        cleanup.document_reader_context = prime_compiled_reader;
        cleanup.document_reader_free = main_prime_compiled_reader_free;
        if (!prime_compiled_reader ||
            !prime_compiled_reader_v1_prepare(
                prime_compiled_reader, reader_error,
                sizeof(reader_error))) {
            fprintf(stderr,
                    "error: could not prepare compiled Prime reader: %s\n",
                    reader_error[0] ? reader_error : "unknown failure");
            rc = 1;
            goto cleanup;
        }
        reader_backend = (ParserDocumentIdsBackend){
            .context = prime_compiled_reader,
            .parse_text_ids = main_prime_compiled_text_backend,
            .parse_file_ids = main_prime_compiled_file_backend,
            .parse_bytes_prefix_ids = main_prime_compiled_bytes_backend,
        };
        if (!parser_set_document_ids_backend(&reader_backend)) {
            fprintf(stderr,
                    "error: could not install compiled Prime document reader\n");
            rc = 1;
            goto cleanup;
        }
    } else if (document_reader_capability) {
        fprintf(stderr, "error: generated language selected an unknown "
                        "reader capability '%s'\n",
                document_reader_capability);
        rc = 1;
        goto cleanup;
    }

    if (!cetta_runtime_session_open_root(&runtime, arena)) {
        fprintf(stderr, "error: could not initialize execution root\n");
        rc = 1;
        goto cleanup;
    }
    cetta_library_context_note_document_file(&runtime.libraries, &runtime.space, script_path);
    if (!space_match_backend_try_set(&runtime.space, space_engine)) {
        const char *reason = space_match_backend_unavailable_reason(space_engine);
        if (reason) {
            fprintf(stderr, "error: %s\n", reason);
        } else {
            fprintf(stderr, "error: cannot initialize the execution space with engine '%s'\n",
                    space_match_backend_kind_name(space_engine));
        }
        rc = 2;
        goto cleanup;
    }

    if (relay_vault_path) {
        Atom *vault = relay_open_vault(&runtime.libraries, arena, relay_vault_path, relay_writable);
        if (!vault) {
            fputs("error: cannot open Relay vault directory\n", stderr);
            rc = 1;
            goto cleanup;
        }
        registry_bind(&runtime.registry, "&vault", vault);
    }
    for (size_t j = 0; j < named_count; ++j) {
        const NamedInput *input = &named_inputs[j];
        size_t size = strlen(input->name) + 2;
        char *ref = arena_alloc(arena, size);
        if (!ref) { rc = 1; goto cleanup; }
        snprintf(ref, size, "&%s", input->name);
        if (input->facts) {
            const char *error = "could not allocate file space";
            Atom *base = eval_new_managed_space(&runtime.space, arena);
            Atom *view = eval_new_managed_space(&runtime.space, arena);
            if (registry_lookup(&runtime.registry, ref)) {
                fprintf(stderr, "error: space name %s is already bound\n", ref);
                rc = 2;
                goto cleanup;
            }
            if (!base || !view || !space_open_file_overlay(view->ground.ptr, base->ground.ptr,
                                                            input->path, &error)) {
                fprintf(stderr, "error: cannot bind %s: %s\n", ref, error);
                rc = 1;
                goto cleanup;
            }
            registry_bind(&runtime.registry, ref, view);
            continue;
        }
        Atom *doc = input->live ? relay_open_file(&runtime.libraries, arena, input->path) :
            relay_open_document(&runtime.libraries, arena, input->path, input->text);
        if (!doc) {
            fputs(input->live ? "error: cannot open Relay file\n" :
                                "error: cannot snapshot Relay document\n", stderr);
            rc = 1;
            goto cleanup;
        }
        registry_bind(&runtime.registry, ref, doc);
    }
    if (repl_mode && lang->id == CETTA_LANGUAGE_RELAY) {
        rc = cetta_runtime_load_prelude(&runtime.space, arena, lang->id, profile)
            ? relay_repl(&runtime, arena, presentation_syntax, presentation_tables) : 1;
        goto cleanup;
    }

    if (!lang_is_mm2) {
        /* The Prime scope experiment: another default profile for the
         * documents that declare none, and the census, which counts the
         * main document's forms under every ownership option and does not
         * run the program. */
        if (lang->id == CETTA_LANGUAGE_PRIME) {
            const char *scope_default = getenv("CETTA_PRIME_SCOPE_DEFAULT");
            if (scope_default && scope_default[0] &&
                !prime_scope_profile_default_set(scope_default)) {
                fprintf(stderr,
                        "error: CETTA_PRIME_SCOPE_DEFAULT names no scope "
                        "profile: %s\n", scope_default);
                rc = 2;
                goto cleanup;
            }
            const char *census = getenv("CETTA_PRIME_SCOPE_CENSUS");
            prime_scope_census_set(census);
        }
        prime_scope_document_reading(true);
        char *presentation_text = NULL;
        bool presented = false;
        /* a conversion keeps the comments of a presentation's text */
        GSLTPresentationCommentV1 *doc_comments = NULL;
        size_t n_doc_comments = 0;
        /* A presentation grounds words as the dialect's own reader does. */
        GSLTPresentationGroundingKindV1 presentation_grounding =
            lang->id == CETTA_LANGUAGE_PETTA ? GSLT_PRES_GROUNDING_PETTA
            : lang->id == CETTA_LANGUAGE_RELAY ? GSLT_PRES_GROUNDING_RELAY
                                             : GSLT_PRES_GROUNDING_HOST;
        if (check_looks && (!presentation_syntax || presentation_gll || (!inline_buf && !filename))) {
            fprintf(stderr, "error: --check-looks reads a compiled presentation "
                            "(--syntax %s)\n", gslt_presentation_v1_names());
            rc = 2;
            goto cleanup;
        }
        if (print_tokens && (!presentation_syntax || presentation_gll || (!inline_buf && !filename))) {
            fprintf(stderr, "error: --print-tokens reads a compiled presentation "
                            "(--syntax %s)\n", gslt_presentation_v1_names());
            rc = 2;
            goto cleanup;
        }
        if (presentation_syntax && presentation_gll && (inline_buf || filename)) {
            presentation_text = main_presentation_read(presentation_syntax, filename, inline_buf,
                document_reader_error, sizeof(document_reader_error));
            if (!presentation_text) {
                fprintf(stderr, "error: %s\n", document_reader_error);
                rc = 1;
                goto cleanup;
            }
        } else if (presentation_syntax && !presentation_gll && (inline_buf || filename)) {
            /* The presentation's reader compiled at build time: atoms are
               built directly, in this process. */
            size_t source_len = inline_text ? strlen(inline_text) : 0u;
            const char *label = inline_text ? "<expression>" : filename;
            uint8_t *owned = inline_text ? NULL : read_file_bytes(filename, &source_len);
            const uint8_t *source = inline_text ? (const uint8_t *)inline_text : owned;
            if (!source) {
                fprintf(stderr, "error: cannot read %s\n", filename);
                rc = 1;
                goto cleanup;
            }
            const GSLTPresentationTablesV1 *read_tables =
                presentation_tables ? presentation_tables : gslt_presentation_v1_find(presentation_syntax);
            if (!read_tables && (print_tokens || check_looks)) {
                fprintf(stderr, "error: these diagnostics require a presentation grammar\n");
                free(owned);
                rc = 2;
                goto cleanup;
            }
            if (print_tokens) {
                int dumped = gslt_presentation_v1_print_tokens(read_tables, (const char *)source, source_len,
                                                               stdout, document_reader_error,
                                                               sizeof(document_reader_error));
                free(owned);
                if (dumped < 0) {
                    fprintf(stderr, "error: %s: %s\n", label, document_reader_error);
                    rc = 1;
                    goto cleanup;
                }
                rc = 0;
                goto cleanup;
            }
            if (check_looks) {
                /* the lint: a report on standard error, nothing runs */
                char *report = NULL;
                int found = gslt_presentation_v1_check_looks(
                    read_tables, presentation_grounding, (const char *)source, source_len,
                    cetta_library_context_universe(&runtime.libraries), &report,
                    document_reader_error, sizeof(document_reader_error));
                free(owned);
                if (found < 0) {
                    fprintf(stderr, "error: %s: %s\n", label, document_reader_error);
                    rc = 1;
                    goto cleanup;
                }
                if (report) fprintf(stderr, "%s", report);
                free(report);
                rc = found > 0 ? 1 : 0;
                goto cleanup;
            }
            n = !strcmp(presentation_syntax, "atoms")
                ? gslt_presentation_v1_read_canonical(
                      presentation_grounding, (const char *)source, source_len,
                      cetta_library_context_universe(&runtime.libraries), &atom_ids,
                      document_reader_error, sizeof(document_reader_error))
                : print_syntax
                ? gslt_presentation_v1_read_ids_comments(
                      read_tables, presentation_grounding,
                      (const char *)source, source_len,
                      cetta_library_context_universe(&runtime.libraries), &atom_ids,
                      &doc_comments, &n_doc_comments,
                      document_reader_error, sizeof(document_reader_error))
                : gslt_presentation_v1_read_ids(
                      read_tables, presentation_grounding,
                      (const char *)source, source_len,
                      cetta_library_context_universe(&runtime.libraries), &atom_ids,
                      document_reader_error, sizeof(document_reader_error));
            free(owned);
            if (n < 0) {
                fprintf(stderr, "error: %s: %s\n", label, document_reader_error);
                rc = 1;
                goto cleanup;
            }
            presented = true;
        }
        const char *document_text = presentation_text ? presentation_text : inline_text;
        /* Its slices are read where the document is processed. */
        bool sliced = !presented && !print_syntax &&
            lang->id == CETTA_LANGUAGE_PETTA && !document_text &&
            !compile_mode && !run_cli &&
            main_petta_open_slices(&cleanup, filename);
        if (!presented)
        n = sliced ? 0
            : document_text
            ? parse_metta_text_ids_diagnostic(
                  document_text, cetta_library_context_universe(&runtime.libraries), &atom_ids,
                  document_reader_error, sizeof(document_reader_error))
            : parse_metta_file_ids_diagnostic(
                  filename, cetta_library_context_universe(&runtime.libraries), &atom_ids,
                  document_reader_error, sizeof(document_reader_error));
        prime_scope_document_reading(false);
        free(presentation_text);
        if (print_syntax && n >= 0) {
            /* Conversion through the atoms: print them in another
               presentation, or in the standard one. */
            TermUniverse *universe = cetta_library_context_universe(&runtime.libraries);
            const GSLTPresentationTablesV1 *target =
                print_tables ? print_tables : gslt_presentation_v1_find(print_syntax);
            bool canonical_input = presentation_syntax && !strcmp(presentation_syntax, "atoms");
            if (canonical_input && !strcmp(print_syntax, "metta"))
                target = gslt_presentation_v1_find("sexpr");
            if (strcmp(print_syntax, "atoms") == 0) {
                char *view = gslt_presentation_v1_canonical_ids(universe, atom_ids, (size_t)n);
                if (!view) {
                    fprintf(stderr, "error: canonical source could not be represented\n");
                    free(atom_ids);
                    gslt_presentation_v1_comments_free(doc_comments, n_doc_comments);
                    rc = 1;
                    goto cleanup;
                }
                fputs(view, stdout);
                free(view);
            } else {
                bool metta_output = !strcmp(print_syntax, "metta");
                char *printed = target
                    ? gslt_presentation_v1_print_ids_comments(
                        target, presentation_grounding, universe, atom_ids, (size_t)n,
                        doc_comments, n_doc_comments, document_reader_error, sizeof(document_reader_error))
                    : main_metta_document(universe, atom_ids, (size_t)n, doc_comments, n_doc_comments);
                if (!target && !printed)
                    snprintf(document_reader_error, sizeof(document_reader_error),
                             "cannot render standard MeTTa document");
                if (printed && (metta_output || canonical_input || lang->id == CETTA_LANGUAGE_RELAY)) {
                    AtomId *back = NULL;
                    int count = metta_output
                        ? parse_metta_text_ids_diagnostic(printed, universe, &back,
                              document_reader_error, sizeof(document_reader_error))
                        : gslt_presentation_v1_read_ids(target, presentation_grounding, printed,
                              strlen(printed), universe, &back, document_reader_error,
                              sizeof(document_reader_error));
                    char *before = gslt_presentation_v1_canonical_ids(universe, atom_ids, (size_t)n);
                    char *after = count == n ?
                        gslt_presentation_v1_canonical_ids(universe, back, (size_t)n) : NULL;
                    if (!before || !after || strcmp(before, after)) {
                        free(printed);
                        printed = NULL;
                        snprintf(document_reader_error, sizeof(document_reader_error),
                                 "cannot preserve atom kinds or variable identity in %s", print_syntax);
                    }
                    free(before);
                    free(after);
                    free(back);
                }
                if (!printed) {
                    fprintf(stderr, "error: %s\n", document_reader_error);
                    free(atom_ids);
                    gslt_presentation_v1_comments_free(doc_comments, n_doc_comments);
                    rc = 1;
                    goto cleanup;
                }
                fputs(printed, stdout);
                free(printed);
            }
            fflush(stdout);
            free(atom_ids);
            gslt_presentation_v1_comments_free(doc_comments, n_doc_comments);
            rc = 0;
            goto cleanup;
        }
        if (n < 0 && lang->id == CETTA_LANGUAGE_HE) {
            /* HE reads one form at a time: the forms before a syntax fault
               run, and the fault is reported only if the run reaches it. */
            size_t source_len = inline_text ? strlen(inline_text) : 0u;
            uint8_t *source = inline_text
                ? NULL : read_file_bytes(filename, &source_len);
            const uint8_t *bytes = inline_text
                ? (const uint8_t *)inline_text : source;
            int complete = 0;
            if (bytes) {
                free(atom_ids);
                atom_ids = NULL;
                (void)parse_metta_bytes_prefix_ids(
                    bytes, source_len, cetta_library_context_universe(&runtime.libraries), &atom_ids,
                    &complete, document_reader_error,
                    sizeof(document_reader_error));
                if (complete > 0 &&
                    tu_kind(cetta_library_context_universe(&runtime.libraries), atom_ids[complete - 1]) == ATOM_SYMBOL &&
                    tu_sym(cetta_library_context_universe(&runtime.libraries), atom_ids[complete - 1]) == g_builtin_syms.bang)
                    complete--;
                n = complete;
                he_source_fault = true;
            }
            free(source);
        }
        cleanup.atom_ids = atom_ids;
        cleanup.atom_count = n;
        cleanup.atom_first = 0;
        if (n < 0) {
            if (document_reader_error[0]) {
                const char *reader_name =
                    lang->id == CETTA_LANGUAGE_HE ? "HE" :
                    lang->id == CETTA_LANGUAGE_PETTA ? "PeTTa" :
                    lang->id == CETTA_LANGUAGE_PRIME ? "Prime" :
                    lang->canonical;
                fprintf(stderr, "error: compiled %s reader: %s\n",
                        reader_name, document_reader_error);
            }
            if (inline_text) {
                fprintf(stderr, "error: could not parse inline MeTTa text\n");
            } else {
                fprintf(stderr, "error: could not read %s\n", filename);
            }
            rc = 1;
            goto cleanup;
        }
        /* The Prime scope census (CETTA_PRIME_SCOPE_CENSUS) is written while
         * the main document is read; the program is not run. */
        const char *scope_census = getenv("CETTA_PRIME_SCOPE_CENSUS");
        if (lang->id == CETTA_LANGUAGE_PRIME && scope_census &&
            scope_census[0]) {
            rc = 0;
            goto cleanup;
        }
    }

    if (gslt_language) {
        if (compile_mode) {
            fprintf(stderr,
                    "error: --compile is not a declared %s observation\n",
                    lang->canonical);
            rc = 2;
            goto cleanup;
        }
        Atom **forms = n > 0
            ? cetta_malloc(sizeof(*forms) * (size_t)n) : NULL;
        for (int index = 0; index < n; index++)
            forms[index] = term_universe_get_pinned_atom(
                cetta_library_context_universe(&runtime.libraries), atom_ids[index]);
        CettaGsltLanguageResult observed = {0};
        CettaGsltHornLimits limits = {
            .max_rule_attempts = 10000000u,
            .max_answers = 1000000u,
            .max_depth = 10000u,
        };
        char language_error[512] = {0};
        bool interact_profile = profile &&
            profile->id == CETTA_PROFILE_ZERO_INTERACT;
        if (interact_profile) {
            cleanup.gslt_revisioned_space_provider =
                cetta_gslt_revisioned_space_provider_create_v1(
                    space_engine, &CETTA_ZERO_INTERACT_SPACE_SCHEMA_V1,
                    language_error, sizeof(language_error));
            if (!cleanup.gslt_revisioned_space_provider) {
                free(forms);
                fprintf(
                    stderr,
                    "error: could not bind the revisioned space provider: %s\n",
                    language_error[0] ? language_error : "unknown failure");
                rc = 1;
                goto cleanup;
            }
            cleanup.gslt_abt_provider = cetta_gslt_abt_provider_create_v1(
                &CETTA_ZERO_INTERACT_ABT_SCHEMA_V1, NULL,
                language_error, sizeof(language_error));
            if (!cleanup.gslt_abt_provider) {
                free(forms);
                fprintf(
                    stderr,
                    "error: could not bind the ABT provider: %s\n",
                    language_error[0] ? language_error : "unknown failure");
                rc = 1;
                goto cleanup;
            }
            const CettaGsltProviderRegistryV1 *provider_registries[] = {
                cetta_gslt_revisioned_space_provider_registry_v1(
                    cleanup.gslt_revisioned_space_provider),
                cetta_gslt_abt_provider_registry_v1(
                    cleanup.gslt_abt_provider),
            };
            if (!cetta_gslt_provider_registry_union_v1(
                    provider_registries,
                    sizeof(provider_registries) /
                        sizeof(provider_registries[0]),
                    &cleanup.gslt_physical_providers,
                    language_error, sizeof(language_error))) {
                free(forms);
                fprintf(
                    stderr,
                    "error: could not compose physical providers: %s\n",
                    language_error[0] ? language_error : "unknown failure");
                rc = 1;
                goto cleanup;
            }
        }
        bool executed = interact_profile
            ? cetta_gslt_language_execute_atoms_with_realization_and_providers_v1(
                  gslt_language, gslt_realization,
                  &cetta_zero_interact_provider_catalog_v1,
                  &cleanup.gslt_physical_providers.registry,
                  forms, (size_t)n, &eval_arena, limits,
                  &observed, language_error, sizeof(language_error))
            : cetta_gslt_language_execute_atoms_with_realization(
                  gslt_language, gslt_realization,
                  forms, (size_t)n, &eval_arena, limits,
                  &observed, language_error, sizeof(language_error));
        free(forms);
        if (!executed) {
            fprintf(stderr, "error: generated language execution failed: %s\n",
                    language_error[0] ? language_error : "unknown failure");
            rc = 1;
            goto cleanup;
        }
        if (observed.outcome != CETTA_GSLT_HORN_COMPLETED) {
            fprintf(stderr,
                    "error: generated language execution is incomplete "
                    "(outcome=%u, attempts=%" PRIu64 ")\n",
                    (unsigned)observed.outcome, observed.rule_attempts);
            cetta_gslt_language_result_free(&observed);
            rc = 1;
            goto cleanup;
        }
        ResultSet visible;
        result_set_init(&visible);
        for (size_t index = 0u; index < observed.answer_count; index++)
            result_set_add(&visible, observed.answers[index]);
        if (visible.len == 0u &&
            strcmp(cetta_gslt_language_observation(gslt_language),
                   "bag") == 0)
            fputs("[]\n", stdout);
        else
            write_results(stdout, &visible, lang->id, profile);
        result_set_free(&visible);
        cetta_gslt_language_result_free(&observed);
        if (emit_runtime_stats) {
            CettaRuntimeStats stats;
            cetta_runtime_stats_snapshot(&stats);
            cetta_runtime_stats_print(stderr, &stats);
        }
        rc = 0;
        goto cleanup;
    }

    if (!cetta_runtime_load_prelude(&runtime.space, arena, lang->id, profile)) {
        fprintf(stderr, "error: could not initialize language prelude\n");
        rc = 1;
        goto cleanup;
    }

    int i = 0;
    bool stop_document_sequence = false;
    /* An Error answer ends the run, and so does a form that is refused for
     * its type; PeTTa's runs end at an uncaught error, which is no answer. */
    bool error_answer_ended = false;
    /* A PeTTa file stopped at an uncaught error: SWI-PeTTa's exit status 2. */
    bool petta_uncaught_error = false;
    bool prime_incomplete_seen = false;
    bool prime_oracle_check_failed = false;
    bool petta_answer_without_text = false;
    bool relay_waiting = false;
    bool relay_contract_error = false;
    size_t relay_directive = 0;
    FILE *output_spool = NULL;
    if (!compile_mode && !g_no_results) {
        const char *tmpdir = getenv("TMPDIR");
        if (tmpdir && tmpdir[0] != '\0') {
            char spool_path[512];
            int n = snprintf(spool_path, sizeof spool_path,
                             "%s/cetta-output-spool-XXXXXX", tmpdir);
            if (n > 0 && (size_t)n < sizeof spool_path) {
                int fd = mkstemp(spool_path);
                if (fd >= 0) {
                    output_spool = fdopen(fd, "w+");
                    unlink(spool_path);
                    if (!output_spool)
                        close(fd);
                }
            }
        }
        if (!output_spool)
            output_spool = tmpfile();
        /* Internal answer storage must not resurrect a closed standard
         * channel. No program has run yet, and this stream is still empty. */
        if (output_spool && fileno(output_spool) < 3) {
            int promoted = fcntl(fileno(output_spool), F_DUPFD_CLOEXEC, 3);
            fclose(output_spool);
            output_spool = promoted >= 0 ? fdopen(promoted, "w+") : NULL;
            if (promoted >= 0 && !output_spool) close(promoted);
        }
        if (!output_spool) {
            fprintf(stderr, "error: could not create output spool\n");
            rc = 1;
            goto cleanup;
        }
        cleanup.output_spool = output_spool;
    }

    if (run_cli) {
        uint64_t query_count = 0;
        for (int pos = 0; pos < n;) {
            int width = 0;
            if (main_document_exec_at(cetta_library_context_universe(&runtime.libraries), atom_ids, n, pos, NULL, &width)) {
                query_count++; pos += width;
            } else pos++;
        }
        if (!run_cli_declare_queries(run_cli, query_count)) { rc=1; goto cleanup; }
        for (int file_index = petta_file_arg_cursor + 1;
             petta_file_arg_cursor >= 0 && file_index < petta_file_arg_end; file_index++) {
            AtomId *future_ids = NULL;
            char error[512] = {0};
            int length = parse_metta_file_ids_diagnostic(argv[file_index],
                cetta_library_context_universe(&runtime.libraries), &future_ids, error, sizeof(error));
            if (length < 0) {
                free(future_ids);
                fprintf(stderr, "error: contracted catalogue reader: %s\n", error);
                rc=1; goto cleanup;
            }
            query_count=0;
            for (int pos=0;pos<length;) {
                int width=0;
                if (main_document_exec_at(cetta_library_context_universe(&runtime.libraries),future_ids,length,pos,NULL,&width)) {
                    query_count++; pos+=width;
                } else pos++;
            }
            free(future_ids);
            if (!run_cli_declare_queries(run_cli,query_count)) { rc=1; goto cleanup; }
        }
    }

process_petta_document:

    /*
     * Upstream PeTTa's parse pass registers every top-level equation head
     * before the execution pass begins.  Record only those authored
     * declarations here; executable payloads can add heads later through the
     * ordinary dynamic-definition seam.
     */
    if (lang->id == CETTA_LANGUAGE_PETTA && cleanup.petta_document_open) {
        if (!main_petta_check_slices(&cleanup, &runtime.libraries, &runtime.space,
                                     &atom_ids)) {
            rc = 1;
            goto cleanup;
        }
        n = main_petta_next_slice(&cleanup, cetta_library_context_universe(&runtime.libraries),
                                  &atom_ids, false);
        if (n < 0) {
            rc = 1;
            goto cleanup;
        }
    } else if (lang->id == CETTA_LANGUAGE_PETTA &&
               !main_petta_predeclare_forms(&runtime.libraries, &runtime.space, atom_ids,
                                            n)) {
        fprintf(stderr, "error: could not predeclare PeTTa equation head\n");
        rc = 1;
        goto cleanup;
    }

    /* Compile mode: load all atoms into space, emit LLVM IR, exit */
    if (compile_mode) {
        if (lang_is_mm2) {
            for (int pi = 0; pi < n; pi++) {
                Atom *at = atoms[pi];
                if (atom_is_symbol_id(at, g_builtin_syms.bang)) {
                    pi++;
                    continue;
                }
                /* MM2 stays on the legacy mutable-Atom lane; 1f only makes the
                   MeTTa/HE persistent ingress born-canonical. */
                space_add(&runtime.space, at);
            }
        } else if (lang->id == CETTA_LANGUAGE_PETTA) {
            int pi = 0;
            while (pi < n) {
                int exec_width = 0;
                if (main_document_exec_at(
                        cetta_library_context_universe(&runtime.libraries), atom_ids,
                        n, pi, NULL, &exec_width)) {
                    pi += exec_width;
                    continue;
                }
                int block_end = pi + 1;
                while (block_end < n &&
                       !main_document_exec_at(
                           cetta_library_context_universe(&runtime.libraries), atom_ids,
                           n, block_end, NULL, NULL)) {
                    block_end++;
                }
                MainPettaBlockLoadResult loaded =
                    main_petta_load_declaration_block(
                        &runtime.libraries, &runtime.space, &runtime.registry,
                        cetta_library_context_universe(&runtime.libraries), atom_ids + pi,
                        block_end - pi);
                if (loaded != MAIN_PETTA_BLOCK_LOAD_OK) {
                    if (loaded == MAIN_PETTA_BLOCK_LOAD_FAILED) {
                        fprintf(
                            stderr,
                            "error: could not compile PeTTa declaration block\n");
                    }
                    rc = loaded == MAIN_PETTA_BLOCK_LOAD_FAILED ? 1 : 2;
                    goto cleanup;
                }
                pi = block_end;
            }
        } else {
            int pi = 0;
            while (pi < n) {
                int exec_width = 0;
                if (main_document_exec_at(
                        cetta_library_context_universe(&runtime.libraries), atom_ids,
                        n, pi, NULL, &exec_width)) {
                    pi += exec_width;
                    continue;
                }
                int block_end = pi + 1;
                while (block_end < n &&
                       !main_document_exec_at(
                           cetta_library_context_universe(&runtime.libraries), atom_ids,
                           n, block_end, NULL, NULL)) {
                    block_end++;
                }
                if (!main_check_declaration_block_head_seals(
                        &runtime.space,
                        cetta_library_context_universe(&runtime.libraries),
                        atom_ids + pi, block_end - pi) ||
                    !space_add_atom_ids_batch(
                        &runtime.space, atom_ids + pi,
                        (CettaCount)(block_end - pi))) {
                    fprintf(stderr,
                            "error: could not load declaration block\n");
                    rc = 1;
                    goto cleanup;
                }
                pi = block_end;
            }
        }
        goto petta_document_complete;
    }

    if (lang->id == CETTA_LANGUAGE_HE)
        eval_session_observe_directives();

    /* Process top-level atoms */
petta_next_slice:
    i = 0;
    for (;;) {
        /* Before each form, and after the last, the rules that wait have their
         * turns until none can fire.  One that fails is a form that does. */
        EvalOutcome detailed;
        bool turn = !main_give_turns(&runtime, run_cli, &eval_arena, arena,
                                     eval_hashcons ? hashcons_table : NULL, &detailed);
        if (!turn && i >= n) {
            /* After its last form the program ends once nothing is due outside that
             * a rule waits for. */
            if (!cleanup.petta_document_open &&
                petta_file_arg_cursor + 1 >= petta_file_arg_end && eval_waiting_rest())
                continue;
            break;
        }
        cleanup.atom_first = i;
        /* A form begins: the earlier forms' results are dead, so the thread
         * keeps no decoded copy of theirs. */
        term_universe_decode_top_level_begin(
            cetta_library_context_universe(&runtime.libraries));
        if (lang_is_mm2) {
            Atom *at = atoms[i];

            /* ! prefix → evaluate and print */
            if (atom_is_symbol_id(at, g_builtin_syms.bang) && i + 1 < n) {
                Atom *expr = atoms[i + 1];
                ResultSet rs;
                result_set_init(&rs);
                Atom *administrative = g_durable_admin
                    ? cetta_library_durable_admin(&runtime.libraries, &eval_arena, expr) : NULL;
                if (administrative) result_set_add(&rs,administrative);
                else eval_top_with_registry(&runtime.space, &eval_arena, arena, &runtime.registry, expr, &rs);
                if (cetta_eval_session_process_exit_requested(
                        &runtime.libraries.session)) {
                    rc = cetta_eval_session_process_exit_code(
                        &runtime.libraries.session);
                    run_cli_process_exit(run_cli, rc);
                    result_set_free(&rs);
                    if (runtime.libraries.session.process_control.answer_policy ==
                            CETTA_EXIT_PUBLISH_PRIOR_ANSWERS)
                        goto publish_answers;
                    goto cleanup;
                }
                write_results(output_spool, &rs, lang->id, profile);
                if (!output_spool_whole(output_spool)) {
                    fprintf(stderr, "error: could not write output spool\n");
                    result_set_free(&rs);
                    rc = 1;
                    goto cleanup;
                }
                bool stop_after_error = result_set_has_error(&rs);
                result_set_free(&rs);
                main_form_ends(&runtime, &eval_arena,
                               eval_hashcons ? hashcons_table : NULL);
                i += 2;
                if (stop_after_error) {
                    error_answer_ended = true;
                    break;
                }
                continue;
            }

            /* Otherwise: add to space */
            /* MM2 lowering still owns this mutable syntax. */
            space_add(&runtime.space, at);
            i++;
            continue;
        }

        /* ! prefix and (syn:exec form) are the same source directive. */
        AtomId payload_id = CETTA_ATOM_ID_NONE;
        int exec_width = 0;
        if (turn || main_document_exec_at(
                cetta_library_context_universe(&runtime.libraries), atom_ids, n, i,
                &payload_id, &exec_width)) {
            if (!turn && !run_cli_query_begin(run_cli)) { rc=1; goto cleanup; }
            CettaRegionReader regions = {
                .registry = &runtime.registry, .space = &runtime.space, .persistent = arena};
            if (!turn && lang->id == CETTA_LANGUAGE_PETTA) {
                AtomId *body = &atom_ids[i + exec_width - 1];
                *body = eval_read_registry_words_id(NULL, &regions,
                    cetta_library_context_universe(&runtime.libraries), &eval_arena,
                    arena, *body);
                if (regions.refused) {
                    eval_print_refused_region(stderr, &regions);
                    rc = 1;
                    goto cleanup;
                }
                cetta_petta_prepare_document_forms(
                    &runtime.space, cetta_library_context_universe(&runtime.libraries), atom_ids + i,
                    exec_width);
                if (!main_document_exec_at(
                        cetta_library_context_universe(&runtime.libraries), atom_ids, n, i,
                        &payload_id, &exec_width)) {
                    fprintf(
                        stderr,
                        "error: could not normalize PeTTa source directive\n");
                    rc = 1;
                    goto cleanup;
                }
            }
            if (!turn && lang->id == CETTA_LANGUAGE_RELAY &&
                !main_relay_read(&runtime.libraries, &eval_arena, &payload_id, true)) {
                rc = 1;
                goto cleanup;
            }
            const PettaPlanNode *source_plan = NULL;
            if (!turn && lang->id == CETTA_LANGUAGE_PETTA) {
                Atom *source = term_universe_get_pinned_atom(
                    cetta_library_context_universe(&runtime.libraries), payload_id);
                /* A thread's definitions stand in the space before the
                 * program has recorded them. */
                source_plan = source && petta_program_synchronize_space(
                        runtime.libraries.petta_program, &runtime.space)
                    ? petta_program_plan_current(
                          runtime.libraries.petta_program, source)
                    : NULL;
                if (!source_plan) {
                    fprintf(
                        stderr,
                        "error: could not compile PeTTa occurrence plan\n");
                    rc = 1;
                    goto cleanup;
                }
            }
            /* HE reads a form with the tokens bound before it. */
            Atom *expr = turn ? NULL
                : lang->id == CETTA_LANGUAGE_HE
                ? eval_copy_read_registry_form(&runtime.registry, &regions,
                      cetta_library_context_universe(&runtime.libraries), arena, payload_id)
                : term_universe_copy_atom(cetta_library_context_universe(&runtime.libraries), arena,
                                           payload_id);
            runtime.libraries.session.test_verdict = run_cli ? run_cli_test_verdict : NULL;
            runtime.libraries.session.test_verdict_context = run_cli;
            ResultSet rs;
            ResultSet *results = turn ? &detailed.results : &rs;
            bool detailed_initialized = turn;
            PrimeNeedTracePrinter trace = {0};
            if (!expr && !turn) {
                if (regions.refused)
                    eval_print_refused_region(stderr, &regions);
                else
                    fprintf(stderr, "error: could not decode top-level eval form\n");
                rc = 1;
                goto cleanup;
            }
            if (lang->id == CETTA_LANGUAGE_PRIME)
                prime_arith_oracle_query_begin();
            Atom *administrative = g_durable_admin && !turn
                ? cetta_library_durable_admin(&runtime.libraries, &eval_arena, expr) : NULL;
            bool refused_query = false;
            if (!administrative && !turn && lang->id == CETTA_LANGUAGE_HE && profile &&
                runtime.libraries.session.options.type_check_auto) {
                if (!main_he_check_form(&runtime.space, &eval_arena, expr, profile, false, &rs)) {
                    result_set_free(&rs);
                    rc = 1;
                    goto cleanup;
                }
                refused_query = rs.len != 0;
                if (!refused_query) result_set_free(&rs);
            }
            if (turn) {
                /* DETAILED holds what it gave. */
            } else if (administrative) {
                result_set_init(&rs);
                result_set_add(&rs,administrative);
            } else if (refused_query) {
                /* rs holds the query's errors. */
            } else if (emit_prime_need_trace) {
                eval_outcome_init(&detailed);
                detailed_initialized = true;
                results = &detailed.results;
                trace.out = stderr;
                trace.form = ++g_prime_need_trace_form;
                eval_top_with_registry_outcome(
                    &runtime.space, &eval_arena, arena, &runtime.registry, expr,
                    &detailed, prime_need_trace_answer, &trace);
                fprintf(stderr,
                        "(prime-need:completion %" PRIu64 " %s"
                        " (occurrences %zu) (values %zu) (faults %zu)"
                        " (steps %" PRIu64 "))\n",
                        trace.form,
                        eval_completion_reason(detailed.completion),
                        (size_t)detailed.results.len,
                        (size_t)eval_outcome_value_count(&detailed),
                        (size_t)eval_outcome_fault_count(&detailed),
                        detailed.steps_spent);
            } else if (g_count_only || run_cli ||
                       lang->id == CETTA_LANGUAGE_RELAY ||
                       lang->id == CETTA_LANGUAGE_TMETTA ||
                       lang->id == CETTA_LANGUAGE_PETTA ||
                       lang->id == CETTA_LANGUAGE_PRIME ||
                       (lang->id == CETTA_LANGUAGE_HE && fuel_override_requested &&
                        fuel_override >= 0) ||
                       (profile && cetta_profile_base(profile)->id == CETTA_PROFILE_HE_EXTENDED)) {
                /* Complete directive streams are observed with a tracker, which
                 * claims there are no further answers, so it is always
                 * observed with a completion tracker.  Finite fuel reaches
                 * the search machine through the same tracker; unlimited
                 * queries carry no fuel purse. */
                eval_outcome_init(&detailed);
                detailed_initialized = true;
                results = &detailed.results;
                /* Prime keeps the fuel as the depth of each path; the
                 * outcome only records whether some path ran out. */
                detailed.depth_fuel = lang->id == CETTA_LANGUAGE_PRIME &&
                                      !g_count_only;
                if (lang->id == CETTA_LANGUAGE_PETTA) {
                    eval_top_with_registry_petta_plan_outcome(
                        &runtime.space, &eval_arena, arena, &runtime.registry,
                        expr, source_plan, &detailed);
                } else {
                    eval_top_with_registry_outcome(
                        &runtime.space, &eval_arena, arena, &runtime.registry, expr,
                        &detailed, NULL, NULL);
                }
            } else {
                /* Prime's local judgment budgets return unsettled syntax;
                 * preserve that observation instead of promoting its local
                 * producer cutoff to failure of the enclosing directive. */
                result_set_init(&rs);
                eval_top_with_registry(
                    &runtime.space, &eval_arena, arena, &runtime.registry,
                    expr, &rs);
            }
            if (cetta_eval_session_process_exit_requested(
                    &runtime.libraries.session)) {
                rc = cetta_eval_session_process_exit_code(
                    &runtime.libraries.session);
                run_cli_process_exit(run_cli, rc);
                if (detailed_initialized)
                    eval_outcome_free(&detailed);
                else
                    result_set_free(&rs);
                prime_need_trace_printer_free(&trace);
                if (runtime.libraries.session.process_control.answer_policy ==
                        CETTA_EXIT_PUBLISH_PRIOR_ANSWERS)
                    goto publish_answers;
                goto cleanup;
            }
            bool report_incomplete_and_continue = false;
            CettaEvalCompletion observed = CETTA_EVAL_COMPLETE;
            if (detailed_initialized)
                observed = detailed.completion;
            else if (lang->id == CETTA_LANGUAGE_HE)
                observed = eval_session_directive_completion();
            if (lang->id == CETTA_LANGUAGE_RELAY) ++relay_directive;
            bool waiting = lang->id == CETTA_LANGUAGE_RELAY &&
                observed == CETTA_EVAL_INCOMPLETE_SUSPENDED && !emit_prime_need_trace;
            if (waiting && (!detailed.frontier ||
                    !cetta_relay_preview_pending(&runtime.libraries, detailed.frontier,
                                                  &eval_arena, results))) {
                waiting = false;
                observed = CETTA_EVAL_INCOMPLETE_CAPACITY;
            }
            if (waiting) {
                relay_waiting = true;
                run_cli_query_stop(run_cli, RUN_REPORT_STOP_OBSERVED_INTERRUPTED);
                fprintf(stderr, "relay: query %zu suspended (%zu answers so far)\n",
                        relay_directive, (size_t)results->len);
            } else if (!emit_prime_need_trace && observed != CETTA_EVAL_COMPLETE) {
                /* An incomplete observation is not a finished answer bag.
                 * Logical failure stays a completed empty result. */
                /* A Prime file run reports the query it could not finish
                 * in its place in the output, as an incomplete verdict
                 * rather than an answer list, and goes on with the next
                 * query; the run then exits 1. */
                if ((runtime.libraries.session.experiments & CETTA_EXPERIMENT_FAILURE_VALUES) &&
                    !g_count_only) {
                    report_incomplete_and_continue = true;
                } else if (lang->id == CETTA_LANGUAGE_PRIME && !g_count_only) {
                    fprintf(output_spool, "(Incomplete %s)\n",
                            eval_completion_reason(observed));
                    prime_incomplete_seen = true;
                    report_incomplete_and_continue = true;
                } else {
                    fprintf(
                        stderr,
                        g_count_only
                            ? "error: count observation incomplete: %s\n"
                            : "error: observation incomplete: %s\n",
                        eval_completion_reason(observed));
                    bool resource_fault = lang->id == CETTA_LANGUAGE_PETTA &&
                        (observed == CETTA_EVAL_INCOMPLETE_CAPACITY ||
                         observed == CETTA_EVAL_INCOMPLETE_STACK);
                    if (resource_fault) {
                        CettaErrorPresentation view = {
                            .code = CETTA_DIAGNOSTIC_RESOURCE,
                            .classification = "resource",
                        };
                        snprintf(view.message, sizeof(view.message), "%s",
                            observed == CETTA_EVAL_INCOMPLETE_STACK
                                ? "Evaluator stack exhausted (StackOverflow)"
                                : "Evaluator capacity exhausted");
                        run_cli_query_fault(run_cli, &view);
                    }
                    if (detailed_initialized) eval_outcome_free(&detailed);
                    else result_set_free(&rs);
                    prime_need_trace_printer_free(&trace);
                    rc = resource_fault ? 2 : 1;
                    goto cleanup;
                }
            }
            /* In Prime an Error is a value: it is reported as the query's
             * answer and the run goes on with the next query. */
            bool stop_after_error = !report_incomplete_and_continue &&
                                    !(runtime.libraries.session.experiments & CETTA_EXPERIMENT_FAILURE_VALUES) &&
                                    lang->id != CETTA_LANGUAGE_PRIME &&
                                    result_set_has_error(results);
            if (lang->id == CETTA_LANGUAGE_RELAY && detailed_initialized &&
                detailed.relay_contract_error) {
                /* The individual branch stopped. Publish its diagnostic
                 * alongside all surviving answers and continue the file. */
                relay_contract_error = true;
                stop_after_error = false;
            }
            /* SWI-PeTTa goes on after an Error value, a caught error among
             * them, and stops only at an uncaught one.  The evaluator knows
             * which it was on every path but the generic one.  An uncaught
             * error ends the run with status 2 and no answers, the earlier
             * queries' included, since answers print when the run completes
             * (P-OBS-7): its report goes to stderr, never among answers. */
            if (lang->id == CETTA_LANGUAGE_PETTA && detailed_initialized &&
                detailed.petta_raise_known) {
                stop_after_error = detailed.petta_raised_error;
                petta_uncaught_error = detailed.petta_raised_error;
            }
            error_answer_ended = stop_after_error && !petta_uncaught_error;
            /* An answer that is not a finite tree has no text, and answers
             * are written when the run completes: the queries after it run,
             * and the run then ends with status 2 and no answers
             * (P-GRAPH-5). */
            if (lang->id == CETTA_LANGUAGE_PETTA && !petta_uncaught_error) {
                for (uint32_t i = 0u; i < results->len; i++) {
                    if (atom_structural_has_rational(results->items[i]))
                        petta_answer_without_text = true;
                }
            }
            /* What follows from a rule's firing answers nobody, but where a
             * failure is a value it is not lost. */
            bool answers = !turn || stop_after_error ||
                ((runtime.libraries.session.experiments & CETTA_EXPERIMENT_FAILURE_VALUES) &&
                 result_set_has_error(results));
            if (!petta_uncaught_error && answers) {
                run_cli_answers(run_cli, results->len);
                run_cli_observe_answers(run_cli, results->items, results->len);
            }
            if (petta_uncaught_error) {
                run_cli_query_stop(run_cli, RUN_REPORT_STOP_FAULT);
                Atom *exception = NULL;
                for (uint32_t j = 0u; j < results->len && !exception; j++)
                    if (atom_is_error(results->items[j]))
                        exception = results->items[j];
                Atom *formal = exception && exception->expr.len >= 2u
                    ? exception->expr.elems[1] : NULL;
                bool python_error = formal && formal->kind == ATOM_EXPR &&
                    formal->expr.len >= 3u &&
                    atom_is_symbol(formal->expr.elems[0], "python_error");
                if (run_cli || python_error || atom_is_symbol(formal, "car_atom_empty")) {
                    CettaErrorPresentation view;
                    cetta_error_present(exception, diagnostic_details, &view);
                    run_cli_query_fault(run_cli, &view);
                    fprintf(stderr, "error: uncaught PeTTa error: %s: %s%s\n",
                        view.classification, view.message,
                        view.truncated ? " [truncated]" : "");
                } else {
                    char message[1024];
                    if (exception &&
                        petta_semantics_error_message(
                            &eval_arena, exception,
                            message, sizeof message)) {
                        /* An uncaught error of PeTTa's typecheck
                         * vocabulary reads as the reference prints it,
                         * under the heading of a PeTTa type error. */
                        fprintf(stderr, "PeTTa type error: %s\n", message);
                    } else {
                        /* No answer: the options that hide or count the
                         * answers leave its text as it is. */
                        fputs("error: uncaught PeTTa error: ", stderr);
                        write_petta_results(stderr, results);
                    }
                    for (uint32_t i = 0u; i < results->len; i++) {
                        char *report = cetta_foreign_python_error_report(
                            results->items[i]);
                        if (report) {
                            fprintf(stderr, "%s\n", report);
                            free(report);
                        }
                    }
                }
            } else if (!petta_answer_without_text && answers && !(waiting && g_count_only)) {
                if (!report_incomplete_and_continue ||
                    (runtime.libraries.session.experiments & CETTA_EXPERIMENT_FAILURE_VALUES))
                    write_results(output_spool, results, lang->id, profile);
                /* The trust records of the oracles this answer used, and
                 * a failed check of one, which stops the run.  Without an
                 * answer spool (--no-results) only the check runs. */
                if (lang->id == CETTA_LANGUAGE_PRIME) {
                    if (output_spool)
                        prime_arith_oracle_query_report(output_spool);
                    if (prime_arith_oracle_check_failed()) {
                        if (output_spool)
                            prime_arith_oracle_report_failure(output_spool);
                        prime_oracle_check_failed = true;
                        stop_after_error = true;
                    }
                }
                if (!output_spool_whole(output_spool)) {
                    fprintf(stderr, "error: could not write output spool\n");
                    if (detailed_initialized)
                        eval_outcome_free(&detailed);
                    else
                        result_set_free(&rs);
                    prime_need_trace_printer_free(&trace);
                    rc = 1;
                    goto cleanup;
                }
            }
            if (trace.allocation_failed) {
                fprintf(stderr,
                        "error: could not allocate Prime receipt trace identity\n");
                stop_after_error = true;
                prime_need_trace_failed = true;
            }
            if (trace.graph_incomplete) {
                fprintf(stderr,
                        "error: could not collect a complete Prime receipt graph\n");
                stop_after_error = true;
                prime_need_trace_failed = true;
            }
            if (detailed_initialized)
                eval_outcome_free(&detailed);
            else
                result_set_free(&rs);
            prime_need_trace_printer_free(&trace);
            runtime.libraries.session.test_verdict = NULL;
            runtime.libraries.session.test_verdict_context = NULL;
            main_form_ends(&runtime, &eval_arena,
                           eval_hashcons ? hashcons_table : NULL);
            if (!turn)
                run_cli_query_end(run_cli, !petta_answer_without_text, true);
            /* An executed directive has been consumed even if its answer
             * is an error. A turn between directives has width zero. */
            i += exec_width;
            if (stop_after_error) {
                stop_document_sequence = true;
                break;
            }
            continue;
        }

        CettaRegionReader regions = {
            .registry = &runtime.registry, .space = &runtime.space, .persistent = arena};
        if (lang->id == CETTA_LANGUAGE_PETTA) {
            int block_end = i + 1;
            while (block_end < n &&
                   !main_document_exec_at(
                       cetta_library_context_universe(&runtime.libraries), atom_ids,
                       n, block_end, NULL, NULL)) {
                block_end++;
            }
            for (int form = i; form < block_end && !regions.refused; form++)
                atom_ids[form] = eval_read_registry_words_id(NULL, &regions,
                    cetta_library_context_universe(&runtime.libraries), &eval_arena,
                    arena, atom_ids[form]);
            if (regions.refused) {
                eval_print_refused_region(stderr, &regions);
                rc = 1;
                goto cleanup;
            }
            MainPettaBlockLoadResult loaded =
                main_petta_load_declaration_block(
                    &runtime.libraries, &runtime.space, &runtime.registry,
                    cetta_library_context_universe(&runtime.libraries), atom_ids + i,
                    block_end - i);
            if (loaded != MAIN_PETTA_BLOCK_LOAD_OK) {
                if (loaded == MAIN_PETTA_BLOCK_LOAD_FAILED) {
                    fprintf(
                        stderr,
                        "error: could not compile PeTTa declaration block\n");
                }
                rc = loaded == MAIN_PETTA_BLOCK_LOAD_FAILED ? 1 : 2;
                goto cleanup;
            }
            i = block_end;
            continue;
        }

        /* Each checked form sees the declarations preceding it. */
        bool check_form = lang->id == CETTA_LANGUAGE_HE && profile &&
            runtime.libraries.session.options.type_check_auto;
        int block_end = i + 1;
        while (!check_form && block_end < n &&
               !main_document_exec_at(
                   cetta_library_context_universe(&runtime.libraries), atom_ids,
                   n, block_end, NULL, NULL)) {
            block_end++;
        }
        /* Apply Prime's public naming policy at the authored statement.
         * A protected-original collision does not prevent later statements
         * from loading (cetta_prime_reserved_definition_error). */
        Atom *refused = NULL;
        if (lang->id == CETTA_LANGUAGE_PRIME) {
            for (int k = i; k < block_end && !refused; k++) {
                refused = cetta_prime_reserved_definition_error(
                    &eval_arena,
                    term_universe_get_pinned_atom(cetta_library_context_universe((CettaLibraryContext *)(&runtime.libraries)),
                                           atom_ids[k]));
                if (refused) block_end = k;
            }
        }
        if (refused && block_end == i) {
            atom_print(refused, output_spool);
            fputc('\n', output_spool);
            i++;
            continue;
        }
        if (lang->id == CETTA_LANGUAGE_HE) {
            /* HE reads a form with the tokens bound before it. */
            for (int form = i; form < block_end && !regions.refused; form++)
                atom_ids[form] = eval_read_registry_words_id(
                    &runtime.registry, &regions, cetta_library_context_universe(&runtime.libraries), &eval_arena, arena,
                    atom_ids[form]);
            if (regions.refused) {
                eval_print_refused_region(stderr, &regions);
                rc = 1;
                goto cleanup;
            }
        }
        for (int form = i; lang->id == CETTA_LANGUAGE_RELAY && form < block_end; form++)
            if (!main_relay_read(&runtime.libraries, &eval_arena, &atom_ids[form], false)) {
                rc = 1;
                goto cleanup;
            }
        /* Prime and HE also read each declaration into the program their
         * compiled relations come from. */
        bool planned =
            runtime.libraries.prime_relational_plan_enabled ||
            (lang->id == CETTA_LANGUAGE_HE && runtime.libraries.petta_program);
        if (check_form) {
            Atom *atom = term_universe_get_pinned_atom(
                cetta_library_context_universe(&runtime.libraries), atom_ids[i]);
            ResultSet errors;
            if (!main_he_check_form(&runtime.space, &eval_arena, atom, profile, true, &errors)) {
                result_set_free(&errors);
                rc = 1;
                goto cleanup;
            }
            if (errors.len) {
                write_results(output_spool, &errors, lang->id, profile);
                result_set_free(&errors);
                stop_document_sequence = error_answer_ended = true;
                i++;
                break;
            }
            result_set_free(&errors);
        }
        bool loaded = planned
            ? main_load_planned_declaration_block(
                  runtime.libraries.petta_program, &runtime.space,
                  cetta_library_context_universe(&runtime.libraries), atom_ids + i,
                  block_end - i)
            : (main_check_declaration_block_head_seals(
                   &runtime.space,
                   cetta_library_context_universe(&runtime.libraries),
                   atom_ids + i, block_end - i) &&
               space_add_atom_ids_batch(
                   &runtime.space, atom_ids + i,
                   (CettaCount)(block_end - i)));
        if (!loaded) {
            fprintf(stderr, "error: could not load declaration block\n");
            rc = 1;
            goto cleanup;
        }
        i = block_end;
    }
    /* A document read a slice at a time goes on with its next slice. */
    if (cleanup.petta_document_open && !stop_document_sequence && i >= n) {
        n = main_petta_next_slice(&cleanup, cetta_library_context_universe(&runtime.libraries),
                                  &atom_ids, false);
        if (n < 0) {
            rc = 1;
            goto cleanup;
        }
        if (n == 0) {
            petta_compiled_document_v1_close(&cleanup.petta_document);
            cleanup.petta_document_open = false;
        }
        goto petta_next_slice;
    }

petta_document_complete:
    if (!stop_document_sequence &&
        lang->id == CETTA_LANGUAGE_PETTA &&
        petta_file_arg_cursor >= 0 &&
        petta_file_arg_cursor + 1 < petta_file_arg_end) {
        petta_file_arg_cursor++;
        filename = argv[petta_file_arg_cursor];
        script_path = main_source_origin(&source_origins,
            (size_t)(petta_file_arg_cursor - filename_arg_index), filename);
        cetta_library_context_set_script_path(&runtime.libraries, script_path);
        cetta_library_context_note_document_file(&runtime.libraries, &runtime.space, script_path);

        free(atom_ids);
        atom_ids = NULL;
        cleanup.atom_ids = NULL;
        cleanup.atom_count = 0;
        cleanup.atom_first = 0;
        document_reader_error[0] = '\0';
        n = parse_metta_file_ids_diagnostic(
            filename, cetta_library_context_universe(&runtime.libraries), &atom_ids,
            document_reader_error, sizeof(document_reader_error));
        cleanup.atom_ids = atom_ids;
        cleanup.atom_count = n;
        cleanup.atom_first = 0;
        if (n < 0) {
            if (document_reader_error[0]) {
                fprintf(stderr, "error: compiled PeTTa reader: %s\n",
                        document_reader_error);
            }
            fprintf(stderr, "error: could not read %s\n", filename);
            rc = 1;
            goto cleanup;
        }
        goto process_petta_document;
    }

    if (compile_mode) {
        compile_space_to_llvm(&runtime.space, arena, stdout);
        rc = 0;
        goto cleanup;
    }

    if (petta_answer_without_text && !petta_uncaught_error)
        fputs("error: a PeTTa answer is not a finite term, so it has no "
              "text\n", stderr);
    /* Whoever hides or counts the answers does not see the error among them. */
    if (error_answer_ended && !ferror(stderr) && (g_no_results || g_count_only) &&
        (i < n || he_source_fault))
        fputs("warning: an Error answer ended the run; the rest of the "
              "program was not run\n", stderr);
publish_answers: ;
    bool he_fault_reached = he_source_fault && !stop_document_sequence;
    if (he_fault_reached) {
        fprintf(stderr, "error: compiled HE reader: %s\n",
                document_reader_error[0] ? document_reader_error
                                         : "MeTTa source parse failed");
        fprintf(stderr, inline_text
                ? "error: could not parse inline MeTTa text\n"
                : "error: could not read %s\n", filename);
    }
    bool write_answers = !g_no_results && !petta_uncaught_error && !petta_answer_without_text &&
        !he_fault_reached;
    if (write_answers && !output_spool_whole(output_spool)) {
        fprintf(stderr, "error: could not write output spool\n");
        rc = 1;
        goto cleanup;
    }
    if (write_answers && fseek(output_spool, 0, SEEK_SET) != 0) {
        fprintf(stderr, "error: could not rewind output spool\n");
        rc = 1;
        goto cleanup;
    }
    if (write_answers) {
        char io_buf[8192];
        size_t nread;
        while ((nread = fread(io_buf, 1, sizeof(io_buf), output_spool)) > 0) {
            if (fwrite(io_buf, 1, nread, stdout) != nread) {
                fprintf(stderr, "error: could not flush output spool to stdout\n");
                rc = 1;
                goto cleanup;
            }
        }
        if (ferror(output_spool) || fflush(stdout) != 0) {
            fputs(ferror(output_spool) ? "error: could not read output spool\n"
                                       : "error: could not flush output spool to stdout\n", stderr);
            rc = 1;
            goto cleanup;
        }
    }

    if (emit_runtime_stats) {
        CettaRuntimeStats stats;
        cetta_runtime_stats_snapshot(&stats);
        cetta_runtime_stats_print(stderr, &stats);
    }

    if (!cetta_eval_session_process_exit_requested(&runtime.libraries.session))
      rc = prime_need_trace_failed || prime_incomplete_seen || he_fault_reached || relay_waiting || relay_contract_error ? 1
        : petta_uncaught_error || petta_answer_without_text ? 2 : 0;
    prime_arith_oracle_report_audit(stderr);
    if (prime_oracle_check_failed) rc = 3;

cleanup: {
    eval_session_unobserve_directives();
    bool stdout_ok = !ferror(stdout) && fflush(stdout) == 0 && !ferror(stdout);
    bool stderr_ok = !ferror(stderr) && fflush(stderr) == 0 && !ferror(stderr);
    bool output_ok = stdout_ok && stderr_ok;
    bool cleanup_ok = cetta_main_cleanup(&cleanup);
    if (!output_ok || !cleanup_ok) rc = 1;
    rc = run_cli_finish(run_cli, rc, output_ok, cleanup_ok, run_report_path, run_contract);
    run_cli_free(run_cli);
    return rc;
}
}

typedef struct {
    int argc;
    char **argv;
    int status;
    sigset_t signals; /* those that the program has blocked */
} CettaMainRun;

static void *cetta_main_run(void *context) {
    CettaMainRun *run = context;
    pid_t process = getpid();
    cetta_program_thread_enter();
    (void)pthread_sigmask(SIG_SETMASK, &run->signals, NULL);
    run->status = cetta_main(run->argc, run->argv);
    /* The run guard goes on in a child of the process that it began in.  A
     * fork takes no other thread along, so nobody there joins this one. */
    if (getpid() != process)
        exit(cetta_run_guard_finish(run->status));
    return NULL;
}

int main(int argc,char **argv) {
#ifdef __GLIBC__
    /* A fixed mapping threshold.  glibc raises its threshold after freeing a
     * large mapped block, and the large blocks after that come from the heap
     * and stay with it, so the resident memory depends on the order of
     * allocations: the same live heap left 535 or 559 MB resident, and 487
     * MB with the threshold fixed at 1 MB.  A threshold the user sets is
     * kept. */
    if (!getenv("MALLOC_MMAP_THRESHOLD_"))
        (void)mallopt(M_MMAP_THRESHOLD, 1 << 20);
    /* glibc then stops adapting the threshold from which it gives the end of
     * the heap back, too.  Its 128 KB are less than one request takes and
     * frees, and the heap shrank and grew with every directive of a program:
     * 1,885 system calls for 1,200 directives, and half of its system time. */
    if (!getenv("MALLOC_TRIM_THRESHOLD_"))
        (void)mallopt(M_TRIM_THRESHOLD, 1 << 22);
#endif
    /* Terms are read by calls that nest as deep as the terms do, so the program
     * runs on a deep stack.  Without room for one it runs on this.  The signals of
     * the process are for the program, wherever it runs. */
    CettaMainRun run = {.argc = argc, .argv = argv};
    pthread_t thread;
    (void)cetta_thread_blocks_signals(&run.signals);
    if (cetta_deep_thread_create(&thread, 16u, cetta_main_run, &run) != 0)
        (void)cetta_main_run(&run);
    else
        (void)pthread_join(thread, NULL);
    (void)pthread_sigmask(SIG_SETMASK, &run.signals, NULL);
    return cetta_run_guard_finish(run.status);
}
