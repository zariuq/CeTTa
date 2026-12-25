#include "outside_record.h"

#include "match.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ── What the operations do ─────────────────────────────────────────────── */

typedef struct {
    CettaOutsideKind kind;
    const char *family;     /* how the names begin */
    const char *names;      /* how they go on; a trailing '*': all that begin so */
} OutsideKindRow;

#define FREE CETTA_OUTSIDE_FREE
#define KEPT CETTA_OUTSIDE_KEPT
#define LOOKS CETTA_OUTSIDE_LOOKS
#define OWN CETTA_OUTSIDE_OWN
#define WAITS CETTA_OUTSIDE_WAITS
#define ACTS CETTA_OUTSIDE_ACTS

/* The longest name that fits counts, and what fits none acts.  An operation
 * that is told by its first argument what to do has that after a '/'. */
static const OutsideKindRow outside_kinds[] = {
    /* Functions of their arguments. */
    {FREE, "", "str str_value float integer toml yaml part llm_response_body "
               "transform_admit argv format-time space_id"},
    {FREE, "", "math_* json_* list_* bnf_* lbnf_* syntax_* lts_*"},
    /* What they do is done by code of the program that they run. */
    {FREE, "", "outcome_* rhometta_* tcalc_* provenance_* prolog_available "
               "deterministic_equations_run* module_run_source_v1"},
    {OWN, "tcalc_guest_", "*"},
    {LOOKS, "", "current-time random-int random-float"},

    {FREE, "fs_", "os_decode os_encode"},
    {LOOKS, "fs_", "access canonical_path entries exists fd_getxattr fd_number "
                   "fd_stat glob grep_page is_file landlock_abi line_window "
                   "metadata open_directory* open_read read_lines* read_link "
                   "read_text* resolve_path stat* stream_info tail_text tell "
                   "tree_page try_canonical_* walk_current walk_metadata "
                   "walk_open"},
    {OWN, "fs_", "close next_entry read_chunk seek walk_step"},
    {LOOKS, "tar/", "open-read"},
    {OWN, "tar/", "close extract-open extract-read members"},

    /* What it writes the step keeps until it is decided. */
    {KEPT, "system_", "write"},
    {KEPT, "module_", "install_definitions_v1 link_space_v1 populate_v1"},
    {FREE, "system_", "arg* has_args is_flag_arg cpu_count entry_directory "
                      "getpid redact_secrets runtime_root uname"},
    {LOOKS, "system_host/", "*"},
    {FREE, "system_host/", "errno-* executable format-time pid platform "
                           "tmp-max"},
    {ACTS, "system_host/", "dotenv-load env-seal notify"},
    {LOOKS, "system_", "cwd environ env_nonempty getenv_or_default monotonic_ns"},
    {WAITS, "", "system_read_line readln!"},

    /* What io_forward keeps from others it keeps no longer than its transaction lasts:
     * a try that begins again asks for it again. */
    {KEPT, "io_", "address forward retract"},
    {LOOKS, "io_", "capabilities http_head status wait_ready"},
    {OWN, "io_", "cancel http_read poll wait"},
    {FREE, "proc_", "abort_signal"},
    {LOOKS, "proc_", "status"},
    {LOOKS, "host_io/", "graphemes identity json-file json-open markdown-parse "
                        "terminal-cpr-parse terminal-size text-render-spans "
                        "text-wrap volume watch"},
    {OWN, "host_io/", "buffer-* cells changes clean clip close json-step "
                      "json-text"},
    {ACTS, "host_io/", "buffer-write-bytes"},

    {FREE, "store_", "encode decode delta_* integer_window key_* scalar_* "
                     "value_byte_limit"},
    {LOOKS, "store_", "batch_info batch_open blob_open blob_read check_view get "
                      "owner_clone postings_bm25 program_watch_clone "
                      "program_watch_open scan_open scan_reverse_open "
                      "snapshot source_candidates source_context source_info "
                      "source_scan source_view space_changes "
                      "space_point_query_open space_query_info space_query_open "
                      "space_query_source space_view storage_info verify view_*"},
    {LOOKS, "store_recall/", "from-space layout live new query"},
    {OWN, "store_recall/", "append bind local"},
    {OWN, "store_", "batch_add candidate_* close program_watch_check scan_next "
                    "space_query_cancel space_query_checkpoint space_query_next"},
    {LOOKS, "supervise_", "epoch get queue tasks uncertain"},
    {LOOKS, "", "durable_read* chroma_info sqlite_observe"},
    {LOOKS, "act_", "artifact_chunk_size artifact_info artifact_reader "
                    "artifact_root export_info info open snapshot workspace"},
    {OWN, "act_", "artifact_close artifact_read close export_close"},

    {OWN, "tensor:", "builder close freeze* put"},
    {OWN, "dag:", "close"},
    {FREE, "tensor_", "*"},
    {LOOKS, "tensor_", "file_info load* open_all"},
    {ACTS, "tensor_", "save*"},
    {FREE, "crypto/", "compare-digest md5 nip44-* schnorr-* sha256 "
                      "xonly-public-key"},
    {LOOKS, "crypto/", "env-trimmed-* md5-new random-hex sha256-new"},
    {OWN, "crypto/", "md5-* sha256-*"},
    {FREE, "re/", "*"},
    {OWN, "re/", "close relation-close relation-next"},
    {OWN, "postings_", "*"},
    {LOOKS, "postings_", "counts inspect sources_current"},
    {OWN, "", "mork_* mm2_*"},
    {LOOKS, "mork_", "path_of_atom space_atoms space_count_atoms space_match "
                     "space_size"},
    {ACTS, "mork_", "space_dump_act"},

    /* Parsers, languages and their programs are resources with a handle. */
    {OWN, "", "authored_parser_* deterministic_equations_* parser_* source_* "
              "structural_tree_relabel_*"},
    {LOOKS, "", "authored_parser_info authored_parser_load* "
                "authored_parser_parse_* deterministic_equations_load gparse_* "
                "language_def_* parser_compile parser_freeze parser_info "
                "parser_load_* parser_parse_* structural_tree_relabel_apply "
                "structural_tree_relabel_load*"},
    {OWN, "language_def_", "term_close"},
    {LOOKS, "langdef_", "*"},
    {OWN, "langdef_", "close publish"},
    {ACTS, "source_", "read_submission*"},
    {LOOKS, "module_", "assemble_* attach_layer_* base_core_* close_package_* "
                       "compile_language_* core_* declarations_* document_* "
                       "finish_* from_space_* interpret_* join_layers_* "
                       "language_* layer_fields_* package_export_* "
                       "portable_* program_* read_portable_* rewrite_rules_* "
                       "write_portable_*"},
    {LOOKS, "tptp_", "*"},
    {OWN, "tptp_", "reader_*"},
    {LOOKS, "tptp_", "reader_open*"},
    {ACTS, "tptp_", "snapshot_construct*"},

    /* A kernel's theory changes in place, and its values are sealed.  What
     * begins with "try-" answers a failure as a value. */
    {OWN, "hol_", "*"},
    {LOOKS, "hol_", "abs aconv admits* assume axioms beta check-dag* checkpoint "
                    "conclusion deduct-antisym eq-mp event infer inst inst-type "
                    "judge_* kernel mk-comb refl same-payload sequent standard "
                    "stats tcalc term term-data text theorem trans try_* type "
                    "type-data type-of view"},
    {LOOKS, "hol_graph-", "aconv app collect concl const const-type dest-* eq "
                          "hyps id lam physical-stats ports same stats support "
                          "type type-arity type-of tyvar var"},
    {LOOKS, "set_", "judge_* try_*"},
    {OWN, "lean_", "*"},
    {LOOKS, "lean_", "axioms backend check-* environment explain hashes kind "
                     "live name rules same-declaration stats theorem theory"},
    {ACTS, "lean_", "write-derivations"},
    {OWN, "mm0_", "*"},
    {LOOKS, "mm0_", "check-mmb live same-declaration statement stats theorem "
                    "theory"},
    {OWN, "megalodon_", "*"},
    {LOOKS, "megalodon_", "check check-* context conversion-trace convertible "
                          "convertible-bounded declaration dependencies evidence "
                          "gslt-* hyp infer inventory is-* known known-in lookup "
                          "new-* normalize normalize-bounded profile proof-* "
                          "proposition revision session-begin* session-inspect "
                          "session-is-done session-judgment statement tcalc "
                          "tcalc-* term-* theorem-info type-*"},
    {ACTS, "megalodon_", "save-library"},
    {OWN, "seal_", "*"},
    {LOOKS, "seal_", "attenuate instantiate kind lock new new-* nickname now-ms "
                     "open portable read-space reader same-brand seal seal-head "
                     "head-* token-attenuate token-head-* token-mint unseal"},
    {LOOKS, "", "holm_stats holm_view mgm_stats mgm_view"},
    {LOOKS, "", "asp_constrain asp_distinct asp_injections asp_models asp_solve "
                "asp_start asp_state asp_trace asp_nogoods clingo_* ipasir_* "
                "sat_* smt_*"},
    {OWN, "asp_", "close decide next step"},
};

#undef FREE
#undef LOOKS
#undef OWN
#undef WAITS
#undef ACTS

/* How much of NAME one of the names of a row gives; 0: none is it. */
static size_t kind_row_fits(const OutsideKindRow *row, const char *name) {
    size_t family = strlen(row->family);
    if (strncmp(name, row->family, family) != 0)
        return 0u;
    name += family;
    if (strncmp(name, "try-", 4u) == 0)
        name += 4u;
    size_t longest = 0u;
    for (const char *at = row->names; *at;) {
        size_t length = strcspn(at, " ");
        bool prefix = at[length - 1u] == '*';
        size_t given = length - prefix;
        if (strncmp(name, at, given) == 0) {
            if (!prefix && !name[given])
                return SIZE_MAX;
            if (prefix && family + given + 1u > longest)
                longest = family + given + 1u;
        }
        at += length;
        at += strspn(at, " ");
    }
    return longest;
}

static bool kind_is_told(const char *name) {
    size_t length = strlen(name);
    for (size_t i = 0u; i < sizeof(outside_kinds) / sizeof(*outside_kinds); i++)
        if (strncmp(outside_kinds[i].family, name, length) == 0 &&
            outside_kinds[i].family[length] == '/')
            return true;
    return false;
}

CettaOutsideKind cetta_outside_kind(const char *name, const char *told,
                                    bool *alone) {
    static const char library[] = "__cetta_lib_";
    if (strncmp(name, library, sizeof(library) - 1u) == 0)
        name += sizeof(library) - 1u;
    char both[96];
    *alone = !kind_is_told(name);
    if (told && !*alone) {
        int length = snprintf(both, sizeof(both), "%s/%s", name, told);
        if (length < 0 || (size_t)length >= sizeof(both))
            return CETTA_OUTSIDE_ACTS;
        name = both;
    }
    CettaOutsideKind kind = CETTA_OUTSIDE_ACTS;
    size_t longest = 0u;
    for (size_t i = 0u; i < sizeof(outside_kinds) / sizeof(*outside_kinds); i++) {
        size_t fits = kind_row_fits(&outside_kinds[i], name);
        if (fits > longest) {
            longest = fits;
            kind = outside_kinds[i].kind;
        }
    }
    return kind;
}

/* ── The record ─────────────────────────────────────────────────────────── */

static _Noreturn void record_exhausted(void) {
    fputs("fatal: CeTTa step record exhausted memory\n", stderr);
    abort();
}

static void *record_grown(void *items, size_t *capacity, size_t size) {
    *capacity = *capacity ? *capacity * 2u : 8u;
    void *grown = realloc(items, *capacity * size);
    if (!grown)
        record_exhausted();
    return grown;
}

static size_t record_question_add(CettaOutsideRecord *record, Atom *question,
                                  size_t next) {
    if (record->question_len == record->question_capacity)
        record->questions = record_grown(record->questions,
            &record->question_capacity, sizeof(*record->questions));
    record->questions[record->question_len] = (CettaOutsideQuestion){
        .question = question ? atom_deep_copy(&record->arena, question) : NULL,
        .next = next,
    };
    return record->question_len++;
}

static void record_open(CettaOutsideRecord *record) {
    if (record->open)
        return;
    arena_init_detached(&record->arena);
    record->open = true;
    record_question_add(record, NULL, 0u);
    record->questions[0].asked = true;
}

size_t cetta_outside_record_question(CettaOutsideRecord *record, Atom *question) {
    record_open(record);
    /* Mostly they are asked in the order in which they were asked before. */
    size_t others = record->question_unasked ? record->question_len - 1u : 0u;
    for (size_t i = 0u; i < others; i++) {
        size_t at = 1u + (record->question_next + i) % others;
        if (!record->questions[at].asked &&
            atom_alpha_eq(record->questions[at].question, question)) {
            record->questions[at].asked = true;
            record->question_unasked--;
            record->question_next = at;
            return at;
        }
    }
    size_t added = record_question_add(record, question, record->given);
    record->questions[added].asked = true;
    record->question_next = added;
    return added;
}

/* Whether AT is an entry of QUESTION that lost tries left. */
static bool record_holds(const CettaOutsideRecord *record, size_t question,
                         size_t at) {
    return at < record->given && record->entries[at].question == question;
}

/* This try does at QUESTION's place what no entry there tells. */
static CettaOutsideAnswer record_differs(CettaOutsideRecord *record,
                                         size_t question,
                                         const CettaOutsideEntry **entry) {
    size_t *next = &record->questions[question].next;
    for (size_t at = *next; record_holds(record, question, at); at++)
        if (record->entries[at].acts || record->entries[at].moves) {
            *entry = &record->entries[at];
            return CETTA_OUTSIDE_PARTED;
        }
    /* What the lost tries only looked at is older than what is seen now. */
    *next = record->given;
    return CETTA_OUTSIDE_NEW;
}

CettaOutsideAnswer cetta_outside_record_ask(CettaOutsideRecord *record,
        size_t question, Atom *call, bool parts, const CettaOutsideEntry **entry) {
    *entry = NULL;
    if (!record->given)
        return CETTA_OUTSIDE_NEW;
    size_t *next = &record->questions[question].next;
    for (size_t at = *next; record_holds(record, question, at); at++) {
        const CettaOutsideEntry *kept = &record->entries[at];
        if (kept->call && !kept->spent && atom_alpha_eq(kept->call, call)) {
            *next = at + 1u;
            *entry = kept;
            return CETTA_OUTSIDE_GIVEN;
        }
        if (kept->acts || kept->moves)
            break;
    }
    return parts ? record_differs(record, question, entry) : CETTA_OUTSIDE_NEW;
}

CettaOutsideAnswer cetta_outside_record_ask_print(CettaOutsideRecord *record,
        size_t question, unsigned channel, const char *text, size_t length,
        const CettaOutsideEntry **entry) {
    *entry = NULL;
    if (!record->given)
        return CETTA_OUTSIDE_NEW;
    size_t *next = &record->questions[question].next;
    size_t at = *next;
    while (record_holds(record, question, at) && !record->entries[at].acts)
        at++;
    if (record_holds(record, question, at)) {
        const CettaOutsideEntry *kept = &record->entries[at];
        if (!kept->call && kept->channel == channel && kept->length == length &&
            memcmp(kept->text, text, length) == 0) {
            *next = at + 1u;
            return CETTA_OUTSIDE_GIVEN;
        }
    }
    return record_differs(record, question, entry);
}

void cetta_outside_record_keep(CettaOutsideRecord *record,
                               const CettaOutsideEntry *entry) {
    record_open(record);
    if (record->len == record->capacity)
        record->entries = record_grown(record->entries, &record->capacity,
                                       sizeof(*record->entries));
    CettaOutsideEntry *kept = &record->entries[record->len++];
    *kept = *entry;
    if (entry->call)
        kept->call = atom_deep_copy(&record->arena, entry->call);
    if (entry->reply.term)
        kept->reply.term = atom_deep_copy(&record->arena, entry->reply.term);
    if (entry->reply.delayed)
        kept->reply.delayed = atom_deep_copy(&record->arena, entry->reply.delayed);
    if (entry->length) {
        char *text = arena_alloc(&record->arena, entry->length);
        memcpy(text, entry->text, entry->length);
        kept->text = text;
    }
    if (!entry->acts)
        return;
    record->acted_len = record->len;
    record->acted_questions = record->question_len;
    record->acted = arena_mark(&record->arena);
}

void cetta_outside_record_hold(CettaOutsideRecord *record, CettaOutsideLetGo *let_go,
                               void *context, uint64_t subject) {
    if (record->hold_len == record->hold_capacity)
        record->holds = record_grown(record->holds, &record->hold_capacity,
                                     sizeof(*record->holds));
    record->holds[record->hold_len++] = (CettaOutsideKept){let_go, context, subject};
}

void cetta_outside_record_take_holds(CettaOutsideRecord *to, CettaOutsideRecord *from) {
    for (size_t i = 0u; i < from->hold_len; i++)
        cetta_outside_record_hold(to, from->holds[i].let_go, from->holds[i].context,
                                  from->holds[i].subject);
    from->hold_len = 0u;
}

bool cetta_outside_record_made(const CettaOutsideRecord *record, const Atom *id,
                               bool ever) {
    size_t from = ever ? 0u : record->acted_len > record->given ? record->acted_len
                                                                : record->given;
    for (size_t at = record->len; at > from; at--) {
        const Atom *reply = record->entries[at - 1u].reply.term;
        if (reply && reply->kind == ATOM_EXPR && reply->expr.len == 2u &&
            atom_eq(reply->expr.elems[1], (Atom *)id))
            return true;
    }
    return false;
}

/* The entries from FROM on, those of each question after one another, are what
 * lost tries left for the next one. */
static void record_give(CettaOutsideRecord *record, size_t from) {
    size_t len = record->len - from;
    CettaOutsideEntry *entries = record->entries;
    CettaOutsideEntry *copy = len ? malloc(len * sizeof(*copy)) : NULL;
    if (len && !copy)
        record_exhausted();
    if (len)
        memcpy(copy, entries + from, len * sizeof(*copy));
    CettaOutsideQuestion *questions = record->questions;
    for (size_t i = 0u; i < record->question_len; i++)
        questions[i].next = 0u;
    for (size_t i = 0u; i < len; i++)
        questions[copy[i].question].next++;
    size_t at = from;
    for (size_t i = 0u; i < record->question_len; i++) {
        size_t count = questions[i].next;
        questions[i].next = at;
        at += count;
    }
    for (size_t i = 0u; i < len; i++)
        entries[questions[copy[i].question].next++] = copy[i];
    /* Each NEXT stands at the end of its entries now, where the others' begin. */
    at = from;
    for (size_t i = 0u; i < record->question_len; i++) {
        size_t end = questions[i].next;
        questions[i].next = at;
        at = end;
    }
    record->given = record->len;
    free(copy);
}

void cetta_outside_record_again(CettaOutsideRecord *record) {
    if (!record->acted_len) {
        cetta_outside_record_end(record);
        return;
    }
    arena_reset(&record->arena, record->acted);
    record->len = record->acted_len;
    record->question_len = record->acted_questions;
    record->question_unasked = record->question_len - 1u;
    record->question_next = 0u;
    for (size_t i = 1u; i < record->question_len; i++)
        record->questions[i].asked = false;
    record_give(record, 0u);
}

void cetta_outside_record_absorb(CettaOutsideRecord *to, CettaOutsideRecord *from) {
    if (!from->acted_len)
        return;
    record_open(to);
    cetta_outside_record_take_holds(to, from);
    /* What this try of TO has come to so far is behind it. */
    size_t before = to->len, questions = to->question_len;
    for (size_t i = 1u; i < from->acted_questions; i++)
        record_question_add(to, from->questions[i].question, before);
    for (size_t i = 0u; i < from->acted_len; i++) {
        CettaOutsideEntry entry = from->entries[i];
        if (entry.question)
            entry.question += (uint32_t)(questions - 1u);
        cetta_outside_record_keep(to, &entry);
    }
    to->question_unasked += from->acted_questions - 1u;
    record_give(to, before);
}

const CettaOutsideEntry *cetta_outside_record_left(
    const CettaOutsideRecord *record, bool search, size_t *at) {
    while (*at < record->given) {
        const CettaOutsideEntry *entry = &record->entries[*at];
        size_t place = (*at)++;
        const CettaOutsideQuestion *question = &record->questions[entry->question];
        if (entry->acts && place >= question->next &&
            (question->asked || !search))
            return entry;
    }
    return NULL;
}

void cetta_outside_record_end(CettaOutsideRecord *record) {
    CettaOutsideRecord ended = *record;
    *record = (CettaOutsideRecord){0};
    if (ended.open)
        arena_free(&ended.arena);
    free(ended.entries);
    free(ended.questions);
    for (size_t i = 0u; i < ended.hold_len; i++)
        ended.holds[i].let_go(ended.holds[i].context, ended.holds[i].subject);
    free(ended.holds);
}
