/* Declaration sessions for cetta --lang lean and lib_lean.
 *
 * The decoder turns lean4export NDJSON into Transform terms. The build selects
 * the ordered driver. The compiled driver uses the generated plan, and the
 * comparison interpreter reads the .tcalc catalogue. Explicit C11 and x86
 * profiles use the reference scheduler. Checked mode compares their decisions.
 * An accepted verdict publishes the declaration named in the request.
 */
#ifndef LEAN_TCALC_SESSION_H
#define LEAN_TCALC_SESSION_H

#include "lean_ndjson_facts.h"
#include "lean_tcalc_execution.h"
#include "lean_rules_format.h"
#include "tcalc_wam_dispatch.h"
#include "../tcalc_engine.h"
#include "../../tcalc_solver.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef enum {
  LEAN_TCALC_PROFILE_STANDARD = 0, /* propext, Classical.choice, Quot.sound */
  LEAN_TCALC_PROFILE_OPEN = 1,     /* permit user axioms */
  LEAN_TCALC_PROFILE_SEALED = 2    /* permit no axioms */
} lean_tcalc_profile;

typedef enum {
  LEAN_TCALC_ACCEPTED = 0,
  LEAN_TCALC_REJECTED = 1,
  LEAN_TCALC_DECLINED = 2,
  LEAN_TCALC_FAULT = 3
} lean_tcalc_verdict;

typedef struct {
  char     *name;
  char      kind[16];
  tr_term   name_term;
  tr_term   decl_fact; /* retained for O(N) proof-axiom BFS */
  uint64_t  type_hash;
  uint64_t  val_hash;
  bool      has_val;
} lean_tcalc_decl_rec;

typedef struct {
  char               *name;
  lean_tcalc_verdict  verdict;
  char                reason[512];
} lean_tcalc_decl_verdict;

typedef struct {
  lean_tcalc_verdict       verdict;
  char                     reason[512];
  char                     input_sha256[65];
  char                    *root_name;
  bool                     has_type_hash;
  uint64_t                 type_hash;
  bool                     has_proof_hash;
  uint64_t                 proof_hash;
  size_t                   decl_count;
  size_t                   steps;
  double                   elapsed_ms;
  char                   **axioms;
  size_t                   naxioms;
  bool                     has_sorry_ax;
  bool                     has_trust_compiler;
  lean_tcalc_decl_verdict *per_decl;
  size_t                   nper_decl;
} lean_tcalc_batch_result;

typedef struct lean_tcalc_session lean_tcalc_session;

const char *lean_tcalc_backend_name(lean_tcalc_backend b);
const char *lean_tcalc_verdict_name(lean_tcalc_verdict v);

/* Resolve default single-source `lean_kernel.tcalc` path (env CETTA_LEAN_RULES,
 * relative paths from cwd or executable directory). Returns true if found. */
bool lean_tcalc_resolve_rules_path(const char *argv0_or_null, char *out, size_t out_cap);

/* Parse profile/backend shorthand used by CLI and lib_lean:
 *   "standard" | "native" | "fast" -> FAST + STANDARD
 *   "open"                         -> FAST + OPEN
 *   "sealed"                       -> FAST + SEALED
 *   "c" | "c11"                    -> C + STANDARD
 *   "c-open"                       -> C + OPEN
 *   "vericore"                     -> VERICORE + STANDARD
 *   "vericore-open"                -> VERICORE + OPEN
 *   "vericore-sealed"              -> VERICORE + SEALED
 *   "checked" | "differential"     -> CHECKED + STANDARD
 *   "checked-open"                 -> CHECKED + OPEN
 */
bool lean_tcalc_parse_profile_spec(const char *spec, lean_tcalc_backend *out_b,
                                   lean_tcalc_profile *out_p, bool *out_unsafe,
                                   bool *out_partial);

lean_tcalc_session *lean_tcalc_session_open(const char *argv0, const char *rules_path,
                                           lean_tcalc_backend backend,
                                           lean_tcalc_profile profile,
                                           bool allow_unsafe, bool allow_partial, size_t max_steps,
                                           char *err_buf, size_t err_cap);
lean_tcalc_session *lean_tcalc_session_new(const char *rules_path,
                                           lean_tcalc_backend backend,
                                           lean_tcalc_profile profile,
                                           bool allow_unsafe,
                                           bool allow_partial,
                                           size_t max_steps,
                                           char *err_buf, size_t err_cap);
lean_tcalc_session *lean_tcalc_session_new_with_execution(const char *rules_path,
                                           lean_tcalc_backend backend,
                                           lean_tcalc_profile profile,
                                           bool allow_unsafe,
                                           bool allow_partial,
                                           size_t max_steps,
                                           lean_tcalc_execution_factory factory,
                                           char *err_buf, size_t err_cap);
void lean_tcalc_session_free(lean_tcalc_session *s);

void lean_tcalc_session_set_budget(lean_tcalc_session *s, size_t max_steps);
size_t lean_tcalc_session_get_budget(const lean_tcalc_session *s);
lean_tcalc_backend lean_tcalc_session_backend(const lean_tcalc_session *s);
size_t lean_tcalc_session_rule_count(const lean_tcalc_session *s);
size_t lean_tcalc_session_decl_count(const lean_tcalc_session *s);
uint64_t lean_tcalc_session_total_steps(const lean_tcalc_session *s);
const char *lean_tcalc_session_rules_path(const lean_tcalc_session *s);

void lean_tcalc_batch_result_free(lean_tcalc_batch_result *r);

/* Check and incrementally admit declarations from an NDJSON file or memory buffer.
 * A terminal rejection leaves the session ready for the next load. If a firing
 * stops before a valid terminal verdict, a new session is required for loads
 * and declaration queries. */
lean_tcalc_verdict lean_tcalc_session_load_file(lean_tcalc_session *s, const char *path,
                                                lean_tcalc_batch_result *out);
lean_tcalc_verdict lean_tcalc_session_load_buffer(lean_tcalc_session *s,
                                                  const char *data, size_t len,
                                                  lean_tcalc_batch_result *out);

/* Query an admitted declaration by dotted Lean name (guillemet-aware). */
bool lean_tcalc_session_lookup_decl(lean_tcalc_session *s, const char *name,
                                    lean_tcalc_decl_rec *out_copy);
void lean_tcalc_decl_rec_free(lean_tcalc_decl_rec *r);

/* Compute transitive axioms for `name` (or all env axioms if `name == NULL`).
 * Caller frees each string and the array. */
bool lean_tcalc_session_axioms(lean_tcalc_session *s, const char *name,
                               char ***out_axioms, size_t *out_n,
                               bool *out_has_sorry, bool *out_has_trust);

/* Format structured JSON explanation for `root_opt` (or last decl if NULL/empty).
 * Missing non-empty `root_opt` returns verdict="fault" with exit code 3 semantics.
 * Caller frees returned heap string. */
char *lean_tcalc_session_explain_json(lean_tcalc_session *s, const char *root_opt,
                                      const lean_tcalc_batch_result *last_opt,
                                      lean_tcalc_verdict *out_verdict);

#endif /* LEAN_TCALC_SESSION_H */
