/* lean_rules_format.h - Canonical .tcalc rule-set loader into tcalc_engine.
 *
 * Loads the single-source Lean-generated rule set (renderProgram from
 * TCalcSpec.LeanRules.RuleFormat) into a tc_program over a tr_ctx, with zero
 * hand-coded checker semantics in C. Also supports rule-premise mutation
 * (--drop-rule-premise) for adversarial rule-mutant qualification.
 */
#ifndef LEAN_RULES_FORMAT_H
#define LEAN_RULES_FORMAT_H

#include "../tcalc_engine.h"
#include <stdbool.h>
#include <stddef.h>

typedef struct {
  tc_program  prog;
  tc_rule    *rules;
  size_t      nrules;
  /* Owned per-rule backing arrays (freed by lean_rule_program_free) */
  char      **names;
  tc_pat    **takes;
  tc_pat    **reads;
  tc_make_pat **makes;
  tr_eq     **tells;
  tr_eq     **apart;
  tr_guard  **guards;
  tr_guard_ext **guard_exts;
} lean_rule_program;

/* Load rules from a UTF-8 buffer in canonical RuleFormat S-expression syntax.
 * If drop_rule != NULL, removes premise/guard index `drop_idx` from that rule
 * (0..ntakes-1: take, ntakes..ntakes+nreads-1: read, else guard) as a negative
 * control mutant. Returns true on success; writes error into err_buf on failure. */
bool lean_rule_program_parse(tr_ctx *ctx, const char *text, size_t len,
                             const char *drop_rule, int drop_idx,
                             lean_rule_program *out,
                             char *err_buf, size_t err_cap);

bool lean_rule_program_load_file(tr_ctx *ctx, const char *path,
                                 const char *drop_rule, int drop_idx,
                                 lean_rule_program *out,
                                 char *err_buf, size_t err_cap);

void lean_rule_program_free(lean_rule_program *rp);

#endif /* LEAN_RULES_FORMAT_H */
