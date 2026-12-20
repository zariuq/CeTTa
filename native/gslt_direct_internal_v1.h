#ifndef CETTA_GSLT_DIRECT_INTERNAL_V1_H
#define CETTA_GSLT_DIRECT_INTERNAL_V1_H

/*
 * The analysed form of a GSLT composition that the direct compilers share
 * (gslt_petta_direct_v1.c): its relation rules, and the binding modes the
 * analysis derived, each with its input and success groundness and whether
 * it is functional (at most one answer).  The MeTTa targets print these as
 * equations; the C target (gslt_rulec_direct_v1.c) reads them as a rule
 * module that rulec compiles to C; the tcalc target (gslt_tcalc_direct_v1.c)
 * prints them as tcalc rules read by demand.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "gslt_composition_v1.h"

typedef struct {
    const char *name;
    size_t arity;
    /* A capability's declared modes, (oslf-external-relation-modes-v1 NAME
       "BITS"): per argument "1", an input that must be ground, or "0", an
       output the call binds; the capability answers at most once.  NULL for
       a guard, whose call binds nothing. */
    const char *modes;
    /* For a capability whose modes are its inputs and then one output, and
       whose PeTTa realization only computes that output by a function of the
       inputs, (let ?x (F ?a0 ..) (quote (NAME ?a0 .. ?x))): F.  A call then
       applies F to its ground inputs, an ordinary function call, rather than
       calling the realization with its output open.  NULL otherwise. */
    const char *function;
} DirectOperatorV1;

typedef struct {
    DirectOperatorV1 *items;
    size_t len;
    size_t cap;
} DirectOperatorsV1;

typedef struct {
    const CettaGsltRewriteV1 *source;
    size_t source_index;
    Atom *head;
    Atom *body;
    /* from an extern source: read for the analysis, rendered by the program
       that owns the source */
    bool external;
} DirectRuleV1;

typedef struct {
    DirectRuleV1 *items;
    size_t len;
    size_t cap;
} DirectRulesV1;

typedef struct {
    const char *relation;
    size_t arity;
    uint8_t *input_ground;
    uint8_t *success_ground;
    uint8_t functional;
    uint8_t decreasing_self;
    uint8_t input_heads_disjoint;
    uint8_t selected;
    uint8_t admitted;
} DirectBindingModeV1;

typedef struct {
    DirectBindingModeV1 *items;
    size_t len;
    size_t cap;
    /* the composition's capabilities, for rendering a moded capability's
       call as a binding of its outputs */
    const DirectOperatorsV1 *capabilities;
} DirectBindingModesV1;

/* The selected modes of a closed entry residual as a rule module of rulec's
 * IR (gslt_rulec_direct_v1.c): its core rows (the wire) and its binding
 * table.  Every operator of the composition is a constructor the program can
 * read (its inputs may carry constructors its rules never mention).  With
 * ADMITTED_ENTRY (an entry mode of one input, or NULL), the module also has
 * the admitted entry gslt:admitted-entry:MODE of a language and the input,
 * which runs the entry on the input. */
bool cetta_gslt_render_rulec_v1(
    const DirectRulesV1 *rules, const DirectBindingModesV1 *modes,
    const DirectOperatorsV1 *operators,
    const char *const *entry_modes, size_t entry_mode_count,
    const char *admitted_entry,
    const char *source_digest,
    uint8_t **wire_out, size_t *wire_len,
    uint8_t **bindings_out, size_t *bindings_len,
    char *error, size_t error_size);

/* The C target: the wire and binding table compiled by rulec (linked in)
 * into one C translation unit.  The wire, binding table, decision DAGs and
 * census are written beside the C file, at the path
 * cetta_gslt_rulec_set_output_v1 names, as PATH.wire, PATH.bindings,
 * PATH.dag and PATH.census, for rulec_validate and readers. */
void cetta_gslt_rulec_set_output_v1(const char *c_path);
void cetta_gslt_rulec_set_safepoint_v1(const char *safepoint);
/* The MeTTa programs (files of equations, CeTTa's PeTTa lane) whose functions
 * realize the composition's capabilities: a capability whose PeTTa
 * realization applies a function to its inputs is compiled from the
 * function's equations instead of called as an external C function. */
void cetta_gslt_rulec_set_functions_v1(const char *const *paths, size_t count);
/* Functions of those programs the host calls by their judgments (NAME#ARITY),
 * compiled with the module whether or not a capability reaches them. */
void cetta_gslt_rulec_set_function_entries_v1(const char *const *entries, size_t count);
/* Namespaces of the host (NS, e.g. heap:) and host functions (NAME#ARITY): a call of a function no
 * program defines whose name begins with such a namespace, or that is such a function, is a block of
 * the host, the C function rc_host_NAME_N (characters but letters and digits underscores). */
void cetta_gslt_rulec_set_host_namespaces_v1(const char *const *namespaces, size_t count);
/* Namespaces of CeTTa's native modules (NS, e.g. syntax:): a call of a function no program defines
 * whose name begins with one is the native operation of that name (as __cetta_lib_ calls are). */
void cetta_gslt_rulec_set_native_namespaces_v1(const char *const *namespaces, size_t count);
bool cetta_gslt_rulec_compile_v1(
    const uint8_t *wire, size_t wire_len,
    const uint8_t *bindings, size_t bindings_len,
    const char *source_digest,
    uint8_t **c_out, size_t *c_len,
    char *error, size_t error_size);

/* The selected modes of a closed entry residual as a tcalc program read by
 * demand (gslt_tcalc_direct_v1.c).  RULES are the composition's relation
 * rules, its target equations left out: they are another dialect's
 * realization of the capabilities, and tcalc's is its own.  Every selected
 * mode is read; none need be functional.  *rule_count_out is the number of
 * tcalc rules written. */
bool cetta_gslt_render_tcalc_v1(
    const DirectRulesV1 *rules, const DirectBindingModesV1 *modes,
    const DirectOperatorsV1 *operators,
    const char *const *entry_modes, size_t entry_mode_count,
    const char *source_digest,
    uint8_t **out, size_t *out_len, size_t *rule_count_out,
    char *error, size_t error_size);

#endif
