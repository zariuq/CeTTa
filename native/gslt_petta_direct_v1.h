#ifndef CETTA_GSLT_PETTA_DIRECT_V1_H
#define CETTA_GSLT_PETTA_DIRECT_V1_H

#include "atom.h"
#include "language_def_core_v1.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The dialect a lowered program is spelled in.  Both spellings realize the
 * same relations from the same composition; they differ only in how a rule
 * hands its result back.  PeTTa seals a result with quote, which its
 * evaluator strips on return.  HE keeps quote, so the HE spelling writes
 * results bare and declares every generated head and result constructor
 * over Atom domains: a declared head does not evaluate its arguments and a
 * declared constructor is returned as it is.  HE has no once; a semidet
 * call is emitted plainly, since the binding-mode analysis bounds it to
 * one answer. */
typedef enum {
    CETTA_GSLT_DIRECT_TARGET_PETTA_V1 = 0,
    CETTA_GSLT_DIRECT_TARGET_HE_V1 = 1,
    /* C for a closed entry residual: its modes read as a rule module
     * (gslt_rulec_direct_v1.c) that rulec compiles, linked natively
     * instead of evaluated. */
    CETTA_GSLT_DIRECT_TARGET_C_V1 = 2,
    /* tcalc for a closed entry residual, read by demand
     * (gslt_tcalc_direct_v1.c): rules over a set store run by step every.
     * The rule count it reports is the number of tcalc rules written. */
    CETTA_GSLT_DIRECT_TARGET_TCALC_V1 = 3
} CettaGsltDirectTargetV1;

/* Lower the relation-rule fragment of an ordered GSLT composition directly
 * to ordinary MeTTa equations in the target dialect.  The output contains
 * no reflected rule data and requires no source-language interpreter. */
bool cetta_gslt_petta_direct_v1(
    Atom *const *presentations,
    size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    uint8_t **program_out,
    size_t *program_len_out,
    size_t *rule_count_out,
    char source_digest_out[65],
    char *error,
    size_t error_size);

/* Request externally callable binding modes in addition to modes reached from
 * rule bodies.  Each entry is RELATION:BITS, with one 0/1 bit per argument;
 * selected mode bodies remain derived from the authored rules. Each requested
 * mode has a gslt:entry:RELATION:BITS entry preserving its complete answer
 * stream regardless of whether functional specialization is selected. */
bool cetta_gslt_petta_direct_selected_v1(
    Atom *const *presentations,
    size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    const char *const *entry_modes,
    size_t entry_mode_count,
    uint8_t **program_out,
    size_t *program_len_out,
    size_t *rule_count_out,
    char source_digest_out[65],
    char *error,
    size_t error_size);

/* Specialize transitively from the requested entry modes. Public generic
 * relation entries are omitted. PeTTa retains the closed Horn dependencies
 * needed by relational premises under private residual names. */
bool cetta_gslt_petta_direct_closed_v1(
    Atom *const *presentations,
    size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    const char *const *entry_modes,
    size_t entry_mode_count,
    uint8_t **program_out,
    size_t *program_len_out,
    size_t *rule_count_out,
    char source_digest_out[65],
    char *error,
    size_t error_size);

/* A program loaded beside the programs that own some of its sources, as
 * the stages of a language pipeline are: a presentation marked EXTERNAL (a
 * host theory: capability declarations, their modes and their target
 * equations, nothing else) is read for the analysis exactly as a source is,
 * but its declarations and equations are not rendered: the program that owns
 * it renders them once, and the programs that share it are loaded together
 * without answering a host call twice.  CLOSED_ENTRY_RESIDUAL is as in
 * closed_v1; the C target, a closed program, takes no extern presentation. */
bool cetta_gslt_petta_direct_linked_v1(
    Atom *const *presentations, const bool *external, size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    const char *const *entry_modes, size_t entry_mode_count,
    bool closed_entry_residual,
    uint8_t **program_out, size_t *program_len_out, size_t *rule_count_out,
    char source_digest_out[65], char *error, size_t error_size);

/* Consume source-inferred integer completion types, authenticated against the
 * complete ordered composition. The present consumer specializes literal
 * integer calls only; it does not infer integer types from groundness. Like
 * the source operational model, its authority is a fixed ordered program:
 * adding matching runtime equations or replacing its primitives is outside
 * this contract. Variable-domain transport from BNF admission is separate. */
bool cetta_gslt_petta_direct_native_types_v1(
    Atom *const *presentations, size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    const Atom *native_type_packet,
    const char *const *entry_modes, size_t entry_mode_count,
    bool closed_entry_residual,
    uint8_t **program_out, size_t *program_len_out, size_t *rule_count_out,
    char source_digest_out[65], char *error, size_t error_size);

/* Keep the ordinary closed entries and additionally compile a separate
 * domain-specialized family. RELATION:TYPE selects a declared closed entry
 * with one input. Its checked wrapper takes a live language handle, verifies
 * the exact wire identity and admits the input before using that family;
 * failed checks use the ordinary entry. No ground-mode bit acquires a new
 * typing meaning. The caller must supply the digest of the wire decoded into
 * admission_language (the CLI establishes this pairing). As with the ordinary
 * compiler, execution assumes the fixed program and its primitive meanings.
 * Generated worker names are not an access-control boundary: only the checked
 * entry establishes admission. Whole compiler correctness remains separate
 * from source-type inference and the selected guard-partition laws. */
bool cetta_gslt_petta_direct_admitted_v1(
    Atom *const *presentations, size_t presentation_count,
    CettaGsltDirectTargetV1 target,
    const Atom *native_type_packet,
    const char *const *entry_modes, size_t entry_mode_count,
    const CettaLanguageDefCoreV1 *admission_language,
    const char admission_wire_digest[65], const char *admission_entry,
    uint8_t **program_out, size_t *program_len_out, size_t *rule_count_out,
    char source_digest_out[65], char *error, size_t error_size);

#endif
