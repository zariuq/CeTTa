#ifndef CETTA_OSLF_EVIDENCE_H
#define CETTA_OSLF_EVIDENCE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A fact refers to the source bytes and the interpretation whose outcomes
 * it preserves. A missing or inapplicable proof leaves exploration alone.
 * The stream is flushed before a successful return and remains caller-owned. */
int cetta_oslf_transform_image(const char *text, size_t length, FILE *out, FILE *err);
int cetta_oslf_transform_run(const char *text, size_t length, const char *proof,
                             size_t bytes, FILE *out, FILE *err);
/* Workers includes the calling thread. Only checked independent parts
 * of a final-outcome search are eligible. One preserves ordinary serial
 * mode. A declined parallel attempt publishes no answers. */
int cetta_oslf_transform_run_threads(const char *text, size_t length, const char *proof,
                                    size_t bytes, uint32_t workers, FILE *out, FILE *err);
/* Ask for an order after Transform has elaborated the program and profile.
 * The ordinary runner handles any request the planner cannot settle.
 * No caller-supplied proof or second source parse is required. */
int cetta_oslf_transform_auto(const char *text, size_t length, const char *profile,
                             uint32_t workers, FILE *out, FILE *err);
/* A borrowed, immutable callback table for clients of tcalc_cli.h. */
struct TcalcPlanner;
const struct TcalcPlanner *cetta_oslf_transform_planner(void);

/* A finite two-sorted relation in a .module. Each source denotes a quorum.
 * The JSON image lists its overlap witnesses. The optional Relay output
 * checks the witness matrix against the declaration, including diagonals. */
int cetta_oslf_quorum(const char *file, size_t faults, bool relay,
                      const char *proof, size_t bytes, FILE *out, FILE *err);

#ifdef __cplusplus
}
#endif
#endif
