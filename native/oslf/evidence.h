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
/* Maximum inspections for automatic discovery, checking and preparation
 * across all attempts. This leaves the execution allowance unchanged. */
uint64_t cetta_oslf_transform_planning_limit(uint64_t execution_budget);
/* Borrowed immutable callback tables for clients of tcalc_cli.h.
 * The default planner leaves diagnostics to the caller. The explicit
 * planner reports its decision and the execution and planning counters. */
struct TcalcPlanner;
const struct TcalcPlanner *cetta_oslf_transform_default(void);
const struct TcalcPlanner *cetta_oslf_transform_planner(void);

#ifdef __cplusplus
}
#endif
#endif
