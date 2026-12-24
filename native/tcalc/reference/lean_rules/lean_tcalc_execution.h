#ifndef LEAN_TCALC_EXECUTION_H
#define LEAN_TCALC_EXECUTION_H

#include "../../tcalc_solver.h"

/* Decoder and result terms use the session's context. An execution may
 * store its own representation internally. */
typedef struct {
  void *state;
  void (*destroy)(void *);
  bool (*put)(void *, uint32_t space, tr_term);
  bool (*evaluate)(void *, tr_term goal, size_t budget, size_t *steps, tr_term *result);
  void (*finish)(void *, bool accepted);
  /* A missing atom is a successful lookup with a TR_NONE result. */
  bool (*find)(void *, uint32_t space, uint32_t head, tr_term key, tr_term *atom);
  bool (*list)(void *, uint32_t space, uint32_t head, tr_term **atoms, size_t *count);
  size_t rules;
} lean_tcalc_execution;

/* A null path selects the built-in catalogue. An explicit path pins the
 * catalogue to the matching saved presentation. */
typedef bool (*lean_tcalc_execution_factory)(tr_ctx *, const char *, lean_tcalc_execution *,
                                              char *error, size_t error_size);

typedef enum {
  LEAN_TCALC_BACKEND_FAST = 0,
  LEAN_TCALC_BACKEND_C = 1,
  LEAN_TCALC_BACKEND_VERICORE = 2,
  LEAN_TCALC_BACKEND_CHECKED = 3,
  LEAN_TCALC_BACKEND_COMPILED = 4
} lean_tcalc_backend;

/* The host selects its normal ordered executor at link time. Explicit C and
 * x86 profiles use the reference scheduler. */
typedef struct {
  lean_tcalc_backend backend;
  lean_tcalc_execution_factory create;
} lean_tcalc_driver;
extern const lean_tcalc_driver lean_tcalc_default_driver;

#endif
