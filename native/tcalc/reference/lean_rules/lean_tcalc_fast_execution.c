#include "lean_tcalc_session.h"
#include "tcalc_fast_vm.h"

#include <stdlib.h>

typedef struct {
  lean_rule_program rules;
  tcalc_fast_vm *vm;
} fast_execution;

static void destroy(void *state) {
  fast_execution *s = state;
  if (s->vm) tcalc_fast_vm_destroy(s->vm);
  lean_rule_program_free(&s->rules);
  free(s);
}

static bool put(void *state, uint32_t space, tr_term fact) {
  fast_execution *s = state;
  return tcalc_fast_vm_insert(s->vm, space, fact);
}

static bool evaluate(void *state, tr_term goal, size_t budget, size_t *steps, tr_term *out) {
  fast_execution *s = state;
  *out = TR_NONE;
  if (!tcalc_fast_vm_insert(s->vm, 0, goal)) return false;
  *steps = tcalc_fast_vm_run(s->vm, budget);
  tcalc_fast_vm_take_first(s->vm, 4, out);
  return true;
}

static bool find(void *state, uint32_t space, uint32_t head, tr_term key, tr_term *out) {
  fast_execution *s = state;
  *out = TR_NONE;
  tcalc_fast_vm_find_by_key(s->vm, space, head, key, out);
  return true;
}

static bool list(void *state, uint32_t space, uint32_t head, tr_term **out, size_t *count) {
  fast_execution *s = state;
  *count = tcalc_fast_vm_list_by_head(s->vm, space, head, out);
  return true;
}

static bool create(tr_ctx *ctx, const char *path, lean_tcalc_execution *out,
                   char *error, size_t error_size) {
  fast_execution *s = calloc(1, sizeof *s);
  if (!s) return false;
  if (!lean_rule_program_load_file(ctx, path, NULL, -1, &s->rules, error, error_size) ||
      !(s->vm = tcalc_fast_vm_create(ctx, &s->rules.prog))) {
    destroy(s);
    return false;
  }
  *out = (lean_tcalc_execution){s, destroy, put, evaluate, NULL, find, list, s->rules.nrules};
  return true;
}

const lean_tcalc_driver lean_tcalc_default_driver = {LEAN_TCALC_BACKEND_FAST, create};
