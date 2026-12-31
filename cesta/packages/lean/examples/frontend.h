/* Shared by the Lean host, the declaration reader and their callers. */
#ifndef CETTA_LEAN_FRONTEND_H
#define CETTA_LEAN_FRONTEND_H
#include <stdbool.h>
#ifndef CESTA_LEAN_H
#define CESTA_LEAN_TYPES_ONLY
#include "cesta_lean.h"
#undef CESTA_LEAN_TYPES_ONLY
#endif
#undef LeanRef /* Lean's tag for a cell is also the reader's type for an entry. */
#include "CettaKernel.h"

typedef bool (*CettaPoll)(b_lean_obj_arg token);
typedef bool (*CettaStop)(void);

void cetta_gate_lock(void);
bool cetta_gate_try(void);
bool cetta_gate_owned(void);
bool cetta_gate_reading(void);
void cetta_gate_install(lean_obj_arg token);
bool cetta_gate_begin(void);
void cetta_gate_finish(void);
bool cetta_gate_poll(CettaPoll poll);
lean_obj_res cetta_gate_take(void);

bool lean_facts_open(const char *path);
const char *cetta_lean_judge(bool quick, b_lean_obj_arg blocks, CettaStop stop,
                             size_t *accepted, size_t *recalled, bool *decided);
void cetta_lean_forget(bool quick);
const char *cetta_lean_compare(b_lean_obj_arg blocks, const char *text, size_t length);
#endif
