/* rc_metta_effects_decls.h - the effects of rc_metta_effects.h, declared for the module that calls
 * them (included before the generated C, as rc_metta_ops_decls.h is): the instance's own functions. */
#ifndef RC_METTA_EFFECTS_DECLS_H
#define RC_METTA_EFFECTS_DECLS_H

#include "native/rule_runtime/rc_rt.h"

/* the programs' states: (get-state &NAME), (change-state! &NAME VALUE) */
static T *rc_metta_get_state(T *name);
static T *rc_metta_change_state(T *name, T *value);
/* the programs' spaces: (add-atom &NAME ATOM), (collapse (match &NAME PATTERN TEMPLATE)) */
static T *rc_metta_space_add(T *name, T *atom);
static T *rc_metta_space_match(T *name, T *pattern, T *tmpl);
static T *rc_metta_space_remove(T *name, T *atom);
/* (collapse (gslt:entry:ENTRY (quote CONFIG))): the module's entry run in a heap of its own */
static T *rc_metta_nested_entry(T *entry, T *config);
/* a native operation of CeTTa's libraries: (__cetta_lib_NAME ARGS...) */
static T *rc_metta_native_library_0(T *head);
static T *rc_metta_native_library_1(T *head, T *a);
static T *rc_metta_native_library_2(T *head, T *a, T *b);
static T *rc_metta_native_library_3(T *head, T *a, T *b, T *c);

#endif /* RC_METTA_EFFECTS_DECLS_H */
