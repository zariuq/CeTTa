/* rc_native_lane_decls.h - the native lane's blocks of the host (rc_native_lane.h), declared for the
 * compiled host that asks them (included before its generated C): native:frames, native:run,
 * native:run-module, native:collect, native:lower, native:lower-kept, native:bind, native:bind-image,
 * native:note, native:note-text, native:tick. */
#ifndef RC_NATIVE_LANE_DECLS_H
#define RC_NATIVE_LANE_DECLS_H

#include "native/rule_runtime/rc_rt.h"

static T *rc_host_native_frames_1(T *d);
static T *rc_host_native_run_1(T *frame);
static T *rc_host_native_run_module_1(T *code);
static T *rc_host_native_collect_0(void);
static T *rc_host_native_lower_1(T *code);
static T *rc_host_native_bind_2(T *code, T *tables);
static T *rc_host_native_bind_image_0(void);
static T *rc_host_native_lower_kept_1(T *code);
static T *rc_host_native_note_2(T *entry, T *code);
static T *rc_host_native_note_text_3(T *entry, T *code, T *size);
static T *rc_host_native_tick_2(T *code, T *id);

#endif /* RC_NATIVE_LANE_DECLS_H */
