/* rc_native_lane_decls.h - the native lane's blocks of the host (rc_native_lane.h), declared for the
 * compiled host that asks them (included before its generated C): native:frames, native:run,
 * native:run-module, native:collect. */
#ifndef RC_NATIVE_LANE_DECLS_H
#define RC_NATIVE_LANE_DECLS_H

#include "native/rule_runtime/rc_rt.h"

static T *rc_host_native_frames_1(T *d);
static T *rc_host_native_run_1(T *frame);
static T *rc_host_native_run_module_1(T *code);
static T *rc_host_native_collect_0(void);

#endif /* RC_NATIVE_LANE_DECLS_H */
