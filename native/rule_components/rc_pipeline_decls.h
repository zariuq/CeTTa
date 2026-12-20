/* rc_pipeline_decls.h - the host's blocks of a compiled pipeline's state (rc_pipeline.h), declared
 * for the module that asks them (included before its generated C). */
#ifndef RC_PIPELINE_DECLS_H
#define RC_PIPELINE_DECLS_H

#include "native/rule_runtime/rc_rt.h"

static T *rc_host_pipeline_current_sources_0(void);
static T *rc_host_pipeline_current_manifests_0(void);
static T *rc_host_pipeline_program_args_0(void);

#endif /* RC_PIPELINE_DECLS_H */
