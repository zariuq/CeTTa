/* rc_pipeline.h - A compiled pipeline's state, as its stages' programs read it
 * (native/compiled_pipeline.c): (pipeline:current-sources) the source it runs and
 * (pipeline:current-manifests) its language's manifest, each a list of one (none outside a
 * pipeline), as lib/language_pipeline.metta answers them on the PeTTa lane.  The host's blocks of
 * those functions; included in an instance after rc_cetta_bridge.h and rc_metta_ops.h, their
 * declarations (rc_pipeline_decls.h) before its generated C. */
#ifndef RC_PIPELINE_H
#define RC_PIPELINE_H

#include "native/compiled_pipeline.h"

static T *rc_pipeline_one(const char *s) {
    if (!s) return rc_bridge_empty_expr();
    T *one[1] = {rc_bridge_mk_cstr(s)};
    return rc_metta_expression(NULL, one, 1u);
}
static T *rc_host_pipeline_current_sources_0(void) { return rc_pipeline_one(cetta_compiled_pipeline_source()); }
static T *rc_host_pipeline_current_manifests_0(void) { return rc_pipeline_one(cetta_compiled_pipeline_manifest()); }
static T *rc_host_pipeline_program_args_0(void) {
    int n = cetta_compiled_pipeline_argc();
    char *const *argv = cetta_compiled_pipeline_argv();
    if (n <= 0 || !argv) return rc_bridge_empty_expr();
    T *stack[16];
    T **items = n <= 16 ? stack : (T **)malloc((size_t)n * sizeof(T *));
    if (!items) abort();
    for (int i = 0; i < n; i++) items[i] = rc_bridge_mk_cstr(argv[i] ? argv[i] : "");
    T *out = rc_metta_expression(NULL, items, (uint32_t)n);
    if (items != stack) free(items);
    return out;
}

#endif /* RC_PIPELINE_H */
