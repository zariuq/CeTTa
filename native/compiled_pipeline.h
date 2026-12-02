/* compiled_pipeline.h - A language defined by a pipeline of stages (a manifest whose root is
 * gslt-language-pipeline-v1, lib/language_pipeline.metta), run with its stages' programs compiled.
 * A compiled language is linked in by its name: a module whose functions are its stage programs'
 * (and its refusal's) compiled, asked by their names (rc_linked.h's RcLinkedFn). */
#ifndef CETTA_COMPILED_PIPELINE_H
#define CETTA_COMPILED_PIPELINE_H

#include "src/atom.h"

#include <stdbool.h>
#include <stdint.h>

/* The pipeline of the manifest run on SOURCE up to STAGE (NULL: its last stage) with its programs
 * compiled, as lib/language_pipeline.metta runs it: the exit status; -1 when the manifest's language
 * is no compiled one (the PeTTa lane runs it). */
int cetta_compiled_pipeline_run(const char *manifest_path, const char *source_path, const char *stage,
                                int prog_argc, char *const *prog_argv);

/* the source, manifest, and program arguments a compiled pipeline is running (its programs'
 * pipeline:current-sources, pipeline:current-manifests, and pipeline:program-args); NULL/0 outside one */
const char *cetta_compiled_pipeline_source(void);
const char *cetta_compiled_pipeline_manifest(void);
int cetta_compiled_pipeline_argc(void);
char *const *cetta_compiled_pipeline_argv(void);

#endif /* CETTA_COMPILED_PIPELINE_H */
