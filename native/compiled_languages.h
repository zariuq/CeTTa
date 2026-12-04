/* compiled_languages.h - The compiled languages of the build, as their builds declare them
 * (tools/compiled_languages.sh writes runtime/generated/compiled_languages.h): the languages a
 * compiled pipeline runs (CETTA_COMPILED_LANGUAGES, native/compiled_pipeline.c) and the stage modules
 * their programs ask (CETTA_COMPILED_STAGE_MODULES, native/compiled_stage_module.c), each a native
 * module native/native_modules.c registers. */
#ifndef CETTA_COMPILED_LANGUAGES_GENERIC_H
#define CETTA_COMPILED_LANGUAGES_GENERIC_H

/* (the bootstrap binary, which compiles the standard library, runs no compiled language: its registry is
 * empty) */
#ifdef CETTA_STAGE0
#include "runtime/generated/compiled_languages_stage0.h"
#else
/* the build's languages: the default build's registry (every optional language absent), or the one a
 * build with languages names for the registry's units (the Makefile's COMPILED_LANGUAGES_H) */
#ifndef CETTA_COMPILED_LANGUAGES_REGISTRY
#define CETTA_COMPILED_LANGUAGES_REGISTRY "runtime/generated/compiled_languages.h"
#endif
#include CETTA_COMPILED_LANGUAGES_REGISTRY
#endif
#include "src/call_outcome.h"

struct CettaLibraryContext;
struct Space;

/* a stage module's call: the operation of HEAD (its prefix's) on ARGS, false for any other head */
#define X(ID, PREFIX)                                                                                 \
    bool cetta_compiled_stages_##ID(struct CettaLibraryContext *ctx, struct Space *space, Arena *arena, \
                                    Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);
CETTA_COMPILED_STAGE_MODULES
#undef X

#endif /* CETTA_COMPILED_LANGUAGES_GENERIC_H */
