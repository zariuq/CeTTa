#ifndef CESTA_JIT_PARAMS_H
#define CESTA_JIT_PARAMS_H

#include "cesta.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define CE_JIT_RENDERER_VERSION 1u
#define CE_JIT_SLOT_PREFIX "cesta_static_params_slot_v1_"
#define CE_JIT_SLOT_MARKER "typedef int cesta_static_params_slot_v1_;"
#define CE_JIT_SLOT_BEGIN  "typedef int cesta_static_params_slot_v1_begin_;"
#define CE_JIT_SLOT_END    "typedef int cesta_static_params_slot_v1_end_;"

enum {
    CE_JP_BOOL = 0,
    CE_JP_I32,
    CE_JP_U32,
    CE_JP_I64,
    CE_JP_U64,
    CE_JP_SIZE
};

typedef struct {
    bool is_signed;
    int64_t s;
    uint64_t u;
} CeJitScalar;

typedef struct {
    CeText name;
    int base_type;
    bool is_array;
    size_t capacity;
    bool has_range;
    CeJitScalar min_v;
    CeJitScalar max_v;
    bool has_default;
    CeJitScalar def_scalar;
    CeJitScalar *def_elems;
    size_t def_nelems;
    bool has_value;
    bool from_input;
    CeJitScalar scalar;
    CeJitScalar *elems;
    size_t nelems;
} CeJitParam;

typedef struct {
    const char *name;
    const char *value;
} CeJitParamKV;

const char *ce_jit_param_type_name(int type);
bool ce_jit_param_is_signed(int type);

/* Parse (static-params ...) or (static-params-schema ...). */
bool ce_jit_params_parse_block(CeArena *arena, const CeAtom *block,
                               CeJitParam **out_params, size_t *out_len,
                               CeError *error);

/* Validate and bind concrete NAME=VALUE inputs against the parsed schema. */
bool ce_jit_params_apply_kv(CeJitParam *params, size_t nparams,
                            const CeJitParamKV *kvs, size_t nkvs,
                            CeError *error);

/* Emit canonical (static-params-schema ...) or concrete (static-params ...). */
void ce_jit_params_write_schema(FILE *f, const CeJitParam *params, size_t nparams);
void ce_jit_params_write_values(FILE *f, const CeJitParam *params, size_t nparams);

/* Canonical macro-free C11 prologue renderers (version CE_JIT_RENDERER_VERSION).
   Abstract rendering declares non-ICE read-only objects wrapped in BEGIN/END
   sentinels for whole-domain --instantiable admission. Concrete rendering emits
   enum constants for int-fitting scalars and pure C11 static const declarations
   for wider scalars and fixed arrays, shared identically by jit-check --param
   and ce_mir_compile_instance. */
bool ce_jit_params_render_abstract(CeArena *arena, const CeJitParam *params,
                                   size_t nparams, CeText *out, CeError *error);
bool ce_jit_params_render_concrete(CeArena *arena, const CeJitParam *params,
                                   size_t nparams, CeText *out, CeError *error);

/* Replace BEGIN..END span with CE_JIT_SLOT_MARKER (build-time --instantiable). */
bool ce_jit_params_strip_abstract_slot(CeArena *arena, CeText closed_c,
                                       CeText *out, CeError *error);

/* Splice concrete prologue in place of the single CE_JIT_SLOT_MARKER (runtime). */
bool ce_jit_params_splice_slot(CeArena *arena, CeText body, CeText replacement,
                               CeText *out, CeError *error);

/* True if IDENT matches any declared static param or array _LEN/_CAP helper. */
bool ce_jit_params_name_matches(const CeJitParam *params, size_t nparams, CeText ident);

#endif
