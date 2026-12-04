/* compiled_stage_module.c - A compiled language's stage operations as CeTTa native operations.
 *
 * A language whose stage programs, on the PeTTa lane, ask its compiled stages by name declares them
 * in its build (tools/compiled_languages.sh): a stage module, the native module that answers the heads
 * that begin with its prefix, and each operation OP of ARITY arguments:
 *   linked   the function FUNCTION#ARITY of a compiled module that answers its functions by name
 *            (rc_linked.h's RC_LINKED_PROVIDE), its answer as it gives it, else (NONE)
 *   image    the atoms of the heap snapshot at the path (mutstore_atoms): a lane that keeps its heap
 *            in spaces builds it from them, as a lane with a heap loads the snapshot itself
 *   setting  a setting's directories, an expression of strings: the environment's variable FUNCTION
 *            when it is set and not empty, else the build's VALUE, each a list separated by colons
 *            whose empty entries are left out (the way a search path is read)
 *   constant the build's string VALUE
 * NONE is the module's symbol.  An operation given another number of arguments answers
 * (Error HEAD "OP expects ARITY argument(s)"), an image operation given anything but one path
 * (Error HEAD "OP expects a path"). */
#include "native/compiled_languages.h"
#include "native/mutstore/mutstore.h"

#include "src/space.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum { CETTA_STAGE_LINKED, CETTA_STAGE_IMAGE, CETTA_STAGE_SETTING, CETTA_STAGE_CONSTANT } CettaStageResult;

typedef struct {
    const char *op;
    CettaStageResult result;
    uint32_t arity;
    bool (*provider)(const char *judgment, Atom **args, uint32_t n, Arena *arena, Atom **out);
    const char *function;
    const char *value;
} CettaStageOp;

/* the directories of a list separated by colons, an expression of strings */
static Atom *stage_directories(Arena *a, const char *list) {
    size_t n = 0u;
    Atom *items[64];
    for (const char *p = list; *p && n < 64u;) {
        const char *end = strchr(p, ':');
        size_t len = end ? (size_t)(end - p) : strlen(p);
        if (len) items[n++] = atom_string_n(a, p, len);
        p += len + (end ? 1u : 0u);
    }
    return atom_expr(a, items, (uint32_t)n);
}

static bool stage_is_path(const Atom *arg) {
    return arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING;
}

/* the atoms of the heap snapshot at the path ARG, or an (Error HEAD WHY) */
static Atom *stage_image_atoms(Arena *a, Atom *head, const Atom *arg) {
    char err[256] = {0};
    size_t len = arg->ground.slen;
    char *path = malloc(len + 1u);
    if (path) {
        memcpy(path, arg->ground.sval, len);
        path[len] = '\0';
    }
    CettaMutStore *st = path ? mutstore_load_file(path, err, sizeof err) : NULL;
    free(path);
    Atom *heap = st ? mutstore_atoms(a, st) : NULL;
    mutstore_free(st);
    return heap ? heap : atom_error(a, head, atom_string(a, err[0] ? err : "out of memory reading the image"));
}

/* (unused in a build whose registry has no stage module) */
static __attribute__((unused)) bool stage_module_call(const char *prefix, const char *none, const CettaStageOp *ops, Arena *arena,
                              Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    const char *name = atom_name_cstr(head);
    size_t n = strlen(prefix);
    if (strncmp(name, prefix, n) != 0) return false;
    const char *op = name + n;
    for (const CettaStageOp *o = ops; o->op; o++) {
        if (strcmp(o->op, op) != 0) continue;
        bool image = o->result == CETTA_STAGE_IMAGE;
        if (nargs != o->arity || (image && !stage_is_path(args[0]))) {
            char why[160];
            if (image)
                snprintf(why, sizeof why, "%s expects a path", o->op);
            else
                snprintf(why, sizeof why, "%s expects %u argument%s", o->op, o->arity, o->arity == 1u ? "" : "s");
            *out = cetta_call_completed_value(atom_error(arena, head, atom_string(arena, why)));
            return true;
        }
        Atom *value = NULL;
        if (image) {
            value = stage_image_atoms(arena, head, args[0]);
        } else if (o->result == CETTA_STAGE_SETTING) {
            const char *set = getenv(o->function);
            value = stage_directories(arena, set && set[0] ? set : o->value);
        } else if (o->result == CETTA_STAGE_CONSTANT) {
            value = atom_string(arena, o->value);
        } else if (!o->provider(o->function, args, nargs, arena, &value) || !value) {
            Atom *e = atom_symbol(arena, none);
            value = atom_expr(arena, &e, 1u);
        }
        *out = cetta_call_completed_value(value);
        return true;
    }
    return false;
}

/* each stage module's call, cetta_compiled_stages_ID (native/native_modules.c registers it) */
#define CETTA_STAGE_MODULE(ID, PREFIX, NONE, OPS)                                                      \
    bool cetta_compiled_stages_##ID(struct CettaLibraryContext *ctx, struct Space *space, Arena *arena, \
                                    Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out) {   \
        (void)ctx;                                                                                      \
        (void)space;                                                                                    \
        return stage_module_call(PREFIX, NONE, OPS, arena, head, args, nargs, out);                     \
    }
#ifdef CETTA_STAGE0
#include "runtime/generated/compiled_stage_ops_stage0.inc"
#else
#ifndef CETTA_COMPILED_STAGE_OPS_REGISTRY
#define CETTA_COMPILED_STAGE_OPS_REGISTRY "runtime/generated/compiled_stage_ops.inc"
#endif
#include CETTA_COMPILED_STAGE_OPS_REGISTRY
#endif
