#include "foreign.h"
#include "foreign_provider.h"
#include "error_presentation.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

struct CettaForeignRuntime {
    int unavailable;
};

void cetta_foreign_drain_releases(void) {}
uint32_t cetta_foreign_objects_any_enabled = 0u;

void cetta_foreign_enable_objects(CettaForeignRuntime *rt, Registry *r) { (void)rt; (void)r; }
bool cetta_foreign_object_head(CettaForeignRuntime *rt, const char *name) {
    (void)rt; (void)name; return false;
}
Atom *cetta_foreign_object_wrap(CettaForeignRuntime *rt, Arena *a, void *object) {
    (void)rt; (void)a; (void)object; return NULL;
}
void *cetta_foreign_object_borrow(const Atom *a) { (void)a; return NULL; }
void *cetta_foreign_python_value(const Atom *a) { (void)a; return NULL; }
void *cetta_foreign_python_owner_new(CettaForeignRuntime *rt) { (void)rt; return NULL; }
void *cetta_foreign_python_owner(CettaForeignRuntime *rt) { (void)rt; return NULL; }
void *cetta_foreign_python_exception(const Atom *a) { (void)a; return NULL; }
void *cetta_foreign_python_he_exception(const Atom *a) { (void)a; return NULL; }
Atom *cetta_foreign_he_error_value(Arena *a, Atom *call, Atom *error) {
    (void)a; (void)call; (void)error; return NULL;
}
bool cetta_foreign_object_provider_callable(Space *s, const Atom *a) { (void)s; (void)a; return false; }
bool cetta_foreign_object_binding_candidate(Space *s, const Atom *a) { (void)s; (void)a; return false; }
bool cetta_foreign_object_provider_open(Space *s, const CettaInvocation *i, CettaOwnedExecution *e, CettaEvalCompletion *c) {
    (void)s; (void)i; (void)e; (void)c; return false;
}

static const char *CETTA_FOREIGN_DISABLED_MSG =
    "python foreign modules require a build with CPython (BUILD=cpython or BUILD=main)";

static void set_reason(char *reason, size_t reason_sz, const char *msg) {
    if (!reason || reason_sz == 0)
        return;
    snprintf(reason, reason_sz, "%s", msg ? msg : "");
}

static bool path_has_suffix(const char *path, const char *suffix) {
    size_t plen;
    size_t slen;
    if (!path || !suffix)
        return false;
    plen = strlen(path);
    slen = strlen(suffix);
    if (plen < slen)
        return false;
    return strcmp(path + plen - slen, suffix) == 0;
}

static bool directory_has_python_entry(const char *path) {
    char init_path[PATH_MAX];
    int n;
    n = snprintf(init_path, sizeof(init_path), "%s/__init__.py", path);
    if (!(n > 0 && (size_t)n < sizeof(init_path)))
        return false;
    return access(init_path, R_OK) == 0;
}

const char *cetta_module_format_name(CettaModuleFormatKind kind) {
    switch (kind) {
    case CETTA_MODULE_FORMAT_METTA:
        return "metta";
    case CETTA_MODULE_FORMAT_FOREIGN:
        return "foreign";
    case CETTA_MODULE_FORMAT_MORK_ACT:
        return "mork-act";
    case CETTA_MODULE_FORMAT_MM2:
        return "mm2";
    }
    return "unknown";
}

const char *cetta_foreign_backend_name(CettaForeignBackendKind kind) {
    switch (kind) {
    case CETTA_FOREIGN_BACKEND_NONE:
        return "none";
    case CETTA_FOREIGN_BACKEND_PYTHON:
        return "python";
    }
    return "unknown";
}

bool cetta_foreign_resolve_candidate(const char *candidate,
                                     char *out, size_t out_sz,
                                     CettaModuleFormat *format_out,
                                     char *reason, size_t reason_sz) {
    struct stat st;

    (void)out;
    (void)out_sz;
    set_reason(reason, reason_sz, "");
    if (!candidate || stat(candidate, &st) != 0)
        return false;
    bool file = S_ISREG(st.st_mode) && path_has_suffix(candidate, ".py") &&
        access(candidate, R_OK) == 0;
    bool package = S_ISDIR(st.st_mode) && directory_has_python_entry(candidate);
    if (file || package) {
        /* Recognized source without a provider. Preserve that distinction
         * from an absent module through the ordinary resolver. */
        if (format_out)
            *format_out = (CettaModuleFormat){
                .kind = CETTA_MODULE_FORMAT_FOREIGN,
                .foreign_backend = CETTA_FOREIGN_BACKEND_NONE,
            };
        set_reason(reason, reason_sz, CETTA_FOREIGN_DISABLED_MSG);
    }
    return false;
}

CettaForeignRuntime *cetta_foreign_runtime_new(void) {
    CettaForeignRuntime *rt = malloc(sizeof(CettaForeignRuntime));
    if (!rt) return NULL;
    rt->unavailable = 1;
    return rt;
}

void cetta_foreign_runtime_free(CettaForeignRuntime *rt) {
    free(rt);
}

void cetta_foreign_global_shutdown(void) {
}

bool cetta_foreign_he_module_execute(CettaForeignRuntime *rt,
                                     const char *canonical_path,
                                     const uint8_t *source, size_t length,
                                     Arena *arena,
                                     CettaForeignHEModule **out,
                                     Atom **error_out) {
    (void)rt;
    (void)canonical_path;
    (void)source;
    (void)length;
    if (out)
        *out = NULL;
    if (error_out)
        *error_out = atom_symbol(arena, CETTA_FOREIGN_DISABLED_MSG);
    return false;
}

void cetta_foreign_he_module_release(CettaForeignHEModule *module) {
    (void)module;
}

bool cetta_foreign_he_module_exports(CettaForeignHEModule *module, Arena *arena,
                                     CettaForeignHEExport **exports_out,
                                     size_t *count_out, Atom **error_out) {
    (void)module;
    if (exports_out)
        *exports_out = NULL;
    if (count_out)
        *count_out = 0u;
    if (error_out)
        *error_out = atom_symbol(arena, CETTA_FOREIGN_DISABLED_MSG);
    return false;
}

void cetta_foreign_he_exports_free(CettaForeignHEExport *exports, size_t count) {
    (void)exports;
    (void)count;
}

bool cetta_foreign_load_module(CettaForeignRuntime *rt,
                               const char *canonical_path,
                               Space *target_space,
                               Arena *persistent_arena,
                               Atom **error_out) {
    (void)rt;
    (void)canonical_path;
    (void)target_space;
    if (error_out)
        *error_out = atom_symbol(persistent_arena, CETTA_FOREIGN_DISABLED_MSG);
    return false;
}

bool cetta_foreign_is_callable_atom(Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED && cetta_foreign_provider_callable(atom);
}

bool cetta_foreign_call(CettaForeignRuntime *rt,
                        Space *space,
                        Arena *a,
                        Atom *callable,
                        Atom **args,
                        uint32_t nargs,
                        ResultSet *rs,
                        Atom **error_out) {
    (void)rt;
    (void)space;
    (void)a;
    (void)callable;
    (void)args;
    (void)nargs;
    (void)rs;
    if (error_out)
        *error_out = atom_symbol(a, CETTA_FOREIGN_DISABLED_MSG);
    return false;
}

bool cetta_foreign_dispatch_native_results(CettaForeignRuntime *rt,
                                           Space *space,
                                           Arena *a,
                                           Atom *head,
                                           Atom **args,
                                           uint32_t nargs,
                                           ResultSet *results,
                                           CettaCallOutcome *end) {
    (void)rt;
    (void)space;
    (void)a;
    (void)head;
    (void)args;
    (void)nargs;
    (void)results;
    (void)end;
    /* An optional adapter may interpret these forms, but its absence does not
       change the language into an eager error semantics.  Decline dispatch so
       the ordinary evaluator preserves unknown foreign syntax as authored. */
    return false;
}

bool cetta_foreign_call_native(CettaForeignRuntime *rt,
                               Space *space,
                               Arena *a,
                               Atom *head,
                               Atom **args,
                               uint32_t nargs,
                               CettaCallOutcome *out) {
    (void)rt;
    (void)space;
    (void)a;
    (void)head;
    (void)args;
    (void)nargs;
    (void)out;
    return false;
}

char *cetta_foreign_python_error_report(Atom *error) {
    (void)error;
    return NULL;
}

bool cetta_foreign_exception_detail(Atom *value, char *out, size_t capacity,
                                    bool *truncated) {
    (void)value;
    if (out && capacity) out[0]='\0';
    if (truncated) *truncated=false;
    return false;
}
