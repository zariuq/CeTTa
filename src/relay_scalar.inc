/* Pure value calls share the prepared-operation tables. No active
 * system, foreign module or ambient file service is consulted. */
#include "str_natives.h"
#include "float_natives.h"
#include "integer_natives.h"
#if CETTA_BUILD_WITH_JSON_GSLT
#include "library_json.h"
#include "generated/cetta_execution_contracts.generated.h"
#endif

static bool relay_scalar_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    if (!call->expr.len || xs[0]->kind != ATOM_SYMBOL) return true;
    const char *name = atom_name_cstr(xs[0]);
#if CETTA_BUILD_WITH_JSON_GSLT
    /* No ambient service dispatch. Use only the JSON value algebra
     * at the arities published by the prepared-operation contracts. */
    if (name && !strncmp(name, "__cetta_lib_json_", 17)) {
        CettaExprLen n = call->expr.len - 1;
        SymbolId head = atom_symbol_current_id(xs[0]);
        /* Relay admits only contracts shared by all dialects. */
        if (!(head == g_builtin_syms.lib_json_capabilities_v1 && n == 1) &&
            !cetta_gslt_prepared_intrinsic_program(head, n, 0u, NULL, NULL, &g_builtin_syms))
            return true;
        *handled = true;
        if (atom_has_vars(call)) return suspend_read(m, b, call);
        if (!relay_data(call)) {
            raise_error(m, call, "ExpectedScalarData");
            return true;
        }
        if (!m->context->json_runtime)
            m->context->json_runtime = cetta_json_library_runtime_v1_new(NULL, 0);
        if (!m->context->json_runtime) return false;
        b->value = cetta_json_library_dispatch_v1(m->context->json_runtime, &m->arena,
                                                   xs[0], xs + 1, (uint32_t)n);
        b->code = NULL;
        return b->value != NULL;
    }
#endif
    if (!name || !(*name == 's' || *name == 'i' || *name == 'f')) return true;
    const CettaStrNative *text = !strncmp(name, "str:", 4) ? cetta_str_native(name+4) : NULL;
    const CettaIntegerNative *integer = !strncmp(name, "integer:", 8) ? cetta_integer_native(name+8) : NULL;
    const CettaFloatNative *number = !strncmp(name, "float:", 6) ? cetta_float_native(name+6) : NULL;
    if (!text && !integer && !number) return true;
    if (strlen(name) != atom_symbol_length(xs[0])) return true;
    uint32_t arity = text ? text->arity : integer ? integer->arity : number->arity;
    if (arity != call->expr.len - 1) return true;
    *handled = true;
    if (atom_has_vars(call)) return suspend_read(m, b, call);
    if (!relay_data(call)) {
        raise_error(m, call, "ExpectedScalarData");
        return true;
    }
    CettaStrRefusal sr = {0};
    CettaIntegerRefusal ir = {0};
    CettaFloatRefusal fr = {0};
    Arena *a = &m->arena;
    Atom *value = text ? text->fn(a, xs+1, &sr) :
        integer ? integer->fn(a, xs+1, &ir) : number->fn(a, xs+1, &fr);
    if (!value) {
        const char *why = sr.reason ? sr.reason : text ? sr.expected :
            integer ? ir.expected : fr.expected;
        if (!why || tm_capacity_failed()) return false;
        Atom *reason = atom_string(a, why);
        Atom *where = sr.reason ? atom_int(a, (int64_t)sr.offset) : atom_unit(a);
        Atom *tag = atom_symbol(a, "Refused");
        if (!reason || !where || !tag || !(value = atom_expr3(a, tag, reason, where)))
            return false;
    }
    b->code = NULL;
    b->value = value;
    return true;
}
