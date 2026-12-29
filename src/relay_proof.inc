/* Only an exact, generated value handoff can reach the proof modules.
 * Calls outside the table remain open syntax. Document positions are
 * special: only a host-issued immutable snapshot can supply one. */
#include "native/native_modules.h"

typedef struct {
    const char *name;
    uint32_t arity, documents, signatures;
} RelayProofOperation;

static const RelayProofOperation relay_proof_ops[] = {
#include "generated/relay_proof_ports.inc"
};

static const RelayProofOperation *relay_proof_op(Atom *sym, CettaExprLen nargs) {
    if (!sym || sym->kind != ATOM_SYMBOL) return NULL;
    const char *s = atom_name_cstr(sym);
    if (!s || strncmp(s, "__cetta_lib_", 12)) return NULL;
    if (strlen(s) != symbol_len(g_symbols, atom_symbol_current_id(sym))) return NULL;
    size_t start = 0, end = sizeof relay_proof_ops / sizeof *relay_proof_ops;
    while (start < end) {
        size_t mid = start + (end - start)/2;
        const RelayProofOperation *op = &relay_proof_ops[mid];
        int order = strcmp(s, op->name);
        if (!order && nargs == op->arity) return op;
        if (order < 0 || (!order && nargs < op->arity)) end = mid;
        else start = mid+1;
    }
    return NULL;
}

static Atom *relay_signature_inputs(TmMachine *m, Atom *sequence) {
    if (!sequence || sequence->kind != ATOM_EXPR || sequence->expr.len > INT_MAX-1 ||
        sequence->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    size_t n = sequence->expr.len;
    Atom **paths = n ? work(m, n * sizeof *paths) : NULL;
    if (n && !paths) return NULL;
    for (size_t j = 0; j < n; ++j) {
        paths[j] = relay_document(m->context, &m->arena, sequence->expr.elems[j], false);
        if (!paths[j]) return NULL;
    }
    return atom_expr(&m->arena, paths, n);
}

static bool relay_proof_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    if (!call->expr.len) return true;
    Atom **xs = call->expr.elems;
    Arena *a = &m->arena;
    if (call->expr.len == 2 && (tm_named(xs[0], "__cetta_lib_fs_read_text") ||
        tm_named(xs[0], "__cetta_lib_fs_exists"))) {
        *handled = true;
        if (m->transaction || m->read_only || b->collector->caller) {
            raise_error(m, call, "ReadOnlyEffect");
            return true;
        }
        if (atom_has_vars(xs[1])) return suspend_read(m, b, xs[1]);
        b->value = relay_file_read(m->context, a, xs[1],
            tm_named(xs[0], "__cetta_lib_fs_exists"), &m->episode);
        b->code = NULL;
        return b->value != NULL || m->episode.completion != CETTA_EVAL_COMPLETE;
    }
    if (call->expr.len == 2 && tm_named(xs[0], "document:text")) {
        *handled = true;
        if (atom_has_vars(xs[1])) return suspend_read(m, b, xs[1]);
        b->value = relay_document_text(m->context, a, xs[1], &m->episode);
        b->code = NULL;
        return b->value != NULL || m->episode.completion != CETTA_EVAL_COMPLETE;
    }
    if (call->expr.len == 2 && tm_named(xs[0], "document:info")) {
        *handled = true;
        Atom *info = relay_document(m->context, a, xs[1], true);
        b->value = info ? info : atom_symbol(a, "not-document");
        b->code = NULL;
        return b->value != NULL;
    }
    const RelayProofOperation *op = relay_proof_op(xs[0], call->expr.len - 1);
    if (!op) return true;
    *handled = true;
    if (m->transaction || m->read_only || b->collector->caller) {
        raise_error(m, call, "ReadOnlyEffect");
        return true;
    }
    if (!relay_guest_allowed(m)) return true;
    if (atom_has_vars(call)) return suspend_read(m, b, call);
    Atom *args[32];
    for (uint32_t j = 0; j < op->arity; ++j) {
        uint32_t bit = UINT32_C(1) << j;
        Atom *arg = xs[j+1];
        if (op->documents & bit) arg = relay_document(m->context, a, arg, false);
        if (op->signatures & bit) arg = relay_signature_inputs(m, arg);
        if (!arg) {
            b->code = NULL;
            b->value = atom_symbol(a, "document-required");
            return b->value != NULL;
        }
        args[j] = arg;
    }
    CettaCallOutcome out;
    if (!cetta_native_module_call_active(m->context, m->space, a, xs[0], args, op->arity,
                                          m->context->active_mask, &out)) {
        *handled = false;
        return true;
    }
    switch (out.kind) {
    case CETTA_CALL_VALUE:
        if (!out.term) return false;
        /* A kernel comparison can return a ground Boolean as an
         * expression. It needs no second invocation of an evaluator. */
        if (out.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE &&
            !(out.result_form == CETTA_CALL_RESULT_EXPRESSION &&
              out.term->kind == ATOM_GROUNDED && out.term->ground.gkind == GV_BOOL)) {
            raise_error(m, call, "IncompatibleProofResult");
            return true;
        }
        b->code = NULL;
        b->value = out.term;
        /* A partial operation can give the application back intact. The
         * adapter temporarily replaced its document grants with private
         * reader inputs. Retain the public head and the original operands. */
        if ((op->documents || op->signatures) && out.term->kind == ATOM_EXPR &&
            out.term->expr.len == call->expr.len) {
            bool unchanged = true;
            for (uint32_t j = 0; j < op->arity; ++j) {
                if (out.term->expr.elems[j + 1] != args[j]) { unchanged = false; break; }
            }
            if (unchanged) {
                Atom *held[33];
                held[0] = out.term->expr.elems[0];
                for (uint32_t j = 0; j < op->arity; ++j) held[j + 1] = xs[j + 1];
                b->value = atom_expr(a, held, call->expr.len);
            }
        }
        return b->value != NULL;
    case CETTA_CALL_RAISED:
        m->error = out.term;
        return m->error != NULL;
    case CETTA_CALL_FAILURE: return finish_branch(m, b, false);
    case CETTA_CALL_SUSPENDED:
        m->episode.completion = CETTA_EVAL_INCOMPLETE_SUSPENDED;
        return true;
    case CETTA_CALL_INTERRUPTED:
        m->episode.completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        return true;
    }
    return false;
}
