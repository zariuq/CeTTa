#include "library_chroma.h"
#include "eval.h"
#include <stdlib.h>
#include <string.h>

#if CETTA_BUILD_WITH_CHROMA
#include "chroma_native_c_abi.h"
#endif

static const char *chroma_abi_version = "chroma-c-abi-v1";
static const char *chroma_upstream_version = "1.5.9";

static Atom *chroma_error(Arena *arena, const char *reason, int64_t code,
                          const char *json_bytes, size_t json_len) {
    return atom_expr(arena, (Atom *[]){
        atom_symbol(arena, "ChromaErrorV1"),
        atom_symbol(arena, reason),
        atom_int(arena, code),
        atom_string_n(arena, json_bytes ? json_bytes : "", json_bytes ? json_len : 0u),
    }, 4u);
}

static Atom *chroma_error_cstr(Arena *arena, const char *reason, int64_t code,
                               const char *json_cstr) {
    return chroma_error(arena, reason, code, json_cstr, json_cstr ? strlen(json_cstr) : 0u);
}

#if CETTA_BUILD_WITH_CHROMA

static const char *chroma_kind = "chroma-store";

typedef struct {
    ChromaNativeHandle *handle;
} ChromaOwner;

static void release_chroma_owner(void *resource) {
    ChromaOwner *owner = resource;
    if (owner->handle) {
        chroma_native_free(owner->handle);
        owner->handle = NULL;
    }
    free(owner);
}

static const char *status_reason(ChromaNativeStatus st) {
    switch (st) {
    case CHROMA_NATIVE_ERR_INVALID_ARGUMENT: return "chroma:invalid-argument";
    case CHROMA_NATIVE_ERR_CLOSED: return "chroma:closed";
    case CHROMA_NATIVE_ERR_OPEN_FAILED: return "chroma:open-failed";
    case CHROMA_NATIVE_ERR_REQUEST_FAILED: return "chroma:request-failed";
    case CHROMA_NATIVE_ERR_PANIC: return "chroma:panic";
    case CHROMA_NATIVE_ERR_ALLOC: return "chroma:capacity";
    default: return "chroma:error";
    }
}

static bool string_bytes(const Atom *atom, const uint8_t **ptr, size_t *len) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_STRING)
        return false;
    *ptr = (const uint8_t *)atom->ground.sval;
    *len = atom_string_len(atom);
    return true;
}

static Atom *chroma_buffer_error(Arena *arena, ChromaNativeStatus st, ChromaNativeBuffer *buf) {
    Atom *err = chroma_error(arena, status_reason(st), (int64_t)st,
                             buf && buf->ptr ? (const char *)buf->ptr : "{}",
                             buf && buf->ptr ? buf->len : 2u);
    if (buf) chroma_native_buffer_free(buf);
    return err;
}

#endif /* CETTA_BUILD_WITH_CHROMA */

bool cetta_chroma_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                       Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    SymbolId op = atom_symbol_current_id(head);
    bool is_info = op == g_builtin_syms.lib_chroma_info;
    bool is_open = op == g_builtin_syms.lib_chroma_open;
    bool is_request = op == g_builtin_syms.lib_chroma_request;
    bool is_close = op == g_builtin_syms.lib_chroma_close;
    if (!is_info && !is_open && !is_request && !is_close) return false;
    if (eval_native_interrupted()) {
        *out = cetta_call_interrupted();
        return true;
    }

    if (is_info) {
        if (nargs != 1u) {
            *out = cetta_call_completed_value(chroma_error_cstr(
                arena, "chroma:invalid-argument", 1,
                "{\"ok\":false,\"status\":1,\"error\":\"InvalidArgumentError\","
                "\"message\":\"chroma:info takes no arguments\"}"));
            return true;
        }
#if CETTA_BUILD_WITH_CHROMA
        Atom *info = atom_expr(arena, (Atom *[]){
            atom_symbol(arena, "ChromaInfoV1"),
            atom_true(arena),
            atom_string(arena, chroma_upstream_version),
            atom_string(arena, chroma_abi_version),
        }, 4u);
#else
        (void)chroma_upstream_version;
        Atom *info = atom_expr(arena, (Atom *[]){
            atom_symbol(arena, "ChromaInfoV1"),
            atom_false(arena),
            atom_string(arena, "disabled"),
            atom_string(arena, chroma_abi_version),
        }, 4u);
#endif
        *out = cetta_call_completed_value(info);
        return true;
    }

#if !CETTA_BUILD_WITH_CHROMA
    (void)ctx;
    (void)args;
    (void)nargs;
    *out = cetta_call_completed_value(chroma_error_cstr(
        arena, "chroma:unavailable", 0,
        "{\"ok\":false,\"status\":0,\"error\":\"UnavailableError\","
        "\"message\":\"CeTTa was built without ENABLE_CHROMA=1\"}"));
    return true;
#else
    Atom *value = NULL;
    if (is_open) {
        const uint8_t *cfg_ptr = NULL;
        size_t cfg_len = 0u;
        if (nargs != 1u || !string_bytes(args[0], &cfg_ptr, &cfg_len)) {
            value = chroma_error_cstr(
                arena, "chroma:invalid-argument", CHROMA_NATIVE_ERR_INVALID_ARGUMENT,
                "{\"ok\":false,\"status\":1,\"error\":\"InvalidArgumentError\","
                "\"message\":\"chroma:open expects a UTF-8 JSON config string\"}");
            goto completed;
        }
        ChromaOwner *owner = calloc(1u, sizeof(*owner));
        if (!owner) {
            value = chroma_error_cstr(
                arena, "chroma:capacity", CHROMA_NATIVE_ERR_ALLOC,
                "{\"ok\":false,\"status\":6,\"error\":\"AllocError\","
                "\"message\":\"failed to allocate chroma-store owner\"}");
            goto completed;
        }
        ChromaNativeBuffer err_buf = {NULL, 0u, 0u};
        ChromaNativeStatus st = chroma_native_open(cfg_ptr, cfg_len, &owner->handle, &err_buf);
        if (st != CHROMA_NATIVE_OK || !owner->handle) {
            free(owner);
            value = chroma_buffer_error(arena, st != CHROMA_NATIVE_OK ? st : CHROMA_NATIVE_ERR_OPEN_FAILED, &err_buf);
            goto completed;
        }
        chroma_native_buffer_free(&err_buf);
        uint64_t id = 0u;
        if (!cetta_native_handle_alloc(ctx, chroma_kind, owner, release_chroma_owner, &id)) {
            release_chroma_owner(owner);
            value = chroma_error_cstr(
                arena, "chroma:capacity", CHROMA_NATIVE_ERR_ALLOC,
                "{\"ok\":false,\"status\":6,\"error\":\"AllocError\","
                "\"message\":\"failed to register chroma-store native handle\"}");
            goto completed;
        }
        Atom *handle_atom = cetta_native_handle_owned_atom(ctx, arena, chroma_kind, id);
        if (!handle_atom) {
            (void)cetta_native_handle_close(ctx, chroma_kind, id);
            value = chroma_error_cstr(
                arena, "chroma:capacity", CHROMA_NATIVE_ERR_ALLOC,
                "{\"ok\":false,\"status\":6,\"error\":\"AllocError\","
                "\"message\":\"failed to wrap chroma-store native handle\"}");
            goto completed;
        }
        value = atom_expr2(arena, atom_symbol(arena, "ChromaOpenedV1"), handle_atom);
        goto completed;
    }

    if (is_request) {
        if (nargs != 2u) {
            value = chroma_error_cstr(
                arena, "chroma:invalid-argument", CHROMA_NATIVE_ERR_INVALID_ARGUMENT,
                "{\"ok\":false,\"status\":1,\"error\":\"InvalidArgumentError\","
                "\"message\":\"chroma:request expects owner and UTF-8 JSON request string\"}");
            goto completed;
        }
        CettaNativeHandleUse use = {0};
        if (!cetta_native_handle_acquire_owned(ctx, chroma_kind, args[0],
                                               CETTA_NATIVE_HANDLE_USE_EXCLUSIVE, &use))
            goto invalid_handle;
        ChromaOwner *owner = cetta_native_handle_use_resource(&use);
        if (!owner || !owner->handle) {
            (void)cetta_native_handle_use_release(&use);
            goto invalid_handle;
        }
        const uint8_t *req_ptr = NULL;
        size_t req_len = 0u;
        if (!string_bytes(args[1], &req_ptr, &req_len)) {
            (void)cetta_native_handle_use_release(&use);
            value = chroma_error_cstr(
                arena, "chroma:invalid-argument", CHROMA_NATIVE_ERR_INVALID_ARGUMENT,
                "{\"ok\":false,\"status\":1,\"error\":\"InvalidArgumentError\","
                "\"message\":\"chroma:request expects a UTF-8 JSON string\"}");
            goto completed;
        }
        ChromaNativeBuffer reply = {NULL, 0u, 0u};
        ChromaNativeStatus st = chroma_native_request(owner->handle, req_ptr, req_len, &reply);
        (void)cetta_native_handle_use_release(&use);
        if (st != CHROMA_NATIVE_OK) {
            value = chroma_buffer_error(arena, st, &reply);
            goto completed;
        }
        Atom *reply_str = atom_string_n(arena, reply.ptr ? (const char *)reply.ptr : "", reply.len);
        chroma_native_buffer_free(&reply);
        value = atom_expr2(arena, atom_symbol(arena, "ChromaReplyV1"), reply_str);
        goto completed;
    }

    /* is_close */
    if (nargs != 1u) {
        value = chroma_error_cstr(
            arena, "chroma:invalid-argument", CHROMA_NATIVE_ERR_INVALID_ARGUMENT,
            "{\"ok\":false,\"status\":1,\"error\":\"InvalidArgumentError\","
            "\"message\":\"chroma:close expects one chroma-store owner\"}");
        goto completed;
    }
    uint64_t id = 0u;
    CettaNativeHandleUse use = {0};
    if (!cetta_native_handle_acquire_owned(ctx, chroma_kind, args[0],
                                           CETTA_NATIVE_HANDLE_USE_EXCLUSIVE, &use))
        goto invalid_handle;
    if (!cetta_native_handle_arg(args[0], chroma_kind, &id)) {
        (void)cetta_native_handle_use_release(&use);
        goto invalid_handle;
    }
    ChromaOwner *owner = cetta_native_handle_use_resource(&use);
    if (!owner || !owner->handle) {
        (void)cetta_native_handle_use_release(&use);
        goto invalid_handle;
    }
    ChromaNativeStatus st = chroma_native_close(owner->handle);
    chroma_native_free(owner->handle);
    owner->handle = NULL;
    (void)cetta_native_handle_use_release(&use);
    (void)cetta_native_handle_close(ctx, chroma_kind, id);
    if (st != CHROMA_NATIVE_OK) {
        value = chroma_error_cstr(
            arena, status_reason(st), (int64_t)st,
            "{\"ok\":false,\"error\":\"CloseError\",\"message\":\"chroma close returned error\"}");
        goto completed;
    }
    value = atom_expr(arena, (Atom *[]){atom_symbol(arena, "ChromaClosedV1")}, 1u);
    goto completed;

invalid_handle:
    value = chroma_error_cstr(
        arena, "chroma:invalid-handle", CHROMA_NATIVE_ERR_CLOSED,
        "{\"ok\":false,\"status\":2,\"error\":\"ClosedError\","
        "\"message\":\"expected a live chroma-store owner\"}");
completed:
    *out = cetta_call_completed_value(value);
    return true;
#endif
}
