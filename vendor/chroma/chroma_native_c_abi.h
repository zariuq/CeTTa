#ifndef CHROMA_NATIVE_C_ABI_H
#define CHROMA_NATIVE_C_ABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Opaque handle owning an in-process pinned Chroma 1.5.9 Frontend, System,
 * and Tokio runtime. No HTTP/TCP listener is created. */
typedef struct ChromaNativeHandle ChromaNativeHandle;

/* Rust-allocated UTF-8 byte buffer returned by open/request.
 * Callers must release non-empty buffers with chroma_native_buffer_free(). */
typedef struct ChromaNativeBuffer {
    uint8_t *ptr;
    size_t len;
    size_t cap;
} ChromaNativeBuffer;

typedef enum ChromaNativeStatus {
    CHROMA_NATIVE_OK = 0,
    CHROMA_NATIVE_ERR_INVALID_ARGUMENT = 1,
    CHROMA_NATIVE_ERR_CLOSED = 2,
    CHROMA_NATIVE_ERR_OPEN_FAILED = 3,
    CHROMA_NATIVE_ERR_REQUEST_FAILED = 4,
    CHROMA_NATIVE_ERR_PANIC = 5,
    CHROMA_NATIVE_ERR_ALLOC = 6
} ChromaNativeStatus;

/* Open a local persistent (or explicitly in-memory) Chroma 1.5.9 Frontend.
 *
 * config_json: UTF-8 JSON object:
 *   {
 *     "persist_path": "/path/to/chroma_db",   // required unless "in_memory": true
 *     "in_memory": false,                     // optional, default false
 *     "sqlite_filename": "chroma.sqlite3",    // optional
 *     "allow_reset": false,                   // optional
 *     "hnsw_cache_size": 1000,                // optional
 *     "hash_type": "md5",                     // optional: "md5" | "sha256"
 *     "migration_mode": "apply"               // optional: "apply" | "validate"
 *   }
 *
 * On CHROMA_NATIVE_OK: *out_handle receives a non-null owned handle;
 * out_error_json (if non-null) is zeroed.
 * On failure: *out_handle is set to NULL; out_error_json (if non-null)
 * receives a UTF-8 JSON error object to be freed via chroma_native_buffer_free.
 */
ChromaNativeStatus chroma_native_open(
    const uint8_t *config_json,
    size_t config_len,
    ChromaNativeHandle **out_handle,
    ChromaNativeBuffer *out_error_json);

/* Execute one synchronous JSON request/reply against an owned handle.
 *
 * Transport-only validation is performed at the C ABI layer (pointer/UTF-8/JSON
 * envelope and op dispatch); domain semantics are executed directly by the
 * pinned Chroma 1.5.9 Frontend.
 *
 * On CHROMA_NATIVE_OK: out_reply_json holds {"ok":true,"result":...}.
 * On CHROMA_NATIVE_ERR_*: out_reply_json holds {"ok":false,"status":...,"error":...,"chroma_code":...,"message":...}.
 */
ChromaNativeStatus chroma_native_request(
    ChromaNativeHandle *handle,
    const uint8_t *req_json,
    size_t req_len,
    ChromaNativeBuffer *out_reply_json);

/* Shut down the owned System, Frontend, SQLite pool, HNSW handles, and Tokio
 * runtime deterministically, leaving the handle shell alive so subsequent
 * requests safely observe CHROMA_NATIVE_ERR_CLOSED without use-after-free.
 * Returns CHROMA_NATIVE_OK on the first close and CHROMA_NATIVE_ERR_CLOSED if
 * already closed. */
ChromaNativeStatus chroma_native_close(ChromaNativeHandle *handle);

/* Close if still open and free the handle shell. NULL is a safe no-op. */
void chroma_native_free(ChromaNativeHandle *handle);

/* Free a buffer returned by chroma_native_open or chroma_native_request and
 * zero its fields. NULL or empty buffers are safe no-ops. */
void chroma_native_buffer_free(ChromaNativeBuffer *buf);

#ifdef __cplusplus
}
#endif

#endif /* CHROMA_NATIVE_C_ABI_H */
