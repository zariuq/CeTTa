#ifndef CETTA_ENV_OVERLAY_H
#define CETTA_ENV_OVERLAY_H

#include <stdbool.h>
#include <stddef.h>

typedef enum {
    CETTA_ENV_ABSENT = 0,
    CETTA_ENV_EMPTY = 1,
    CETTA_ENV_NONEMPTY = 2,
} CettaEnvState;

typedef enum {
    CETTA_ENV_ORDINARY_ABSENT = 0,
    CETTA_ENV_ORDINARY_VALUE = 1,
    CETTA_ENV_ORDINARY_PROTECTED = 2,
    CETTA_ENV_ORDINARY_NO_MEMORY = 3,
} CettaEnvOrdinaryStatus;

typedef enum {
    CETTA_DOTENV_LOADED_FALSE = 0,
    CETTA_DOTENV_LOADED_TRUE = 1,
    CETTA_DOTENV_ERR_SEALED = 2,
    CETTA_DOTENV_ERR_LOOKUP = 3,
    CETTA_DOTENV_ERR_UNICODE = 4,
    CETTA_DOTENV_ERR_RESERVED_SCOPE = 5,
    CETTA_DOTENV_ERR_VALUE = 6,
    CETTA_DOTENV_ERR_TOO_LARGE = 7,
    CETTA_DOTENV_ERR_IO = 8,
    CETTA_DOTENV_ERR_NO_MEMORY = 9,
} CettaDotenvLoadStatus;

/* Zero-leak observation over the effective environment (process environ +
 * native dotenv overlay, honoring override precedence). Invalid names (empty,
 * containing NUL or '=') observe as CETTA_ENV_ABSENT. */
CettaEnvState cetta_env_state(const char *name, size_t len);

/* Read an ordinary (non-protected, non-tainted) value from the effective
 * environment. Protected or interpolated-tainted keys return
 * CETTA_ENV_ORDINARY_PROTECTED without exposing secret bytes.
 * On CETTA_ENV_ORDINARY_VALUE, *value_out is malloc'd and caller frees it. */
CettaEnvOrdinaryStatus cetta_env_lookup_ordinary(const char *name, size_t len,
                                                 char **value_out,
                                                 size_t *value_len_out);

/* Host-only lookup for native credential consumers (scoped HTTP auth and
 * constant-time crypto digest comparison). Never pass the returned bytes into
 * any evaluator Atom; always release with cetta_env_wipe_free(). */
bool cetta_env_lookup_host_dup(const char *name, char **value_out,
                               size_t *value_len_out);

/* Wipe NUL-terminated host secret copy with volatile writes and free it. */
void cetta_env_wipe_free(char *secret);

/* Irreversibly seal the native overlay for production bootstrap. Subsequent
 * cetta_env_dotenv_load calls fail closed with CETTA_DOTENV_ERR_SEALED. */
void cetta_env_seal(void);
bool cetta_env_is_sealed(void);

/* Load a .env file natively in C without materializing file or secret bytes in
 * evaluator memory. Registers extra_protected monotonically, propagates taint
 * transitively through ${VAR}/${VAR:-default} interpolation across reloads,
 * honors override=false/true process precedence, and fails closed on sealed
 * overlays or CETTA_IO_AUTH_* entries. */
CettaDotenvLoadStatus cetta_env_dotenv_load(const char *path,
                                            bool override,
                                            bool interpolate,
                                            const char *encoding,
                                            const char *const *extra_protected,
                                            size_t extra_protected_count,
                                            char *detail_out,
                                            size_t detail_size);

/* Redact host-owned process secrets and native-overlay protected/tainted
 * secrets (length >= 6) from text. Caller frees returned malloc'd string. */
char *cetta_env_redact_secrets(const char *input);

#endif
