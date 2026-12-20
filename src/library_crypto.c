/* lib/crypto: cryptographic primitives for Nostr agent mail (BIP-340 Schnorr
 * over secp256k1, NIP-44 v2 encryption), constant-time digest comparison,
 * OS entropy, and owned incremental SHA-256 hashing over exact raw bytes.
 *
 * The curve operations are the vendored libsecp256k1's; NIP-44 itself is in
 * crypto_primitives.c; incremental SHA-256 reuses native_sha256.c directly.
 *
 * (__cetta_lib_crypto OPERATION (OPERANDS...)) answers a value, True/true or
 * False/false, an owned NativeHandle, or (crypto:failed KIND DETAIL). */
#include "library_crypto.h"
#include "crypto_primitives.h"
#include "env_overlay.h"
#include "library.h"
#include "library_host_io.h"
#include "native_handle.h"
#include "native_sha256.h"
#include "petta_semantics.h"
#include "tensor.h"
#include "utf8.h"
#include "vendor/secp256k1/include/secp256k1.h"
#include "vendor/secp256k1/include/secp256k1_ecdh.h"
#include "vendor/secp256k1/include/secp256k1_extrakeys.h"
#include "vendor/secp256k1/include/secp256k1_schnorrsig.h"
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

#define RANDOM_BYTES_MAX (CETTA_STRING_BYTES_MAX / 2u)

/* ── text ──────────────────────────────────────────────────────────────── */

static bool text(Atom *x, const uint8_t **bytes, size_t *length) {
    if (!x) return false;
    if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_STRING) {
        *bytes = (const uint8_t *)x->ground.sval;
        *length = atom_string_len(x);
        return true;
    }
    if (x->kind == ATOM_SYMBOL) {
        const char *name = atom_name_cstr(x);
        if (!name) return false;
        *bytes = (const uint8_t *)name;
        *length = strlen(name);
        return true;
    }
    return false;
}

static int hex_digit(uint8_t c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool hex_into(const uint8_t *s, size_t length, uint8_t *out) {
    if (length % 2u) return false;
    for (size_t i = 0u; i < length / 2u; i++) {
        int high = hex_digit(s[2u * i]), low = hex_digit(s[2u * i + 1u]);
        if (high < 0 || low < 0) return false;
        out[i] = (uint8_t)(high << 4 | low);
    }
    return true;
}

/* Hex text of exactly `want` bytes. */
static bool hex_exact(Atom *x, uint8_t *out, size_t want) {
    const uint8_t *s;
    size_t length;
    return text(x, &s, &length) && length == 2u * want && hex_into(s, length, out);
}

/* Hex text of any length, decoded into the arena. */
static bool hex_any(Arena *a, Atom *x, uint8_t **out, size_t *length) {
    const uint8_t *s;
    size_t n;
    if (!text(x, &s, &n) || n % 2u) return false;
    *out = arena_alloc(a, n / 2u + 1u);
    *length = n / 2u;
    return hex_into(s, n, *out);
}

static Atom *hex_atom(Arena *a, const uint8_t *bytes, size_t length) {
    static const char digits[] = "0123456789abcdef";
    char *out = arena_alloc(a, 2u * length + 1u);
    for (size_t i = 0u; i < length; i++) {
        out[2u * i] = digits[bytes[i] >> 4];
        out[2u * i + 1u] = digits[bytes[i] & 0x0fu];
    }
    out[2u * length] = '\0';
    return atom_string_n(a, out, 2u * length);
}

static bool utf8_valid(const uint8_t *bytes, size_t length) {
    uint32_t scalar, width;
    for (size_t at = 0u; at < length; at += width)
        if (!cetta_utf8_decode_one(bytes, length, at, &scalar, &width)) return false;
    return true;
}

/* ── the curve ─────────────────────────────────────────────────────────── */

static secp256k1_context *crypto_context;
static pthread_once_t crypto_context_once = PTHREAD_ONCE_INIT;

/* One context for the process, randomized once against side channels and
 * read-only afterwards, which libsecp256k1 allows from any thread. */
static void crypto_context_create(void) {
    uint8_t seed[32];
    secp256k1_context *context = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    if (context && (!cetta_crypto_entropy(seed, sizeof(seed)) ||
                    !secp256k1_context_randomize(context, seed))) {
        secp256k1_context_destroy(context);
        context = NULL;
    }
    cetta_crypto_wipe(seed, sizeof(seed));
    crypto_context = context;
}

static const secp256k1_context *curve(void) {
    pthread_once(&crypto_context_once, crypto_context_create);
    return crypto_context;
}

static int ecdh_x_only(unsigned char *output, const unsigned char *x32,
                       const unsigned char *y32, void *data) {
    (void)y32; (void)data;
    memcpy(output, x32, 32u);
    return 1;
}

/* ── operations ────────────────────────────────────────────────────────── */

static Atom *failure(Arena *a, const char *kind, const char *detail) {
    return atom_expr3(a, atom_symbol(a, "crypto:failed"), atom_symbol(a, kind), atom_string(a, detail));
}

static Atom *invalid_secret_key(Arena *a) {
    return failure(a, "crypto:invalid-secret-key", "expected a secret key between 1 and the curve order");
}

static Atom *boolean_value(const CettaLibraryContext *context, Arena *arena, bool value) {
    if (context && context->session.language_id == CETTA_LANGUAGE_PETTA)
        return petta_semantics_boolean_value(arena, value);
    return atom_symbol_id(arena, value ? g_builtin_syms.true_text : g_builtin_syms.false_text);
}

static Atom *xonly_public_key(Arena *a, Atom **x) {
    uint8_t secret[32], point[32];
    secp256k1_keypair keypair;
    secp256k1_xonly_pubkey key;
    Atom *value;
    if (!hex_exact(x[0], secret, 32u))
        return failure(a, "crypto:invalid-hex", "expected a 32-byte secret key in hex");
    if (!secp256k1_keypair_create(curve(), &keypair, secret)) {
        value = invalid_secret_key(a);
    } else {
        secp256k1_keypair_xonly_pub(curve(), &key, NULL, &keypair);
        secp256k1_xonly_pubkey_serialize(curve(), point, &key);
        value = hex_atom(a, point, 32u);
    }
    cetta_crypto_wipe(secret, sizeof(secret));
    cetta_crypto_wipe(&keypair, sizeof(keypair));
    return value;
}

static Atom *schnorr_sign(Arena *a, Atom **x) {
    uint8_t secret[32], aux[32], signature[64], *message;
    size_t message_length;
    secp256k1_keypair keypair;
    Atom *value;
    if (!hex_exact(x[0], secret, 32u) || !hex_any(a, x[1], &message, &message_length) ||
        !hex_exact(x[2], aux, 32u)) {
        cetta_crypto_wipe(secret, sizeof(secret));
        return failure(a, "crypto:invalid-hex",
                       "expected a 32-byte secret key, a message and 32 bytes of auxiliary randomness in hex");
    }
    secp256k1_schnorrsig_extraparams params = SECP256K1_SCHNORRSIG_EXTRAPARAMS_INIT;
    params.ndata = aux;
    if (!secp256k1_keypair_create(curve(), &keypair, secret))
        value = invalid_secret_key(a);
    else if (!secp256k1_schnorrsig_sign_custom(curve(), signature, message, message_length, &keypair, &params))
        value = failure(a, "crypto:signing-failed", "the signature could not be made");
    else
        value = hex_atom(a, signature, 64u);
    cetta_crypto_wipe(secret, sizeof(secret));
    cetta_crypto_wipe(&keypair, sizeof(keypair));
    cetta_crypto_wipe(aux, sizeof(aux));
    return value;
}

static bool schnorr_verifies(Arena *a, Atom **x) {
    uint8_t point[32], signature[64], *message;
    size_t message_length;
    secp256k1_xonly_pubkey key;
    return hex_exact(x[0], point, 32u) && hex_any(a, x[1], &message, &message_length) &&
        hex_exact(x[2], signature, 64u) && secp256k1_xonly_pubkey_parse(curve(), &key, point) &&
        secp256k1_schnorrsig_verify(curve(), signature, message, message_length, &key);
}

static Atom *nip44_conversation_key(Arena *a, Atom **x) {
    uint8_t secret[32], point[33] = {0x02u}, shared[32], key[32];
    secp256k1_pubkey peer;
    Atom *value;
    if (!hex_exact(x[0], secret, 32u) || !hex_exact(x[1], point + 1u, 32u)) {
        cetta_crypto_wipe(secret, sizeof(secret));
        return failure(a, "crypto:invalid-hex", "expected a 32-byte secret key and a 32-byte x-only public key in hex");
    }
    if (!secp256k1_ec_seckey_verify(curve(), secret)) {
        value = invalid_secret_key(a);
    } else if (!secp256k1_ec_pubkey_parse(curve(), &peer, point, sizeof(point))) {
        value = failure(a, "crypto:invalid-public-key", "expected the x coordinate of a curve point");
    } else if (!secp256k1_ecdh(curve(), shared, &peer, secret, ecdh_x_only, NULL)) {
        value = failure(a, "crypto:invalid-public-key", "the shared point is at infinity");
    } else {
        static const uint8_t salt[] = "nip44-v2";
        const uint8_t *parts[1] = {shared};
        const size_t lengths[1] = {sizeof(shared)};
        cetta_crypto_hmac_sha256(salt, sizeof(salt) - 1u, parts, lengths, 1u, key);
        value = hex_atom(a, key, sizeof(key));
    }
    cetta_crypto_wipe(secret, sizeof(secret));
    cetta_crypto_wipe(shared, sizeof(shared));
    cetta_crypto_wipe(key, sizeof(key));
    return value;
}

static Atom *nip44_failure(Arena *a, CettaNip44Status status) {
    switch (status) {
    case CETTA_NIP44_INVALID_PLAINTEXT_LENGTH:
        return failure(a, "crypto:invalid-plaintext-length", "expected a plaintext of 1 to 65535 bytes");
    case CETTA_NIP44_UNKNOWN_VERSION:
        return failure(a, "crypto:unknown-version", "unknown NIP-44 version");
    case CETTA_NIP44_INVALID_PAYLOAD_SIZE:
        return failure(a, "crypto:invalid-payload", "invalid NIP-44 payload size");
    case CETTA_NIP44_INVALID_BASE64:
        return failure(a, "crypto:invalid-payload", "invalid base64");
    case CETTA_NIP44_INVALID_DATA_SIZE:
        return failure(a, "crypto:invalid-payload", "invalid NIP-44 data size");
    case CETTA_NIP44_INVALID_MAC:
        return failure(a, "crypto:invalid-mac", "invalid NIP-44 MAC");
    case CETTA_NIP44_INVALID_PADDING:
        return failure(a, "crypto:invalid-padding", "invalid NIP-44 padding");
    case CETTA_NIP44_NO_MEMORY:
    case CETTA_NIP44_OK:
        break;
    }
    return failure(a, "crypto:unavailable", "out of memory");
}

static Atom *nip44_encrypt(Arena *a, Atom **x) {
    uint8_t conversation[32], nonce[32];
    const uint8_t *plaintext;
    size_t length, payload_length;
    char *payload;
    if (!hex_exact(x[0], conversation, 32u) || !hex_exact(x[2], nonce, 32u)) {
        cetta_crypto_wipe(conversation, sizeof(conversation));
        return failure(a, "crypto:invalid-hex", "expected a 32-byte conversation key and a 32-byte nonce in hex");
    }
    Atom *value;
    if (!text(x[1], &plaintext, &length))
        value = failure(a, "crypto:invalid-argument", "expected the plaintext as text");
    else if (length >= 1u && length <= CETTA_NIP44_PLAINTEXT_MAX && !utf8_valid(plaintext, length))
        value = failure(a, "crypto:invalid-utf8", "expected the plaintext as UTF-8");
    else {
        CettaNip44Status status = cetta_crypto_nip44_encrypt(conversation, nonce, plaintext, length,
                                                             &payload, &payload_length);
        if (status == CETTA_NIP44_OK) {
            value = atom_string_n(a, payload, payload_length);
            free(payload);
        } else {
            value = nip44_failure(a, status);
        }
    }
    cetta_crypto_wipe(conversation, sizeof(conversation));
    return value;
}

static Atom *nip44_decrypt(Arena *a, Atom **x) {
    uint8_t conversation[32], *plaintext;
    const uint8_t *payload;
    size_t length, plaintext_length;
    if (!hex_exact(x[0], conversation, 32u)) {
        cetta_crypto_wipe(conversation, sizeof(conversation));
        return failure(a, "crypto:invalid-hex", "expected a 32-byte conversation key in hex");
    }
    Atom *value;
    if (!text(x[1], &payload, &length)) {
        value = failure(a, "crypto:invalid-argument", "expected the payload as text");
    } else {
        CettaNip44Status status = cetta_crypto_nip44_decrypt(conversation, payload, length,
                                                             &plaintext, &plaintext_length);
        if (status != CETTA_NIP44_OK) {
            value = nip44_failure(a, status);
        } else {
            value = utf8_valid(plaintext, plaintext_length)
                ? atom_string_n(a, (const char *)plaintext, plaintext_length)
                : failure(a, "crypto:invalid-utf8", "the plaintext is not UTF-8");
            cetta_crypto_wipe(plaintext, plaintext_length);
            free(plaintext);
        }
    }
    cetta_crypto_wipe(conversation, sizeof(conversation));
    return value;
}

static bool strict_string_bytes(Atom *x, const uint8_t **bytes, size_t *length) {
    if (!x || x->kind != ATOM_GROUNDED || x->ground.gkind != GV_STRING)
        return false;
    *bytes = (const uint8_t *)x->ground.sval;
    *length = atom_string_len(x);
    return true;
}

/* Unicode 15 Python str.isspace set (identical to str:strip-python). */
static bool crypto_python_space(uint32_t c) {
    return (c >= 9u && c <= 13u) || (c >= 0x1cu && c <= 0x20u) ||
        c == 0x85u || c == 0xa0u || c == 0x1680u ||
        (c >= 0x2000u && c <= 0x200au) || c == 0x2028u ||
        c == 0x2029u || c == 0x202fu || c == 0x205fu || c == 0x3000u;
}

/* Host-only lookup and Python-whitespace trim of an environment variable
 * (process environ + native dotenv overlay). Secret bytes remain strictly on
 * the host side and are wiped via cetta_env_wipe_free() by the caller. */
static bool env_trimmed_slice(const char *name, char **owned_out,
                              const uint8_t **start_out, size_t *len_out) {
    *owned_out = NULL;
    *start_out = NULL;
    *len_out = 0u;
    if (!name || !*name || strchr(name, '=')) return false;
    char *raw = NULL;
    size_t len = 0u;
    if (!cetta_env_lookup_host_dup(name, &raw, &len) || !raw || !len) {
        cetta_env_wipe_free(raw);
        return false;
    }
    size_t first = len, last = len;
    for (size_t at = 0u; at < len;) {
        uint32_t c = 0u, width = 1u;
        bool valid = cetta_utf8_decode_one((const uint8_t *)raw, len, at, &c, &width);
        bool space = valid && crypto_python_space(c);
        if (!valid) width = 1u;
        if (!space) {
            if (first == len) first = at;
            last = at + width;
        }
        at += width;
    }
    if (first >= len || last <= first) {
        cetta_env_wipe_free(raw);
        return false;
    }
    *owned_out = raw;
    *start_out = (const uint8_t *)raw + first;
    *len_out = last - first;
    return true;
}

static bool valid_env_name_arg(Atom *x, const char **name_out) {
    const uint8_t *bytes;
    size_t length;
    if (!strict_string_bytes(x, &bytes, &length)) return false;
    if (length > 0u && memchr(bytes, '\0', length)) return false;
    *name_out = (const char *)bytes;
    return true;
}

static Atom *compare_digest(const CettaLibraryContext *ctx, Arena *a, Atom **x) {
    const uint8_t *left, *right;
    size_t left_len, right_len;
    if (!strict_string_bytes(x[0], &left, &left_len) ||
        !strict_string_bytes(x[1], &right, &right_len))
        return failure(a, "crypto:invalid-argument", "expected two string or byte operands");
    return boolean_value(ctx, a, cetta_crypto_compare_digest(left, left_len, right, right_len));
}

static Atom *env_trimmed_nonempty(const CettaLibraryContext *ctx, Arena *a, Atom *name_atom) {
    const char *name;
    if (!valid_env_name_arg(name_atom, &name))
        return failure(a, "crypto:invalid-argument", "expected an environment variable name without NUL");
    char *owned = NULL;
    const uint8_t *secret;
    size_t secret_len;
    bool nonempty = env_trimmed_slice(name, &owned, &secret, &secret_len);
    cetta_env_wipe_free(owned);
    return boolean_value(ctx, a, nonempty);
}

static Atom *env_trimmed_compare_digest(const CettaLibraryContext *ctx, Arena *a, Atom **x) {
    const char *name;
    const uint8_t *candidate;
    size_t candidate_len;
    if (!valid_env_name_arg(x[0], &name) ||
        !strict_string_bytes(x[1], &candidate, &candidate_len))
        return failure(a, "crypto:invalid-argument",
                       "expected an environment variable name without NUL and a string or byte candidate");
    char *owned = NULL;
    const uint8_t *secret;
    size_t secret_len;
    if (!env_trimmed_slice(name, &owned, &secret, &secret_len))
        return boolean_value(ctx, a, false);
    bool equal = cetta_crypto_compare_digest(candidate, candidate_len, secret, secret_len);
    cetta_env_wipe_free(owned);
    return boolean_value(ctx, a, equal);
}

static Atom *random_hex(Arena *a, Atom *count) {
    if (!count || count->kind != ATOM_GROUNDED || count->ground.gkind != GV_INT ||
        count->ground.ival < 0 || count->ground.ival > (int64_t)RANDOM_BYTES_MAX)
        return failure(a, "crypto:invalid-argument", "expected a nonnegative byte count whose hex fits a string");
    size_t length = (size_t)count->ground.ival;
    uint8_t *bytes = malloc(length ? length : 1u);
    if (!bytes) return failure(a, "crypto:unavailable", "out of memory");
    Atom *value = cetta_crypto_entropy(bytes, length) ? hex_atom(a, bytes, length)
        : failure(a, "crypto:entropy-unavailable", "the system random source failed");
    cetta_crypto_wipe(bytes, length);
    free(bytes);
    return value;
}

/* ── incremental SHA-256 ───────────────────────────────────────────────── */

static const char sha256_kind[] = "crypto-sha256";

static void release_sha256(void *resource) {
    CettaNativeSha256 *sha = resource;
    if (!sha) return;
    cetta_crypto_wipe(sha, sizeof(*sha));
    free(sha);
}

static Atom *own_sha256(CettaLibraryContext *ctx, Arena *a, const CettaNativeSha256 *initial) {
    if (!ctx) return failure(a, "crypto:unavailable", "missing library context");
    CettaNativeSha256 *sha = malloc(sizeof(*sha));
    if (!sha) return failure(a, "crypto:unavailable", "out of memory");
    if (initial) *sha = *initial;
    else cetta_native_sha256_init(sha);
    uint64_t id = 0u;
    if (!cetta_native_handle_alloc_sized(ctx, sha256_kind, sha, release_sha256,
            sizeof(*sha), &id)) {
        release_sha256(sha);
        return failure(a, "crypto:unavailable", "out of memory");
    }
    Atom *owned = cetta_native_handle_owned_atom(ctx, a, sha256_kind, id);
    if (!owned) {
        (void)cetta_native_handle_close(ctx, sha256_kind, id);
        return failure(a, "crypto:unavailable", "out of memory");
    }
    return owned;
}

static CettaNativeSha256 *acquire_sha256(CettaLibraryContext *ctx, Atom *handle,
                                         CettaNativeHandleUse *use) {
    memset(use, 0, sizeof(*use));
    if (!ctx || !handle) return NULL;
    if (!cetta_native_handle_acquire_owned(ctx, sha256_kind, handle,
            CETTA_NATIVE_HANDLE_USE_EXCLUSIVE, use))
        return NULL;
    return (CettaNativeSha256 *)cetta_native_handle_use_resource(use);
}

static bool sha256_size_arg(Atom *atom, size_t *out) {
    if (!atom || !out) return false;
    atom = atom_prime_held_payload(atom);
    if (!atom || atom->kind != ATOM_GROUNDED) return false;
    if (atom->ground.gkind == GV_INT) {
        if (atom->ground.ival < 0 || (uint64_t)atom->ground.ival > (uint64_t)SIZE_MAX)
            return false;
        *out = (size_t)atom->ground.ival;
        return true;
    }
    if (atom->ground.gkind != GV_BIGINT) return false;
    const char *s = atom_bigint_cstr(atom);
    if (!s || !*s) return false;
    for (const char *p = s; *p; ++p)
        if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno || !end || *end || v > (unsigned long long)SIZE_MAX) return false;
    *out = (size_t)v;
    return true;
}

static bool sha256_checked_range(size_t offset, size_t len, size_t total) {
    return offset <= total && len <= total - offset;
}

typedef void (*CryptoHashFeedFn)(void *hash_ctx, const uint8_t *bytes, size_t len);

static void sha256_feed_cb(void *hash_ctx, const uint8_t *bytes, size_t len) {
    cetta_native_sha256_update((CettaNativeSha256 *)hash_ctx, bytes, len);
}

static void md5_feed_cb(void *hash_ctx, const uint8_t *bytes, size_t len) {
    cetta_crypto_md5_update((CettaCryptoMd5 *)hash_ctx, bytes, len);
}

static bool hash_feed_tensor(void *hash_ctx, CryptoHashFeedFn feed_fn, CettaTensor *tensor,
                             size_t offset, size_t len) {
    if (len == 0u) return true;
    CettaTensorDenseSpan span;
    if (cetta_tensor_dense_span(tensor, &span) && span.allocation && span.strides &&
        span.strides[0] == 1 && span.offset <= span.allocation_bytes &&
        offset <= span.allocation_bytes - span.offset &&
        len <= span.allocation_bytes - span.offset - offset) {
        feed_fn(hash_ctx, (const uint8_t *)span.allocation + span.offset + offset, len);
        return true;
    }
    uint8_t chunk[4096];
    size_t done = 0u;
    while (done < len) {
        size_t step = len - done;
        if (step > sizeof(chunk)) step = sizeof(chunk);
        for (size_t i = 0u; i < step; ++i) {
            bool present = false;
            CettaTensorScalar value;
            CettaTensorStatus st = cetta_tensor_get(tensor, offset + done + i, &present, &value);
            if (st != CETTA_TENSOR_OK || !present) return false;
            chunk[i] = value.u8;
        }
        feed_fn(hash_ctx, chunk, step);
        done += step;
    }
    return true;
}

static Atom *hash_feed_source(CettaLibraryContext *ctx, Arena *a, void *hash_ctx,
                              CryptoHashFeedFn feed_fn, Atom **x, bool sliced) {
    size_t offset = 0u, req_len = 0u;
    if (sliced && (!sha256_size_arg(x[2], &offset) || !sha256_size_arg(x[3], &req_len)))
        return failure(a, "crypto:invalid-argument", "expected nonnegative integer offset and length");
    Atom *src = atom_prime_held_payload(x[1]);
    if (src && src->kind == ATOM_GROUNDED && src->ground.gkind == GV_STRING) {
        size_t total = atom_string_len(src);
        if (sliced && !sha256_checked_range(offset, req_len, total))
            return failure(a, "crypto:out-of-range", "slice offset and length exceed byte source length");
        size_t len = sliced ? req_len : total;
        size_t off = sliced ? offset : 0u;
        if (len > 0u)
            feed_fn(hash_ctx, (const uint8_t *)src->ground.sval + off, len);
        return boolean_value(ctx, a, true);
    }
    CettaTensor *tensor = src ? cetta_tensor_from_atom(src) : NULL;
    if (tensor) {
        if (cetta_tensor_dtype(tensor) != CETTA_TENSOR_U8 ||
            cetta_tensor_rank(tensor) != 1u ||
            cetta_tensor_stored(tensor) != cetta_tensor_count(tensor)) {
            return failure(a, "crypto:invalid-argument",
                           "expected a raw byte string, rank-1 U8 byte vector, or live fixed host-buffer handle");
        }
        size_t total = cetta_tensor_count(tensor);
        if (sliced && !sha256_checked_range(offset, req_len, total))
            return failure(a, "crypto:out-of-range", "slice offset and length exceed byte source length");
        size_t len = sliced ? req_len : total;
        size_t off = sliced ? offset : 0u;
        return hash_feed_tensor(hash_ctx, feed_fn, tensor, off, len)
            ? boolean_value(ctx, a, true)
            : failure(a, "crypto:unavailable", "failed to read byte vector");
    }
    uint64_t buf_id = 0u;
    if (src && cetta_native_handle_arg(src, "host-buffer", &buf_id)) {
        CettaNativeHandleUse buf_use;
        int buf_err = 0;
        if (sliced) {
            uint8_t *ptr = NULL;
            if (cetta_host_buffer_acquire_fixed_slice(ctx, src, offset, req_len, &buf_use, &ptr, &buf_err)) {
                if (req_len > 0u) feed_fn(hash_ctx, ptr, req_len);
                cetta_host_buffer_release_slice(&buf_use);
                return boolean_value(ctx, a, true);
            }
            if (buf_err == ERANGE)
                return failure(a, "crypto:out-of-range", "slice offset and length exceed byte source length");
            return failure(a, "crypto:invalid-argument",
                           "expected a raw byte string, rank-1 U8 byte vector, or live fixed host-buffer handle");
        }
        const uint8_t *ptr = NULL;
        size_t len = 0u;
        if (cetta_host_buffer_acquire_fixed_bytes(ctx, src, &buf_use, &ptr, &len, &buf_err)) {
            if (len > 0u) feed_fn(hash_ctx, ptr, len);
            cetta_host_buffer_release_slice(&buf_use);
            return boolean_value(ctx, a, true);
        }
        return failure(a, "crypto:invalid-argument",
                       "expected a raw byte string, rank-1 U8 byte vector, or live fixed host-buffer handle");
    }
    return failure(a, "crypto:invalid-argument",
                   "expected a raw byte string, rank-1 U8 byte vector, or live fixed host-buffer handle");
}

static Atom *sha256_update(CettaLibraryContext *ctx, Arena *a, Atom **x, bool sliced) {
    CettaNativeHandleUse use;
    CettaNativeSha256 *sha = acquire_sha256(ctx, x[0], &use);
    if (!sha)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-sha256 handle");
    Atom *answer = hash_feed_source(ctx, a, sha, sha256_feed_cb, x, sliced);
    (void)cetta_native_handle_use_release(&use);
    return answer;
}

static Atom *sha256_snapshot(CettaLibraryContext *ctx, Arena *a, Atom *handle, bool as_hex) {
    CettaNativeHandleUse use;
    CettaNativeSha256 *sha = acquire_sha256(ctx, handle, &use);
    if (!sha)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-sha256 handle");
    CettaNativeSha256 snapshot = *sha;
    (void)cetta_native_handle_use_release(&use);
    Atom *value;
    if (as_hex) {
        char hex[65];
        cetta_native_sha256_finish_hex(&snapshot, hex);
        value = atom_string_n(a, hex, 64u);
        cetta_crypto_wipe(hex, sizeof(hex));
    } else {
        uint8_t raw[32];
        cetta_native_sha256_finish(&snapshot, raw);
        value = atom_string_n(a, (const char *)raw, 32u);
        cetta_crypto_wipe(raw, sizeof(raw));
    }
    cetta_crypto_wipe(&snapshot, sizeof(snapshot));
    return value;
}

static Atom *sha256_copy(CettaLibraryContext *ctx, Arena *a, Atom *handle) {
    CettaNativeHandleUse use;
    CettaNativeSha256 *sha = acquire_sha256(ctx, handle, &use);
    if (!sha)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-sha256 handle");
    CettaNativeSha256 snapshot = *sha;
    (void)cetta_native_handle_use_release(&use);
    Atom *value = own_sha256(ctx, a, &snapshot);
    cetta_crypto_wipe(&snapshot, sizeof(snapshot));
    return value;
}

static Atom *sha256_close(CettaLibraryContext *ctx, Arena *a, Atom *handle) {
    CettaNativeHandleUse use;
    CettaNativeSha256 *sha = acquire_sha256(ctx, handle, &use);
    if (!sha)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-sha256 handle");
    uint64_t id = 0u;
    bool closed = cetta_native_handle_arg(handle, sha256_kind, &id) &&
        cetta_native_handle_close(ctx, sha256_kind, id);
    (void)cetta_native_handle_use_release(&use);
    return closed
        ? boolean_value(ctx, a, true)
        : failure(a, "crypto:invalid-handle", "expected a live owned crypto-sha256 handle");
}

/* ── incremental MD5 (RFC 1321) ────────────────────────────────────────── */

static const char md5_kind[] = "crypto-md5";

static void release_md5(void *resource) {
    CettaCryptoMd5 *md5 = resource;
    if (!md5) return;
    cetta_crypto_wipe(md5, sizeof(*md5));
    free(md5);
}

static Atom *own_md5(CettaLibraryContext *ctx, Arena *a, const CettaCryptoMd5 *initial) {
    if (!ctx) return failure(a, "crypto:unavailable", "missing library context");
    CettaCryptoMd5 *md5 = malloc(sizeof(*md5));
    if (!md5) return failure(a, "crypto:unavailable", "out of memory");
    if (initial) *md5 = *initial;
    else cetta_crypto_md5_init(md5);
    uint64_t id = 0u;
    if (!cetta_native_handle_alloc_sized(ctx, md5_kind, md5, release_md5,
            sizeof(*md5), &id)) {
        release_md5(md5);
        return failure(a, "crypto:unavailable", "out of memory");
    }
    Atom *owned = cetta_native_handle_owned_atom(ctx, a, md5_kind, id);
    if (!owned) {
        (void)cetta_native_handle_close(ctx, md5_kind, id);
        return failure(a, "crypto:unavailable", "out of memory");
    }
    return owned;
}

static CettaCryptoMd5 *acquire_md5(CettaLibraryContext *ctx, Atom *handle,
                                   CettaNativeHandleUse *use) {
    memset(use, 0, sizeof(*use));
    if (!ctx || !handle) return NULL;
    if (!cetta_native_handle_acquire_owned(ctx, md5_kind, handle,
            CETTA_NATIVE_HANDLE_USE_EXCLUSIVE, use))
        return NULL;
    return (CettaCryptoMd5 *)cetta_native_handle_use_resource(use);
}

static Atom *md5_update(CettaLibraryContext *ctx, Arena *a, Atom **x, bool sliced) {
    CettaNativeHandleUse use;
    CettaCryptoMd5 *md5 = acquire_md5(ctx, x[0], &use);
    if (!md5)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-md5 handle");
    Atom *answer = hash_feed_source(ctx, a, md5, md5_feed_cb, x, sliced);
    (void)cetta_native_handle_use_release(&use);
    return answer;
}

static Atom *md5_snapshot(CettaLibraryContext *ctx, Arena *a, Atom *handle, bool as_hex) {
    CettaNativeHandleUse use;
    CettaCryptoMd5 *md5 = acquire_md5(ctx, handle, &use);
    if (!md5)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-md5 handle");
    CettaCryptoMd5 snapshot = *md5;
    (void)cetta_native_handle_use_release(&use);
    Atom *value;
    if (as_hex) {
        char hex[33];
        cetta_crypto_md5_finish_hex(&snapshot, hex);
        value = atom_string_n(a, hex, 32u);
        cetta_crypto_wipe(hex, sizeof(hex));
    } else {
        uint8_t raw[16];
        cetta_crypto_md5_finish(&snapshot, raw);
        value = atom_string_n(a, (const char *)raw, 16u);
        cetta_crypto_wipe(raw, sizeof(raw));
    }
    cetta_crypto_wipe(&snapshot, sizeof(snapshot));
    return value;
}

static Atom *md5_copy(CettaLibraryContext *ctx, Arena *a, Atom *handle) {
    CettaNativeHandleUse use;
    CettaCryptoMd5 *md5 = acquire_md5(ctx, handle, &use);
    if (!md5)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-md5 handle");
    CettaCryptoMd5 snapshot = *md5;
    (void)cetta_native_handle_use_release(&use);
    Atom *value = own_md5(ctx, a, &snapshot);
    cetta_crypto_wipe(&snapshot, sizeof(snapshot));
    return value;
}

static Atom *md5_close(CettaLibraryContext *ctx, Arena *a, Atom *handle) {
    CettaNativeHandleUse use;
    CettaCryptoMd5 *md5 = acquire_md5(ctx, handle, &use);
    if (!md5)
        return failure(a, "crypto:invalid-handle", "expected a live owned crypto-md5 handle");
    uint64_t id = 0u;
    bool closed = cetta_native_handle_arg(handle, md5_kind, &id) &&
        cetta_native_handle_close(ctx, md5_kind, id);
    (void)cetta_native_handle_use_release(&use);
    return closed
        ? boolean_value(ctx, a, true)
        : failure(a, "crypto:invalid-handle", "expected a live owned crypto-md5 handle");
}

bool cetta_crypto_call(CettaLibraryContext *ctx, Arena *a, Atom *head, Atom **args,
                       uint32_t nargs, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL || atom_symbol_current_id(head) != g_builtin_syms.lib_crypto)
        return false;
    Atom *value;
    const char *operation = nargs == 2u && args[0] && args[0]->kind == ATOM_SYMBOL &&
        args[1] && args[1]->kind == ATOM_EXPR ? atom_name_cstr(args[0]) : NULL;
    Atom **x = operation ? args[1]->expr.elems : NULL;
    CettaExprLen count = operation ? args[1]->expr.len : 0u;
    if (!operation)
        value = failure(a, "crypto:invalid-argument", "expected a crypto operation and inert operand tuple");
    else if (!strcmp(operation, "random-hex") && count == 1u)
        value = random_hex(a, x[0]);
    else if (!strcmp(operation, "compare-digest") && count == 2u)
        value = compare_digest(ctx, a, x);
    else if (!strcmp(operation, "env-trimmed-nonempty") && count == 1u)
        value = env_trimmed_nonempty(ctx, a, x[0]);
    else if (!strcmp(operation, "env-trimmed-compare-digest") && count == 2u)
        value = env_trimmed_compare_digest(ctx, a, x);
    else if (!strcmp(operation, "sha256-new") && count == 0u)
        value = own_sha256(ctx, a, NULL);
    else if (!strcmp(operation, "sha256-update") && count == 2u)
        value = sha256_update(ctx, a, x, false);
    else if (!strcmp(operation, "sha256-update-slice") && count == 4u)
        value = sha256_update(ctx, a, x, true);
    else if (!strcmp(operation, "sha256-digest") && count == 1u)
        value = sha256_snapshot(ctx, a, x[0], false);
    else if (!strcmp(operation, "sha256-hexdigest") && count == 1u)
        value = sha256_snapshot(ctx, a, x[0], true);
    else if (!strcmp(operation, "sha256-copy") && count == 1u)
        value = sha256_copy(ctx, a, x[0]);
    else if (!strcmp(operation, "sha256-close") && count == 1u)
        value = sha256_close(ctx, a, x[0]);
    else if (!strcmp(operation, "md5-new") && count == 0u)
        value = own_md5(ctx, a, NULL);
    else if (!strcmp(operation, "md5-update") && count == 2u)
        value = md5_update(ctx, a, x, false);
    else if (!strcmp(operation, "md5-update-slice") && count == 4u)
        value = md5_update(ctx, a, x, true);
    else if (!strcmp(operation, "md5-digest") && count == 1u)
        value = md5_snapshot(ctx, a, x[0], false);
    else if (!strcmp(operation, "md5-hexdigest") && count == 1u)
        value = md5_snapshot(ctx, a, x[0], true);
    else if (!strcmp(operation, "md5-copy") && count == 1u)
        value = md5_copy(ctx, a, x[0]);
    else if (!strcmp(operation, "md5-close") && count == 1u)
        value = md5_close(ctx, a, x[0]);
    else if (!curve())
        value = failure(a, "crypto:unavailable", "the curve context could not be created");
    else if (!strcmp(operation, "xonly-public-key") && count == 1u)
        value = xonly_public_key(a, x);
    else if (!strcmp(operation, "schnorr-sign") && count == 3u)
        value = schnorr_sign(a, x);
    else if (!strcmp(operation, "schnorr-verify") && count == 3u)
        value = boolean_value(ctx, a, schnorr_verifies(a, x));
    else if (!strcmp(operation, "nip44-conversation-key") && count == 2u)
        value = nip44_conversation_key(a, x);
    else if (!strcmp(operation, "nip44-encrypt") && count == 3u)
        value = nip44_encrypt(a, x);
    else if (!strcmp(operation, "nip44-decrypt") && count == 2u)
        value = nip44_decrypt(a, x);
    else
        value = failure(a, "crypto:invalid-argument", "expected a crypto operation and inert operand tuple");
    *out = cetta_call_completed_value(value);
    return true;
}
