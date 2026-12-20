#if defined(_WIN32)
#define _CRT_RAND_S
#endif
#include "crypto_primitives.h"
#include "native_sha256.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#if !defined(_WIN32)
#include <sys/random.h>
#endif

void cetta_crypto_wipe(void *bytes, size_t length) {
    volatile uint8_t *at = bytes;
    while (length--) *at++ = 0u;
}

/* Constant-time byte comparison matching CPython's _operator._tscmp:
 * volatile reads and a volatile accumulator prevent short-circuiting, and a
 * length mismatch still runs the same loop over b_len bytes. */
bool cetta_crypto_compare_digest(const uint8_t *a, size_t a_len,
                                 const uint8_t *b, size_t b_len) {
    const volatile uint8_t *left = (const volatile uint8_t *)a;
    const volatile uint8_t *right = (const volatile uint8_t *)b;
    volatile uint8_t diff = 0u;
    if (a_len != b_len) {
        left = right;
        diff = 1u;
    }
    for (size_t i = 0u; i < b_len; i++) {
        diff |= (uint8_t)(left[i] ^ right[i]);
    }
    return diff == 0u;
}

bool cetta_crypto_entropy(uint8_t *out, size_t length) {
#if defined(_WIN32)
    while (length) {
        unsigned int value;
        if (rand_s(&value) != 0) return false;
        for (unsigned i = 0u; i < 4u && length; i++, length--) *out++ = (uint8_t)(value >> (8u * i));
    }
    return true;
#else
    while (length) {
        size_t chunk = length > 256u ? 256u : length;
        if (getentropy(out, chunk) != 0) {
            if (errno == EINTR) continue;
            return false;
        }
        out += chunk;
        length -= chunk;
    }
    return true;
#endif
}

static uint32_t rotate_left(uint32_t value, unsigned bits) {
    return value << bits | value >> (32u - bits);
}

static void sha1_block(uint32_t state[5], const uint8_t block[64]) {
    uint32_t w[80];
    for (unsigned i = 0u; i < 16u; i++)
        w[i] = (uint32_t)block[4u * i] << 24 | (uint32_t)block[4u * i + 1u] << 16 |
               (uint32_t)block[4u * i + 2u] << 8 | block[4u * i + 3u];
    for (unsigned i = 16u; i < 80u; i++) w[i] = rotate_left(w[i - 3u] ^ w[i - 8u] ^ w[i - 14u] ^ w[i - 16u], 1u);
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3], e = state[4];
    for (unsigned i = 0u; i < 80u; i++) {
        uint32_t f, k;
        if (i < 20u) { f = (b & c) | (~b & d); k = 0x5a827999u; }
        else if (i < 40u) { f = b ^ c ^ d; k = 0x6ed9eba1u; }
        else if (i < 60u) { f = (b & c) | (b & d) | (c & d); k = 0x8f1bbcdcu; }
        else { f = b ^ c ^ d; k = 0xca62c1d6u; }
        uint32_t t = rotate_left(a, 5u) + f + e + k + w[i];
        e = d;
        d = c;
        c = rotate_left(b, 30u);
        b = a;
        a = t;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
}

void cetta_crypto_sha1(const uint8_t *const *parts, const size_t *lengths, size_t count,
                       uint8_t out[20]) {
    uint32_t state[5] = {0x67452301u, 0xefcdab89u, 0x98badcfeu, 0x10325476u, 0xc3d2e1f0u};
    uint8_t block[64];
    size_t used = 0u;
    uint64_t total = 0u;
    for (size_t p = 0u; p < count; p++) {
        for (size_t i = 0u; i < lengths[p]; i++) {
            block[used++] = parts[p][i];
            if (used == sizeof(block)) {
                sha1_block(state, block);
                used = 0u;
            }
        }
        total += lengths[p];
    }
    block[used++] = 0x80u;
    if (used > 56u) {
        memset(block + used, 0, sizeof(block) - used);
        sha1_block(state, block);
        used = 0u;
    }
    memset(block + used, 0, 56u - used);
    for (unsigned i = 0u; i < 8u; i++) block[56u + i] = (uint8_t)(total * 8u >> (56u - 8u * i));
    sha1_block(state, block);
    for (unsigned i = 0u; i < 20u; i++) out[i] = (uint8_t)(state[i / 4u] >> (24u - 8u * (i % 4u)));
}

void cetta_crypto_hmac_sha256(const uint8_t *key, size_t key_len,
                              const uint8_t *const *parts, const size_t *lengths,
                              size_t count, uint8_t out[32]) {
    uint8_t block[64] = {0}, pad[64], inner[32];
    CettaNativeSha256 sha;
    if (key_len > sizeof(block)) {
        cetta_native_sha256_init(&sha);
        cetta_native_sha256_update(&sha, key, key_len);
        cetta_native_sha256_finish(&sha, block);
    } else if (key_len) {
        memcpy(block, key, key_len);
    }
    for (size_t i = 0u; i < sizeof(pad); i++) pad[i] = block[i] ^ 0x36u;
    cetta_native_sha256_init(&sha);
    cetta_native_sha256_update(&sha, pad, sizeof(pad));
    for (size_t i = 0u; i < count; i++)
        if (lengths[i]) cetta_native_sha256_update(&sha, parts[i], lengths[i]);
    cetta_native_sha256_finish(&sha, inner);
    for (size_t i = 0u; i < sizeof(pad); i++) pad[i] = block[i] ^ 0x5cu;
    cetta_native_sha256_init(&sha);
    cetta_native_sha256_update(&sha, pad, sizeof(pad));
    cetta_native_sha256_update(&sha, inner, sizeof(inner));
    cetta_native_sha256_finish(&sha, out);
    cetta_crypto_wipe(block, sizeof(block));
    cetta_crypto_wipe(pad, sizeof(pad));
    cetta_crypto_wipe(inner, sizeof(inner));
    cetta_crypto_wipe(&sha, sizeof(sha));
}

static uint32_t load32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static uint32_t rotl32(uint32_t value, unsigned amount) {
    return value << amount | value >> (32u - amount);
}

static void md5_block(uint32_t state[4], const uint8_t block[64]) {
    static const uint32_t k[64] = {
        0xd76aa478u, 0xe8c7b756u, 0x242070dbu, 0xc1bdceeeu,
        0xf57c0fafu, 0x4787c62au, 0xa8304613u, 0xfd469501u,
        0x698098d8u, 0x8b44f7afu, 0xffff5bb1u, 0x895cd7beu,
        0x6b901122u, 0xfd987193u, 0xa679438eu, 0x49b40821u,
        0xf61e2562u, 0xc040b340u, 0x265e5a51u, 0xe9b6c7aau,
        0xd62f105du, 0x02441453u, 0xd8a1e681u, 0xe7d3fbc8u,
        0x21e1cde6u, 0xc33707d6u, 0xf4d50d87u, 0x455a14edu,
        0xa9e3e905u, 0xfcefa3f8u, 0x676f02d9u, 0x8d2a4c8au,
        0xfffa3942u, 0x8771f681u, 0x6d9d6122u, 0xfde5380cu,
        0xa4beea44u, 0x4bdecfa9u, 0xf6bb4b60u, 0xbebfbc70u,
        0x289b7ec6u, 0xeaa127fau, 0xd4ef3085u, 0x04881d05u,
        0xd9d4d039u, 0xe6db99e5u, 0x1fa27cf8u, 0xc4ac5665u,
        0xf4292244u, 0x432aff97u, 0xab9423a7u, 0xfc93a039u,
        0x655b59c3u, 0x8f0ccc92u, 0xffeff47du, 0x85845dd1u,
        0x6fa87e4fu, 0xfe2ce6e0u, 0xa3014314u, 0x4e0811a1u,
        0xf7537e82u, 0xbd3af235u, 0x2ad7d2bbu, 0xeb86d391u,
    };
    static const unsigned s[64] = {
        7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u,
        5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u,
        4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u,
        6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u,
    };
    uint32_t m[16];
    for (unsigned i = 0u; i < 16u; ++i) m[i] = load32(block + 4u * i);
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    for (unsigned i = 0u; i < 64u; ++i) {
        uint32_t f, g;
        if (i < 16u) {
            f = (b & c) | (~b & d);
            g = i;
        } else if (i < 32u) {
            f = (d & b) | (~d & c);
            g = (5u * i + 1u) & 15u;
        } else if (i < 48u) {
            f = b ^ c ^ d;
            g = (3u * i + 5u) & 15u;
        } else {
            f = c ^ (b | ~d);
            g = (7u * i) & 15u;
        }
        uint32_t next_d = d;
        d = c;
        c = b;
        b = b + rotl32(a + f + k[i] + m[g], s[i]);
        a = next_d;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
}

void cetta_crypto_md5_init(CettaCryptoMd5 *md5) {
    if (!md5) return;
    md5->state[0] = 0x67452301u;
    md5->state[1] = 0xefcdab89u;
    md5->state[2] = 0x98badcfeu;
    md5->state[3] = 0x10325476u;
    md5->byte_len = 0u;
    md5->block_len = 0u;
    memset(md5->block, 0, sizeof(md5->block));
}

void cetta_crypto_md5_update(CettaCryptoMd5 *md5, const uint8_t *bytes, size_t len) {
    if (!md5 || !bytes || !len) return;
    md5->byte_len += (uint64_t)len;
    size_t offset = 0u;
    if (md5->block_len > 0u) {
        size_t need = 64u - md5->block_len;
        size_t take = len < need ? len : need;
        memcpy(md5->block + md5->block_len, bytes, take);
        md5->block_len += (uint32_t)take;
        offset += take;
        if (md5->block_len == 64u) {
            md5_block(md5->state, md5->block);
            md5->block_len = 0u;
        }
    }
    while (offset + 64u <= len) {
        md5_block(md5->state, bytes + offset);
        offset += 64u;
    }
    if (offset < len) {
        size_t rem = len - offset;
        memcpy(md5->block, bytes + offset, rem);
        md5->block_len = (uint32_t)rem;
    }
}

void cetta_crypto_md5_finish(CettaCryptoMd5 *md5, uint8_t out[16]) {
    if (!md5 || !out) return;
    uint64_t bits = md5->byte_len << 3;
    md5->block[md5->block_len++] = 0x80u;
    if (md5->block_len > 56u) {
        memset(md5->block + md5->block_len, 0, 64u - md5->block_len);
        md5_block(md5->state, md5->block);
        md5->block_len = 0u;
    }
    memset(md5->block + md5->block_len, 0, 56u - md5->block_len);
    for (unsigned i = 0u; i < 8u; ++i)
        md5->block[56u + i] = (uint8_t)(bits >> (8u * i));
    md5_block(md5->state, md5->block);
    for (unsigned i = 0u; i < 4u; ++i) {
        out[4u * i] = (uint8_t)md5->state[i];
        out[4u * i + 1u] = (uint8_t)(md5->state[i] >> 8);
        out[4u * i + 2u] = (uint8_t)(md5->state[i] >> 16);
        out[4u * i + 3u] = (uint8_t)(md5->state[i] >> 24);
    }
    cetta_crypto_wipe(md5, sizeof(*md5));
}

void cetta_crypto_md5_finish_hex(CettaCryptoMd5 *md5, char out[33]) {
    static const char digits[] = "0123456789abcdef";
    uint8_t raw[16];
    cetta_crypto_md5_finish(md5, raw);
    for (unsigned i = 0u; i < 16u; ++i) {
        out[2u * i] = digits[raw[i] >> 4];
        out[2u * i + 1u] = digits[raw[i] & 0x0fu];
    }
    out[32] = '\0';
    cetta_crypto_wipe(raw, sizeof(raw));
}

static void quarter(uint32_t *x, unsigned a, unsigned b, unsigned c, unsigned d) {
    x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 16u);
    x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 12u);
    x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 8u);
    x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 7u);
}

static void chacha_block(const uint32_t state[16], uint8_t out[64]) {
    uint32_t x[16];
    memcpy(x, state, sizeof(x));
    for (unsigned round = 0u; round < 10u; round++) {
        quarter(x, 0u, 4u, 8u, 12u); quarter(x, 1u, 5u, 9u, 13u);
        quarter(x, 2u, 6u, 10u, 14u); quarter(x, 3u, 7u, 11u, 15u);
        quarter(x, 0u, 5u, 10u, 15u); quarter(x, 1u, 6u, 11u, 12u);
        quarter(x, 2u, 7u, 8u, 13u); quarter(x, 3u, 4u, 9u, 14u);
    }
    for (unsigned i = 0u; i < 16u; i++) {
        uint32_t word = x[i] + state[i];
        out[4u * i] = (uint8_t)word;
        out[4u * i + 1u] = (uint8_t)(word >> 8);
        out[4u * i + 2u] = (uint8_t)(word >> 16);
        out[4u * i + 3u] = (uint8_t)(word >> 24);
    }
    cetta_crypto_wipe(x, sizeof(x));
}

void cetta_crypto_chacha20(const uint8_t key[32], const uint8_t nonce[12],
                           uint32_t counter, const uint8_t *in, uint8_t *out,
                           size_t length) {
    uint32_t state[16] = {0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u};
    uint8_t block[64];
    for (unsigned i = 0u; i < 8u; i++) state[4u + i] = load32(key + 4u * i);
    state[12] = counter;
    for (unsigned i = 0u; i < 3u; i++) state[13u + i] = load32(nonce + 4u * i);
    for (size_t at = 0u; at < length; at += sizeof(block)) {
        size_t n = length - at < sizeof(block) ? length - at : sizeof(block);
        chacha_block(state, block);
        for (size_t i = 0u; i < n; i++) out[at + i] = in[at + i] ^ block[i];
        state[12]++;
    }
    cetta_crypto_wipe(state, sizeof(state));
    cetta_crypto_wipe(block, sizeof(block));
}

static const char base64_digits[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

size_t cetta_crypto_base64_encode(const uint8_t *bytes, size_t length, char *out) {
    char *at = out;
    for (size_t i = 0u; i < length; i += 3u) {
        uint32_t group = (uint32_t)bytes[i] << 16;
        if (i + 1u < length) group |= (uint32_t)bytes[i + 1u] << 8;
        if (i + 2u < length) group |= bytes[i + 2u];
        *at++ = base64_digits[group >> 18 & 63u];
        *at++ = base64_digits[group >> 12 & 63u];
        *at++ = i + 1u < length ? base64_digits[group >> 6 & 63u] : '=';
        *at++ = i + 2u < length ? base64_digits[group & 63u] : '=';
    }
    *at = '\0';
    return (size_t)(at - out);
}

static int base64_digit(uint8_t c) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (c == '+') return 62;
    if (c == '/') return 63;
    return -1;
}

bool cetta_crypto_base64_decode(const uint8_t *text, size_t length, uint8_t *out,
                                size_t *out_length) {
    size_t written = 0u;
    if (length % 4u) return false;
    for (size_t i = 0u; i < length; i += 4u) {
        uint32_t group = 0u;
        unsigned padding = 0u;
        for (unsigned j = 0u; j < 4u; j++) {
            int digit = 0;
            if (text[i + j] == '=') {
                if (i + 4u != length || j < 2u) return false;
                padding++;
            } else if (padding || (digit = base64_digit(text[i + j])) < 0) {
                return false;
            }
            group = group << 6 | (uint32_t)digit;
        }
        out[written++] = (uint8_t)(group >> 16);
        if (padding < 2u) out[written++] = (uint8_t)(group >> 8);
        if (padding < 1u) out[written++] = (uint8_t)group;
    }
    *out_length = written;
    return true;
}

size_t cetta_crypto_nip44_padded_length(size_t length) {
    if (length <= 32u) return 32u;
    size_t power = 1u;
    while (power < length) power <<= 1;
    size_t chunk = power <= 256u ? 32u : power / 8u;
    return chunk * ((length - 1u) / chunk + 1u);
}

void cetta_crypto_nip44_message_keys(const uint8_t conversation[32],
                                     const uint8_t nonce[32], uint8_t keys[76]) {
    uint8_t okm[96];
    for (unsigned counter = 1u; counter <= 3u; counter++) {
        const uint8_t octet = (uint8_t)counter;
        const uint8_t *previous = counter == 1u ? okm : okm + 32u * (counter - 2u);
        const uint8_t *parts[3] = {previous, nonce, &octet};
        const size_t lengths[3] = {counter == 1u ? 0u : 32u, 32u, 1u};
        cetta_crypto_hmac_sha256(conversation, 32u, parts, lengths, 3u, okm + 32u * (counter - 1u));
    }
    memcpy(keys, okm, 76u);
    cetta_crypto_wipe(okm, sizeof(okm));
}

static void nip44_mac(const uint8_t keys[76], const uint8_t nonce[32],
                      const uint8_t *ciphertext, size_t length, uint8_t out[32]) {
    const uint8_t *parts[2] = {nonce, ciphertext};
    const size_t lengths[2] = {32u, length};
    cetta_crypto_hmac_sha256(keys + 44u, 32u, parts, lengths, 2u, out);
}

static bool equal_in_constant_time(const uint8_t *a, const uint8_t *b, size_t length) {
    return cetta_crypto_compare_digest(a, length, b, length);
}

CettaNip44Status cetta_crypto_nip44_encrypt(const uint8_t conversation[32],
                                            const uint8_t nonce[32],
                                            const uint8_t *plaintext, size_t length,
                                            char **payload, size_t *payload_length) {
    uint8_t keys[76];
    if (length < 1u || length > CETTA_NIP44_PLAINTEXT_MAX) return CETTA_NIP44_INVALID_PLAINTEXT_LENGTH;
    size_t padded = 2u + cetta_crypto_nip44_padded_length(length);
    size_t total = 1u + 32u + padded + 32u;
    uint8_t *data = malloc(total);
    char *text = malloc((total + 2u) / 3u * 4u + 1u);
    if (!data || !text) {
        free(data);
        free(text);
        return CETTA_NIP44_NO_MEMORY;
    }
    uint8_t *ciphertext = data + 33u;
    data[0] = 2u;
    memcpy(data + 1u, nonce, 32u);
    ciphertext[0] = (uint8_t)(length >> 8);
    ciphertext[1] = (uint8_t)length;
    memcpy(ciphertext + 2u, plaintext, length);
    memset(ciphertext + 2u + length, 0, padded - 2u - length);
    cetta_crypto_nip44_message_keys(conversation, nonce, keys);
    cetta_crypto_chacha20(keys, keys + 32u, 0u, ciphertext, ciphertext, padded);
    nip44_mac(keys, nonce, ciphertext, padded, ciphertext + padded);
    *payload_length = cetta_crypto_base64_encode(data, total, text);
    *payload = text;
    cetta_crypto_wipe(keys, sizeof(keys));
    cetta_crypto_wipe(data, total);
    free(data);
    return CETTA_NIP44_OK;
}

CettaNip44Status cetta_crypto_nip44_decrypt(const uint8_t conversation[32],
                                            const uint8_t *payload, size_t length,
                                            uint8_t **plaintext, size_t *plaintext_length) {
    uint8_t keys[76], mac[32];
    size_t data_length;
    if (length == 0u || payload[0] == '#') return CETTA_NIP44_UNKNOWN_VERSION;
    if (length < 132u || length > 87472u) return CETTA_NIP44_INVALID_PAYLOAD_SIZE;
    size_t capacity = length / 4u * 3u;
    uint8_t *data = malloc(capacity);
    if (!data) return CETTA_NIP44_NO_MEMORY;
    CettaNip44Status status = CETTA_NIP44_OK;
    if (!cetta_crypto_base64_decode(payload, length, data, &data_length)) {
        status = CETTA_NIP44_INVALID_BASE64;
    } else if (data_length < 99u || data_length > 65603u) {
        status = CETTA_NIP44_INVALID_DATA_SIZE;
    } else if (data[0] != 2u) {
        status = CETTA_NIP44_UNKNOWN_VERSION;
    } else {
        const uint8_t *nonce = data + 1u;
        uint8_t *padded = data + 33u;
        size_t padded_length = data_length - 65u;
        cetta_crypto_nip44_message_keys(conversation, nonce, keys);
        nip44_mac(keys, nonce, padded, padded_length, mac);
        if (!equal_in_constant_time(mac, data + data_length - 32u, 32u)) {
            status = CETTA_NIP44_INVALID_MAC;
        } else {
            cetta_crypto_chacha20(keys, keys + 32u, 0u, padded, padded, padded_length);
            size_t plain = (size_t)padded[0] << 8 | padded[1];
            if (plain == 0u || padded_length != 2u + cetta_crypto_nip44_padded_length(plain)) {
                status = CETTA_NIP44_INVALID_PADDING;
            } else {
                memmove(data, padded + 2u, plain);
                cetta_crypto_wipe(data + plain, capacity - plain);
                *plaintext = data;
                *plaintext_length = plain;
            }
        }
        cetta_crypto_wipe(keys, sizeof(keys));
    }
    if (status != CETTA_NIP44_OK) {
        cetta_crypto_wipe(data, capacity);
        free(data);
    }
    return status;
}
