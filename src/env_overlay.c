/* Native process-local environment overlay and .env file loader.
 *
 * Security invariants:
 * - Real .env files are opened, decoded, parsed, and interpolated strictly in
 *   C; raw file bytes and credential values never enter evaluator Atoms.
 * - Host-authorized HTTP scope policy (CETTA_IO_AUTH_*) is never read from the
 *   overlay and any .env entry targeting CETTA_IO_AUTH_* fails closed before
 *   mutating the overlay.
 * - Protected keys (CETTA_IO_AUTH_*_ENV targets, conservative credential names,
 *   and caller-registered names) and any key transitively interpolated from a
 *   protected or tainted key are marked tainted monotonically in C.
 * - Guest code can observe absent/empty/nonempty state for any key and read
 *   ordinary untainted values; native HTTP credential headers, constant-time
 *   crypto digest compare, and secret redaction consume native-owned secrets
 *   directly and wipe temporary buffers before free.
 * - Monotonic cetta_env_seal() locks the overlay for production bootstrap so
 *   later model work cannot reload or replace overlay values. */
#define _GNU_SOURCE
#include "env_overlay.h"

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

extern char **environ;

#define CETTA_DOTENV_MAX_BYTES ((size_t)(16u * 1024u * 1024u))

typedef struct {
    char *key;
    char *value;
    bool tainted;
} CettaEnvEntry;

typedef struct {
    char *key;
    char *value; /* NULL means key-only binding (Python None) */
    bool is_none;
    bool tainted;
} DotenvItem;

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} StrBuf;

static pthread_rwlock_t g_env_lock = PTHREAD_RWLOCK_INITIALIZER;
static bool g_env_sealed = false;
static CettaEnvEntry *g_entries = NULL;
static size_t g_entry_count = 0u;
static size_t g_entry_cap = 0u;
static char **g_protected = NULL;
static size_t g_protected_count = 0u;
static size_t g_protected_cap = 0u;

static void env_wipe(void *ptr, size_t n) {
    if (!ptr || !n) return;
    volatile unsigned char *p = (volatile unsigned char *)ptr;
    while (n--) *p++ = 0u;
}

void cetta_env_wipe_free(char *secret) {
    if (!secret) return;
    env_wipe(secret, strlen(secret));
    free(secret);
}

static bool env_valid_name(const char *name, size_t len) {
    if (!name || len == 0u) return false;
    if (memchr(name, '\0', len) != NULL) return false;
    if (memchr(name, '=', len) != NULL) return false;
    return true;
}

static char *env_copy_name_stack_or_heap(const char *name, size_t len,
                                         char stack_buf[256], bool *heap_out) {
    *heap_out = false;
    if (len < 256u) {
        memcpy(stack_buf, name, len);
        stack_buf[len] = '\0';
        return stack_buf;
    }
    char *heap = (char *)malloc(len + 1u);
    if (!heap) return NULL;
    memcpy(heap, name, len);
    heap[len] = '\0';
    *heap_out = true;
    return heap;
}

static bool ascii_ieq(const char *a, size_t a_len, const char *b) {
    size_t b_len = strlen(b);
    if (a_len != b_len) return false;
    for (size_t i = 0u; i < a_len; i++) {
        unsigned char ca = (unsigned char)a[i];
        unsigned char cb = (unsigned char)b[i];
        if (ca >= 'A' && ca <= 'Z') ca = (unsigned char)(ca - 'A' + 'a');
        if (cb >= 'A' && cb <= 'Z') cb = (unsigned char)(cb - 'A' + 'a');
        if (ca != cb) return false;
    }
    return true;
}

static bool ascii_ends_with_segment_ci(const char *name, size_t len, const char *suffix) {
    size_t slen = strlen(suffix);
    if (len < slen) return false;
    if (len > slen && name[len - slen - 1u] != '_') return false;
    return ascii_ieq(name + (len - slen), slen, suffix);
}

/* Host-configured CETTA_IO_AUTH_<ALIAS>_ENV target scan over real process environ. */
static bool env_is_io_auth_target(const char *name) {
    static const char prefix[] = "CETTA_IO_AUTH_";
    static const size_t prefix_len = sizeof(prefix) - 1u;
    static const char suffix[] = "_ENV";
    static const size_t suffix_len = sizeof(suffix) - 1u;
    if (!name || !*name || !environ) return false;
    for (char **e = environ; *e; ++e) {
        const char *entry = *e;
        if (strncmp(entry, prefix, prefix_len) != 0) continue;
        const char *eq = strchr(entry, '=');
        if (!eq) continue;
        size_t key_len = (size_t)(eq - entry);
        if (key_len <= prefix_len + suffix_len) continue;
        if (memcmp(entry + key_len - suffix_len, suffix, suffix_len) != 0) continue;
        if (strcmp(eq + 1, name) == 0) return true;
    }
    return false;
}

static bool env_name_is_builtin_credential(const char *name) {
    if (!name || !*name) return false;
    if (strncmp(name, "CETTA_IO_AUTH_", 14u) == 0) return true;
    if (env_is_io_auth_target(name)) return true;
    size_t len = strlen(name);
    if (ascii_ieq(name, len, "TOKEN")) return true;
    static const char *const suffixes[] = {
        "API_KEY", "ADMIN_KEY", "ACCESS_KEY", "PRIVATE_KEY", "SECRET_KEY",
        "AUTH_KEY", "SIGNING_KEY", "ENCRYPTION_KEY", "CLIENT_KEY", "MASTER_KEY",
        "API_TOKEN", "OAUTH_TOKEN", "SESSION_TOKEN", "BOT_TOKEN", "AUTH_TOKEN",
        "ACCESS_TOKEN", "REFRESH_TOKEN", "BEARER_TOKEN", "WS_TOKEN",
        "CSRF_TOKEN", "JWT_TOKEN", "ID_TOKEN", "PAT_TOKEN",
        "SECRET", "PASSWORD", "PASSWD", "CREDENTIAL", "CREDENTIALS",
        "AUTHORIZATION"
    };
    for (size_t i = 0u; i < sizeof(suffixes) / sizeof(*suffixes); i++) {
        if (ascii_ends_with_segment_ci(name, len, suffixes[i])) return true;
    }
    return false;
}

static CettaEnvEntry *env_find_entry_locked(const char *name) {
    for (size_t i = 0u; i < g_entry_count; i++) {
        if (strcmp(g_entries[i].key, name) == 0) return &g_entries[i];
    }
    return NULL;
}

static bool env_in_protected_list_locked(const char *name) {
    for (size_t i = 0u; i < g_protected_count; i++) {
        if (strcmp(g_protected[i], name) == 0) return true;
    }
    return false;
}

static bool env_key_is_protected_locked(const char *name) {
    if (env_name_is_builtin_credential(name)) return true;
    if (env_in_protected_list_locked(name)) return true;
    CettaEnvEntry *entry = env_find_entry_locked(name);
    if (entry && entry->tainted) return true;
    return false;
}

static bool env_register_protected_locked(const char *name) {
    if (!name || !env_valid_name(name, strlen(name))) return true;
    if (env_in_protected_list_locked(name)) return true;
    if (g_protected_count == g_protected_cap) {
        size_t next_cap = g_protected_cap ? g_protected_cap * 2u : 16u;
        if (next_cap < g_protected_cap || next_cap > SIZE_MAX / sizeof(char *))
            return false;
        char **grown = (char **)realloc(g_protected, next_cap * sizeof(char *));
        if (!grown) return false;
        g_protected = grown;
        g_protected_cap = next_cap;
    }
    char *copy = strdup(name);
    if (!copy) return false;
    g_protected[g_protected_count++] = copy;
    return true;
}

static const char *env_effective_raw_locked(const char *name, bool *tainted_out) {
    CettaEnvEntry *entry = env_find_entry_locked(name);
    if (entry) {
        if (tainted_out) *tainted_out = entry->tainted || env_key_is_protected_locked(name);
        return entry->value;
    }
    const char *raw = getenv(name);
    if (tainted_out) *tainted_out = env_key_is_protected_locked(name);
    return raw;
}

static bool env_upsert_locked(const char *key, const char *value, bool tainted) {
    bool final_tainted = tainted || env_key_is_protected_locked(key);
    CettaEnvEntry *existing = env_find_entry_locked(key);
    if (existing) {
        char *copy = strdup(value ? value : "");
        if (!copy) return false;
        if (existing->tainted || final_tainted) {
            cetta_env_wipe_free(existing->value);
        } else {
            free(existing->value);
        }
        existing->value = copy;
        /* Monotonic taint: once a key has held a credential or interpolated
         * credential, it never downgrades to ordinary. */
        existing->tainted = existing->tainted || final_tainted;
        return true;
    }
    if (g_entry_count == g_entry_cap) {
        size_t next_cap = g_entry_cap ? g_entry_cap * 2u : 32u;
        if (next_cap < g_entry_cap || next_cap > SIZE_MAX / sizeof(CettaEnvEntry))
            return false;
        CettaEnvEntry *grown = (CettaEnvEntry *)realloc(g_entries, next_cap * sizeof(CettaEnvEntry));
        if (!grown) return false;
        g_entries = grown;
        g_entry_cap = next_cap;
    }
    char *kcopy = strdup(key);
    char *vcopy = strdup(value ? value : "");
    if (!kcopy || !vcopy) {
        free(kcopy);
        if (vcopy) cetta_env_wipe_free(vcopy);
        return false;
    }
    g_entries[g_entry_count].key = kcopy;
    g_entries[g_entry_count].value = vcopy;
    g_entries[g_entry_count].tainted = final_tainted;
    g_entry_count++;
    return true;
}

CettaEnvState cetta_env_state(const char *name, size_t len) {
    if (!env_valid_name(name, len)) return CETTA_ENV_ABSENT;
    char stack_buf[256];
    bool heap = false;
    char *key = env_copy_name_stack_or_heap(name, len, stack_buf, &heap);
    if (!key) return CETTA_ENV_ABSENT;
    pthread_rwlock_rdlock(&g_env_lock);
    const char *val = env_effective_raw_locked(key, NULL);
    CettaEnvState state = !val ? CETTA_ENV_ABSENT : (val[0] ? CETTA_ENV_NONEMPTY : CETTA_ENV_EMPTY);
    pthread_rwlock_unlock(&g_env_lock);
    if (heap) free(key);
    return state;
}

CettaEnvOrdinaryStatus cetta_env_lookup_ordinary(const char *name, size_t len,
                                                 char **value_out,
                                                 size_t *value_len_out) {
    if (value_out) *value_out = NULL;
    if (value_len_out) *value_len_out = 0u;
    if (!env_valid_name(name, len)) return CETTA_ENV_ORDINARY_ABSENT;
    char stack_buf[256];
    bool heap = false;
    char *key = env_copy_name_stack_or_heap(name, len, stack_buf, &heap);
    if (!key) return CETTA_ENV_ORDINARY_NO_MEMORY;
    pthread_rwlock_rdlock(&g_env_lock);
    if (env_key_is_protected_locked(key)) {
        pthread_rwlock_unlock(&g_env_lock);
        if (heap) free(key);
        return CETTA_ENV_ORDINARY_PROTECTED;
    }
    const char *val = env_effective_raw_locked(key, NULL);
    if (!val) {
        pthread_rwlock_unlock(&g_env_lock);
        if (heap) free(key);
        return CETTA_ENV_ORDINARY_ABSENT;
    }
    size_t vlen = strlen(val);
    char *copy = (char *)malloc(vlen + 1u);
    if (!copy) {
        pthread_rwlock_unlock(&g_env_lock);
        if (heap) free(key);
        return CETTA_ENV_ORDINARY_NO_MEMORY;
    }
    memcpy(copy, val, vlen + 1u);
    pthread_rwlock_unlock(&g_env_lock);
    if (heap) free(key);
    if (value_out) *value_out = copy;
    else free(copy);
    if (value_len_out) *value_len_out = vlen;
    return CETTA_ENV_ORDINARY_VALUE;
}

bool cetta_env_lookup_host_dup(const char *name, char **value_out,
                               size_t *value_len_out) {
    if (value_out) *value_out = NULL;
    if (value_len_out) *value_len_out = 0u;
    if (!name || !env_valid_name(name, strlen(name))) return false;
    pthread_rwlock_rdlock(&g_env_lock);
    const char *val = env_effective_raw_locked(name, NULL);
    if (!val) {
        pthread_rwlock_unlock(&g_env_lock);
        return false;
    }
    size_t vlen = strlen(val);
    char *copy = (char *)malloc(vlen + 1u);
    if (!copy) {
        pthread_rwlock_unlock(&g_env_lock);
        return false;
    }
    memcpy(copy, val, vlen + 1u);
    pthread_rwlock_unlock(&g_env_lock);
    if (value_out) *value_out = copy;
    else cetta_env_wipe_free(copy);
    if (value_len_out) *value_len_out = vlen;
    return true;
}

void cetta_env_seal(void) {
    pthread_rwlock_wrlock(&g_env_lock);
    g_env_sealed = true;
    pthread_rwlock_unlock(&g_env_lock);
}

bool cetta_env_is_sealed(void) {
    pthread_rwlock_rdlock(&g_env_lock);
    bool sealed = g_env_sealed;
    pthread_rwlock_unlock(&g_env_lock);
    return sealed;
}

/* ---- UTF-8 validation & Python-space classification ---- */

static bool utf8_decode_strict(const unsigned char *s, size_t len, size_t pos,
                               uint32_t *cp_out, size_t *width_out) {
    if (pos >= len) return false;
    unsigned char b0 = s[pos];
    if (b0 < 0x80u) {
        *cp_out = b0;
        *width_out = 1u;
        return true;
    }
    if ((b0 & 0xe0u) == 0xc0u) {
        if (pos + 1u >= len) return false;
        unsigned char b1 = s[pos + 1u];
        if ((b1 & 0xc0u) != 0x80u) return false;
        uint32_t cp = ((uint32_t)(b0 & 0x1fu) << 6) | (uint32_t)(b1 & 0x3fu);
        if (cp < 0x80u) return false;
        *cp_out = cp;
        *width_out = 2u;
        return true;
    }
    if ((b0 & 0xf0u) == 0xe0u) {
        if (pos + 2u >= len) return false;
        unsigned char b1 = s[pos + 1u], b2 = s[pos + 2u];
        if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u) return false;
        uint32_t cp = ((uint32_t)(b0 & 0x0fu) << 12) |
                      ((uint32_t)(b1 & 0x3fu) << 6) |
                      (uint32_t)(b2 & 0x3fu);
        if (cp < 0x800u || (cp >= 0xd800u && cp <= 0xdfffu)) return false;
        *cp_out = cp;
        *width_out = 3u;
        return true;
    }
    if ((b0 & 0xf8u) == 0xf0u) {
        if (pos + 3u >= len) return false;
        unsigned char b1 = s[pos + 1u], b2 = s[pos + 2u], b3 = s[pos + 3u];
        if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u || (b3 & 0xc0u) != 0x80u)
            return false;
        uint32_t cp = ((uint32_t)(b0 & 0x07u) << 18) |
                      ((uint32_t)(b1 & 0x3fu) << 12) |
                      ((uint32_t)(b2 & 0x3fu) << 6) |
                      (uint32_t)(b3 & 0x3fu);
        if (cp < 0x10000u || cp > 0x10ffffu) return false;
        *cp_out = cp;
        *width_out = 4u;
        return true;
    }
    return false;
}

static bool is_python_space(uint32_t c) {
    return (c >= 9u && c <= 13u) || (c >= 0x1cu && c <= 0x20u) ||
           c == 0x85u || c == 0xa0u || c == 0x1680u ||
           (c >= 0x2000u && c <= 0x200au) || c == 0x2028u ||
           c == 0x2029u || c == 0x202fu || c == 0x205fu || c == 0x3000u;
}

static bool is_non_nl_space(uint32_t c) {
    return is_python_space(c) && c != '\r' && c != '\n';
}

/* ---- Dynamic string builder (wiped on free) ---- */

static bool sb_reserve(StrBuf *sb, size_t extra) {
    if (extra > SIZE_MAX - sb->len - 1u) return false;
    size_t needed = sb->len + extra + 1u;
    if (needed <= sb->cap) return true;
    size_t cap = sb->cap ? sb->cap : 64u;
    while (cap < needed) {
        if (cap > SIZE_MAX / 2u) { cap = needed; break; }
        cap *= 2u;
    }
    char *next = (char *)malloc(cap);
    if (!next) return false;
    if (sb->data) {
        memcpy(next, sb->data, sb->len);
        env_wipe(sb->data, sb->cap);
        free(sb->data);
    }
    sb->data = next;
    sb->cap = cap;
    sb->data[sb->len] = '\0';
    return true;
}

static bool sb_append(StrBuf *sb, const char *bytes, size_t n) {
    if (!sb_reserve(sb, n)) return false;
    if (n) memcpy(sb->data + sb->len, bytes, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
    return true;
}

static bool sb_append_ch(StrBuf *sb, char c) {
    return sb_append(sb, &c, 1u);
}

static void sb_wipe_free(StrBuf *sb) {
    if (sb->data) {
        env_wipe(sb->data, sb->cap);
        free(sb->data);
    }
    sb->data = NULL;
    sb->len = 0u;
    sb->cap = 0u;
}

/* ---- python-dotenv 1.2.2 parser ---- */

static void dotenv_items_wipe_free(DotenvItem *items, size_t count) {
    if (!items) return;
    for (size_t i = 0u; i < count; i++) {
        free(items[i].key);
        cetta_env_wipe_free(items[i].value);
    }
    free(items);
}

static bool dotenv_items_push(DotenvItem **items, size_t *count, size_t *cap,
                              char *key, char *value, bool is_none, bool tainted) {
    if (*count == *cap) {
        size_t next = *cap ? (*cap * 2u) : 16u;
        if (next < *cap || next > SIZE_MAX / sizeof(DotenvItem)) return false;
        DotenvItem *grown = (DotenvItem *)realloc(*items, next * sizeof(DotenvItem));
        if (!grown) return false;
        *items = grown;
        *cap = next;
    }
    (*items)[*count].key = key;
    (*items)[*count].value = value;
    (*items)[*count].is_none = is_none;
    (*items)[*count].tainted = tainted;
    (*count)++;
    return true;
}

static size_t skip_multiline_ws(const unsigned char *s, size_t len, size_t pos) {
    while (pos < len) {
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict(s, len, pos, &cp, &w) || !is_python_space(cp)) break;
        pos += w;
    }
    return pos;
}

static size_t skip_non_nl_ws(const unsigned char *s, size_t len, size_t pos) {
    while (pos < len) {
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict(s, len, pos, &cp, &w) || !is_non_nl_space(cp)) break;
        pos += w;
    }
    return pos;
}

static size_t skip_rest_of_line(const unsigned char *s, size_t len, size_t pos) {
    while (pos < len && s[pos] != '\n' && s[pos] != '\r') pos++;
    if (pos < len) {
        if (s[pos] == '\r' && pos + 1u < len && s[pos + 1u] == '\n') pos += 2u;
        else pos += 1u;
    }
    return pos;
}

static bool decode_quoted_escapes(const char *src, size_t len, bool is_double,
                                  char **out, bool *oom_out) {
    StrBuf sb = {0};
    if (!sb_reserve(&sb, len)) { *oom_out = true; return false; }
    for (size_t i = 0u; i < len; ) {
        if (src[i] == '\\' && i + 1u < len) {
            char nxt = src[i + 1u];
            if (!is_double) {
                if (nxt == '\\' || nxt == '\'') {
                    if (!sb_append_ch(&sb, nxt)) { sb_wipe_free(&sb); *oom_out = true; return false; }
                    i += 2u;
                    continue;
                }
            } else {
                char decoded = 0;
                bool matched = true;
                switch (nxt) {
                case '\\': decoded = '\\'; break;
                case '\'': decoded = '\''; break;
                case '"':  decoded = '"'; break;
                case 'a':  decoded = '\a'; break;
                case 'b':  decoded = '\b'; break;
                case 'f':  decoded = '\f'; break;
                case 'n':  decoded = '\n'; break;
                case 'r':  decoded = '\r'; break;
                case 't':  decoded = '\t'; break;
                case 'v':  decoded = '\v'; break;
                default: matched = false; break;
                }
                if (matched) {
                    if (!sb_append_ch(&sb, decoded)) { sb_wipe_free(&sb); *oom_out = true; return false; }
                    i += 2u;
                    continue;
                }
            }
        }
        if (!sb_append_ch(&sb, src[i])) { sb_wipe_free(&sb); *oom_out = true; return false; }
        i += 1u;
    }
    *out = sb.data ? sb.data : strdup("");
    if (!*out) { *oom_out = true; return false; }
    return true;
}

/* Matches python-dotenv 1.2.2 parse_unquoted_value:
 * re.sub(r"\s+#.*", "", part).rstrip() */
static char *parse_unquoted_value(const unsigned char *s, size_t len,
                                  size_t *pos_io, bool *oom_out) {
    size_t start = *pos_io;
    size_t end = start;
    while (end < len && s[end] != '\n' && s[end] != '\r') end++;
    *pos_io = end;

    /* Find first run of one or more Python spaces immediately followed by '#'. */
    size_t cut = end;
    size_t p = start;
    while (p < end) {
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict(s, end, p, &cp, &w)) break;
        if (is_python_space(cp)) {
            size_t ws_start = p;
            p += w;
            while (p < end) {
                uint32_t cp2 = 0u; size_t w2 = 0u;
                if (!utf8_decode_strict(s, end, p, &cp2, &w2) || !is_python_space(cp2)) break;
                p += w2;
            }
            if (p < end && s[p] == '#') {
                cut = ws_start;
                break;
            }
        } else {
            p += w;
        }
    }

    /* Strip trailing Python whitespace from [start, cut). */
    size_t trim_end = start;
    p = start;
    while (p < cut) {
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict(s, cut, p, &cp, &w)) break;
        p += w;
        if (!is_python_space(cp)) trim_end = p;
    }

    size_t out_len = trim_end - start;
    char *res = (char *)malloc(out_len + 1u);
    if (!res) { *oom_out = true; return NULL; }
    if (out_len) memcpy(res, s + start, out_len);
    res[out_len] = '\0';
    return res;
}

/* Matches python-dotenv 1.2.2 greedy regex q((?:\\q|[^q])*)q with exact
 * backtracking semantics in O(N). Does not advance *pos_io on mismatch. */
static bool parse_quoted_value(const unsigned char *s, size_t len, size_t *pos_io,
                               char quote, char **out, bool *oom_out) {
    size_t start = *pos_io;
    if (start >= len || s[start] != (unsigned char)quote) return false;
    size_t p = start + 1u;
    size_t last_escaped_q = SIZE_MAX;
    size_t close_pos = SIZE_MAX;
    while (p < len) {
        if (s[p] == '\\' && p + 1u < len && s[p + 1u] == (unsigned char)quote) {
            last_escaped_q = p + 1u;
            p += 2u;
            continue;
        }
        if (s[p] == (unsigned char)quote) {
            close_pos = p;
            break;
        }
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict(s, len, p, &cp, &w)) return false;
        p += w;
    }
    if (close_pos == SIZE_MAX) {
        if (last_escaped_q != SIZE_MAX) close_pos = last_escaped_q;
        else return false;
    }
    if (!decode_quoted_escapes((const char *)(s + start + 1u),
                               close_pos - (start + 1u),
                               quote == '"', out, oom_out)) {
        return false;
    }
    *pos_io = close_pos + 1u;
    return true;
}

static bool parse_dotenv_buffer(const char *text, size_t len,
                                DotenvItem **items_out, size_t *count_out) {
    const unsigned char *s = (const unsigned char *)text;
    DotenvItem *items = NULL;
    size_t count = 0u, cap = 0u;
    size_t pos = 0u;
    bool oom = false;

    while (pos < len) {
        pos = skip_multiline_ws(s, len, pos);
        if (pos >= len) break;

        /* Optional export followed by one or more non-newline spaces. */
        if (pos + 6u <= len && memcmp(s + pos, "export", 6u) == 0) {
            size_t after_ws = skip_non_nl_ws(s, len, pos + 6u);
            if (after_ws > pos + 6u) pos = after_ws;
        }

        /* Key */
        char *key = NULL;
        bool is_comment = false;
        if (pos < len && s[pos] == '#') {
            is_comment = true;
        } else if (pos < len && s[pos] == '\'') {
            size_t kstart = pos + 1u;
            size_t kend = kstart;
            while (kend < len && s[kend] != '\'') kend++;
            if (kend >= len || kend == kstart) {
                pos = skip_rest_of_line(s, len, pos);
                continue;
            }
            size_t klen = kend - kstart;
            key = (char *)malloc(klen + 1u);
            if (!key) { oom = true; break; }
            memcpy(key, s + kstart, klen);
            key[klen] = '\0';
            pos = kend + 1u;
        } else {
            size_t kstart = pos;
            size_t kend = kstart;
            while (kend < len) {
                uint32_t cp = 0u; size_t w = 0u;
                if (!utf8_decode_strict(s, len, kend, &cp, &w)) break;
                if (cp == '=' || cp == '#' || is_python_space(cp)) break;
                kend += w;
            }
            if (kend == kstart) {
                pos = skip_rest_of_line(s, len, pos);
                continue;
            }
            size_t klen = kend - kstart;
            key = (char *)malloc(klen + 1u);
            if (!key) { oom = true; break; }
            memcpy(key, s + kstart, klen);
            key[klen] = '\0';
            pos = kend;
        }

        pos = skip_non_nl_ws(s, len, pos);

        /* Optional =value */
        char *val = NULL;
        bool is_none = true;
        bool parse_err = false;
        if (pos < len && s[pos] == '=') {
            pos++;
            pos = skip_non_nl_ws(s, len, pos);
            is_none = false;
            if (pos >= len || s[pos] == '\n' || s[pos] == '\r') {
                val = strdup("");
                if (!val) { oom = true; free(key); break; }
            } else if (s[pos] == '\'' || s[pos] == '"') {
                char q = (char)s[pos];
                if (!parse_quoted_value(s, len, &pos, q, &val, &oom)) {
                    free(key);
                    if (oom) break;
                    pos = skip_rest_of_line(s, len, pos);
                    continue;
                }
            } else {
                val = parse_unquoted_value(s, len, &pos, &oom);
                if (oom) { free(key); break; }
            }
        }

        /* Optional trailing comment */
        size_t after_ws = skip_non_nl_ws(s, len, pos);
        if (after_ws < len && s[after_ws] == '#') {
            pos = after_ws + 1u;
            while (pos < len && s[pos] != '\n' && s[pos] != '\r') pos++;
        }

        /* Required end of line */
        pos = skip_non_nl_ws(s, len, pos);
        if (pos < len) {
            if (s[pos] == '\r' && pos + 1u < len && s[pos + 1u] == '\n') pos += 2u;
            else if (s[pos] == '\n' || s[pos] == '\r') pos += 1u;
            else parse_err = true;
        }

        if (parse_err) {
            free(key);
            cetta_env_wipe_free(val);
            pos = skip_rest_of_line(s, len, pos);
            continue;
        }

        if (!is_comment && key) {
            if (!dotenv_items_push(&items, &count, &cap, key, val, is_none, false)) {
                free(key);
                cetta_env_wipe_free(val);
                oom = true;
                break;
            }
        } else {
            free(key);
            cetta_env_wipe_free(val);
        }
    }

    if (oom) {
        dotenv_items_wipe_free(items, count);
        return false;
    }
    *items_out = items;
    *count_out = count;
    return true;
}

/* ---- Variable interpolation with structural transitive taint ---- */

static DotenvItem *find_local_item(DotenvItem *items, size_t count, const char *name) {
    for (size_t i = 0u; i < count; i++) {
        if (strcmp(items[i].key, name) == 0) return &items[i];
    }
    return NULL;
}

static bool lookup_interp_var_locked(const char *ref_name,
                                     DotenvItem *local_items, size_t local_count,
                                     bool override,
                                     bool *found_out, bool *is_none_out,
                                     const char **val_out, bool *tainted_out) {
    DotenvItem *local = find_local_item(local_items, local_count, ref_name);
    bool eff_tainted = false;
    const char *eff_val = env_effective_raw_locked(ref_name, &eff_tainted);

    if (override) {
        if (local) {
            *found_out = true;
            *is_none_out = local->is_none;
            *val_out = local->value;
            *tainted_out = eff_tainted || local->tainted;
            return true;
        }
        if (eff_val) {
            *found_out = true;
            *is_none_out = false;
            *val_out = eff_val;
            *tainted_out = eff_tainted;
            return true;
        }
    } else {
        if (eff_val) {
            *found_out = true;
            *is_none_out = false;
            *val_out = eff_val;
            *tainted_out = eff_tainted;
            return true;
        }
        if (local) {
            *found_out = true;
            *is_none_out = local->is_none;
            *val_out = local->value;
            *tainted_out = eff_tainted || local->tainted;
            return true;
        }
    }
    *found_out = false;
    *is_none_out = false;
    *val_out = NULL;
    *tainted_out = eff_tainted;
    return true;
}

/* Matches python-dotenv 1.2.2 variables.py:
 * \$\{(?P<name>[^\}:]*)(?::-(?P<default>[^\}]*))?\} */
static bool resolve_one_value_locked(const char *raw,
                                     DotenvItem *local_items, size_t local_count,
                                     bool override,
                                     char **resolved_out, bool *tainted_out) {
    StrBuf sb = {0};
    size_t len = strlen(raw);
    size_t pos = 0u;
    bool any_tainted = false;

    if (!sb_reserve(&sb, len)) return false;

    while (pos < len) {
        if (raw[pos] == '$' && pos + 1u < len && raw[pos + 1u] == '{') {
            size_t p = pos + 2u;
            size_t name_start = p;
            while (p < len && raw[p] != '}' && raw[p] != ':') p++;
            size_t name_end = p;
            bool matched = false;
            bool has_default = false;
            size_t def_start = 0u, def_end = 0u;
            size_t close_pos = 0u;

            if (p < len && raw[p] == '}') {
                matched = true;
                close_pos = p;
            } else if (p + 1u < len && raw[p] == ':' && raw[p + 1u] == '-') {
                has_default = true;
                p += 2u;
                def_start = p;
                while (p < len && raw[p] != '}') p++;
                if (p < len && raw[p] == '}') {
                    def_end = p;
                    matched = true;
                    close_pos = p;
                }
            }

            if (matched) {
                size_t name_len = name_end - name_start;
                char stack_name[256];
                bool heap = false;
                char *ref_name = env_copy_name_stack_or_heap(raw + name_start, name_len,
                                                             stack_name, &heap);
                if (!ref_name) { sb_wipe_free(&sb); return false; }

                bool found = false, is_none = false, ref_tainted = false;
                const char *val = NULL;
                if (env_valid_name(ref_name, name_len)) {
                    lookup_interp_var_locked(ref_name, local_items, local_count,
                                             override, &found, &is_none, &val, &ref_tainted);
                } else {
                    /* Still check local dict for any key name when valid check skipped */
                    DotenvItem *loc = find_local_item(local_items, local_count, ref_name);
                    if (loc) {
                        found = true;
                        is_none = loc->is_none;
                        val = loc->value;
                        ref_tainted = loc->tainted;
                    }
                }
                if (heap) free(ref_name);

                if (ref_tainted) any_tainted = true;

                if (found) {
                    if (!is_none && val) {
                        if (!sb_append(&sb, val, strlen(val))) {
                            sb_wipe_free(&sb);
                            return false;
                        }
                    }
                } else if (has_default) {
                    if (!sb_append(&sb, raw + def_start, def_end - def_start)) {
                        sb_wipe_free(&sb);
                        return false;
                    }
                }
                pos = close_pos + 1u;
                continue;
            }
        }
        if (!sb_append_ch(&sb, raw[pos])) { sb_wipe_free(&sb); return false; }
        pos++;
    }

    *resolved_out = sb.data ? sb.data : strdup("");
    if (!*resolved_out) return false;
    *tainted_out = any_tainted;
    return true;
}

static bool dotenv_is_disabled_locked(void) {
    const char *val = env_effective_raw_locked("PYTHON_DOTENV_DISABLED", NULL);
    if (!val) return false;
    size_t len = strlen(val);
    return ascii_ieq(val, len, "1") || ascii_ieq(val, len, "true") ||
           ascii_ieq(val, len, "t") || ascii_ieq(val, len, "yes") ||
           ascii_ieq(val, len, "y");
}

static bool parse_encoding_name(const char *encoding, bool *strip_bom_out) {
    if (!encoding || !*encoding) {
        *strip_bom_out = false;
        return true;
    }
    char norm[32];
    size_t n = 0u;
    for (const char *p = encoding; *p; p++) {
        if (n + 1u >= sizeof(norm)) return false;
        char c = *p;
        if (c == '_') c = '-';
        else if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
        norm[n++] = c;
    }
    norm[n] = '\0';
    if (strcmp(norm, "utf-8") == 0 || strcmp(norm, "utf8") == 0) {
        *strip_bom_out = false;
        return true;
    }
    if (strcmp(norm, "utf-8-sig") == 0 || strcmp(norm, "utf8-sig") == 0) {
        *strip_bom_out = true;
        return true;
    }
    return false;
}

static void set_detail(char *buf, size_t size, const char *msg) {
    if (!buf || size == 0u) return;
    if (!msg) msg = "";
    snprintf(buf, size, "%s", msg);
}

static CettaDotenvLoadStatus read_dotenv_file_raw(const char *path,
                                                  char **raw_out,
                                                  size_t *len_out,
                                                  char *detail_out,
                                                  size_t detail_size) {
    struct stat st;
    if (stat(path, &st) != 0) {
        if (errno == ENOENT || errno == ENOTDIR) return CETTA_DOTENV_LOADED_FALSE;
        set_detail(detail_out, detail_size, strerror(errno));
        return CETTA_DOTENV_ERR_IO;
    }
    if (!S_ISREG(st.st_mode) && !S_ISFIFO(st.st_mode)) {
        return CETTA_DOTENV_LOADED_FALSE;
    }

    int fd;
    do {
        fd = open(path, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        if (errno == ENOENT || errno == ENOTDIR) return CETTA_DOTENV_LOADED_FALSE;
        set_detail(detail_out, detail_size, strerror(errno));
        return CETTA_DOTENV_ERR_IO;
    }

    struct stat fst;
    if (fstat(fd, &fst) != 0 || (!S_ISREG(fst.st_mode) && !S_ISFIFO(fst.st_mode))) {
        close(fd);
        return CETTA_DOTENV_LOADED_FALSE;
    }

    size_t cap = 4096u;
    if (S_ISREG(fst.st_mode) && fst.st_size > 0) {
        if ((uint64_t)fst.st_size > (uint64_t)CETTA_DOTENV_MAX_BYTES) {
            close(fd);
            set_detail(detail_out, detail_size, "dotenv file exceeds 16 MiB limit");
            return CETTA_DOTENV_ERR_TOO_LARGE;
        }
        cap = (size_t)fst.st_size + 1u;
    }

    char *buf = (char *)malloc(cap);
    if (!buf) {
        close(fd);
        return CETTA_DOTENV_ERR_NO_MEMORY;
    }
    size_t total = 0u;
    for (;;) {
        if (total + 1u >= cap) {
            if (total >= CETTA_DOTENV_MAX_BYTES) {
                env_wipe(buf, cap);
                free(buf);
                close(fd);
                set_detail(detail_out, detail_size, "dotenv input exceeds 16 MiB limit");
                return CETTA_DOTENV_ERR_TOO_LARGE;
            }
            size_t next_cap = cap * 2u;
            if (next_cap > CETTA_DOTENV_MAX_BYTES + 1u) next_cap = CETTA_DOTENV_MAX_BYTES + 1u;
            char *next = (char *)malloc(next_cap);
            if (!next) {
                env_wipe(buf, cap);
                free(buf);
                close(fd);
                return CETTA_DOTENV_ERR_NO_MEMORY;
            }
            memcpy(next, buf, total);
            env_wipe(buf, cap);
            free(buf);
            buf = next;
            cap = next_cap;
        }
        size_t avail = cap - total - 1u;
        ssize_t got = read(fd, buf + total, avail);
        if (got < 0) {
            if (errno == EINTR) continue;
            int err = errno;
            env_wipe(buf, cap);
            free(buf);
            close(fd);
            set_detail(detail_out, detail_size, strerror(err));
            return CETTA_DOTENV_ERR_IO;
        }
        if (got == 0) break;
        total += (size_t)got;
        if (total > CETTA_DOTENV_MAX_BYTES) {
            env_wipe(buf, cap);
            free(buf);
            close(fd);
            set_detail(detail_out, detail_size, "dotenv input exceeds 16 MiB limit");
            return CETTA_DOTENV_ERR_TOO_LARGE;
        }
    }
    close(fd);
    buf[total] = '\0';
    *raw_out = buf;
    *len_out = total;
    return CETTA_DOTENV_LOADED_TRUE;
}

CettaDotenvLoadStatus cetta_env_dotenv_load(const char *path,
                                            bool override,
                                            bool interpolate,
                                            const char *encoding,
                                            const char *const *extra_protected,
                                            size_t extra_protected_count,
                                            char *detail_out,
                                            size_t detail_size) {
    set_detail(detail_out, detail_size, "");

    /* Step 1: check seal, register protected keys monotonically, check disabled. */
    pthread_rwlock_wrlock(&g_env_lock);
    if (g_env_sealed) {
        pthread_rwlock_unlock(&g_env_lock);
        set_detail(detail_out, detail_size, "environment overlay is sealed");
        return CETTA_DOTENV_ERR_SEALED;
    }
    for (size_t i = 0u; i < extra_protected_count; i++) {
        if (!env_register_protected_locked(extra_protected[i])) {
            pthread_rwlock_unlock(&g_env_lock);
            return CETTA_DOTENV_ERR_NO_MEMORY;
        }
    }
    bool disabled = dotenv_is_disabled_locked();
    pthread_rwlock_unlock(&g_env_lock);

    if (disabled) return CETTA_DOTENV_LOADED_FALSE;

    bool strip_bom = false;
    if (!parse_encoding_name(encoding, &strip_bom)) {
        set_detail(detail_out, detail_size, encoding ? encoding : "");
        return CETTA_DOTENV_ERR_LOOKUP;
    }

    if (!path || !path[0]) return CETTA_DOTENV_LOADED_FALSE;

    /* Step 2: read raw file outside rwlock so I/O or FIFOs do not stall HTTP threads. */
    char *raw = NULL;
    size_t raw_len = 0u;
    CettaDotenvLoadStatus rstat = read_dotenv_file_raw(path, &raw, &raw_len,
                                                       detail_out, detail_size);
    if (rstat != CETTA_DOTENV_LOADED_TRUE) return rstat;

    /* Step 3: strict UTF-8 validation, NUL check, optional BOM strip, universal newlines. */
    size_t start = 0u;
    if (strip_bom && raw_len >= 3u &&
        (unsigned char)raw[0] == 0xefu &&
        (unsigned char)raw[1] == 0xbbu &&
        (unsigned char)raw[2] == 0xbfu) {
        start = 3u;
    }

    for (size_t p = start; p < raw_len; ) {
        if (raw[p] == '\0') {
            env_wipe(raw, raw_len);
            free(raw);
            set_detail(detail_out, detail_size, "embedded null byte");
            return CETTA_DOTENV_ERR_VALUE;
        }
        uint32_t cp = 0u; size_t w = 0u;
        if (!utf8_decode_strict((const unsigned char *)raw, raw_len, p, &cp, &w)) {
            char msg[96];
            snprintf(msg, sizeof(msg), "invalid utf-8 byte at offset %zu", p);
            env_wipe(raw, raw_len);
            free(raw);
            set_detail(detail_out, detail_size, msg);
            return CETTA_DOTENV_ERR_UNICODE;
        }
        p += w;
    }

    size_t norm_cap = (raw_len - start) + 1u;
    char *norm = (char *)malloc(norm_cap);
    if (!norm) {
        env_wipe(raw, raw_len);
        free(raw);
        return CETTA_DOTENV_ERR_NO_MEMORY;
    }
    size_t norm_len = 0u;
    for (size_t p = start; p < raw_len; p++) {
        if (raw[p] == '\r') {
            if (p + 1u < raw_len && raw[p + 1u] == '\n') p++;
            norm[norm_len++] = '\n';
        } else {
            norm[norm_len++] = raw[p];
        }
    }
    norm[norm_len] = '\0';
    env_wipe(raw, raw_len);
    free(raw);

    /* Step 4: parse 1:1 python-dotenv 1.2.2 grammar. */
    DotenvItem *raw_items = NULL;
    size_t raw_count = 0u;
    if (!parse_dotenv_buffer(norm, norm_len, &raw_items, &raw_count)) {
        env_wipe(norm, norm_cap);
        free(norm);
        return CETTA_DOTENV_ERR_NO_MEMORY;
    }
    env_wipe(norm, norm_cap);
    free(norm);

    /* Step 5: atomic fail-closed validation BEFORE mutating the overlay. */
    for (size_t i = 0u; i < raw_count; i++) {
        if (strncmp(raw_items[i].key, "CETTA_IO_AUTH_", 14u) == 0) {
            set_detail(detail_out, detail_size, raw_items[i].key);
            dotenv_items_wipe_free(raw_items, raw_count);
            return CETTA_DOTENV_ERR_RESERVED_SCOPE;
        }
        if (!raw_items[i].is_none &&
            (raw_items[i].key[0] == '\0' || strchr(raw_items[i].key, '=') != NULL)) {
            set_detail(detail_out, detail_size, "illegal environment variable name");
            dotenv_items_wipe_free(raw_items, raw_count);
            return CETTA_DOTENV_ERR_VALUE;
        }
    }

    /* Step 6: resolve variables and commit atomically under write lock. */
    pthread_rwlock_wrlock(&g_env_lock);
    if (g_env_sealed) {
        pthread_rwlock_unlock(&g_env_lock);
        dotenv_items_wipe_free(raw_items, raw_count);
        set_detail(detail_out, detail_size, "environment overlay is sealed");
        return CETTA_DOTENV_ERR_SEALED;
    }
    if (raw_count == 0u) {
        pthread_rwlock_unlock(&g_env_lock);
        dotenv_items_wipe_free(raw_items, raw_count);
        return CETTA_DOTENV_LOADED_FALSE;
    }

    DotenvItem *resolved = NULL;
    size_t resolved_count = 0u, resolved_cap = 0u;
    bool oom = false;

    for (size_t i = 0u; i < raw_count; i++) {
        const char *k = raw_items[i].key;
        bool k_protected = env_key_is_protected_locked(k);
        char *final_val = NULL;
        bool final_none = raw_items[i].is_none;
        bool final_tainted = k_protected;

        if (!final_none) {
            if (interpolate) {
                bool interp_tainted = false;
                if (!resolve_one_value_locked(raw_items[i].value, resolved, resolved_count,
                                              override, &final_val, &interp_tainted)) {
                    oom = true;
                    break;
                }
                if (interp_tainted) final_tainted = true;
            } else {
                final_val = strdup(raw_items[i].value);
                if (!final_val) { oom = true; break; }
            }
        }

        DotenvItem *dup = find_local_item(resolved, resolved_count, k);
        if (dup) {
            cetta_env_wipe_free(dup->value);
            dup->value = final_val;
            dup->is_none = final_none;
            dup->tainted = dup->tainted || final_tainted;
        } else {
            char *kcopy = strdup(k);
            if (!kcopy ||
                !dotenv_items_push(&resolved, &resolved_count, &resolved_cap,
                                   kcopy, final_val, final_none, final_tainted)) {
                free(kcopy);
                cetta_env_wipe_free(final_val);
                oom = true;
                break;
            }
        }
    }

    if (!oom) {
        for (size_t i = 0u; i < resolved_count; i++) {
            if (resolved[i].is_none) continue;
            const char *k = resolved[i].key;
            bool already_present = (env_find_entry_locked(k) != NULL) || (getenv(k) != NULL);
            if (already_present && !override) continue;
            if (!env_upsert_locked(k, resolved[i].value, resolved[i].tainted)) {
                oom = true;
                break;
            }
        }
    }

    pthread_rwlock_unlock(&g_env_lock);
    dotenv_items_wipe_free(raw_items, raw_count);
    dotenv_items_wipe_free(resolved, resolved_count);

    if (oom) return CETTA_DOTENV_ERR_NO_MEMORY;
    return CETTA_DOTENV_LOADED_TRUE;
}

/* ---- Secret redaction (process environ + native overlay tainted secrets) ---- */

static bool legacy_secret_name(const char *name, size_t length) {
    static const char *const suffixes[] = {"KEY", "TOKEN", "SECRET", "PASSWORD"};
    for (size_t i = 0u; i < sizeof(suffixes) / sizeof(*suffixes); ++i) {
        size_t n = strlen(suffixes[i]);
        if (length >= n && memcmp(name + length - n, suffixes[i], n) == 0) return true;
    }
    return false;
}

static bool redact_collect_secret(char ***list, size_t *count, size_t *cap,
                                  const char *secret) {
    if (!secret || strlen(secret) < 6u) return true;
    for (size_t i = 0u; i < *count; i++) {
        if (strcmp((*list)[i], secret) == 0) return true;
    }
    if (*count == *cap) {
        size_t next = *cap ? (*cap * 2u) : 16u;
        if (next < *cap || next > SIZE_MAX / sizeof(char *)) return false;
        char **grown = (char **)realloc(*list, next * sizeof(char *));
        if (!grown) return false;
        *list = grown;
        *cap = next;
    }
    char *copy = strdup(secret);
    if (!copy) return false;
    (*list)[(*count)++] = copy;
    return true;
}

char *cetta_env_redact_secrets(const char *input) {
    if (!input) return NULL;
    char *text = strdup(input);
    if (!text) return NULL;

    char **secrets = NULL;
    size_t secret_count = 0u, secret_cap = 0u;
    bool oom = false;

    pthread_rwlock_rdlock(&g_env_lock);
    for (char **entry = environ; entry && *entry; ++entry) {
        const char *equals = strchr(*entry, '=');
        if (!equals) continue;
        size_t key_len = (size_t)(equals - *entry);
        /* Host HTTP credential policy metadata (URL prefix, header name, env
         * variable name, auth prefix) is policy config, not secret material;
         * its target variable value (CETTA_IO_AUTH_*_ENV) IS redacted below. */
        if (key_len >= 14u && memcmp(*entry, "CETTA_IO_AUTH_", 14u) == 0) continue;
        bool match = legacy_secret_name(*entry, key_len);
        if (!match && key_len > 0u) {
            char stack_k[256];
            bool kheap = false;
            char *kbuf = env_copy_name_stack_or_heap(*entry, key_len, stack_k, &kheap);
            if (!kbuf) { oom = true; break; }
            match = env_key_is_protected_locked(kbuf);
            if (kheap) free(kbuf);
        }
        if (!match) continue;
        if (!redact_collect_secret(&secrets, &secret_count, &secret_cap, equals + 1)) {
            oom = true;
            break;
        }
    }
    if (!oom) {
        for (size_t i = 0u; i < g_entry_count; i++) {
            if (!g_entries[i].tainted && !env_key_is_protected_locked(g_entries[i].key))
                continue;
            if (!redact_collect_secret(&secrets, &secret_count, &secret_cap,
                                       g_entries[i].value)) {
                oom = true;
                break;
            }
        }
    }
    pthread_rwlock_unlock(&g_env_lock);

    if (oom) {
        for (size_t i = 0u; i < secret_count; i++) cetta_env_wipe_free(secrets[i]);
        free(secrets);
        free(text);
        return NULL;
    }

    /* Sort descending by length so longer derived secrets (e.g. "Bearer <tok>")
     * are redacted completely before shorter inner tokens. */
    for (size_t i = 1u; i < secret_count; i++) {
        char *cur = secrets[i];
        size_t cur_len = strlen(cur);
        size_t j = i;
        while (j > 0u && strlen(secrets[j - 1u]) < cur_len) {
            secrets[j] = secrets[j - 1u];
            j--;
        }
        secrets[j] = cur;
    }

    static const char replacement[] = "[redacted]";
    const size_t mark = sizeof(replacement) - 1u;

    for (size_t i = 0u; i < secret_count; i++) {
        const char *secret = secrets[i];
        size_t width = strlen(secret);
        size_t count = 0u;
        for (const char *p = text; (p = strstr(p, secret)); p += width) ++count;
        if (!count) continue;
        size_t old = strlen(text);
        if (mark > width && count > (SIZE_MAX - old - 1u) / (mark - width)) {
            for (size_t k = 0u; k < secret_count; k++) cetta_env_wipe_free(secrets[k]);
            free(secrets);
            free(text);
            return NULL;
        }
        size_t size = mark >= width ? old + count * (mark - width)
                                    : old - count * (width - mark);
        char *next = (char *)malloc(size + 1u);
        if (!next) {
            for (size_t k = 0u; k < secret_count; k++) cetta_env_wipe_free(secrets[k]);
            free(secrets);
            free(text);
            return NULL;
        }
        const char *from = text, *found;
        char *to = next;
        while ((found = strstr(from, secret))) {
            size_t prefix = (size_t)(found - from);
            memcpy(to, from, prefix); to += prefix;
            memcpy(to, replacement, mark); to += mark;
            from = found + width;
        }
        strcpy(to, from);
        free(text);
        text = next;
    }

    for (size_t i = 0u; i < secret_count; i++) cetta_env_wipe_free(secrets[i]);
    free(secrets);
    return text;
}
