#define _GNU_SOURCE
#include "library_tar.h"
#include "eval.h"
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <inttypes.h>
#include <limits.h>
#include <pwd.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

#if CETTA_BUILD_WITH_ZLIB
#include <zlib.h>
#endif

#define TAR_BLOCKSIZE 512u
#define TAR_RECORDSIZE 10240u
#define TAR_IO_CHUNK 65536u
#define TAR_META_LIMIT (16u * 1024u * 1024u)

static const char *tar_reader_kind = "tar-reader";
static const char *tar_stream_kind = "tar-stream";
static const char *tar_writer_kind = "tar-writer";

typedef enum {
    TAR_COMP_NONE = 0,
    TAR_COMP_GZ = 1
} TarComp;

typedef enum {
    TAR_OK = 0,
    TAR_ERR_OS,
    TAR_ERR_READ,
    TAR_ERR_EOF,
    TAR_ERR_GZIP,
    TAR_ERR_COMPRESSION,
    TAR_ERR_CAPACITY,
    TAR_ERR_KEY,
    TAR_ERR_CLOSED,
    TAR_ERR_INTERRUPTED
} TarErrKind;

typedef struct {
    TarErrKind kind;
    int os_errno;
    char message[256];
} TarErr;

static void tar_err_set(TarErr *err, TarErrKind kind, int os_errno, const char *msg) {
    if (!err) return;
    err->kind = kind;
    err->os_errno = os_errno;
    snprintf(err->message, sizeof(err->message), "%s", msg ? msg : "tar error");
}

static Atom *tar_failed(Arena *arena, const char *kind, int code, const char *detail) {
    return atom_expr(arena, (Atom *[]){
        atom_symbol(arena, "tar:failed"),
        atom_symbol(arena, kind),
        atom_int(arena, (int64_t)code),
        atom_string(arena, detail ? detail : ""),
    }, 4u);
}

static Atom *tar_failed_err(Arena *arena, const TarErr *err) {
    const char *kind = "tar:read";
    switch (err->kind) {
    case TAR_ERR_OS: kind = "tar:os"; break;
    case TAR_ERR_READ: kind = "tar:read"; break;
    case TAR_ERR_EOF: kind = "tar:eof"; break;
    case TAR_ERR_GZIP: kind = "tar:gzip"; break;
    case TAR_ERR_COMPRESSION: kind = "tar:compression"; break;
    case TAR_ERR_CAPACITY: kind = "tar:capacity"; break;
    case TAR_ERR_KEY: kind = "tar:key"; break;
    case TAR_ERR_CLOSED: kind = "tar:closed"; break;
    default: kind = "tar:read"; break;
    }
    return tar_failed(arena, kind, err->os_errno, err->message);
}

static const char *tar_path_arg(Atom *atom) {
    if (!atom) return NULL;
    if (atom->kind == ATOM_SYMBOL) return atom_name_cstr(atom);
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING &&
        !memchr(atom->ground.sval, '\0', atom_string_len(atom)))
        return atom->ground.sval;
    return NULL;
}

static int tar_open_fd(const char *path, int flags, mode_t mode) {
    flockfile(stdout);
    flockfile(stderr);
    int fd;
    do fd = open(path, flags | O_CLOEXEC, mode);
    while (fd < 0 && errno == EINTR && !eval_native_interrupted());
    if (fd >= 0 && fd < 3) {
        int moved = fcntl(fd, F_DUPFD_CLOEXEC, 3);
        int saved = errno;
        (void)close(fd);
        fd = moved;
        errno = saved;
    }
    int saved = errno;
    funlockfile(stderr);
    funlockfile(stdout);
    errno = saved;
    return fd;
}

static ssize_t tar_read_fd(int fd, uint8_t *buf, size_t len) {
    ssize_t n;
    do n = read(fd, buf, len);
    while (n < 0 && errno == EINTR && !eval_native_interrupted());
    return n;
}

static bool tar_write_all_fd(int fd, const uint8_t *buf, size_t len, TarErr *err) {
    size_t done = 0u;
    while (done < len) {
        if (eval_native_interrupted()) {
            tar_err_set(err, TAR_ERR_INTERRUPTED, 0, "interrupted");
            return false;
        }
        ssize_t n;
        do n = write(fd, buf + done, len - done);
        while (n < 0 && errno == EINTR && !eval_native_interrupted());
        if (n < 0) {
            tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
            return false;
        }
        done += (size_t)n;
    }
    return true;
}

static uint64_t tar_round_block(uint64_t n) {
    uint64_t rem = n % TAR_BLOCKSIZE;
    return rem ? n + (TAR_BLOCKSIZE - rem) : n;
}

static const char *tar_type_symbol(uint8_t typeflag) {
    switch (typeflag) {
    case '0':
    case '\0': return "reg";
    case '1': return "lnk";
    case '2': return "sym";
    case '3': return "chr";
    case '4': return "blk";
    case '5': return "dir";
    case '6': return "fifo";
    case '7': return "cont";
    default: return "other";
    }
}

static bool tar_type_has_data(uint8_t typeflag) {
    return typeflag != '1' && typeflag != '2' && typeflag != '3' &&
           typeflag != '4' && typeflag != '5' && typeflag != '6';
}

/* ------------------------------------------------------------------------
 * PAX key/value overrides (per-file or global) */

typedef struct {
    char *path;
    char *linkpath;
    char *uname;
    char *gname;
    bool has_size;
    uint64_t size;
    bool has_mtime;
    int64_t mtime;
    bool has_uid;
    int64_t uid;
    bool has_gid;
    int64_t gid;
} TarPax;

static void tar_pax_clear(TarPax *p) {
    if (!p) return;
    free(p->path);
    free(p->linkpath);
    free(p->uname);
    free(p->gname);
    memset(p, 0, sizeof(*p));
}

static bool tar_pax_copy(TarPax *dst, const TarPax *src) {
    memset(dst, 0, sizeof(*dst));
    if (src->path && !(dst->path = strdup(src->path))) goto oom;
    if (src->linkpath && !(dst->linkpath = strdup(src->linkpath))) goto oom;
    if (src->uname && !(dst->uname = strdup(src->uname))) goto oom;
    if (src->gname && !(dst->gname = strdup(src->gname))) goto oom;
    dst->has_size = src->has_size; dst->size = src->size;
    dst->has_mtime = src->has_mtime; dst->mtime = src->mtime;
    dst->has_uid = src->has_uid; dst->uid = src->uid;
    dst->has_gid = src->has_gid; dst->gid = src->gid;
    return true;
oom:
    tar_pax_clear(dst);
    return false;
}

static bool tar_parse_decimal_u64(const char *s, size_t len, uint64_t *out) {
    if (!len) return false;
    uint64_t val = 0u;
    for (size_t i = 0u; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
        uint64_t d = (uint64_t)(s[i] - '0');
        if (val > (UINT64_MAX - d) / 10u) return false;
        val = val * 10u + d;
    }
    *out = val;
    return true;
}

static bool tar_parse_decimal_i64_or_float(const char *s, size_t len, int64_t *out) {
    if (!len) return false;
    size_t i = 0u;
    bool neg = false;
    if (s[i] == '-') { neg = true; i++; }
    else if (s[i] == '+') { i++; }
    if (i >= len || s[i] < '0' || s[i] > '9') return false;
    uint64_t mag = 0u;
    while (i < len && s[i] >= '0' && s[i] <= '9') {
        uint64_t d = (uint64_t)(s[i] - '0');
        if (mag > ((uint64_t)INT64_MAX - d) / 10u) return false;
        mag = mag * 10u + d;
        i++;
    }
    if (i < len) {
        if (s[i] != '.') return false;
        i++;
        if (i >= len) return false;
        while (i < len) {
            if (s[i] < '0' || s[i] > '9') return false;
            i++;
        }
    }
    *out = neg ? -(int64_t)mag : (int64_t)mag;
    return true;
}

static bool tar_parse_pax_records(const uint8_t *buf, size_t len, TarPax *pax, TarErr *err) {
    size_t pos = 0u;
    while (pos < len && buf[pos] != 0u) {
        size_t dstart = pos;
        while (pos < len && buf[pos] >= '0' && buf[pos] <= '9') pos++;
        if (pos == dstart || pos >= len || buf[pos] != ' ') {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            return false;
        }
        uint64_t rec_len = 0u;
        if (!tar_parse_decimal_u64((const char *)(buf + dstart), pos - dstart, &rec_len) ||
            rec_len < 5u || rec_len > (uint64_t)(len - dstart)) {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            return false;
        }
        size_t rec_end = dstart + (size_t)rec_len;
        if (buf[rec_end - 1u] != '\n') {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            return false;
        }
        size_t kv_start = pos + 1u;
        size_t kv_end = rec_end - 1u;
        const uint8_t *eq = memchr(buf + kv_start, '=', kv_end - kv_start);
        if (!eq) {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            return false;
        }
        size_t klen = (size_t)(eq - (buf + kv_start));
        const char *k = (const char *)(buf + kv_start);
        const char *v = (const char *)(eq + 1);
        size_t vlen = (size_t)((buf + kv_end) - (eq + 1));

        if (klen == 4u && !memcmp(k, "path", 4u)) {
            char *copy = malloc(vlen + 1u);
            if (!copy) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
            if (vlen) memcpy(copy, v, vlen);
            copy[vlen] = '\0';
            free(pax->path);
            pax->path = copy;
        } else if (klen == 8u && !memcmp(k, "linkpath", 8u)) {
            char *copy = malloc(vlen + 1u);
            if (!copy) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
            if (vlen) memcpy(copy, v, vlen);
            copy[vlen] = '\0';
            free(pax->linkpath);
            pax->linkpath = copy;
        } else if (klen == 5u && !memcmp(k, "uname", 5u)) {
            char *copy = malloc(vlen + 1u);
            if (!copy) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
            if (vlen) memcpy(copy, v, vlen);
            copy[vlen] = '\0';
            free(pax->uname);
            pax->uname = copy;
        } else if (klen == 5u && !memcmp(k, "gname", 5u)) {
            char *copy = malloc(vlen + 1u);
            if (!copy) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
            if (vlen) memcpy(copy, v, vlen);
            copy[vlen] = '\0';
            free(pax->gname);
            pax->gname = copy;
        } else if (klen == 4u && !memcmp(k, "size", 4u)) {
            uint64_t sz = 0u;
            if (tar_parse_decimal_u64(v, vlen, &sz) && sz <= (uint64_t)INT64_MAX) {
                pax->has_size = true;
                pax->size = sz;
            } else {
                tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
                return false;
            }
        } else if (klen == 5u && !memcmp(k, "mtime", 5u)) {
            int64_t mt = 0;
            if (tar_parse_decimal_i64_or_float(v, vlen, &mt)) {
                pax->has_mtime = true;
                pax->mtime = mt;
            }
        } else if (klen == 3u && !memcmp(k, "uid", 3u)) {
            int64_t u = 0;
            if (tar_parse_decimal_i64_or_float(v, vlen, &u)) {
                pax->has_uid = true;
                pax->uid = u;
            }
        } else if (klen == 3u && !memcmp(k, "gid", 3u)) {
            int64_t g = 0;
            if (tar_parse_decimal_i64_or_float(v, vlen, &g)) {
                pax->has_gid = true;
                pax->gid = g;
            }
        }
        pos = rec_end;
    }
    return true;
}

/* ------------------------------------------------------------------------
 * Streaming input (plain or RFC 1952 gzip via zlib) */

typedef struct {
    int fd;
    TarComp comp;
    uint64_t pos;
    bool eof;
#if CETTA_BUILD_WITH_ZLIB
    bool z_init;
    bool gz_stream_ended;
    z_stream zs;
    uint8_t in_buf[32768];
#endif
} TarInStream;

static void tar_in_close(TarInStream *s) {
    if (!s) return;
#if CETTA_BUILD_WITH_ZLIB
    if (s->z_init) {
        inflateEnd(&s->zs);
        s->z_init = false;
    }
#endif
    if (s->fd >= 0) {
        (void)close(s->fd);
        s->fd = -1;
    }
}

static bool tar_in_init(TarInStream *s, int fd, TarComp comp, TarErr *err) {
    memset(s, 0, sizeof(*s));
    s->fd = fd;
    s->comp = comp;
    if (comp == TAR_COMP_GZ) {
#if !CETTA_BUILD_WITH_ZLIB
        tar_err_set(err, TAR_ERR_COMPRESSION, 0, "gzip support is not enabled");
        return false;
#else
        s->zs.zalloc = Z_NULL;
        s->zs.zfree = Z_NULL;
        s->zs.opaque = Z_NULL;
        s->zs.avail_in = 0u;
        s->zs.next_in = s->in_buf;
        if (inflateInit2(&s->zs, 16 + MAX_WBITS) != Z_OK) {
            tar_err_set(err, TAR_ERR_GZIP, 0, "failed to initialize gzip decompressor");
            return false;
        }
        s->z_init = true;
        s->gz_stream_ended = false;
#endif
    }
    return true;
}

static bool tar_in_rewind(TarInStream *s, TarErr *err) {
    if (lseek(s->fd, 0, SEEK_SET) < 0) {
        tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
        return false;
    }
    s->pos = 0u;
    s->eof = false;
#if CETTA_BUILD_WITH_ZLIB
    if (s->comp == TAR_COMP_GZ) {
        if (inflateReset(&s->zs) != Z_OK) {
            tar_err_set(err, TAR_ERR_GZIP, 0, "failed to reset gzip stream");
            return false;
        }
        s->zs.avail_in = 0u;
        s->zs.next_in = s->in_buf;
        s->gz_stream_ended = false;
    }
#endif
    return true;
}

static bool tar_in_read(TarInStream *s, uint8_t *dst, size_t want,
                        size_t *got_out, TarErr *err) {
    *got_out = 0u;
    if (want == 0u || s->eof) return true;
    if (s->comp == TAR_COMP_NONE) {
        size_t total = 0u;
        while (total < want) {
            if (eval_native_interrupted()) {
                tar_err_set(err, TAR_ERR_INTERRUPTED, 0, "interrupted");
                return false;
            }
            ssize_t n = tar_read_fd(s->fd, dst + total, want - total);
            if (n < 0) {
                tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                return false;
            }
            if (n == 0) {
                s->eof = true;
                break;
            }
            total += (size_t)n;
            s->pos += (uint64_t)n;
        }
        *got_out = total;
        return true;
    }
#if !CETTA_BUILD_WITH_ZLIB
    tar_err_set(err, TAR_ERR_COMPRESSION, 0, "gzip support is not enabled");
    return false;
#else
    size_t total = 0u;
    while (total < want) {
        if (eval_native_interrupted()) {
            tar_err_set(err, TAR_ERR_INTERRUPTED, 0, "interrupted");
            return false;
        }
        if (s->gz_stream_ended) {
            /* Check for concatenated multi-member gzip stream or clean EOF. */
            if (s->zs.avail_in == 0u) {
                ssize_t n = tar_read_fd(s->fd, s->in_buf, sizeof(s->in_buf));
                if (n < 0) {
                    tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                    return false;
                }
                if (n == 0) {
                    s->eof = true;
                    break;
                }
                s->zs.next_in = s->in_buf;
                s->zs.avail_in = (uInt)n;
            }
            /* Skip trailing zero padding if any, matching Python gzip behavior
             * when concatenated members are absent. */
            while (s->zs.avail_in > 0u && *s->zs.next_in == 0u) {
                s->zs.next_in++;
                s->zs.avail_in--;
            }
            if (s->zs.avail_in == 0u) continue;
            if (s->zs.avail_in == 1u) {
                uint8_t first = s->zs.next_in[0];
                s->in_buf[0] = first;
                ssize_t n = tar_read_fd(s->fd, s->in_buf + 1u, sizeof(s->in_buf) - 1u);
                if (n < 0) {
                    tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                    return false;
                }
                s->zs.next_in = s->in_buf;
                s->zs.avail_in = (uInt)(1u + (size_t)n);
            }
            if (s->zs.avail_in < 2u || s->zs.next_in[0] != 0x1fu || s->zs.next_in[1] != 0x8bu) {
                tar_err_set(err, TAR_ERR_GZIP, 0, "Not a gzipped file");
                return false;
            }
            if (inflateReset(&s->zs) != Z_OK) {
                tar_err_set(err, TAR_ERR_GZIP, 0, "failed to reset gzip stream");
                return false;
            }
            s->gz_stream_ended = false;
        }
        if (s->zs.avail_in == 0u) {
            ssize_t n = tar_read_fd(s->fd, s->in_buf, sizeof(s->in_buf));
            if (n < 0) {
                tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                return false;
            }
            if (n == 0) {
                tar_err_set(err, TAR_ERR_EOF, 0,
                            "Compressed file ended before the end-of-stream marker was reached");
                return false;
            }
            s->zs.next_in = s->in_buf;
            s->zs.avail_in = (uInt)n;
        }
        size_t chunk = want - total;
        if (chunk > (size_t)UINT_MAX) chunk = (size_t)UINT_MAX;
        s->zs.next_out = dst + total;
        s->zs.avail_out = (uInt)chunk;
        int rc = inflate(&s->zs, Z_NO_FLUSH);
        size_t produced = chunk - (size_t)s->zs.avail_out;
        total += produced;
        s->pos += (uint64_t)produced;
        if (rc == Z_STREAM_END) {
            s->gz_stream_ended = true;
            continue;
        }
        if (rc == Z_OK || rc == Z_BUF_ERROR) continue;
        if (rc == Z_DATA_ERROR || rc == Z_NEED_DICT) {
            tar_err_set(err, TAR_ERR_GZIP, 0, s->zs.msg ? s->zs.msg : "invalid gzip data");
            return false;
        }
        if (rc == Z_MEM_ERROR) {
            tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
            return false;
        }
        tar_err_set(err, TAR_ERR_GZIP, 0, s->zs.msg ? s->zs.msg : "gzip inflate failed");
        return false;
    }
    *got_out = total;
    return true;
#endif
}

static bool tar_in_skip(TarInStream *s, uint64_t count, TarErr *err) {
    if (count == 0u || s->eof) return true;
    if (s->comp == TAR_COMP_NONE) {
        struct stat st;
        if (fstat(s->fd, &st) == 0 && S_ISREG(st.st_mode)) {
            uint64_t fsize = st.st_size > 0 ? (uint64_t)st.st_size : 0u;
            uint64_t target = (count > UINT64_MAX - s->pos) ? UINT64_MAX : s->pos + count;
            if (target >= fsize) {
                if (lseek(s->fd, (off_t)fsize, SEEK_SET) < 0) {
                    tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                    return false;
                }
                s->pos = fsize;
                s->eof = true;
                return true;
            }
            if (lseek(s->fd, (off_t)target, SEEK_SET) < 0) {
                tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                return false;
            }
            s->pos = target;
            return true;
        }
    }
    uint8_t *scratch = malloc(TAR_IO_CHUNK);
    if (!scratch) {
        tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
        return false;
    }
    uint64_t left = count;
    bool ok = true;
    while (left > 0u && !s->eof) {
        size_t step = left > TAR_IO_CHUNK ? TAR_IO_CHUNK : (size_t)left;
        size_t got = 0u;
        if (!tar_in_read(s, scratch, step, &got, err)) {
            ok = false;
            break;
        }
        if (got == 0u) break;
        left -= (uint64_t)got;
    }
    free(scratch);
    return ok;
}

static bool tar_in_seek_to(TarInStream *s, uint64_t target, TarErr *err) {
    if (target < s->pos) {
        if (!tar_in_rewind(s, err)) return false;
    }
    return tar_in_skip(s, target - s->pos, err);
}

/* ------------------------------------------------------------------------
 * Tar header parser */

static bool tar_nti(const uint8_t *p, size_t len, int64_t *out) {
    if (len == 0u) { *out = 0; return true; }
    if (p[0] == 0x80u || p[0] == 0xffu) {
        /* GNU base-256 integer */
        bool neg = (p[0] == 0xffu);
        uint64_t acc = 0u;
        for (size_t i = 1u; i < len; i++) {
            uint8_t b = neg ? (uint8_t)(0xffu - p[i]) : p[i];
            if (acc > (UINT64_MAX >> 8)) return false;
            acc = (acc << 8) | (uint64_t)b;
        }
        if (neg) {
            if (acc >= (uint64_t)INT64_MAX) return false;
            *out = -(int64_t)(acc + 1u);
        } else {
            if (acc > (uint64_t)INT64_MAX) return false;
            *out = (int64_t)acc;
        }
        return true;
    }
    size_t i = 0u;
    while (i < len && (p[i] == ' ' || p[i] == '\0')) i++;
    if (i == len) { *out = 0; return true; }
    uint64_t val = 0u;
    bool any = false;
    for (; i < len; i++) {
        if (p[i] == '\0' || p[i] == ' ') break;
        if (p[i] < '0' || p[i] > '7') return false;
        any = true;
        uint64_t d = (uint64_t)(p[i] - '0');
        if (val > ((uint64_t)INT64_MAX - d) / 8u) return false;
        val = val * 8u + d;
    }
    if (!any) { *out = 0; return true; }
    *out = (int64_t)val;
    return true;
}

static void tar_calc_checksums(const uint8_t buf[TAR_BLOCKSIZE],
                               int64_t *unsigned_sum, int64_t *signed_sum) {
    int64_t u = 256; /* 8 spaces for checksum field [148..156) */
    int64_t s = 256;
    for (size_t i = 0u; i < 148u; i++) {
        u += (int64_t)buf[i];
        s += (int64_t)(int8_t)buf[i];
    }
    for (size_t i = 156u; i < TAR_BLOCKSIZE; i++) {
        u += (int64_t)buf[i];
        s += (int64_t)(int8_t)buf[i];
    }
    *unsigned_sum = u;
    *signed_sum = s;
}

static char *tar_nts(const uint8_t *p, size_t max_len) {
    size_t n = 0u;
    while (n < max_len && p[n] != '\0') n++;
    char *s = malloc(n + 1u);
    if (!s) return NULL;
    if (n) memcpy(s, p, n);
    s[n] = '\0';
    return s;
}

typedef struct {
    char *name;
    char *linkname;
    char *uname;
    char *gname;
    uint8_t typeflag;
    uint64_t size;
    int64_t mode;
    int64_t uid;
    int64_t gid;
    int64_t mtime;
    uint64_t offset;
    uint64_t offset_data;
} TarMember;

static void tar_member_free(TarMember *m) {
    if (!m) return;
    free(m->name);
    free(m->linkname);
    free(m->uname);
    free(m->gname);
    memset(m, 0, sizeof(*m));
}

typedef struct {
    uint32_t refs;
    bool closed;
    TarInStream in;
    TarPax global_pax;
    TarMember *members;
    size_t count;
    size_t cap;
    bool scan_complete;
    uint64_t next_scan_offset;
} TarReader;

static void tar_reader_drop(TarReader *r) {
    if (!r) return;
    if (r->refs > 0u) r->refs--;
    if (r->refs > 0u) return;
    tar_in_close(&r->in);
    tar_pax_clear(&r->global_pax);
    for (size_t i = 0u; i < r->count; i++) tar_member_free(&r->members[i]);
    free(r->members);
    free(r);
}

static void release_tar_reader(void *resource) {
    TarReader *r = resource;
    if (!r) return;
    r->closed = true;
    tar_in_close(&r->in);
    tar_reader_drop(r);
}

typedef struct {
    TarReader *reader;
    size_t member_index;
    uint64_t data_offset;
    uint64_t size;
    uint64_t read_pos;
    bool closed;
} TarMemberStream;

static void release_tar_stream(void *resource) {
    TarMemberStream *s = resource;
    if (!s) return;
    s->closed = true;
    if (s->reader) {
        tar_reader_drop(s->reader);
        s->reader = NULL;
    }
    free(s);
}

static bool tar_reader_append(TarReader *r, const TarMember *m, TarErr *err) {
    if (r->count == r->cap) {
        size_t ncap = r->cap ? r->cap * 2u : 16u;
        TarMember *nm = realloc(r->members, ncap * sizeof(*nm));
        if (!nm) {
            tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
            return false;
        }
        r->members = nm;
        r->cap = ncap;
    }
    r->members[r->count++] = *m;
    return true;
}

typedef enum {
    TAR_NEXT_MEMBER = 0,
    TAR_NEXT_EOF = 1,
    TAR_NEXT_EMPTY_ARCHIVE = 2,
    TAR_NEXT_ERROR = 3
} TarNextStatus;

static TarNextStatus tar_read_next_member(TarReader *r, bool first,
                                          TarMember *out_m, uint64_t *next_off,
                                          TarErr *err) {
    TarPax local_pax;
    memset(&local_pax, 0, sizeof(local_pax));
    bool has_local_pax = false;
    char *gnu_longname = NULL;
    char *gnu_longlink = NULL;
    uint64_t first_hdr_offset = 0u;
    bool have_first_hdr = false;
    unsigned meta_chain = 0u;

    for (;;) {
        uint8_t buf[TAR_BLOCKSIZE];
        uint64_t hdr_offset = r->in.pos;
        size_t got = 0u;
        if (!tar_in_read(&r->in, buf, TAR_BLOCKSIZE, &got, err)) goto fail;
        if (got == 0u) {
            if (have_first_hdr) {
                tar_err_set(err, TAR_ERR_READ, 0, "empty header");
                goto fail;
            }
            tar_pax_clear(&local_pax);
            free(gnu_longname);
            free(gnu_longlink);
            return first ? TAR_NEXT_EMPTY_ARCHIVE : TAR_NEXT_EOF;
        }
        if (got < TAR_BLOCKSIZE) {
            tar_err_set(err, TAR_ERR_READ, 0, "truncated header");
            goto fail;
        }
        bool all_zero = true;
        for (size_t i = 0u; i < TAR_BLOCKSIZE; i++) {
            if (buf[i] != 0u) { all_zero = false; break; }
        }
        if (all_zero) {
            if (have_first_hdr) {
                tar_err_set(err, TAR_ERR_READ, 0, "end of file header");
                goto fail;
            }
            tar_pax_clear(&local_pax);
            free(gnu_longname);
            free(gnu_longlink);
            return TAR_NEXT_EOF;
        }

        int64_t chksum = 0, u_sum = 0, s_sum = 0;
        if (!tar_nti(buf + 148, 8u, &chksum)) {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            goto fail;
        }
        tar_calc_checksums(buf, &u_sum, &s_sum);
        if (chksum != u_sum && chksum != s_sum) {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            goto fail;
        }

        int64_t mode = 0, uid = 0, gid = 0, size_i = 0, mtime = 0;
        if (!tar_nti(buf + 100, 8u, &mode) ||
            !tar_nti(buf + 108, 8u, &uid) ||
            !tar_nti(buf + 116, 8u, &gid) ||
            !tar_nti(buf + 124, 12u, &size_i) || size_i < 0 ||
            !tar_nti(buf + 136, 12u, &mtime)) {
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            goto fail;
        }
        uint64_t size = (uint64_t)size_i;
        uint8_t typeflag = buf[156];

        if (typeflag == 'x' || typeflag == 'g' || typeflag == 'X' ||
            typeflag == 'L' || typeflag == 'K') {
            if (++meta_chain > 32u || size > TAR_META_LIMIT) {
                tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
                goto fail;
            }
            uint64_t padded = tar_round_block(size);
            uint8_t *mbuf = malloc((size_t)(padded ? padded : 1u));
            if (!mbuf) {
                tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                goto fail;
            }
            size_t mgot = 0u;
            if (padded > 0u && !tar_in_read(&r->in, mbuf, (size_t)padded, &mgot, err)) {
                free(mbuf);
                goto fail;
            }
            if (mgot < padded) {
                free(mbuf);
                tar_err_set(err, TAR_ERR_READ, 0, "unexpected end of data");
                goto fail;
            }
            if (typeflag == 'g') {
                if (!tar_parse_pax_records(mbuf, (size_t)size, &r->global_pax, err)) {
                    free(mbuf);
                    goto fail;
                }
            } else if (typeflag == 'x' || typeflag == 'X') {
                if (!have_first_hdr) { first_hdr_offset = hdr_offset; have_first_hdr = true; }
                if (!has_local_pax) {
                    if (!tar_pax_copy(&local_pax, &r->global_pax)) {
                        free(mbuf);
                        tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                        goto fail;
                    }
                    has_local_pax = true;
                }
                if (!tar_parse_pax_records(mbuf, (size_t)size, &local_pax, err)) {
                    free(mbuf);
                    goto fail;
                }
            } else if (typeflag == 'L') {
                if (!have_first_hdr) { first_hdr_offset = hdr_offset; have_first_hdr = true; }
                char *s = tar_nts(mbuf, (size_t)size);
                if (!s) {
                    free(mbuf);
                    tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                    goto fail;
                }
                free(gnu_longname);
                gnu_longname = s;
            } else if (typeflag == 'K') {
                if (!have_first_hdr) { first_hdr_offset = hdr_offset; have_first_hdr = true; }
                char *s = tar_nts(mbuf, (size_t)size);
                if (!s) {
                    free(mbuf);
                    tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                    goto fail;
                }
                free(gnu_longlink);
                gnu_longlink = s;
            }
            free(mbuf);
            continue;
        }

        /* Regular member header */
        char *name = tar_nts(buf + 0, 100u);
        char *linkname = tar_nts(buf + 157, 100u);
        char *uname = tar_nts(buf + 265, 32u);
        char *gname = tar_nts(buf + 297, 32u);
        char *prefix = tar_nts(buf + 345, 155u);
        if (!name || !linkname || !uname || !gname || !prefix) {
            free(name); free(linkname); free(uname); free(gname); free(prefix);
            tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
            goto fail;
        }
        /* Old V7 directory: AREGTYPE with trailing '/' */
        size_t nlen = strlen(name);
        if (typeflag == '\0' && nlen > 0u && name[nlen - 1u] == '/') {
            typeflag = '5';
        }
        /* POSIX USTAR prefix */
        if (prefix[0] != '\0' && memcmp(buf + 257, "ustar\0", 6u) == 0) {
            size_t plen = strlen(prefix);
            char *joined = malloc(plen + 1u + nlen + 1u);
            if (!joined) {
                free(name); free(linkname); free(uname); free(gname); free(prefix);
                tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                goto fail;
            }
            memcpy(joined, prefix, plen);
            joined[plen] = '/';
            memcpy(joined + plen + 1u, name, nlen + 1u);
            free(name);
            name = joined;
        }
        free(prefix);

        /* Apply GNU longname/longlink */
        if (gnu_longname) {
            free(name);
            name = gnu_longname;
            gnu_longname = NULL;
        }
        if (gnu_longlink) {
            free(linkname);
            linkname = gnu_longlink;
            gnu_longlink = NULL;
        }

        /* Apply effective PAX headers (local overrides global) */
        const TarPax *pax = has_local_pax ? &local_pax : &r->global_pax;
        if (pax->path) {
            char *c = strdup(pax->path);
            if (!c) { free(name); free(linkname); free(uname); free(gname); tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); goto fail; }
            free(name); name = c;
        }
        if (pax->linkpath) {
            char *c = strdup(pax->linkpath);
            if (!c) { free(name); free(linkname); free(uname); free(gname); tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); goto fail; }
            free(linkname); linkname = c;
        }
        if (pax->uname) {
            char *c = strdup(pax->uname);
            if (!c) { free(name); free(linkname); free(uname); free(gname); tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); goto fail; }
            free(uname); uname = c;
        }
        if (pax->gname) {
            char *c = strdup(pax->gname);
            if (!c) { free(name); free(linkname); free(uname); free(gname); tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); goto fail; }
            free(gname); gname = c;
        }
        if (pax->has_size) size = pax->size;
        if (pax->has_mtime) mtime = pax->mtime;
        if (pax->has_uid) uid = pax->uid;
        if (pax->has_gid) gid = pax->gid;

        /* Strip trailing slashes on directory names (matches CPython tarfile) */
        if (typeflag == '5') {
            size_t len = strlen(name);
            while (len > 0u && name[len - 1u] == '/') name[--len] = '\0';
        }

        if (size > UINT64_MAX - TAR_BLOCKSIZE) {
            free(name); free(linkname); free(uname); free(gname);
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            goto fail;
        }
        uint64_t data_off = r->in.pos;
        uint64_t advance = tar_type_has_data(typeflag) ? tar_round_block(size) : 0u;
        if (advance > UINT64_MAX - data_off) {
            free(name); free(linkname); free(uname); free(gname);
            tar_err_set(err, TAR_ERR_READ, 0, "invalid header");
            goto fail;
        }

        memset(out_m, 0, sizeof(*out_m));
        out_m->name = name;
        out_m->linkname = linkname;
        out_m->uname = uname;
        out_m->gname = gname;
        out_m->typeflag = typeflag;
        out_m->size = size;
        out_m->mode = mode;
        out_m->uid = uid;
        out_m->gid = gid;
        out_m->mtime = mtime;
        out_m->offset = have_first_hdr ? first_hdr_offset : hdr_offset;
        out_m->offset_data = data_off;
        *next_off = data_off + advance;

        tar_pax_clear(&local_pax);
        free(gnu_longname);
        free(gnu_longlink);
        return TAR_NEXT_MEMBER;
    }

fail:
    tar_pax_clear(&local_pax);
    free(gnu_longname);
    free(gnu_longlink);
    return TAR_NEXT_ERROR;
}

static bool tar_reader_scan_all(TarReader *r, TarErr *err) {
    while (!r->scan_complete) {
        if (!tar_in_seek_to(&r->in, r->next_scan_offset, err)) return false;
        if (r->in.pos != r->next_scan_offset) {
            tar_err_set(err, TAR_ERR_READ, 0, "unexpected end of data");
            return false;
        }
        TarMember m;
        uint64_t next_off = 0u;
        TarNextStatus st = tar_read_next_member(r, false, &m, &next_off, err);
        if (st == TAR_NEXT_EOF || st == TAR_NEXT_EMPTY_ARCHIVE) {
            r->scan_complete = true;
            break;
        }
        if (st == TAR_NEXT_ERROR) return false;
        if (!tar_reader_append(r, &m, err)) {
            tar_member_free(&m);
            return false;
        }
        r->next_scan_offset = next_off;
    }
    return true;
}

/* ------------------------------------------------------------------------
 * Streaming output (plain or RFC 1952 gzip via zlib) */

typedef struct {
    dev_t dev;
    ino_t ino;
    char *arcname;
} TarInodeEntry;

typedef struct {
    int fd;
    TarComp comp;
    bool closed;
    bool has_self_id;
    dev_t self_dev;
    ino_t self_ino;
    uint64_t uncompressed_bytes;
#if CETTA_BUILD_WITH_ZLIB
    bool z_init;
    z_stream zs;
    uint8_t out_buf[TAR_IO_CHUNK];
#endif
    TarInodeEntry *inodes;
    size_t inode_count;
    size_t inode_cap;
} TarWriter;

static void tar_writer_free_inodes(TarWriter *w) {
    for (size_t i = 0u; i < w->inode_count; i++) free(w->inodes[i].arcname);
    free(w->inodes);
    w->inodes = NULL;
    w->inode_count = 0u;
    w->inode_cap = 0u;
}

static bool tar_out_write(TarWriter *w, const uint8_t *data, size_t len, TarErr *err) {
    if (len == 0u) return true;
    w->uncompressed_bytes += (uint64_t)len;
    if (w->comp == TAR_COMP_NONE) {
        return tar_write_all_fd(w->fd, data, len, err);
    }
#if !CETTA_BUILD_WITH_ZLIB
    tar_err_set(err, TAR_ERR_COMPRESSION, 0, "gzip support is not enabled");
    return false;
#else
    size_t off = 0u;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > (size_t)UINT_MAX) chunk = (size_t)UINT_MAX;
        w->zs.next_in = (Bytef *)(data + off);
        w->zs.avail_in = (uInt)chunk;
        while (w->zs.avail_in > 0u) {
            w->zs.next_out = w->out_buf;
            w->zs.avail_out = (uInt)sizeof(w->out_buf);
            int rc = deflate(&w->zs, Z_NO_FLUSH);
            if (rc == Z_STREAM_ERROR) {
                tar_err_set(err, TAR_ERR_GZIP, 0, "gzip deflate failed");
                return false;
            }
            size_t have = sizeof(w->out_buf) - (size_t)w->zs.avail_out;
            if (have > 0u && !tar_write_all_fd(w->fd, w->out_buf, have, err))
                return false;
        }
        off += chunk;
    }
    return true;
#endif
}

static bool tar_out_write_zeros(TarWriter *w, size_t count, TarErr *err) {
    static const uint8_t zeros[4096] = {0};
    while (count > 0u) {
        size_t chunk = count > sizeof(zeros) ? sizeof(zeros) : count;
        if (!tar_out_write(w, zeros, chunk, err)) return false;
        count -= chunk;
    }
    return true;
}

static bool tar_writer_finish(TarWriter *w, TarErr *err) {
    if (w->closed) return true;
    bool ok = true;
    /* Two 512-byte zero EOF blocks + pad to 10240-byte record boundary */
    if (ok) ok = tar_out_write_zeros(w, TAR_BLOCKSIZE * 2u, err);
    if (ok) {
        uint64_t rem = w->uncompressed_bytes % TAR_RECORDSIZE;
        if (rem != 0u) {
            ok = tar_out_write_zeros(w, (size_t)(TAR_RECORDSIZE - rem), err);
        }
    }
#if CETTA_BUILD_WITH_ZLIB
    if (w->comp == TAR_COMP_GZ && w->z_init) {
        if (ok) {
            w->zs.next_in = Z_NULL;
            w->zs.avail_in = 0u;
            for (;;) {
                w->zs.next_out = w->out_buf;
                w->zs.avail_out = (uInt)sizeof(w->out_buf);
                int rc = deflate(&w->zs, Z_FINISH);
                size_t have = sizeof(w->out_buf) - (size_t)w->zs.avail_out;
                if (have > 0u && !tar_write_all_fd(w->fd, w->out_buf, have, err)) {
                    ok = false;
                    break;
                }
                if (rc == Z_STREAM_END) break;
                if (rc != Z_OK && rc != Z_BUF_ERROR) {
                    tar_err_set(err, TAR_ERR_GZIP, 0, "gzip finish failed");
                    ok = false;
                    break;
                }
            }
        }
        deflateEnd(&w->zs);
        w->z_init = false;
    }
#endif
    if (w->fd >= 0) {
        if (close(w->fd) < 0 && ok) {
            tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
            ok = false;
        }
        w->fd = -1;
    }
    w->closed = true;
    return ok;
}

static void release_tar_writer(void *resource) {
    TarWriter *w = resource;
    if (!w) return;
    if (!w->closed) {
#if CETTA_BUILD_WITH_ZLIB
        if (w->z_init) {
            deflateEnd(&w->zs);
            w->z_init = false;
        }
#endif
        if (w->fd >= 0) {
            (void)close(w->fd);
            w->fd = -1;
        }
        w->closed = true;
    }
    tar_writer_free_inodes(w);
    free(w);
}

static bool is_pure_ascii(const char *s) {
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p >= 0x80u) return false;
    }
    return true;
}

static bool pax_buf_append(char **buf, size_t *len, size_t *cap,
                           const char *key, const char *val) {
    size_t klen = strlen(key);
    size_t vlen = strlen(val);
    /* "%zu %s=%s\n" */
    size_t body_len = 1u + klen + 1u + vlen + 1u;
    size_t digits = 1u;
    size_t total = 0u;
    for (;;) {
        total = digits + body_len;
        size_t actual_digits = 0u;
        size_t tmp = total;
        do { actual_digits++; tmp /= 10u; } while (tmp > 0u);
        if (actual_digits == digits) break;
        digits = actual_digits;
    }
    if (*len + total + 1u > *cap) {
        size_t ncap = *cap ? *cap * 2u : 256u;
        while (ncap < *len + total + 1u) ncap *= 2u;
        char *nb = realloc(*buf, ncap);
        if (!nb) return false;
        *buf = nb;
        *cap = ncap;
    }
    int wrote = snprintf(*buf + *len, total + 1u, "%zu %s=%s\n", total, key, val);
    if (wrote < 0 || (size_t)wrote != total) return false;
    *len += total;
    return true;
}

static void tar_write_octal(uint8_t *dst, size_t width, uint64_t val) {
    /* Write width-1 octal digits followed by NUL (matches POSIX USTAR) */
    if (width < 2u) return;
    size_t digits = width - 1u;
    dst[digits] = '\0';
    for (size_t i = digits; i > 0u; i--) {
        dst[i - 1u] = (uint8_t)('0' + (val & 7u));
        val >>= 3;
    }
}

static void tar_finalize_header(uint8_t hdr[TAR_BLOCKSIZE]) {
    memcpy(hdr + 257, "ustar\0", 6u);
    memcpy(hdr + 263, "00", 2u);
    memset(hdr + 148, ' ', 8u);
    uint64_t sum = 0u;
    for (size_t i = 0u; i < TAR_BLOCKSIZE; i++) sum += hdr[i];
    /* 6 octal digits + NUL + space */
    tar_write_octal(hdr + 148, 7u, sum);
    hdr[155] = ' ';
}

static bool tar_write_pax_and_header(TarWriter *w, const char *arcname,
                                     uint8_t typeflag, uint64_t size,
                                     mode_t mode, uid_t uid, gid_t gid,
                                     int64_t mtime, const char *linkname,
                                     const char *uname, const char *gname,
                                     TarErr *err) {
    char *pax = NULL;
    size_t pax_len = 0u, pax_cap = 0u;

    /* Determine whether arcname fits in USTAR (name[100] or prefix[155]/name[100]) */
    char ustar_prefix[156];
    char ustar_name[101];
    ustar_prefix[0] = '\0';
    ustar_name[0] = '\0';
    size_t alen = strlen(arcname);
    bool need_pax_path = !is_pure_ascii(arcname);
    if (!need_pax_path) {
        if (alen <= 100u) {
            memcpy(ustar_name, arcname, alen);
            ustar_name[alen] = '\0';
        } else {
            /* Try USTAR split at last '/' within first 155 bytes */
            size_t split = 0u;
            size_t max_p = alen > 155u ? 155u : alen;
            for (size_t i = max_p; i > 0u; i--) {
                if (arcname[i] == '/' && alen - i - 1u <= 100u && alen - i - 1u > 0u) {
                    split = i;
                    break;
                }
            }
            if (split > 0u) {
                memcpy(ustar_prefix, arcname, split);
                ustar_prefix[split] = '\0';
                memcpy(ustar_name, arcname + split + 1u, alen - split - 1u);
                ustar_name[alen - split - 1u] = '\0';
            } else {
                need_pax_path = true;
            }
        }
    }
    if (need_pax_path) {
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "path", arcname)) goto oom;
        size_t copy_n = alen > 100u ? 100u : alen;
        memcpy(ustar_name, arcname, copy_n);
        ustar_name[copy_n] = '\0';
    }

    const char *lnk = linkname ? linkname : "";
    size_t llen = strlen(lnk);
    bool need_pax_link = llen > 100u || !is_pure_ascii(lnk);
    if (need_pax_link) {
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "linkpath", lnk)) goto oom;
    }

    uint64_t hdr_size = size;
    if (size >= (UINT64_C(1) << 33)) {
        char num[32];
        snprintf(num, sizeof(num), "%" PRIu64, size);
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "size", num)) goto oom;
        hdr_size = 0u;
    }

    uint64_t hdr_uid = (uint64_t)uid;
    if (hdr_uid >= (UINT64_C(1) << 21)) {
        char num[32];
        snprintf(num, sizeof(num), "%" PRIu64, hdr_uid);
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "uid", num)) goto oom;
        hdr_uid = 0u;
    }

    uint64_t hdr_gid = (uint64_t)gid;
    if (hdr_gid >= (UINT64_C(1) << 21)) {
        char num[32];
        snprintf(num, sizeof(num), "%" PRIu64, hdr_gid);
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "gid", num)) goto oom;
        hdr_gid = 0u;
    }

    uint64_t hdr_mtime = mtime >= 0 ? (uint64_t)mtime : 0u;
    if (mtime < 0 || (uint64_t)mtime >= (UINT64_C(1) << 33)) {
        char num[32];
        snprintf(num, sizeof(num), "%" PRId64, mtime);
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "mtime", num)) goto oom;
        hdr_mtime = 0u;
    }

    const char *un = uname ? uname : "";
    const char *gn = gname ? gname : "";
    if (strlen(un) > 32u || !is_pure_ascii(un)) {
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "uname", un)) goto oom;
    }
    if (strlen(gn) > 32u || !is_pure_ascii(gn)) {
        if (!pax_buf_append(&pax, &pax_len, &pax_cap, "gname", gn)) goto oom;
    }

    if (pax_len > 0u) {
        uint8_t phdr[TAR_BLOCKSIZE];
        memset(phdr, 0, sizeof(phdr));
        char pname[101];
        snprintf(pname, sizeof(pname), "PaxHeader/%.*s", 89, ustar_name);
        memcpy(phdr + 0, pname, strlen(pname));
        tar_write_octal(phdr + 100, 8u, 0644u);
        tar_write_octal(phdr + 108, 8u, 0u);
        tar_write_octal(phdr + 116, 8u, 0u);
        tar_write_octal(phdr + 124, 12u, (uint64_t)pax_len);
        tar_write_octal(phdr + 136, 12u, hdr_mtime);
        phdr[156] = 'x';
        tar_finalize_header(phdr);
        if (!tar_out_write(w, phdr, TAR_BLOCKSIZE, err)) { free(pax); return false; }
        if (!tar_out_write(w, (const uint8_t *)pax, pax_len, err)) { free(pax); return false; }
        size_t rem = pax_len % TAR_BLOCKSIZE;
        if (rem && !tar_out_write_zeros(w, TAR_BLOCKSIZE - rem, err)) { free(pax); return false; }
    }
    free(pax);
    pax = NULL;

    uint8_t hdr[TAR_BLOCKSIZE];
    memset(hdr, 0, sizeof(hdr));
    memcpy(hdr + 0, ustar_name, strlen(ustar_name));
    tar_write_octal(hdr + 100, 8u, (uint64_t)(mode & 07777u));
    tar_write_octal(hdr + 108, 8u, hdr_uid);
    tar_write_octal(hdr + 116, 8u, hdr_gid);
    tar_write_octal(hdr + 124, 12u, hdr_size);
    tar_write_octal(hdr + 136, 12u, hdr_mtime);
    hdr[156] = typeflag;
    if (llen > 0u) {
        size_t cl = llen > 100u ? 100u : llen;
        memcpy(hdr + 157, lnk, cl);
    }
    if (un[0]) {
        size_t cu = strlen(un);
        if (cu > 32u) cu = 32u;
        memcpy(hdr + 265, un, cu);
    }
    if (gn[0]) {
        size_t cg = strlen(gn);
        if (cg > 32u) cg = 32u;
        memcpy(hdr + 297, gn, cg);
    }
    if (ustar_prefix[0]) {
        memcpy(hdr + 345, ustar_prefix, strlen(ustar_prefix));
    }
    tar_finalize_header(hdr);
    return tar_out_write(w, hdr, TAR_BLOCKSIZE, err);

oom:
    free(pax);
    tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
    return false;
}

static const char *tar_writer_find_inode(const TarWriter *w, dev_t dev, ino_t ino) {
    for (size_t i = 0u; i < w->inode_count; i++) {
        if (w->inodes[i].dev == dev && w->inodes[i].ino == ino)
            return w->inodes[i].arcname;
    }
    return NULL;
}

static bool tar_writer_record_inode(TarWriter *w, dev_t dev, ino_t ino, const char *arcname, TarErr *err) {
    if (w->inode_count == w->inode_cap) {
        size_t ncap = w->inode_cap ? w->inode_cap * 2u : 16u;
        TarInodeEntry *ne = realloc(w->inodes, ncap * sizeof(*ne));
        if (!ne) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
        w->inodes = ne;
        w->inode_cap = ncap;
    }
    char *copy = strdup(arcname);
    if (!copy) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
    w->inodes[w->inode_count++] = (TarInodeEntry){ .dev = dev, .ino = ino, .arcname = copy };
    return true;
}

static int tar_cmp_names(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa, sb);
}

static bool tar_writer_add_path(TarWriter *w, const char *src_path,
                                const char *raw_arcname, bool recursive,
                                TarErr *err) {
    const char *an = (raw_arcname && raw_arcname[0]) ? raw_arcname : src_path;
    while (*an == '/') an++;

    struct stat st;
    if (lstat(src_path, &st) < 0) {
        tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
        return false;
    }
    if (w->has_self_id && st.st_dev == w->self_dev && st.st_ino == w->self_ino) {
        return true; /* Skip archiving the archive itself, matching TarFile.add */
    }

    char uname_buf[64] = "";
    char gname_buf[64] = "";
    struct passwd pw, *pw_res = NULL;
    char pw_mem[1024];
    if (getpwuid_r(st.st_uid, &pw, pw_mem, sizeof(pw_mem), &pw_res) == 0 && pw_res && pw_res->pw_name) {
        snprintf(uname_buf, sizeof(uname_buf), "%s", pw_res->pw_name);
    }
    struct group gr, *gr_res = NULL;
    char gr_mem[1024];
    if (getgrgid_r(st.st_gid, &gr, gr_mem, sizeof(gr_mem), &gr_res) == 0 && gr_res && gr_res->gr_name) {
        snprintf(gname_buf, sizeof(gname_buf), "%s", gr_res->gr_name);
    }

    uint8_t typeflag = '0';
    uint64_t size = 0u;
    char *linkname = NULL;

    if (S_ISREG(st.st_mode)) {
        const char *prev = st.st_nlink > 1 ? tar_writer_find_inode(w, st.st_dev, st.st_ino) : NULL;
        if (prev && strcmp(prev, an) != 0) {
            typeflag = '1';
            linkname = strdup(prev);
            if (!linkname) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
        } else {
            typeflag = '0';
            size = st.st_size > 0 ? (uint64_t)st.st_size : 0u;
            if (st.st_ino != 0 && !prev) {
                if (!tar_writer_record_inode(w, st.st_dev, st.st_ino, an, err)) return false;
            }
        }
    } else if (S_ISDIR(st.st_mode)) {
        typeflag = '5';
    } else if (S_ISLNK(st.st_mode)) {
        typeflag = '2';
        size_t cap = 256u;
        for (;;) {
            char *buf = malloc(cap);
            if (!buf) { tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); return false; }
            ssize_t n = readlink(src_path, buf, cap - 1u);
            if (n < 0) {
                int e = errno;
                free(buf);
                tar_err_set(err, TAR_ERR_OS, e, strerror(e));
                return false;
            }
            if ((size_t)n < cap - 1u) {
                buf[n] = '\0';
                linkname = buf;
                break;
            }
            free(buf);
            if (cap > (size_t)1u << 20) {
                tar_err_set(err, TAR_ERR_OS, ENAMETOOLONG, strerror(ENAMETOOLONG));
                return false;
            }
            cap *= 2u;
        }
    } else if (S_ISFIFO(st.st_mode)) {
        typeflag = '6';
    } else if (S_ISCHR(st.st_mode)) {
        typeflag = '3';
    } else if (S_ISBLK(st.st_mode)) {
        typeflag = '4';
    } else {
        /* Unsupported file type (e.g., socket): skip matching TarFile.add */
        return true;
    }

    int src_fd = -1;
    if (typeflag == '0') {
        src_fd = tar_open_fd(src_path, O_RDONLY, 0);
        if (src_fd < 0) {
            free(linkname);
            tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
            return false;
        }
    }

    bool ok = tar_write_pax_and_header(w, an, typeflag, size, st.st_mode,
                                       st.st_uid, st.st_gid, (int64_t)st.st_mtime,
                                       linkname, uname_buf, gname_buf, err);
    free(linkname);
    if (!ok) {
        if (src_fd >= 0) (void)close(src_fd);
        return false;
    }

    if (typeflag == '0') {
        uint8_t *buf = malloc(TAR_IO_CHUNK);
        if (!buf) {
            (void)close(src_fd);
            tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
            return false;
        }
        uint64_t left = size;
        while (left > 0u) {
            size_t want = left > TAR_IO_CHUNK ? TAR_IO_CHUNK : (size_t)left;
            ssize_t n = tar_read_fd(src_fd, buf, want);
            if (n < 0) {
                tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
                ok = false;
                break;
            }
            if (n == 0) {
                tar_err_set(err, TAR_ERR_OS, EIO, "file shrank while reading");
                ok = false;
                break;
            }
            if (!tar_out_write(w, buf, (size_t)n, err)) {
                ok = false;
                break;
            }
            left -= (uint64_t)n;
        }
        free(buf);
        (void)close(src_fd);
        if (!ok) return false;
        uint64_t rem = size % TAR_BLOCKSIZE;
        if (rem != 0u && !tar_out_write_zeros(w, (size_t)(TAR_BLOCKSIZE - rem), err))
            return false;
    } else if (typeflag == '5' && recursive) {
        DIR *dir = opendir(src_path);
        if (!dir) {
            tar_err_set(err, TAR_ERR_OS, errno, strerror(errno));
            return false;
        }
        char **names = NULL;
        size_t ncount = 0u, ncap = 0u;
        struct dirent *ent;
        while ((ent = readdir(dir)) != NULL) {
            if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
            if (ncount == ncap) {
                size_t next = ncap ? ncap * 2u : 16u;
                char **nn = realloc(names, next * sizeof(*nn));
                if (!nn) { ok = false; tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); break; }
                names = nn;
                ncap = next;
            }
            names[ncount] = strdup(ent->d_name);
            if (!names[ncount]) { ok = false; tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory"); break; }
            ncount++;
        }
        (void)closedir(dir);
        if (ok && ncount > 1u) qsort(names, ncount, sizeof(*names), tar_cmp_names);
        for (size_t i = 0u; i < ncount && ok; i++) {
            size_t slen = strlen(src_path) + 1u + strlen(names[i]) + 1u;
            size_t al = strlen(an) + 1u + strlen(names[i]) + 1u;
            char *sub_src = malloc(slen);
            char *sub_arc = malloc(al);
            if (!sub_src || !sub_arc) {
                free(sub_src); free(sub_arc);
                tar_err_set(err, TAR_ERR_CAPACITY, ENOMEM, "out of memory");
                ok = false;
                break;
            }
            snprintf(sub_src, slen, "%s/%s", src_path, names[i]);
            if (an[0]) snprintf(sub_arc, al, "%s/%s", an, names[i]);
            else snprintf(sub_arc, al, "%s", names[i]);
            ok = tar_writer_add_path(w, sub_src, sub_arc, true, err);
            free(sub_src);
            free(sub_arc);
        }
        for (size_t i = 0u; i < ncount; i++) free(names[i]);
        free(names);
        if (!ok) return false;
    }
    return true;
}

/* ------------------------------------------------------------------------
 * Operation dispatch: (__cetta_lib_tar OP (ARGS...)) */

static Atom *op_open_read(CettaLibraryContext *ctx, Arena *arena,
                          Atom **args, size_t nargs) {
    if (nargs != 2u) return tar_failed(arena, "tar:invalid-argument", 0, "expected (path compression)");
    const char *path = tar_path_arg(args[0]);
    if (!path) return tar_failed(arena, "tar:invalid-argument", 0, "expected path without NUL");
    bool req_gz = atom_is_symbol(args[1], "gz");
    bool req_none = atom_is_symbol(args[1], "none");
    bool req_auto = atom_is_symbol(args[1], "auto");
    if (!req_gz && !req_none && !req_auto)
        return tar_failed(arena, "tar:invalid-argument", 0, "expected compression gz, none, or auto");

    int fd = tar_open_fd(path, O_RDONLY, 0);
    if (fd < 0) return tar_failed(arena, "tar:os", errno, strerror(errno));
    struct stat st;
    if (fstat(fd, &st) == 0 && S_ISDIR(st.st_mode)) {
        (void)close(fd);
        return tar_failed(arena, "tar:os", EISDIR, strerror(EISDIR));
    }

    uint8_t magic[2] = {0, 0};
    ssize_t peek = tar_read_fd(fd, magic, sizeof(magic));
    if (peek < 0) {
        int e = errno;
        (void)close(fd);
        return tar_failed(arena, "tar:os", e, strerror(e));
    }
    if (peek == 0) {
        (void)close(fd);
        return tar_failed(arena, "tar:read", 0, "empty file");
    }
    bool is_gz = (peek == 2 && magic[0] == 0x1fu && magic[1] == 0x8bu);
    if (req_gz && !is_gz) {
        (void)close(fd);
        return tar_failed(arena, "tar:read", 0, "not a gzip file");
    }
    TarComp comp = req_gz ? TAR_COMP_GZ : (req_none ? TAR_COMP_NONE : (is_gz ? TAR_COMP_GZ : TAR_COMP_NONE));
    if (lseek(fd, 0, SEEK_SET) < 0) {
        int e = errno;
        (void)close(fd);
        return tar_failed(arena, "tar:os", e, strerror(e));
    }

    TarReader *r = calloc(1u, sizeof(*r));
    if (!r) {
        (void)close(fd);
        return tar_failed(arena, "tar:capacity", ENOMEM, "out of memory");
    }
    r->refs = 1u;
    TarErr err;
    memset(&err, 0, sizeof(err));
    if (!tar_in_init(&r->in, fd, comp, &err)) {
        (void)close(fd);
        free(r);
        return tar_failed_err(arena, &err);
    }

    /* Probe first member on open, matching CPython TarFile.__init__ */
    TarMember first_m;
    uint64_t next_off = 0u;
    TarNextStatus nst = tar_read_next_member(r, true, &first_m, &next_off, &err);
    if (nst == TAR_NEXT_EMPTY_ARCHIVE) {
        tar_reader_drop(r);
        return tar_failed(arena, "tar:read", 0, "empty file");
    }
    if (nst == TAR_NEXT_ERROR) {
        tar_reader_drop(r);
        return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
    }
    if (nst == TAR_NEXT_EOF) {
        r->scan_complete = true;
    } else {
        if (!tar_reader_append(r, &first_m, &err)) {
            tar_member_free(&first_m);
            tar_reader_drop(r);
            return tar_failed_err(arena, &err);
        }
        r->next_scan_offset = next_off;
    }

    uint64_t id = 0u;
    if (!cetta_native_handle_alloc(ctx, tar_reader_kind, r, release_tar_reader, &id)) {
        tar_reader_drop(r);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to allocate tar reader handle");
    }
    Atom *handle = cetta_native_handle_owned_atom(ctx, arena, tar_reader_kind, id);
    if (!handle) {
        (void)cetta_native_handle_close(ctx, tar_reader_kind, id);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to wrap tar reader handle");
    }
    return atom_expr2(arena, atom_symbol(arena, "tar:reader"), handle);
}

static Atom *op_members(CettaLibraryContext *ctx, Arena *arena,
                        Atom **args, size_t nargs) {
    if (nargs != 1u) return tar_failed(arena, "tar:invalid-argument", 0, "expected (reader)");
    uint64_t id = 0u;
    if (!cetta_native_handle_arg(args[0], tar_reader_kind, &id))
        return tar_failed(arena, "tar:invalid-handle", 0, "expected a live tar-reader handle");
    TarReader *r = cetta_native_handle_get(ctx, tar_reader_kind, id);
    if (!r || r->closed)
        return tar_failed(arena, "tar:closed", 0, "tar reader is closed");

    TarErr err;
    memset(&err, 0, sizeof(err));
    if (!tar_reader_scan_all(r, &err)) {
        return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
    }

    Atom **items = r->count ? malloc(r->count * sizeof(*items)) : NULL;
    if (r->count && !items)
        return tar_failed(arena, "tar:capacity", ENOMEM, "out of memory");
    for (size_t i = 0u; i < r->count; i++) {
        const TarMember *m = &r->members[i];
        items[i] = atom_expr(arena, (Atom *[]){
            atom_symbol(arena, "tar:member"),
            atom_int(arena, (int64_t)i),
            atom_string(arena, m->name ? m->name : ""),
            atom_symbol(arena, tar_type_symbol(m->typeflag)),
            atom_int(arena, (int64_t)m->size),
            atom_int(arena, m->mode),
            atom_int(arena, m->mtime),
            atom_string(arena, m->linkname ? m->linkname : ""),
        }, 8u);
    }
    Atom *list = r->count ? atom_expr(arena, items, (uint32_t)r->count) : atom_unit(arena);
    free(items);
    return atom_expr2(arena, atom_symbol(arena, "tar:member-list"), list);
}

static Atom *op_extract_open(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, size_t nargs) {
    if (nargs != 2u || args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT)
        return tar_failed(arena, "tar:invalid-argument", 0, "expected (reader member-index)");
    uint64_t id = 0u;
    if (!cetta_native_handle_arg(args[0], tar_reader_kind, &id))
        return tar_failed(arena, "tar:invalid-handle", 0, "expected a live tar-reader handle");
    TarReader *r = cetta_native_handle_get(ctx, tar_reader_kind, id);
    if (!r || r->closed)
        return tar_failed(arena, "tar:closed", 0, "tar reader is closed");

    int64_t idx = args[1]->ground.ival;
    if (idx < 0) return tar_failed(arena, "tar:key", 0, "member index out of range");
    if (!r->scan_complete && (uint64_t)idx >= r->count) {
        TarErr err;
        memset(&err, 0, sizeof(err));
        if (!tar_reader_scan_all(r, &err))
            return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
    }
    if ((uint64_t)idx >= r->count)
        return tar_failed(arena, "tar:key", 0, "member index out of range");

    size_t target_idx = (size_t)idx;
    /* Follow link targets (matching TarFile.extractfile) with depth cap */
    for (unsigned depth = 0u; depth < 16u; depth++) {
        const TarMember *m = &r->members[target_idx];
        if (m->typeflag == '1' || m->typeflag == '2') {
            if (!r->scan_complete) {
                TarErr err;
                memset(&err, 0, sizeof(err));
                if (!tar_reader_scan_all(r, &err))
                    return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
                m = &r->members[target_idx];
            }
            const char *lname = m->linkname ? m->linkname : "";
            bool found = false;
            for (size_t j = 0u; j < r->count; j++) {
                if (r->members[j].name && strcmp(r->members[j].name, lname) == 0) {
                    target_idx = j;
                    found = true;
                    break;
                }
            }
            if (!found) return tar_failed(arena, "tar:key", 0, "linkname not found");
            continue;
        }
        break;
    }

    const TarMember *m = &r->members[target_idx];
    if (!tar_type_has_data(m->typeflag)) {
        return atom_symbol(arena, "tar:no-data");
    }

    TarMemberStream *s = calloc(1u, sizeof(*s));
    if (!s) return tar_failed(arena, "tar:capacity", ENOMEM, "out of memory");
    r->refs++;
    s->reader = r;
    s->member_index = target_idx;
    s->data_offset = m->offset_data;
    s->size = m->size;
    s->read_pos = 0u;
    s->closed = false;

    uint64_t sid = 0u;
    if (!cetta_native_handle_alloc(ctx, tar_stream_kind, s, release_tar_stream, &sid)) {
        release_tar_stream(s);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to allocate tar stream handle");
    }
    Atom *handle = cetta_native_handle_owned_atom(ctx, arena, tar_stream_kind, sid);
    if (!handle) {
        (void)cetta_native_handle_close(ctx, tar_stream_kind, sid);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to wrap tar stream handle");
    }
    return atom_expr2(arena, atom_symbol(arena, "tar:stream"), handle);
}

static Atom *op_extract_read(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, size_t nargs) {
    if (nargs != 2u || args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT)
        return tar_failed(arena, "tar:invalid-argument", 0, "expected (stream max-bytes)");
    uint64_t sid = 0u;
    if (!cetta_native_handle_arg(args[0], tar_stream_kind, &sid))
        return tar_failed(arena, "tar:invalid-handle", 0, "expected a live tar-stream handle");
    TarMemberStream *s = cetta_native_handle_get(ctx, tar_stream_kind, sid);
    if (!s || s->closed || !s->reader || s->reader->closed)
        return tar_failed(arena, "tar:closed", 0, "I/O operation on closed file");

    int64_t req = args[1]->ground.ival;
    uint64_t remaining = s->size - s->read_pos;
    if (remaining == 0u) return atom_symbol(arena, "tar:eof");
    if (req == 0) return atom_expr2(arena, atom_symbol(arena, "tar:chunk"), atom_string_n(arena, "", 0u));

    uint64_t want = (req < 0 || (uint64_t)req > remaining) ? remaining : (uint64_t)req;
    if (want > (uint64_t)SIZE_MAX)
        return tar_failed(arena, "tar:capacity", ENOMEM, "read size exceeds address space");

    TarErr err;
    memset(&err, 0, sizeof(err));
    uint64_t target_pos = s->data_offset + s->read_pos;
    if (s->reader->in.pos != target_pos) {
        if (!tar_in_seek_to(&s->reader->in, target_pos, &err))
            return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
        if (s->reader->in.pos != target_pos)
            return tar_failed(arena, "tar:read", 0, "unexpected end of data");
    }

    uint8_t *buf = malloc((size_t)want);
    if (!buf) return tar_failed(arena, "tar:capacity", ENOMEM, "out of memory");
    size_t got = 0u;
    if (!tar_in_read(&s->reader->in, buf, (size_t)want, &got, &err)) {
        free(buf);
        return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
    }
    if (got < (size_t)want) {
        free(buf);
        return tar_failed(arena, "tar:read", 0, "unexpected end of data");
    }
    s->read_pos += (uint64_t)got;
    Atom *chunk = atom_expr2(arena, atom_symbol(arena, "tar:chunk"),
                             atom_string_n(arena, (const char *)buf, got));
    free(buf);
    return chunk;
}

static Atom *op_open_write(CettaLibraryContext *ctx, Arena *arena,
                           Atom **args, size_t nargs) {
    if (nargs != 3u) return tar_failed(arena, "tar:invalid-argument", 0, "expected (path compression mode)");
    const char *path = tar_path_arg(args[0]);
    if (!path) return tar_failed(arena, "tar:invalid-argument", 0, "expected path without NUL");
    bool use_gz = atom_is_symbol(args[1], "gz");
    bool use_none = atom_is_symbol(args[1], "none");
    bool trunc_mode = atom_is_symbol(args[2], "truncate");
    bool excl_mode = atom_is_symbol(args[2], "exclusive");
    if ((!use_gz && !use_none) || (!trunc_mode && !excl_mode))
        return tar_failed(arena, "tar:invalid-argument", 0, "expected compression gz|none and mode truncate|exclusive");

#if !CETTA_BUILD_WITH_ZLIB
    if (use_gz) return tar_failed(arena, "tar:compression", 0, "gzip support is not enabled");
#endif

    int flags = O_WRONLY | O_CREAT | (excl_mode ? O_EXCL : O_TRUNC);
    int fd = tar_open_fd(path, flags, 0666);
    if (fd < 0) return tar_failed(arena, "tar:os", errno, strerror(errno));

    TarWriter *w = calloc(1u, sizeof(*w));
    if (!w) {
        (void)close(fd);
        return tar_failed(arena, "tar:capacity", ENOMEM, "out of memory");
    }
    w->fd = fd;
    w->comp = use_gz ? TAR_COMP_GZ : TAR_COMP_NONE;
    struct stat st;
    if (fstat(fd, &st) == 0) {
        w->has_self_id = true;
        w->self_dev = st.st_dev;
        w->self_ino = st.st_ino;
    }
#if CETTA_BUILD_WITH_ZLIB
    if (use_gz) {
        if (deflateInit2(&w->zs, 9, Z_DEFLATED, 16 + MAX_WBITS, 8, Z_DEFAULT_STRATEGY) != Z_OK) {
            (void)close(fd);
            free(w);
            return tar_failed(arena, "tar:gzip", 0, "failed to initialize gzip compressor");
        }
        w->z_init = true;
    }
#endif

    uint64_t wid = 0u;
    if (!cetta_native_handle_alloc(ctx, tar_writer_kind, w, release_tar_writer, &wid)) {
        release_tar_writer(w);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to allocate tar writer handle");
    }
    Atom *handle = cetta_native_handle_owned_atom(ctx, arena, tar_writer_kind, wid);
    if (!handle) {
        (void)cetta_native_handle_close(ctx, tar_writer_kind, wid);
        return tar_failed(arena, "tar:capacity", ENOMEM, "failed to wrap tar writer handle");
    }
    return atom_expr2(arena, atom_symbol(arena, "tar:writer"), handle);
}

static Atom *op_add_file(CettaLibraryContext *ctx, Arena *arena,
                         Atom **args, size_t nargs) {
    if (nargs != 4u) return tar_failed(arena, "tar:invalid-argument", 0, "expected (writer src-path arcname recursive)");
    uint64_t wid = 0u;
    if (!cetta_native_handle_arg(args[0], tar_writer_kind, &wid))
        return tar_failed(arena, "tar:invalid-handle", 0, "expected a live tar-writer handle");
    TarWriter *w = cetta_native_handle_get(ctx, tar_writer_kind, wid);
    if (!w || w->closed)
        return tar_failed(arena, "tar:closed", 0, "tar writer is closed");

    const char *src_path = tar_path_arg(args[1]);
    const char *arcname = tar_path_arg(args[2]);
    if (!src_path || !arcname)
        return tar_failed(arena, "tar:invalid-argument", 0, "expected paths without NUL");
    bool recursive = false;
    if (args[3]->kind == ATOM_GROUNDED && args[3]->ground.gkind == GV_BOOL) {
        recursive = args[3]->ground.bval;
    } else if (atom_is_symbol(args[3], "True") || atom_is_symbol(args[3], "true")) {
        recursive = true;
    } else if (atom_is_symbol(args[3], "False") || atom_is_symbol(args[3], "false")) {
        recursive = false;
    } else {
        return tar_failed(arena, "tar:invalid-argument", 0, "expected Bool for recursive");
    }

    TarErr err;
    memset(&err, 0, sizeof(err));
    if (!tar_writer_add_path(w, src_path, arcname, recursive, &err)) {
        return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
    }
    return atom_symbol(arena, "tar:added");
}

static Atom *op_close(CettaLibraryContext *ctx, Arena *arena,
                      Atom **args, size_t nargs) {
    if (nargs != 1u) return tar_failed(arena, "tar:invalid-argument", 0, "expected (handle)");
    uint64_t id = 0u;
    if (cetta_native_handle_arg(args[0], tar_writer_kind, &id)) {
        TarWriter *w = cetta_native_handle_get(ctx, tar_writer_kind, id);
        if (!w) return tar_failed(arena, "tar:invalid-handle", 0, "tar writer handle is already closed");
        TarErr err;
        memset(&err, 0, sizeof(err));
        bool ok = tar_writer_finish(w, &err);
        (void)cetta_native_handle_close(ctx, tar_writer_kind, id);
        if (!ok) return err.kind == TAR_ERR_INTERRUPTED ? NULL : tar_failed_err(arena, &err);
        return atom_symbol(arena, "tar:closed");
    }
    if (cetta_native_handle_arg(args[0], tar_reader_kind, &id)) {
        TarReader *r = cetta_native_handle_get(ctx, tar_reader_kind, id);
        if (!r) return tar_failed(arena, "tar:invalid-handle", 0, "tar reader handle is already closed");
        r->closed = true;
        tar_in_close(&r->in);
        (void)cetta_native_handle_close(ctx, tar_reader_kind, id);
        return atom_symbol(arena, "tar:closed");
    }
    if (cetta_native_handle_arg(args[0], tar_stream_kind, &id)) {
        TarMemberStream *s = cetta_native_handle_get(ctx, tar_stream_kind, id);
        if (!s) return tar_failed(arena, "tar:invalid-handle", 0, "tar stream handle is already closed");
        s->closed = true;
        (void)cetta_native_handle_close(ctx, tar_stream_kind, id);
        return atom_symbol(arena, "tar:closed");
    }
    return tar_failed(arena, "tar:invalid-handle", 0, "expected a live tar handle");
}

bool cetta_tar_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                    Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL ||
        atom_symbol_current_id(head) != g_builtin_syms.lib_tar)
        return false;
    if (eval_native_interrupted()) {
        *out = cetta_call_interrupted();
        return true;
    }
    const char *op = (nargs == 2u && args[0] && args[0]->kind == ATOM_SYMBOL &&
                      args[1] && args[1]->kind == ATOM_EXPR)
        ? atom_name_cstr(args[0]) : NULL;
    if (!op) {
        *out = cetta_call_completed_value(
            tar_failed(arena, "tar:invalid-argument", 0,
                       "expected a tar operation and inert operand tuple"));
        return true;
    }
    Atom **elems = args[1]->expr.elems;
    size_t len = args[1]->expr.len;
    Atom *value = NULL;
    if (!strcmp(op, "open-read")) value = op_open_read(ctx, arena, elems, len);
    else if (!strcmp(op, "members")) value = op_members(ctx, arena, elems, len);
    else if (!strcmp(op, "extract-open")) value = op_extract_open(ctx, arena, elems, len);
    else if (!strcmp(op, "extract-read")) value = op_extract_read(ctx, arena, elems, len);
    else if (!strcmp(op, "open-write")) value = op_open_write(ctx, arena, elems, len);
    else if (!strcmp(op, "add-file")) value = op_add_file(ctx, arena, elems, len);
    else if (!strcmp(op, "close")) value = op_close(ctx, arena, elems, len);
    else value = tar_failed(arena, "tar:invalid-argument", 0, "unknown tar operation");

    *out = value ? cetta_call_completed_value(value) : cetta_call_interrupted();
    return true;
}
