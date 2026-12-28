#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "relay.h"
#include "library.h"
#include "native_handle.h"
#include "native_sha256.h"
#include "scalar_trie.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#ifdef __linux__
#include <sys/mman.h>
#endif
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* The host selects an existing directory. Relay terms can name a
 * digest, not a path. Restoring content never restores this handle. */
static const char vault_kind[] = "relay-vault";
typedef struct {
    int fd;
    bool writable;
} Vault;

static void close_vault(void *p) {
    Vault *v = p;
    close(v->fd);
    free(v);
}

Atom *relay_open_vault(CettaLibraryContext *ctx, Arena *a, const char *path, bool writable) {
    Vault *v = calloc(1, sizeof *v);
    if (!v) return NULL;
    v->fd = open(path, O_RDONLY | O_CLOEXEC | O_DIRECTORY | O_NOFOLLOW);
    if (v->fd < 0) { free(v); return NULL; }
    v->writable = writable;
    uint64_t id;
    if (!cetta_native_handle_alloc(ctx, vault_kind, v, close_vault, &id)) {
        close_vault(v);
        return NULL;
    }
    Atom *out = cetta_native_handle_owned_atom(ctx, a, vault_kind, id);
    if (!out) (void)cetta_native_handle_close(ctx, vault_kind, id);
    return out;
}

static bool key_of(const Atom *key, char file[71]) {
    if (!key || key->kind != ATOM_GROUNDED || key->ground.gkind != GV_STRING ||
        key->ground.slen != 64) return false;
    for (unsigned i = 0; i < 64; ++i) {
        char c = key->ground.sval[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
        file[i] = c;
    }
    memcpy(file + 64, ".relay", 7);
    return true;
}

static bool valid_digest(const char *file, const char *bytes, size_t n) {
    char digest[65];
    cetta_native_sha256_hex((const uint8_t *)bytes, n, digest);
    return !memcmp(digest, file, 64);
}

static Atom *read_body(Arena *a, int dir, const char *file) {
    int fd = openat(dir, file, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return atom_symbol(a, errno == ENOENT ? "missing" : "unreadable");
    struct stat st;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 0 ||
        (uintmax_t)st.st_size > SIZE_MAX - 1) {
        close(fd);
        return atom_symbol(a, "unreadable");
    }
    size_t n = (size_t)st.st_size;
    char *data = malloc(n + 1);
    if (!data) { close(fd); return NULL; }
    size_t offset = 0;
    while (offset <= n) {
        ssize_t got = read(fd, data + offset, n + 1 - offset);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) { offset = n + 1; break; }
        if (!got) break;
        offset += (size_t)got;
    }
    close(fd);
    Atom *out = offset == n && valid_digest(file, data, n)
        ? atom_string_n(a, data, n) : atom_symbol(a, "corrupt");
    free(data);
    return out;
}

static Atom *publish_body(Arena *a, Vault *v, const char *file, Atom *key, Atom *body) {
#if defined(O_TMPFILE) && defined(AT_EMPTY_PATH)
    int fd = openat(v->fd, ".", O_TMPFILE | O_WRONLY | O_CLOEXEC, 0600);
    if (fd < 0) return atom_symbol(a, "cannot-stage");
    size_t n = body->ground.slen, offset = 0;
    while (offset < n) {
        ssize_t sent = write(fd, body->ground.sval + offset, n - offset);
        if (sent < 0 && errno == EINTR) continue;
        if (sent <= 0) break;
        offset += (size_t)sent;
    }
    if (offset != n || fsync(fd)) {
        close(fd);
        return atom_symbol(a, "not-written");
    }
    int linked = linkat(fd, "", v->fd, file, AT_EMPTY_PATH);
    int reason = errno;
    close(fd);
    if (linked) {
        if (reason != EEXIST) return atom_symbol(a, "not-written");
        Atom *prior = read_body(a, v->fd, file);
        if (!prior) return NULL;
        if (!atom_eq(prior, body)) return atom_symbol(a, "conflict");
    }
    const char *state = fsync(v->fd) ? "DurabilityUnknown" : "Stored";
    return atom_expr2(a, atom_symbol(a, state), key);
#else
    (void)v; (void)file; (void)key; (void)body;
    return atom_symbol(a, "cannot-stage");
#endif
}

Atom *relay_vault(CettaLibraryContext *ctx, Arena *a, bool put, Atom *handle, Atom *input) {
    Vault *v = cetta_native_handle_get_owned(ctx, vault_kind, handle);
    if (!v || (put && !v->writable)) return atom_symbol(a, "unauthorized");
    Atom *key = input;
    if (put) {
        if (input->kind != ATOM_EXPR || input->expr.len != 4 ||
            !atom_is_symbol(input->expr.elems[0], "RelayImage"))
            return atom_symbol(a, "not-image");
        Atom *version = input->expr.elems[1];
        if (version->kind != ATOM_GROUNDED || version->ground.gkind != GV_INT ||
            version->ground.ival != 1) return atom_symbol(a, "unknown-format");
        key = input->expr.elems[2];
    }
    char file[71];
    if (!key_of(key, file)) return atom_symbol(a, "invalid-key");
    Atom *body = put ? input->expr.elems[3] : read_body(a, v->fd, file);
    if (!body) return NULL;
    if (body->kind != ATOM_GROUNDED || body->ground.gkind != GV_STRING)
        return put ? atom_symbol(a, "not-image") : body;
    if (put && !valid_digest(file, body->ground.sval, body->ground.slen))
        return atom_symbol(a, "corrupt");

    /* A digest alone does not establish that its input is a document. */
    Atom *atoms = atom_symbol(a, "atoms");
    Atom *source = relay_source(ctx, a, false, atoms, body);
    Atom *normal = source ? relay_source(ctx, a, true, atoms, source) : NULL;
    if (!normal) return NULL;
    if (!atom_eq(normal, body)) return atom_symbol(a, "noncanonical");
    if (put) return publish_body(a, v, file, key, body);
    Atom *fields[] = {atom_symbol(a, "RelayImage"), atom_int(a, 1), key, body};
    return fields[0] && fields[1] ? atom_expr(a, fields, 4) : NULL;
}

/* A host-granted input is a snapshot, not an unrestricted request to
 * resolve a path. Kernels that expect files receive a local descriptor
 * path. Neither a digest nor a printed handle reopens a document. */
static const char relay_document_kind[] = "relay-document";
typedef struct {
    int fd;
    int64_t size;
    const uint8_t *text;
    char digest[65];
} RelayDocument;

static void close_document(void *ptr) {
    RelayDocument *d = ptr;
#ifdef __linux__
    if (d->text && d->size) munmap((void *)d->text, (size_t)d->size);
#endif
    close(d->fd);
    free(d);
}

Atom *relay_open_document(CettaLibraryContext *ctx, Arena *a, const char *path, bool text) {
#if defined(__linux__) && defined(MFD_ALLOW_SEALING) && defined(F_ADD_SEALS)
    int in = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (in < 0) return NULL;
    struct stat st;
    if (fstat(in, &st) || !S_ISREG(st.st_mode) || st.st_size < 0 ||
        (uintmax_t)st.st_size > INT64_MAX) { close(in); return NULL; }
    RelayDocument *d = calloc(1, sizeof *d);
    if (!d) { close(in); return NULL; }
    d->fd = memfd_create("relay-document", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (d->fd < 0) { close(in); free(d); return NULL; }
    CettaNativeSha256 hash;
    cetta_native_sha256_init(&hash);
    uint8_t bytes[32768];
    for (;;) {
        ssize_t got = read(in, bytes, sizeof bytes);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0 || got > st.st_size - d->size) goto failed;
        if (!got) break;
        ssize_t i = 0;
        while (i < got) {
            ssize_t n = write(d->fd, bytes+i, (size_t)(got-i));
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) goto failed;
            i += n;
        }
        cetta_native_sha256_update(&hash, bytes, (size_t)got);
        d->size += got;
    }
    if (d->size != st.st_size || lseek(d->fd, 0, SEEK_SET) != 0 ||
        fcntl(d->fd, F_ADD_SEALS,
              F_SEAL_WRITE | F_SEAL_SEAL | F_SEAL_GROW | F_SEAL_SHRINK)) goto failed;
    cetta_native_sha256_finish_hex(&hash, d->digest);
    if (text) {
        /* Validate exactly the sealed bytes. A nul cannot travel intact
         * through every downstream source reader. */
        if ((uintmax_t)d->size >= SIZE_MAX) goto failed;
        size_t n = (size_t)d->size;
        void *bytes_view = n ? mmap(NULL, n, PROT_READ, MAP_PRIVATE, d->fd, 0) : (void *)"";
        if (bytes_view == MAP_FAILED) goto failed;
        d->text = bytes_view;
        if (memchr(d->text, 0, n) || !cetta_scalar_trie_valid_utf8(d->text, n)) goto failed;
    }
    uint64_t id;
    if (!cetta_native_handle_alloc(ctx, relay_document_kind, d, close_document, &id)) goto failed;
    close(in);
    Atom *out = cetta_native_handle_owned_atom(ctx, a, relay_document_kind, id);
    if (!out) (void)cetta_native_handle_close(ctx, relay_document_kind, id);
    return out;
failed:
    close(in);
    close_document(d);
#else
    (void)ctx; (void)a; (void)path; (void)text;
#endif
    return NULL;
}

Atom *relay_document_text(CettaLibraryContext *ctx, Arena *a, Atom *handle, CettaEvalEpisode *episode) {
    RelayDocument *d = cetta_native_handle_get_owned(ctx, relay_document_kind, handle);
    if (!d || !d->text) return atom_symbol(a, "text-grant-required");
    if (!cetta_eval_episode_step(episode, (uint64_t)d->size)) return NULL;
    return atom_string_n(a, (const char *)d->text, (size_t)d->size);
}

Atom *relay_document(CettaLibraryContext *ctx, Arena *a, Atom *handle, bool metadata) {
    RelayDocument *d = cetta_native_handle_get_owned(ctx, relay_document_kind, handle);
    if (!d) return NULL;
    if (metadata) {
        Atom *name = atom_symbol(a, "Document");
        Atom *key = atom_string(a, d->digest);
        Atom *size = atom_int(a, d->size);
        return name && key && size ? atom_expr3(a, name, key, size) : NULL;
    }
    char path[64];
    int n = snprintf(path, sizeof path, "/proc/self/fd/%d", d->fd);
    return n > 0 && (size_t)n < sizeof path ? atom_string(a, path) : NULL;
}
