/* Deterministic changing-seekable-input & rewind-failure controls for lean_ndjson.c.
 * Exercises the observed pass-1/pass-2 stream-change diagnostic (StreamHash) and
 * rewind failure handling: same-length mutations, length changes, and fseeko
 * rewind failure report LEAN_FAULT, while identical bytes read under different
 * chunk splits are accepted. Stale look-ahead liveness itself cannot authorize
 * declarations even without the checksum (cleared dead slots fail closed with
 * LEAN_FAULT, live roots stay retained, and pass 2 re-parses every record). */
#define _GNU_SOURCE
#include "native/lean/lean_kernel.h"
#include "native/lean/lean_cli.h"
#include "native/lean/lean_record.h"
#include "symbol.h"

#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef struct {
    const char *pass1;
    size_t pass1_len;
    const char *pass2;
    size_t pass2_len;
    size_t pass1_max_read;
    size_t pass2_max_read;
    size_t pos;
    int seeks;
    bool in_pass2;
    bool fail_rewind;
} MutatingStream;

static ssize_t ms_read(void *cookie, char *buf, size_t size) {
    MutatingStream *m = cookie;
    const char *src = m->in_pass2 ? m->pass2 : m->pass1;
    size_t len = m->in_pass2 ? m->pass2_len : m->pass1_len;
    size_t limit = m->in_pass2 ? m->pass2_max_read : m->pass1_max_read;
    if (m->pos >= len) return 0;
    size_t avail = len - m->pos;
    if (size > avail) size = avail;
    if (limit && size > limit) size = limit;
    memcpy(buf, src + m->pos, size);
    m->pos += size;
    return (ssize_t)size;
}

static int ms_seek(void *cookie, off64_t *offset, int whence) {
    MutatingStream *m = cookie;
    const size_t len = m->in_pass2 ? m->pass2_len : m->pass1_len;
    int64_t base = 0;
    if (whence == SEEK_CUR) base = (int64_t)m->pos;
    else if (whence == SEEK_END) base = (int64_t)len;
    else if (whence != SEEK_SET) return -1;
    int64_t next = base + (int64_t)*offset;
    if (next < 0) return -1;
    /* Rewind after look_ahead: lean_source_open peeks 1 byte (pos == 1) and
     * open_document seeks back to 0 before pass 1, then seeks back to 0 after
     * look_ahead reads pass 1 to EOF (pos == pass1_len). */
    if (whence == SEEK_SET && *offset == 0 && m->pos == m->pass1_len) {
        if (m->fail_rewind) return -1;
        m->in_pass2 = true;
    }
    ++m->seeks;
    m->pos = (size_t)next;
    *offset = (off64_t)m->pos;
    return 0;
}

static LeanVerdict run_stream(MutatingStream *ms, const char **reason_out, size_t *checked_out) {
    cookie_io_functions_t fns = {.read = ms_read, .seek = ms_seek};
    FILE *f = fopencookie(ms, "rb", fns);
    assert(f != NULL);
    /* Disable stdio big buffering so pass1_max_read / pass2_max_read chunk splits
     * reach fread() cleanly. */
    setvbuf(f, NULL, _IONBF, 0);

    CettaLeanCliOpts opts = {
        .profile = CETTA_LEAN_PROFILE_OPEN,
        .max_steps = CETTA_LEAN_DECLARATION_WORK,
        .num_threads = 1,
        .per_declaration = true,
    };
    LeanHistory h;
    assert(lean_history_open(&h, &opts));
    h.checking = true;
    LeanVerdict v = lean_history_read(&h, f, &opts);
    if (reason_out) *reason_out = h.kernel.reason;
    if (checked_out) *checked_out = h.kernel.checked;
    lean_history_close(&h);
    fclose(f);
    return v;
}

/* An ordinary file. It has been read once when the source is open, and NEXT is written over it then. */
static struct { const char *path, *next; } between;

static LeanSource *open_then_write(LeanKernel *k, void *input, const LeanReceiver *receiver) {
    LeanSource *s = lean_ndjson_open(k, input, receiver, true);
    if (between.next) {
        FILE *f = fopen(between.path, "r+b");
        assert(f && fputs(between.next, f) >= 0 && !fclose(f));
    }
    return s;
}

static LeanVerdict run_file(const char *first, const char *next, bool old, const char **reason) {
    char path[] = "/tmp/lean-changing-XXXXXX";
    int fd = mkstemp(path);
    assert(fd >= 0 && write(fd, first, strlen(first)) == (ssize_t)strlen(first));
    /* The times of a file that has not just been written tell of every change. */
    struct timespec past[2] = {{.tv_sec = 1000000000}, {.tv_sec = 1000000000}};
    assert(!old || !futimens(fd, past));
    close(fd);
    if (old) sleep(3); /* the other time, that of the last change of any kind, cannot be set */
    between.path = path;
    between.next = next;
    FILE *f = fopen(path, "rb");
    assert(f);
    CettaLeanCliOpts opts = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = CETTA_LEAN_DECLARATION_WORK,
                             .num_threads = 1, .per_declaration = true};
    LeanHistory h;
    assert(lean_history_open(&h, &opts));
    h.checking = true;
    LeanVerdict v = lean_history_take(&h, open_then_write, f, &opts);
    *reason = h.kernel.reason;
    lean_history_close(&h);
    fclose(f);
    unlink(path);
    return v;
}

static const char VALID_320_A[] =
    "{\"meta\":{\"format\":{\"version\":\"3.2.0\"},\"lean\":{\"version\":\"4.38.0-rc1\"}}}\n"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n"
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n"
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"thmA\"}}\n"
    "{\"ie\":0,\"sort\":0}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n"
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}\n"
    "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":1,\"value\":2}}\n";

/* Exact same byte length as VALID_320_A: "thmA" -> "thmB". */
static const char VALID_320_B[] =
    "{\"meta\":{\"format\":{\"version\":\"3.2.0\"},\"lean\":{\"version\":\"4.38.0-rc1\"}}}\n"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n"
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n"
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"thmB\"}}\n"
    "{\"ie\":0,\"sort\":0}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n"
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}\n"
    "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":1,\"value\":2}}\n";

/* 3.1.0 exports (exact same byte length) exercising ProofUses path. */
static const char VALID_310_A[] =
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n"
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n"
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t1\"}}\n"
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"t2\"}}\n"
    "{\"ie\":0,\"sort\":0}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n"
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}\n"
    "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":1,\"value\":2}}\n"
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":3}\n"
    "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":1,\"value\":3}}\n";

static const char VALID_310_B[] =
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n"
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n"
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t1\"}}\n"
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"t2\"}}\n"
    "{\"ie\":0,\"sort\":0}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n"
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n"
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}\n"
    "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":1,\"value\":2}}\n"
    "{\"const\":{\"name\":3,\"us\":[]},\"ie\":3}\n"
    "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":1,\"value\":3}}\n";

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;

    assert(sizeof(VALID_320_A) == sizeof(VALID_320_B));
    assert(sizeof(VALID_310_A) == sizeof(VALID_310_B));

    const char *reason = NULL;
    size_t checked = 0;

    /* 1. Positive control: identical bytes under very different chunk splits (17B vs 256KiB). */
    {
        MutatingStream ms = {
            .pass1 = VALID_320_A, .pass1_len = sizeof(VALID_320_A) - 1,
            .pass2 = VALID_320_A, .pass2_len = sizeof(VALID_320_A) - 1,
            .pass1_max_read = 17, .pass2_max_read = 262144,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_ACCEPT && checked == 3 && ms.in_pass2);
    }

    /* 2. Negative control: same-length 1-byte change in 3.2.0 between pass 1 and pass 2. */
    {
        MutatingStream ms = {
            .pass1 = VALID_320_A, .pass1_len = sizeof(VALID_320_A) - 1,
            .pass2 = VALID_320_B, .pass2_len = sizeof(VALID_320_B) - 1,
            .pass1_max_read = 64, .pass2_max_read = 64,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_FAULT && reason && strcmp(reason, "export changed while reading") == 0);
    }

    /* 3. Negative control: same-length 1-byte ProofUses change in 3.1.0 between pass 1 and pass 2. */
    {
        MutatingStream ms = {
            .pass1 = VALID_310_A, .pass1_len = sizeof(VALID_310_A) - 1,
            .pass2 = VALID_310_B, .pass2_len = sizeof(VALID_310_B) - 1,
            .pass1_max_read = 31, .pass2_max_read = 97,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_FAULT && reason && strcmp(reason, "export changed while reading") == 0);
    }

    /* 4. Negative control: length change (extra valid record appended) between pass 1 and pass 2. */
    {
        static const char EXTRA[] = "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"extra\"}}\n";
        char extended[sizeof(VALID_320_A) + sizeof(EXTRA)];
        memcpy(extended, VALID_320_A, sizeof(VALID_320_A) - 1);
        memcpy(extended + sizeof(VALID_320_A) - 1, EXTRA, sizeof(EXTRA));
        MutatingStream ms = {
            .pass1 = VALID_320_A, .pass1_len = sizeof(VALID_320_A) - 1,
            .pass2 = extended, .pass2_len = sizeof(VALID_320_A) + sizeof(EXTRA) - 2,
            .pass1_max_read = 128, .pass2_max_read = 128,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_FAULT && reason && strcmp(reason, "export changed while reading") == 0);
    }

    /* 5. Negative control: fseeko rewind failure after look_ahead consumes pass 1. */
    {
        MutatingStream ms = {
            .pass1 = VALID_320_A, .pass1_len = sizeof(VALID_320_A) - 1,
            .pass2 = VALID_320_A, .pass2_len = sizeof(VALID_320_A) - 1,
            .pass1_max_read = 256, .pass2_max_read = 256,
            .fail_rewind = true,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_FAULT && reason && strcmp(reason, "rewind export") == 0);
    }

    /* Slot 2 and its replacement at 3 both contain hp. The first
     * pass has no later demand for 2. A new demand in the second
     * pass must fail at the retired coordinate, even when reading
     * slot 3 instead would give a well-typed result. */
    {
        char changed[sizeof(VALID_310_A)];
        memcpy(changed, VALID_310_A, sizeof(changed));
        char *use = strstr(changed, "\"value\":3");
        assert(use);
        use[strlen("\"value\":")] = '2';
        MutatingStream ms = {
            .pass1 = VALID_310_A, .pass1_len = sizeof(VALID_310_A) - 1,
            .pass2 = changed, .pass2_len = sizeof(changed) - 1,
            .pass1_max_read = 49, .pass2_max_read = 103,
        };
        LeanVerdict v = run_stream(&ms, &reason, &checked);
        assert(v == LEAN_FAULT && reason && strcmp(reason, "released expression") == 0);
    }

    /* 6. An ordinary file, known by its times or, just after it was written, by its bytes. */
    for (int old = 0; old < 2; ++old) {
        assert(run_file(VALID_320_A, NULL, old, &reason) == LEAN_ACCEPT);
        assert(run_file(VALID_320_A, VALID_320_B, old, &reason) == LEAN_FAULT);
        assert(reason && !strcmp(reason, "export changed while reading"));
    }

    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("PASS: 10 changing-input, retirement and rewind controls");
    return 0;
}
