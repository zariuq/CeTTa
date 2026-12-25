/* The input can end between any two bytes. A temporary end of a read
 * must not change tokenization, item position or the notation environment. */
#include "mg_gslt_reader.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const uint8_t *bytes;
    size_t pos, size, chunk;
    bool broken;
} Feed;

static ptrdiff_t pull(void *context, uint8_t *out, size_t room) {
    Feed *f = context;
    if (f->pos == f->size) return f->broken ? -1 : 0;
    size_t count = f->size - f->pos;
    if (count > room) count = room;
    if (count > f->chunk) count = f->chunk;
    memcpy(out, f->bytes + f->pos, count);
    f->pos += count;
    return (ptrdiff_t)count;
}

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "line %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static void check_scalars(size_t chunk) {
    /* A valid scalar split inside a multibyte sequence, then an invalid
     * byte and an incomplete final sequence preserved byte for byte. */
    const uint8_t bytes[] = {0, 0x61, 0xc3, 0xa9, 0xe2, 0x82, 0xac, 0xf0, 0x9f, 0x98, 0x80,
                             0x80, 0xe2, 0x82};
    const uint32_t scalars[] = {0, 'a', 233, 8364, 128512, 0xdc80, 0xdce2, 0xdc82};
    Feed f = {bytes, 0, sizeof bytes, chunk, false};
    CettaByteWindow w = {.read=pull, .context=&f};
    CettaByteSource source = {.window=&w};
    size_t pos = 0;
    for (size_t i = 0; i < sizeof scalars / sizeof *scalars; ++i) {
        uint32_t c;
        size_t n = cetta_byte_scalar(source, pos, &c);
        CHECK(n && c == scalars[i]);
        CHECK(cetta_byte_scalar(source, pos, &c) == n && c == scalars[i]);
        pos += n;
        CHECK(cetta_byte_commit(source, pos));
    }
    CHECK(pos == sizeof bytes && !cetta_byte_available(source, pos) && w.status == CETTA_BYTE_EOF);
    CHECK(!cetta_byte_available(source, pos - 1) && w.status == CETTA_BYTE_POSITION);
    cetta_byte_window_free(&w);
}

static bool count_token(void *context, const MgGsltValue *v) {
    CHECK(v);
    ++*(size_t *)context;
    return true;
}

static bool take_three(void *context, const MgGsltValue *v) {
    CHECK(v && *(size_t *)context < 3);
    return ++*(size_t *)context < 3;
}

/* A reading ends where the callback wants no more, and goes on from there. */
static void check_stop(void) {
    const char doc[] = "Axiom a : x.\nAxiom b : x.\nAxiom c : x.\nAxiom d : x.\n";
    size_t taken = 0;
    CHECK(mg_gslt_read_tokens(doc, strlen(doc), take_three, &taken) == MG_GSLT_READ_STOPPED && taken == 3);
    MgSource *s = mg_source_new(doc, strlen(doc));
    CHECK(s);
    taken = 0;
    CHECK(mg_source_read_items(s, take_three, &taken) == MG_GSLT_READ_STOPPED && taken == 3);
    CHECK(!mg_source_complete(s));
    const MgSourceItem *item;
    CHECK(mg_source_next(s, &item) == 1 && !strcmp(item->name, "d") && item->end_line == 4);
    CHECK(mg_source_next(s, &item) == 0 && mg_source_complete(s));
    mg_source_free(s);
}

static void check_document(size_t chunk) {
    const char sig[] = "Infix foo 100 left := f.\nInfix bar 200 left := g.\n";
    const char doc[] = "(** π😀\nline *)\nAxiom witness : a foo b bar c.\n(** tail *)";
    Feed f = {(const uint8_t *)sig, 0, strlen(sig), chunk, false};
    CettaByteWindow w = {.read=pull, .context=&f};
    CettaByteSource source = {.window=&w};
    MgSource *s = mg_source_new(NULL, 0);
    CHECK(s);
    mg_source_set_document(s, source);
    CHECK(mg_source_read_items(s, NULL, NULL) == MG_GSLT_READ_END && mg_source_complete(s));
    cetta_byte_window_free(&w);

    f = (Feed){(const uint8_t *)doc, 0, strlen(doc), chunk, false};
    w = (CettaByteWindow){.read=pull, .context=&f};
    mg_source_set_document(s, source);
    const MgSourceItem *item;
    CHECK(mg_source_next(s, &item) == 1 && item->kind == MG_DOC_AXIOM);
    CHECK(!strcmp(item->name, "witness") && item->end_line == 3);
    CHECK(item->a && item->a->kind == MG_L_INFIX && !strcmp(item->a->text, "bar"));
    CHECK(item->a->a && item->a->a->kind == MG_L_INFIX && !strcmp(item->a->a->text, "foo"));
    CHECK(mg_source_next(s, &item) == 0 && mg_source_complete(s));
    cetta_byte_window_free(&w);
    /* The syntax reader ends at a partial item. File checking still
     * observes that the last item was cut short. */
    const char partial[] = "Axiom incomplete : x";
    mg_source_set_input(s, partial, strlen(partial));
    CHECK(mg_source_next(s, &item) == 0 && !mg_source_complete(s));
    mg_source_free(s);

    for (int fail = 0; fail < 2; ++fail) {
        f.pos = 0;
        f.broken = fail;
        w = (CettaByteWindow){.read=pull, .context=&f};
        size_t tokens = 0;
        CHECK(mg_gslt_source_tokens(source, count_token, &tokens) ==
              (fail ? MG_GSLT_READ_IO : MG_GSLT_READ_END));
        CHECK(tokens == 9);
        cetta_byte_window_free(&w);
    }
    f.pos = 0;
    w = (CettaByteWindow){.read=pull, .context=&f};
    s = mg_source_new(NULL, 0);
    CHECK(s);
    mg_source_set_document(s, source);
    CHECK(mg_source_read_items(s, NULL, NULL) == MG_GSLT_READ_IO && !mg_source_complete(s));
    mg_source_free(s);
    cetta_byte_window_free(&w);
}

static void check_sliding(void) {
    const char line[] = "Axiom a : x.\n";
    size_t count = 6000, width = strlen(line);
    uint8_t *doc = malloc(width * count);
    CHECK(doc);
    for (size_t i = 0; i < count; ++i) memcpy(doc + i * width, line, width);
    Feed f = {doc, 0, width * count, 31, false};
    CettaByteWindow w = {.read=pull, .context=&f};
    MgSource *s = mg_source_new(NULL, 0);
    CHECK(s);
    mg_source_set_document(s, (CettaByteSource){.window=&w});
    const MgSourceItem *item;
    for (size_t i = 0; i < count; ++i) {
        CHECK(mg_source_next(s, &item) == 1 && item->end_line == (int)i + 1);
        if (!i) CHECK(f.pos < f.size);
    }
    CHECK(mg_source_next(s, &item) == 0 && mg_source_complete(s));
    CHECK(w.base > 0 && w.capacity < f.size && w.status == CETTA_BYTE_EOF);
    mg_source_free(s);
    cetta_byte_window_free(&w);
    free(doc);
}

int main(void) {
    for (size_t chunk = 1; chunk <= 64; ++chunk) {
        check_scalars(chunk);
        check_document(chunk);
    }
    check_sliding();
    check_stop();
    puts("PASS: 64 source fragment sizes, notation across files, interruption and sliding cursors");
    return 0;
}
