#define _DEFAULT_SOURCE
#include "src/raw_source_region.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static void roundtrip(const uint8_t *body, size_t length, size_t preferred) {
    size_t needed, depth;
    assert(cetta_raw_source_depth(body, length, preferred, &depth));
    assert(depth >= (preferred ? preferred : 1u));
    assert(cetta_raw_source_render(body, length, preferred, NULL, 0, &needed));
    uint8_t *text = malloc(needed + 4u);
    assert(text);
    memset(text, 0xa5, needed + 4u);
    assert(!cetta_raw_source_render(body, length, preferred, text, needed - 1u, &needed));
    assert(text[0] == 0xa5);
    assert(cetta_raw_source_render(body, length, preferred, text + 2, needed, &needed));
    CettaRawSourceRegion region;
    assert(cetta_raw_source_scan(text, needed + 4u, 2u, &region) == CETTA_RAW_COMPLETE);
    assert(region.start == 2u && region.end == needed + 2u);
    assert(region.body_end - region.body_start == length);
    assert(!length || !memcmp(text + region.body_start, body, length));
    assert(region.fence_depth == depth);
    size_t full_end = region.end;
    for (size_t end = region.body_start; end < full_end; ++end)
        assert(cetta_raw_source_scan(text, end, 2u, &region) == CETTA_RAW_INCOMPLETE);
    free(text);
}

/* A source without a length is read no further than its region: nothing can
 * read the page that begins right behind this text. */
static void stays_inside(const char *text, CettaRawSourceStatus status, size_t end) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), length = strlen(text);
    uint8_t *pages = mmap(NULL, 2u * page, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(pages != MAP_FAILED && length <= page);
    assert(!mprotect(pages + page, page, PROT_NONE));
    uint8_t *source = pages + page - length;
    memcpy(source, text, length);
    CettaRawSourceRegion region;
    assert(cetta_raw_source_scan(source, SIZE_MAX, 0u, &region) == status);
    if (status == CETTA_RAW_COMPLETE) assert(region.end == end);
    assert(!munmap(pages, 2u * page));
}

static bool count_region(void *context,const CettaRawSourceRegion *r,CettaRawSourceStatus status) {
    size_t *count=context;
    assert(r->start<r->body_start && r->body_start<=r->body_end && r->body_end<r->end);
    assert(status==CETTA_RAW_COMPLETE);
    ++*count;return true;
}

/* Random sources of LENGTH bytes, from pieces that open, close and cut
 * strings, regions, comments, brackets and characters of several bytes. A
 * document that is read as it grows by STEP bytes is read as a scan of each of
 * its beginnings says. */
static void grows_alike(void) {
    static const char *const pieces[] = {"\"", "\\", "#", "##", "r", "r#\"", "\"#", "Expr##\"", "\"##",
        "(", ")", "[", "]", ";", "\n", " ", "word", "\xe2\x88\x80", "\xf0\x9f\x8c\xb1", "$x", "\xff"};
    uint32_t seed = 20261224u;
    for (int round = 0; round < 20000; ++round) {
        uint8_t source[64];
        size_t length = 0u;
        for (;;) {
            seed = seed * 1103515245u + 12345u;
            /* The malformed byte is rare: nothing is read behind it. */
            size_t which = (seed >> 16) % (4u * sizeof(pieces) / sizeof(*pieces));
            const char *piece = pieces[which / 4u];
            if (which / 4u == sizeof(pieces) / sizeof(*pieces) - 1u && which % 4u) piece = " ";
            if (length + strlen(piece) > sizeof(source)) break;
            memcpy(source + length, piece, strlen(piece));
            length += strlen(piece);
        }
        bool raw = round % 8;
        CettaSourceDocument document = {0};
        for (size_t n = 0u, step = 1u + (size_t)round % 5u;; n = n + step < length ? n + step : length) {
            size_t error = 1000u, expected = 2000u;
            CettaSourceDocumentStatus status =
                cetta_source_document_read(&document, source, n, raw, NULL, NULL, &error);
            assert(status == cetta_source_document_scan(source, n, raw, NULL, NULL, &expected));
            assert(error == expected);
            if (n == length || status == CETTA_SOURCE_DOCUMENT_INVALID) break;
        }
        cetta_source_document_close(&document);
    }
}

int main(void) {
    const char *cases[] = {"", "hello", "\\n\\t", "\"", "\"#", "\"###",
        "r#\"guest\"#", "\r\n  def f():\n    return \"value\"\n",
        "(guest ; ) # \" \"\"\")", "\xe2\x88\x80\xf0\x9f\x8c\xb1"};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i)
        for (size_t depth = 0; depth < 6; ++depth)
            roundtrip((const uint8_t *)cases[i], strlen(cases[i]), depth);
    const uint8_t controls[] = {'a', 0, 'b', 1, 127, '\r', '\n'};
    roundtrip(controls, sizeof(controls), 1);
    CettaRawSourceRegion region;
    const uint8_t invalid[] = {'r','#','"',0xc0,0xaf,'"','#'};
    assert(cetta_raw_source_scan(invalid, sizeof(invalid), 0, &region) == CETTA_RAW_INVALID_UTF8);
    assert(region.error_offset == 3);
    size_t count = 123;
    assert(!cetta_raw_source_render(invalid + 3, 2, 1, NULL, 0, &count));
    assert(count == 123);
    assert(!cetta_raw_source_render(NULL, 0, SIZE_MAX, NULL, 0, &count));
    assert(cetta_raw_source_scan((const uint8_t *)"r##word", 7, 0, &region) == CETTA_RAW_NOT_PRESENT);
    assert(cetta_raw_source_scan((const uint8_t *)"r#", 2, 0, &region) == CETTA_RAW_NOT_PRESENT);
    assert(cetta_raw_source_scan((const uint8_t *)"r#\"\"##", 6, 0, &region) == CETTA_RAW_COMPLETE);
    assert(region.end == 5); /* extra hash belongs to the host */
    stays_inside("word ", CETTA_RAW_NOT_PRESENT, 0u);
    stays_inside("r#)", CETTA_RAW_NOT_PRESENT, 0u);
    stays_inside("r#\"\"#", CETTA_RAW_COMPLETE, 5u);
    stays_inside("Terms##\"a\"#b\"##", CETTA_RAW_COMPLETE, 15u);
    const char *complete[] = {"(f r#\"( ] ; \\\" guest\"#)",
        "; r#\"comment\n(f \"r#\\\"quoted\")", "(f [r##\"r#\"body\"#\"##])",
        "!(f\n r#\"body\r\n\"#)", "r#\"first\"#r##\"second\"##"};
    size_t expected[]={1,0,1,1,2};
    for(size_t i=0;i<sizeof(complete)/sizeof(*complete);i++) {
        size_t found=0,error=0;
        assert(cetta_source_document_scan((const uint8_t *)complete[i],strlen(complete[i]),true,
            count_region,&found,&error)==CETTA_SOURCE_DOCUMENT_COMPLETE);
        assert(found==expected[i]);
    }
    const char *unfinished[]={"(f r#\"body", "(f r##\"wrong\"#)","(f", "\"text\\"};
    for(size_t i=0;i<sizeof(unfinished)/sizeof(*unfinished);i++) {
        size_t error=0;
        assert(cetta_source_document_scan((const uint8_t *)unfinished[i],strlen(unfinished[i]),true,
            NULL,NULL,&error)==CETTA_SOURCE_DOCUMENT_INCOMPLETE);
    }
    const char *bad[]={")", "([)]", "(f]\n"};
    for(size_t i=0;i<sizeof(bad)/sizeof(*bad);i++) {
        size_t error=0;
        assert(cetta_source_document_scan((const uint8_t *)bad[i],strlen(bad[i]),true,
            NULL,NULL,&error)==CETTA_SOURCE_DOCUMENT_INVALID);
    }
    grows_alike();
    return 0;
}
