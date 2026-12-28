/* Pack tab-separated symbol records into a CETTASF1 space. The record
 * order, duplicate rows and empty fields are significant. */
#define _POSIX_C_SOURCE 200809L
#include "flat_rows.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static bool order_arg(const char *arg, CettaSpaceFileOrder *order, uint32_t *cols) {
    uint32_t n = 0;
    for (;;) {
        if (n == CETTA_SPACE_FILE_MAX_ORDER_WIDTH || *arg < '0' || *arg > '9') return false;
        uint64_t k = 0;
        do {
            k = 10 * k + (*arg++ - '0');
            if (k > UINT32_MAX) return false;
        } while (*arg >= '0' && *arg <= '9');
        for (uint32_t j = 0; j < n; ++j) if (cols[j] == k) return false;
        cols[n++] = (uint32_t)k;
        if (!*arg) break;
        if (*arg++ != ',') return false;
    }
    *order = (CettaSpaceFileOrder){cols,n};
    return true;
}

static int compare_keys(const void *p, const void *q) {
    CettaActBytes a = ((const CettaActItem *)p)->key;
    CettaActBytes b = ((const CettaActItem *)q)->key;
    int order = memcmp(a.data, b.data, a.size < b.size ? a.size : b.size);
    return order ? order : (a.size > b.size) - (a.size < b.size);
}

static bool mork_set(const char *path, const CettaSpaceFileFact *facts, size_t n) {
    CettaActItem *items = calloc(n, sizeof(*items));
    if (n && !items) return false;
    bool ok = false;
    unsigned char *image = NULL;
    size_t size = 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned char key[CETTA_MORK_ROW_BYTES];
        size_t length;
        if (!cetta_mork_record(facts[i].fields, facts[i].arity, key, &length)) {
            fputs("a MORK row needs at most 63 short symbol fields\n", stderr);
            goto done;
        }
        unsigned char *owned = malloc(length);
        if (!owned) goto done;
        memcpy(owned, key, length);
        items[i].key = (CettaActBytes){owned, length};
    }
    if (n > 1) qsort(items, n, sizeof(*items), compare_keys);
    for (size_t i = 1; i < n; ++i) {
        if (!compare_keys(items + i - 1, items + i)) {
            fputs("duplicate fact in MORK set\n", stderr);
            goto done;
        }
    }
    ok = cetta_act_build(items, n, &image, &size) == CETTA_ACT_OK &&
         cetta_act_publish(path, (CettaActBytes){image,size}) == CETTA_ACT_OK;
done:
    for (size_t i = 0; i < n; ++i) free((void *)items[i].key.data);
    free(items);
    free(image);
    return ok;
}

static bool pack(const char *path, const CettaSpaceFileOrder *orders, size_t count, bool mork) {
    CettaSpaceFileFact *facts = NULL;
    CettaSpaceFileField *fields = NULL;
    size_t rows = 0, cap = 0, used = 0, allocated = 0;
    char *line = NULL;
    bool ok = false;
    for (;;) {
        size_t size = 0;
        ssize_t got = getline(&line, &size, stdin);
        if (got < 0) break;
        size_t len = (size_t)got;
        if (len && line[len-1] == '\n') {
            --len;
            if (len && line[len-1] == '\r') --len;
        }
        if (len > UINT32_MAX) goto done;
        if (rows == cap) {
            if (cap > SIZE_MAX / 2 / sizeof(*facts)) goto done;
            cap = cap ? 2 * cap : 64;
            CettaSpaceFileFact *grown = realloc(facts, cap * sizeof(*facts));
            if (!grown) goto done;
            facts = grown;
        }
        size_t start = used;
        size_t pos = 0;
        for (size_t i = 0; i <= len; ++i) {
            if (i != len && line[i] != '\t') continue;
            if (used == allocated) {
                if (allocated > SIZE_MAX / 2 / sizeof(*fields)) goto done;
                allocated = allocated ? 2 * allocated : 256;
                CettaSpaceFileField *grown = realloc(fields, allocated * sizeof(*fields));
                if (!grown) goto done;
                fields = grown;
            }
            fields[used++] = (CettaSpaceFileField){line + pos, (uint32_t)(i - pos)};
            pos = i + 1;
        }
        if (used - start > UINT32_MAX) goto done;
        facts[rows++].arity = (uint32_t)(used - start);
        line = NULL;
    }
    if (feof(stdin) && !ferror(stdin)) {
        size_t offset = 0;
        for (size_t i = 0; i < rows; ++i) {
            facts[i].fields = fields + offset;
            offset += facts[i].arity;
        }
        ok = mork ? mork_set(path, facts, rows)
                  : cetta_space_file_write_ordered(path, facts, rows, orders, count);
    }
done:
    free(line);
    for (size_t i = 0, j = 0; i < rows; ++i) {
        free((void *)fields[j].bytes);
        j += facts[i].arity;
    }
    free(fields);
    free(facts);
    return ok;
}

int main(int argc, char **argv) {
    bool mork = argc > 1 && !strcmp(argv[1], "--mork-set");
    if (mork) { --argc; ++argv; }
    if (argc < 2 || (mork && argc != 2)) {
        fputs("usage: cetta-pack-space OUTPUT [0 0,1 ...] < rows.tsv\n       cetta-pack-space --mork-set OUTPUT < rows.tsv\n", stderr);
        return 2;
    }
    size_t n = (size_t)argc - 2;
    uint32_t (*cols)[CETTA_SPACE_FILE_MAX_ORDER_WIDTH] = calloc(n, sizeof(*cols));
    CettaSpaceFileOrder *orders = calloc(n, sizeof(*orders));
    int status = 1;
    if (n && (!cols || !orders)) goto done;
    for (size_t i = 0; i < n; ++i) {
        if (!order_arg(argv[i+2], orders + i, cols[i])) {
            fputs("invalid column order\n", stderr);
            status = 2;
            goto done;
        }
    }
    if (pack(argv[1], orders, n, mork)) status = 0;
done:
    free(orders);
    free(cols);
    if (status == 1) fputs("could not pack symbol records\n", stderr);
    return status;
}
