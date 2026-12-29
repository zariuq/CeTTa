/* The space file's laws, executed (Mettapedia.Machines.SpaceFileLaws):
 * reading a file back gives the facts it was written from, in order and
 * multiplicity; a lookup on a first symbol through the side reads exactly
 * the facts a scan selects, and reads no other record; a symbol the
 * dictionary lacks answers nothing and reads no record.  Malformed files
 * are refused when opened. */
#define _POSIX_C_SOURCE 200809L
#include "space_file.h"
#include "native/mam/cetta_mam_order.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static uint64_t rng_state = 0x9e3779b97f4a7c15ull;

static uint64_t rng(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static int failures = 0;

static void fail(const char *what) {
    fprintf(stderr, "FAIL: %s\n", what);
    failures++;
}

/* Symbols of the generated facts: the empty one, one holding a zero byte,
 * and short ASCII ones that share prefixes. */
enum { ALPHABET = 24, MAX_ARITY = 4 };
static char alphabet_bytes[ALPHABET][8];
static uint32_t alphabet_length[ALPHABET];

static void make_alphabet(void) {
    alphabet_length[0] = 0u;
    alphabet_bytes[1][0] = 'z';
    alphabet_bytes[1][1] = '\0';
    alphabet_bytes[1][2] = 'z';
    alphabet_length[1] = 3u;
    for (int index = 2; index < ALPHABET; index++) {
        uint32_t length = 1u + (uint32_t)(index % 4);
        for (uint32_t at = 0u; at < length; at++)
            alphabet_bytes[index][at] = (char)('a' + (index + (int)at) % 5);
        alphabet_length[index] = length;
    }
}

static bool field_equal(CettaSpaceFileField a, const char *bytes, uint32_t length) {
    return a.length == length && (!length || memcmp(a.bytes, bytes, length) == 0);
}

static void temp_path(char *path, size_t size) {
    const char *dir = getenv("TMPDIR");
    snprintf(path, size, "%s/cetta-space-file-XXXXXX", dir && dir[0] ? dir : "/tmp");
    int fd = mkstemp(path);
    if (fd >= 0)
        close(fd);
}

static void check_round(int round) {
    size_t count = (size_t)(rng() % 400u);
    if (round == 0)
        count = 0u;
    CettaSpaceFileFact *facts = calloc(count ? count : 1u, sizeof(*facts));
    CettaSpaceFileField *fields = calloc((count ? count : 1u) * MAX_ARITY, sizeof(*fields));
    uint32_t *symbols = calloc((count ? count : 1u) * MAX_ARITY, sizeof(*symbols));
    for (size_t index = 0u; index < count; index++) {
        uint32_t arity = (uint32_t)(rng() % (MAX_ARITY + 1u));
        for (uint32_t field = 0u; field < arity; field++) {
            uint32_t symbol = (uint32_t)(rng() % ALPHABET);
            symbols[index * MAX_ARITY + field] = symbol;
            fields[index * MAX_ARITY + field] = (CettaSpaceFileField){
                alphabet_bytes[symbol], alphabet_length[symbol]};
        }
        facts[index] = (CettaSpaceFileFact){fields + index * MAX_ARITY, arity};
    }
    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write(path, facts, count)) {
        fail("a file is written");
        goto done;
    }
    const char *error = NULL;
    CettaSpaceFile *file = cetta_space_file_open(path, &error);
    if (!file) {
        fprintf(stderr, "open: %s\n", error ? error : "?");
        fail("a written file opens");
        goto done;
    }
    /* Reading back gives the facts, in order and multiplicity. */
    if (cetta_space_file_fact_count(file) != count)
        fail("the file holds as many facts as were written");
    for (size_t index = 0u; index < count; index++) {
        CettaSpaceFileField read[MAX_ARITY];
        uint32_t arity = 0u;
        if (!cetta_space_file_fact(file, index, read, MAX_ARITY, &arity) ||
            arity != facts[index].arity) {
            fail("a fact reads back with its arity");
            break;
        }
        for (uint32_t field = 0u; field < arity; field++) {
            uint32_t symbol = symbols[index * MAX_ARITY + field];
            if (!field_equal(read[field], alphabet_bytes[symbol], alphabet_length[symbol])) {
                fail("a fact reads back with its symbols");
                break;
            }
        }
    }
    /* Lookups: every alphabet symbol and two the facts never use. */
    unsigned char *selected = calloc(count ? count : 1u, 1u);
    for (int key = -2; key < ALPHABET; key++) {
        const char *key_bytes = key >= 0 ? alphabet_bytes[key] : key == -1 ? "absent" : "zz\0";
        uint32_t key_length = key >= 0 ? alphabet_length[key] : key == -1 ? 6u : 3u;
        bool used = false;
        for (size_t index = 0u; index < count; index++) {
            selected[index] = facts[index].arity > 0u &&
                field_equal(facts[index].fields[0], key_bytes, key_length);
            if (facts[index].arity)
                for (uint32_t field = 0u; field < facts[index].arity; field++)
                    used = used || field_equal(facts[index].fields[field], key_bytes, key_length);
        }
        CettaSpaceFileReadObserver obs = {0u};
        CettaSpaceFileCursor cursor;
        bool found = cetta_space_file_seek(file, key_bytes, key_length, &cursor);
        if (found != used)
            fail("a seek finds exactly the symbols the dictionary holds");
        if (obs.records_read != 0u)
            fail("a seek reads no record");
        uint64_t fact, run = 0u;
        while (cetta_space_file_cursor_next(&cursor, &fact)) {
            run++;
            if (fact >= count || !selected[fact]) {
                fail("a lookup reads only facts with that first symbol");
                break;
            }
            selected[fact] = 2u;
            CettaSpaceFileField first;
            uint32_t arity;
            CettaSpaceFileField read[MAX_ARITY];
            if (!cetta_space_file_fact_observed(file, fact, read, MAX_ARITY, &arity, &obs) || arity == 0u) {
                fail("a looked-up fact reads back");
                break;
            }
            first = read[0];
            if (!field_equal(first, key_bytes, key_length))
                fail("a looked-up fact starts with the key");
        }
        for (size_t index = 0u; index < count; index++)
            if (selected[index] == 1u) {
                fail("a lookup reads every fact with that first symbol");
                break;
            }
        if (obs.records_read != run)
            fail("a lookup reads only the records it answers");
        if (!used && run != 0u)
            fail("an absent symbol answers nothing");
    }
    free(selected);
    cetta_space_file_close(file);
done:
    unlink(path);
    free(facts);
    free(fields);
    free(symbols);
}

static bool fact_equal(const CettaSpaceFileFact *a, const CettaSpaceFileFact *b) {
    if (a->arity != b->arity)
        return false;
    for (uint32_t field = 0u; field < a->arity; field++)
        if (!field_equal(a->fields[field], b->fields[field].bytes, b->fields[field].length))
            return false;
    return true;
}

static void random_facts(CettaSpaceFileFact *facts, CettaSpaceFileField *fields,
                         size_t count) {
    for (size_t index = 0u; index < count; index++) {
        uint32_t arity = (uint32_t)(rng() % (MAX_ARITY + 1u));
        for (uint32_t field = 0u; field < arity; field++) {
            uint32_t symbol = (uint32_t)(rng() % ALPHABET);
            fields[index * MAX_ARITY + field] = (CettaSpaceFileField){
                alphabet_bytes[symbol], alphabet_length[symbol]};
        }
        facts[index] = (CettaSpaceFileFact){fields + index * MAX_ARITY, arity};
    }
}

/* Compaction keeps the space's facts: the file's facts no tombstone hides,
 * in order, then the added ones; and every lookup answers as a scan of
 * them (SpaceFileOverlay.compact_same_bag, renumber_reads_back). */
static void check_compaction(void) {
    size_t count = (size_t)(rng() % 200u);
    size_t added_count = (size_t)(rng() % 40u);
    size_t tomb_count = (size_t)(rng() % 12u);
    CettaSpaceFileFact *facts = calloc(count + 1u, sizeof(*facts));
    CettaSpaceFileField *fields = calloc((count + 1u) * MAX_ARITY, sizeof(*fields));
    CettaSpaceFileFact *added = calloc(added_count + 1u, sizeof(*added));
    CettaSpaceFileField *added_fields = calloc((added_count + 1u) * MAX_ARITY, sizeof(*added_fields));
    CettaSpaceFileFact *tombs = calloc(tomb_count + 1u, sizeof(*tombs));
    CettaSpaceFileField *tomb_fields = calloc((tomb_count + 1u) * MAX_ARITY, sizeof(*tomb_fields));
    random_facts(facts, fields, count);
    random_facts(added, added_fields, added_count);
    random_facts(tombs, tomb_fields, tomb_count);
    /* Half the tombstones name a fact the file holds. */
    for (size_t index = 0u; count && index < tomb_count; index += 2u)
        tombs[index] = facts[rng() % count];
    char path[256], compacted[256];
    temp_path(path, sizeof(path));
    temp_path(compacted, sizeof(compacted));
    CettaSpaceFile *file = NULL, *result = NULL;
    if (!cetta_space_file_write(path, facts, count) ||
        !(file = cetta_space_file_open(path, NULL))) {
        fail("a file for compaction is written and opened");
        goto done;
    }
    if (!cetta_space_file_compact(file, added, added_count, tombs, tomb_count, compacted) ||
        !(result = cetta_space_file_open(compacted, NULL))) {
        fail("a compacted file is written and opened");
        goto done;
    }
    /* The expected facts. */
    CettaSpaceFileFact *expected = calloc(count + added_count + 1u, sizeof(*expected));
    size_t expected_count = 0u;
    for (size_t index = 0u; index < count; index++) {
        bool gone = false;
        for (size_t tomb = 0u; tomb < tomb_count && !gone; tomb++)
            gone = fact_equal(&facts[index], &tombs[tomb]);
        if (!gone)
            expected[expected_count++] = facts[index];
    }
    for (size_t index = 0u; index < added_count; index++)
        expected[expected_count++] = added[index];
    if (cetta_space_file_fact_count(result) != expected_count)
        fail("compaction keeps as many facts as the space holds");
    for (size_t index = 0u; index < expected_count && index < cetta_space_file_fact_count(result); index++) {
        CettaSpaceFileField read[MAX_ARITY];
        uint32_t arity = 0u;
        CettaSpaceFileFact got = {read, 0u};
        if (!cetta_space_file_fact(result, index, read, MAX_ARITY, &arity)) {
            fail("a compacted fact reads back");
            break;
        }
        got.arity = arity;
        if (!fact_equal(&got, &expected[index])) {
            fail("compaction keeps the facts in order");
            break;
        }
    }
    for (int key = 0; key < ALPHABET; key++) {
        size_t want = 0u, run = 0u;
        for (size_t index = 0u; index < expected_count; index++)
            want += expected[index].arity > 0u &&
                field_equal(expected[index].fields[0], alphabet_bytes[key], alphabet_length[key]);
        CettaSpaceFileCursor cursor;
        uint64_t fact;
        cetta_space_file_seek(result, alphabet_bytes[key], alphabet_length[key], &cursor);
        while (cetta_space_file_cursor_next(&cursor, &fact))
            run++;
        if (run != want) {
            fail("a lookup in the compacted file answers as a scan");
            break;
        }
    }
    free(expected);
done:
    cetta_space_file_close(file);
    cetta_space_file_close(result);
    unlink(path);
    unlink(compacted);
    free(facts); free(fields); free(added); free(added_fields); free(tombs); free(tomb_fields);
}

/* A small file's bytes, for the negative controls. */
static unsigned char *small_file(size_t *size_out) {
    static CettaSpaceFileField ab[2] = {{"a", 1u}, {"b", 1u}};
    static CettaSpaceFileField bc[2] = {{"b", 1u}, {"c", 1u}};
    static CettaSpaceFileField ac[2] = {{"a", 1u}, {"c", 1u}};
    CettaSpaceFileFact facts[3] = {{ab, 2u}, {bc, 2u}, {ac, 2u}};
    char path[256];
    temp_path(path, sizeof(path));
    unsigned char *bytes = NULL;
    if (cetta_space_file_write(path, facts, 3u)) {
        FILE *stream = fopen(path, "rb");
        if (stream) {
            fseek(stream, 0, SEEK_END);
            long size = ftell(stream);
            fseek(stream, 0, SEEK_SET);
            bytes = malloc((size_t)size);
            if (bytes && fread(bytes, 1u, (size_t)size, stream) == (size_t)size)
                *size_out = (size_t)size;
            else {
                free(bytes);
                bytes = NULL;
            }
            fclose(stream);
        }
    }
    unlink(path);
    return bytes;
}

static uint64_t header_u64(const unsigned char *bytes, size_t at) {
    uint64_t value;
    memcpy(&value, bytes + at, sizeof(value));
    return value;
}

static void put_u64(unsigned char *bytes, size_t at, uint64_t value) {
    memcpy(bytes + at, &value, sizeof(value));
}

static void expect_refused(const unsigned char *bytes, size_t size, const char *what) {
    char path[256];
    temp_path(path, sizeof(path));
    FILE *stream = fopen(path, "wb");
    if (!stream || fwrite(bytes, 1u, size, stream) != size) {
        fail("a control is written");
        if (stream)
            fclose(stream);
        unlink(path);
        return;
    }
    fclose(stream);
    CettaSpaceFile *file = cetta_space_file_open(path, NULL);
    if (file) {
        fprintf(stderr, "accepted: %s\n", what);
        fail("a malformed file is refused");
        cetta_space_file_close(file);
    }
    unlink(path);
}

static void check_controls(void) {
    size_t size = 0u;
    unsigned char *good = small_file(&size);
    if (!good) {
        fail("the control file is written");
        return;
    }
    unsigned char *bad = malloc(size);
    uint64_t dict_bytes_off = header_u64(good, 64);
    uint64_t rec_bytes_off = header_u64(good, 80);
    uint64_t order_cols_off = header_u64(good, 96);
    uint64_t order_data_off = header_u64(good, 104);
    /* For 3 facts with width=1 and key_width=4: raw keys = 12 bytes, padded to 16. */
    uint64_t order_keys_off = order_data_off;
    uint64_t order_facts_off = order_data_off + 16u;

    expect_refused(good, size - 1u, "truncated");
    memcpy(bad, good, size); bad[0] = 'X';
    expect_refused(bad, size, "magic");
    memcpy(bad, good, size); bad[8] = 2u;
    expect_refused(bad, size, "version");
    memcpy(bad, good, size); bad[16] = 1u;
    expect_refused(bad, size, "flags");
    memcpy(bad, good, size); put_u64(bad, 32, UINT64_MAX / 4u);
    expect_refused(bad, size, "fact count");
    memcpy(bad, good, size); put_u64(bad, 48, 3u);
    expect_refused(bad, size, "key width");
    memcpy(bad, good, size);
    { unsigned char swap = bad[dict_bytes_off]; bad[dict_bytes_off] = bad[dict_bytes_off + 1u]; bad[dict_bytes_off + 1u] = swap; }
    expect_refused(bad, size, "dictionary order");
    memcpy(bad, good, size); bad[rec_bytes_off + 1u] = 0x05u;
    expect_refused(bad, size, "record position");
    memcpy(bad, good, size); put_u64(bad, order_facts_off + 8u, header_u64(good, order_facts_off));
    expect_refused(bad, size, "order duplicate fact_id permutation");
    memcpy(bad, good, size); bad[order_keys_off] = 3u;
    expect_refused(bad, size, "order key");
    /* Duplicate column inside a width-2 order header is refused even by open_view. */
    {
        static CettaSpaceFileField ab[2] = {{"a", 1u}, {"b", 1u}};
        CettaSpaceFileFact one[1] = {{ab, 2u}};
        uint32_t cols2[2] = {0u, 1u};
        CettaSpaceFileOrder ord2[1] = {{cols2, 2u}};
        char p2[256];
        temp_path(p2, sizeof(p2));
        if (cetta_space_file_write_ordered(p2, one, 1u, ord2, 1u)) {
            FILE *s = fopen(p2, "rb");
            if (s) {
                fseek(s, 0, SEEK_END);
                long sz2 = ftell(s);
                fseek(s, 0, SEEK_SET);
                unsigned char *b2 = malloc((size_t)sz2);
                if (b2 && fread(b2, 1u, (size_t)sz2, s) == (size_t)sz2) {
                    uint64_t ocols = header_u64(b2, 96);
                    /* Set col[1] = col[0] = 0 -> duplicate column. */
                    memset(b2 + ocols + 4u, 0, 4u);
                    expect_refused(b2, (size_t)sz2, "duplicate order column");
                }
                free(b2);
                fclose(s);
            }
        }
        unlink(p2);
    }
    (void)order_cols_off;

    /* The unmodified control still opens and validates. */
    char path[256];
    temp_path(path, sizeof(path));
    FILE *stream = fopen(path, "wb");
    if (stream) {
        fwrite(good, 1u, size, stream);
        fclose(stream);
        CettaSpaceFile *file = cetta_space_file_open(path, NULL);
        if (!file || !cetta_space_file_is_validated(file))
            fail("the unmodified control opens validated");
        cetta_space_file_close(file);
    }
    unlink(path);
    free(bad);
    free(good);
}

static void check_duplicates_and_places(void) {
    static CettaSpaceFileField f0[3] = {{"rel", 3u}, {"a", 1u}, {"b", 1u}};
    static CettaSpaceFileField f1[3] = {{"rel", 3u}, {"a", 1u}, {"c", 1u}};
    static CettaSpaceFileField f2[3] = {{"rel", 3u}, {"a", 1u}, {"b", 1u}};
    static CettaSpaceFileField f3[3] = {{"rel", 3u}, {"x", 1u}, {"b", 1u}};
    static CettaSpaceFileField f4[3] = {{"rel", 3u}, {"a", 1u}, {"b", 1u}};
    CettaSpaceFileFact facts[5] = {
        {f0, 3u}, {f1, 3u}, {f2, 3u}, {f3, 3u}, {f4, 3u}
    };
    uint32_t o0[1] = {0u};
    uint32_t o01[2] = {0u, 1u};
    uint32_t o02[2] = {0u, 2u};
    uint32_t o012[3] = {0u, 1u, 2u};
    CettaSpaceFileOrder orders[4] = {
        {o0, 1u}, {o01, 2u}, {o02, 2u}, {o012, 3u}
    };

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, facts, 5u, orders, 4u)) {
        fail("duplicate multi-order file written");
        unlink(path);
        return;
    }
    const char *err = NULL;
    CettaSpaceFile *file = cetta_space_file_open(path, &err);
    if (!file || cetta_space_file_order_count(file) != 4u) {
        fail("duplicate multi-order file opens");
        cetta_space_file_close(file);
        unlink(path);
        return;
    }

    /* Full-width [0,1,2] seek for duplicate (rel a b) yields distinct fact IDs 0, 2, 4 in order. */
    CettaSpaceFileField pfx[3] = {{"rel", 3u}, {"a", 1u}, {"b", 1u}};
    CettaSpaceFileCursor cur;
    uint64_t count = 0u;
    if (!cetta_space_file_seek_prefix(file, 3u, pfx, 3u, &cur) ||
        !cetta_space_file_cursor_fact_ordered(&cur) ||
        !cetta_space_file_cursor_validated_remaining(&cur, &count) ||
        count != 3u)
        fail("duplicate seek finds 3 exact-ordered physical fact IDs");

    uint64_t expected_ids[3] = {0u, 2u, 4u};
    for (size_t i = 0u; i < 3u; i++) {
        CettaMamPlace place;
        if (!cetta_space_file_cursor_next_place(&cur, &place) ||
            place.context != 0u || place.syntax != expected_ids[i]) {
            fail("duplicate place syntax matches distinct physical fact_id");
            break;
        }
        uint32_t arity = 0u;
        CettaSpaceFileField fld = {NULL, 0u};
        if (!cetta_space_file_place_arity(file, place, &arity) || arity != 3u ||
            !cetta_space_file_place_field(file, place, 2u, &fld) ||
            !field_equal(fld, "b", 1u)) {
            fail("place accessors inspect borrowed fields");
            break;
        }
    }
    CettaMamPlace extra;
    if (cetta_space_file_cursor_next_place(&cur, &extra))
        fail("duplicate cursor ends after 3 copies");

    /* Invalid place contexts and out-of-range indices are rejected. */
    uint32_t dummy_arity = 0u;
    CettaSpaceFileField dummy_field = {NULL, 0u};
    CettaMamPlace bad_ctx = {.syntax = 0u, .context = 1u};
    CettaMamPlace bad_id = {.syntax = 5u, .context = 0u};
    if (cetta_space_file_place_arity(file, bad_ctx, &dummy_arity) ||
        cetta_space_file_place_field(file, bad_ctx, 0u, &dummy_field) ||
        cetta_space_file_place_arity(file, bad_id, &dummy_arity) ||
        cetta_space_file_place_field(file, cetta_space_file_place(0u), 3u, &dummy_field))
        fail("invalid place context/index rejected");

    /* Corrupted duplicate physical fact ID inside order_facts is rejected by
     * validate() AND caught on open_view() cursor iteration. */
    FILE *s = fopen(path, "rb");
    if (s) {
        fseek(s, 0, SEEK_END);
        long sz = ftell(s);
        fseek(s, 0, SEEK_SET);
        unsigned char *buf = malloc((size_t)sz);
        if (buf && fread(buf, 1u, (size_t)sz, s) == (size_t)sz) {
            /* Corrupt order 3 ([0,1,2]) facts: replace entry 1 (fact 2) with duplicate fact 0. */
            uint64_t odata = header_u64(buf, 104);
            /* Offset to order 3 facts:
             * order 0 ([0]): keys=align8(5*1*4)=24, facts=40 -> 64
             * order 1 ([0,1]): keys=align8(5*2*4)=40, facts=40 -> 80
             * order 2 ([0,2]): keys=align8(5*2*4)=40, facts=40 -> 80
             * order 3 ([0,1,2]): keys=align8(5*3*4)=64, facts at +288. */
            uint64_t o3_facts = odata + 64u + 80u + 80u + 64u;
            put_u64(buf, (size_t)(o3_facts + 8u), header_u64(buf, (size_t)o3_facts));
            char bad_path[256];
            temp_path(bad_path, sizeof(bad_path));
            FILE *w = fopen(bad_path, "wb");
            if (w) {
                fwrite(buf, 1u, (size_t)sz, w);
                fclose(w);
                if (cetta_space_file_open(bad_path, NULL) != NULL)
                    fail("open refuses duplicate fact_id in order");
                CettaSpaceFile *view = cetta_space_file_open_view(bad_path, NULL);
                if (!view) {
                    fail("open_view opens structurally bounded header");
                } else {
                    if (cetta_space_file_validate(view, NULL))
                        fail("validate refuses duplicate fact_id in order");
                    CettaSpaceFileCursor vcur;
                    if (cetta_space_file_seek_prefix(view, 3u, pfx, 3u, &vcur)) {
                        uint64_t id = 0u;
                        bool first_ok = cetta_space_file_cursor_next(&vcur, &id);
                        bool second_ok = cetta_space_file_cursor_next(&vcur, &id);
                        if (!first_ok || second_ok || !cetta_space_file_cursor_corrupt(&vcur))
                            fail("open_view catches duplicate fact_id via monotonic guard");
                    }
                    cetta_space_file_close(view);
                }
            }
            unlink(bad_path);
        }
        free(buf);
        fclose(s);
    }

    cetta_space_file_close(file);
    unlink(path);
}

static void check_partial_prefix_source_order(void) {
    /* Source order has col 2 values z, m, b, z, a (disagreeing with lex order a, b, m, z, z)
     * plus variable-arity (edge) vs (edge a) where "a" is symbol 0 (code 1 vs absent 0). */
    static CettaSpaceFileField f0[3] = {{"edge", 4u}, {"a", 1u}, {"z", 1u}};
    static CettaSpaceFileField f1[3] = {{"edge", 4u}, {"a", 1u}, {"m", 1u}};
    static CettaSpaceFileField f2[3] = {{"edge", 4u}, {"a", 1u}, {"b", 1u}};
    static CettaSpaceFileField f3[3] = {{"edge", 4u}, {"a", 1u}, {"z", 1u}};
    static CettaSpaceFileField f4[3] = {{"edge", 4u}, {"a", 1u}, {"a", 1u}};
    static CettaSpaceFileField f5[1] = {{"edge", 4u}};
    CettaSpaceFileFact facts[6] = {
        {f0, 3u}, {f1, 3u}, {f2, 3u}, {f3, 3u}, {f4, 3u}, {f5, 1u}
    };
    uint32_t o012[3] = {0u, 1u, 2u};
    uint32_t o01[2] = {0u, 1u};
    uint32_t o02[2] = {0u, 2u};
    CettaSpaceFileOrder orders[3] = {{o012, 3u}, {o01, 2u}, {o02, 2u}};

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, facts, 6u, orders, 3u)) {
        fail("partial-prefix order file written");
        unlink(path);
        return;
    }
    CettaSpaceFile *file = cetta_space_file_open(path, NULL);
    if (!file) {
        fail("partial-prefix order file opens");
        unlink(path);
        return;
    }

    /* 1. Partial prefix [0,1] on wider order 0 ([0,1,2]) MUST report fact_ordered == false
     *    and yields [4, 2, 1, 0, 3] (col 2 order), NOT source order [0, 1, 2, 3, 4]. */
    CettaSpaceFileField pfx01[2] = {{"edge", 4u}, {"a", 1u}};
    CettaSpaceFileCursor cur;
    if (!cetta_space_file_seek_prefix(file, 0u, pfx01, 2u, &cur) ||
        cetta_space_file_cursor_fact_ordered(&cur))
        fail("partial prefix on [0,1,2] reports fact_ordered == false");

    uint64_t got_partial[8];
    size_t n_partial = 0u;
    uint64_t fid = 0u;
    while (cetta_space_file_cursor_next(&cur, &fid) && n_partial < 8u)
        got_partial[n_partial++] = fid;
    uint64_t want_partial[5] = {4u, 2u, 1u, 0u, 3u};
    if (n_partial != 5u || memcmp(got_partial, want_partial, sizeof(want_partial)) != 0)
        fail("partial prefix on [0,1,2] yields secondary-key order (excluding arity-1 fact 5)");

    /* collect_ordered sorts only the K=5 hits into source order [0,1,2,3,4]. */
    if (!cetta_space_file_seek_prefix(file, 0u, pfx01, 2u, &cur))
        fail("re-seek partial prefix");
    uint64_t sorted_hits[8];
    size_t n_sorted = 0u;
    uint64_t want_source[5] = {0u, 1u, 2u, 3u, 4u};
    if (!cetta_space_file_cursor_collect_ordered(&cur, sorted_hits, 8u, &n_sorted) ||
        n_sorted != 5u || memcmp(sorted_hits, want_source, sizeof(want_source)) != 0)
        fail("collect_ordered restores exact source occurrence order");

    /* 2. find_order prefers exact-width order 1 ([0,1]) with fact_ordered == true,
     *    streaming [0,1,2,3,4] directly without sorting! */
    uint64_t chosen = 99u;
    bool exact_ord = false;
    if (!cetta_space_file_find_order(file, o01, 2u, &chosen, &exact_ord) ||
        chosen != 1u || !exact_ord)
        fail("find_order selects exact-width [0,1] order");
    if (!cetta_space_file_seek_prefix(file, chosen, pfx01, 2u, &cur) ||
        !cetta_space_file_cursor_fact_ordered(&cur))
        fail("exact-width [0,1] seek reports fact_ordered == true");
    if (!cetta_space_file_cursor_collect_ordered(&cur, sorted_hits, 8u, &n_sorted) ||
        n_sorted != 5u || memcmp(sorted_hits, want_source, sizeof(want_source)) != 0)
        fail("exact-width [0,1] streams source order directly");

    /* 3. Non-contiguous [0,2] order finds (edge $x z) -> [0, 3] in source order. */
    CettaSpaceFileField pfx02[2] = {{"edge", 4u}, {"z", 1u}};
    if (!cetta_space_file_find_order(file, o02, 2u, &chosen, &exact_ord) ||
        chosen != 2u || !exact_ord)
        fail("find_order selects exact-width [0,2] order");
    if (!cetta_space_file_seek_prefix(file, chosen, pfx02, 2u, &cur) ||
        !cetta_space_file_cursor_fact_ordered(&cur))
        fail("exact-width [0,2] seek reports fact_ordered == true");
    uint64_t want_z[2] = {0u, 3u};
    if (!cetta_space_file_cursor_collect_ordered(&cur, sorted_hits, 8u, &n_sorted) ||
        n_sorted != 2u || memcmp(sorted_hits, want_z, sizeof(want_z)) != 0)
        fail("exact-width [0,2] yields [0, 3] in source order");

    cetta_space_file_close(file);
    unlink(path);
}

static void check_absent_and_malformed_elision(void) {
    static CettaSpaceFileField f0[3] = {{"edge", 4u}, {"alpha", 5u}, {"v0", 2u}};
    static CettaSpaceFileField f1[3] = {{"edge", 4u}, {"beta", 4u}, {"v1", 2u}};
    static CettaSpaceFileField f2[3] = {{"edge", 4u}, {"gamma", 5u}, {"v2", 2u}};
    CettaSpaceFileFact facts[3] = {{f0, 3u}, {f1, 3u}, {f2, 3u}};
    uint32_t o01[2] = {0u, 1u};
    CettaSpaceFileOrder ord[1] = {{o01, 2u}};

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, facts, 3u, ord, 1u)) {
        fail("elision test file written");
        unlink(path);
        return;
    }

    /* Absent member & validation discipline on genuine file. */
    CettaSpaceFile *valid = cetta_space_file_open(path, NULL);
    CettaSpaceFile *view = cetta_space_file_open_view(path, NULL);
    if (!valid || !view || !cetta_space_file_is_validated(valid) ||
        cetta_space_file_is_validated(view)) {
        fail("open vs open_view validation flag");
        cetta_space_file_close(valid);
        cetta_space_file_close(view);
        unlink(path);
        return;
    }

    CettaSpaceFileField present[2] = {{"edge", 4u}, {"beta", 4u}};
    CettaSpaceFileField absent[2] = {{"edge", 4u}, {"missing", 7u}};
    CettaSpaceFileField empty_pair[2] = {{"edge", 4u}, {"v1", 2u}}; /* both in dict, no match in col1 */
    uint64_t cnt = 999u;

    /* Validated open gives authoritative counts (including 0 for absent/empty, 1 for unique). */
    if (!cetta_space_file_prefix_count_validated(valid, 0u, absent, 2u, &cnt) || cnt != 0u ||
        !cetta_space_file_prefix_count_validated(valid, 0u, empty_pair, 2u, &cnt) || cnt != 0u ||
        !cetta_space_file_prefix_count_validated(valid, 0u, present, 2u, &cnt) || cnt != 1u)
        fail("validated prefix_count gives authoritative 0/0/1");

    /* Header-only view MUST refuse authoritative absence/count/unique! */
    CettaSpaceFileCursor vcur;
    if (cetta_space_file_prefix_count_validated(view, 0u, absent, 2u, &cnt) ||
        cetta_space_file_prefix_count_validated(view, 0u, present, 2u, &cnt) ||
        !cetta_space_file_seek_prefix(view, 0u, present, 2u, &vcur) ||
        cetta_space_file_cursor_validated_remaining(&vcur, &cnt))
        fail("header-only view refuses authoritative absence/count/unique");

    /* Absent member on view returns false with zero corruption. */
    if (cetta_space_file_seek_prefix(view, 0u, absent, 2u, &vcur) ||
        cetta_space_file_cursor_corrupt(&vcur))
        fail("absent member seek returns false cleanly on view");

    /* Explicit validate() upgrades view to validated. */
    const char *err = NULL;
    if (!cetta_space_file_validate(view, &err) || !cetta_space_file_is_validated(view) ||
        !cetta_space_file_prefix_count_validated(view, 0u, present, 2u, &cnt) || cnt != 1u)
        fail("explicit validate upgrades view to authoritative");

    cetta_space_file_close(valid);
    cetta_space_file_close(view);

    /* Now tamper with order_keys so binary search FALSELY ELIDES the hit (edge beta v1):
     * overwrite row 1's key [edge, beta] with [edge, gamma] (making the keys unsorted /
     * hiding beta from binary search!). */
    FILE *s = fopen(path, "rb");
    if (s) {
        fseek(s, 0, SEEK_END);
        long sz = ftell(s);
        fseek(s, 0, SEEK_SET);
        unsigned char *buf = malloc((size_t)sz);
        if (buf && fread(buf, 1u, (size_t)sz, s) == (size_t)sz) {
            uint64_t odata = header_u64(buf, 104);
            /* Order 0: width=2, key_width=4 -> 8 bytes per row. Row 1 is at odata + 8, row 2 at odata + 16. */
            memcpy(buf + odata + 8u, buf + odata + 16u, 8u);
            char bad_path[256];
            temp_path(bad_path, sizeof(bad_path));
            FILE *w = fopen(bad_path, "wb");
            if (w) {
                fwrite(buf, 1u, (size_t)sz, w);
                fclose(w);
                /* 1. Full open refuses the eliding order. */
                if (cetta_space_file_open(bad_path, NULL) != NULL)
                    fail("open refuses malformed order that elides a hit");
                /* 2. Header-only view refuses to report authoritative absence, and
                 *    validate() catches it; meanwhile seeking gamma catches the forged row! */
                CettaSpaceFile *bad_view = cetta_space_file_open_view(bad_path, NULL);
                if (!bad_view) {
                    fail("open_view accepts bounded header before validation");
                } else {
                    if (cetta_space_file_prefix_count_validated(bad_view, 0u, present, 2u, &cnt))
                        fail("unvalidated view must NOT claim authoritative absence on elided hit");
                    if (cetta_space_file_validate(bad_view, NULL) ||
                        cetta_space_file_is_validated(bad_view))
                        fail("validate refuses malformed order that elides a hit");
                    /* Seeking gamma hits tampered row 1 (whose actual record is beta!):
                     * cursor_next must reject it and flag corrupt == true. */
                    CettaSpaceFileField gamma[2] = {{"edge", 4u}, {"gamma", 5u}};
                    CettaSpaceFileCursor gcur;
                    uint64_t gid = 0u;
                    if (!cetta_space_file_seek_prefix(bad_view, 0u, gamma, 2u, &gcur) ||
                        cetta_space_file_cursor_next(&gcur, &gid) ||
                        !cetta_space_file_cursor_corrupt(&gcur))
                        fail("unvalidated view guard rejects forged index row disagreeing with record");
                    cetta_space_file_close(bad_view);
                }
            }
            unlink(bad_path);
        }
        free(buf);
        fclose(s);
    }
    unlink(path);
}

static void check_immutability_during_held_view(void) {
    static CettaSpaceFileField a0[3] = {{"rel", 3u}, {"k1", 2u}, {"orig1", 5u}};
    static CettaSpaceFileField a1[3] = {{"rel", 3u}, {"k2", 2u}, {"orig2", 5u}};
    CettaSpaceFileFact orig[2] = {{a0, 3u}, {a1, 3u}};

    static CettaSpaceFileField b0[3] = {{"rel", 3u}, {"k1", 2u}, {"new1", 4u}};
    static CettaSpaceFileField b1[3] = {{"rel", 3u}, {"k3", 2u}, {"new3", 4u}};
    CettaSpaceFileFact added[2] = {{b0, 3u}, {b1, 3u}};
    CettaSpaceFileFact tomb[1] = {{a0, 3u}};

    uint32_t o01[2] = {0u, 1u};
    uint32_t o02[2] = {0u, 2u};
    CettaSpaceFileOrder orders[2] = {{o01, 2u}, {o02, 2u}};

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, orig, 2u, orders, 2u)) {
        fail("immutability original file written");
        unlink(path);
        return;
    }

    CettaSpaceFile *held_valid = cetta_space_file_open(path, NULL);
    CettaSpaceFile *held_view = cetta_space_file_open_view(path, NULL);
    if (!held_valid || !held_view) {
        fail("immutability held handles open");
        cetta_space_file_close(held_valid);
        cetta_space_file_close(held_view);
        unlink(path);
        return;
    }

    /* Borrow a slice before in-place compaction and replacement at the same path. */
    CettaSpaceFileField borrowed_valid = {NULL, 0u}, borrowed_view = {NULL, 0u};
    if (!cetta_space_file_place_field(held_valid, cetta_space_file_place(0u), 2u, &borrowed_valid) ||
        !cetta_space_file_place_field(held_view, cetta_space_file_place(1u), 2u, &borrowed_view))
        fail("immutability borrowed slices acquired");

    /* Compact onto the SAME path while both handles stay mapped! */
    if (!cetta_space_file_compact(held_valid, added, 2u, tomb, 1u, path))
        fail("in-place compaction onto same path succeeds");

    /* Newly opened handle sees compacted 3 facts with both orders [0,1] and [0,2] preserved. */
    CettaSpaceFile *fresh = cetta_space_file_open(path, NULL);
    if (!fresh || cetta_space_file_fact_count(fresh) != 3u ||
        cetta_space_file_order_count(fresh) != 2u) {
        fail("compacted replacement preserves facts and multi-column orders");
    } else {
        CettaSpaceFileField pfx[2] = {{"rel", 3u}, {"new3", 4u}};
        uint64_t cnt = 0u;
        if (!cetta_space_file_prefix_count_validated(fresh, 1u, pfx, 2u, &cnt) || cnt != 1u)
            fail("compacted replacement preserves [0,2] order lookup");
    }
    cetta_space_file_close(fresh);

    /* Unlink path completely while held_valid and held_view remain open! */
    unlink(path);

    /* Both held views and previously borrowed slices must remain exact and immutable. */
    if (!field_equal(borrowed_valid, "orig1", 5u) ||
        !field_equal(borrowed_view, "orig2", 5u) ||
        cetta_space_file_fact_count(held_valid) != 2u ||
        cetta_space_file_fact_count(held_view) != 2u)
        fail("held views stay immutable after replacement and unlink");

    CettaSpaceFileField pfx_orig[2] = {{"rel", 3u}, {"orig1", 5u}};
    CettaSpaceFileCursor cur;
    uint64_t id = 99u;
    if (!cetta_space_file_seek_prefix(held_view, 1u, pfx_orig, 2u, &cur) ||
        !cetta_space_file_cursor_next(&cur, &id) || id != 0u ||
        cetta_space_file_cursor_next(&cur, &id) ||
        cetta_space_file_cursor_corrupt(&cur))
        fail("held unvalidated view still answers original queries cleanly after unlink");

    cetta_space_file_close(held_view);
    cetta_space_file_close(held_valid);
}

static void check_multi_order_random(int round) {
    size_t count = round == 0 ? 0u : (size_t)(rng() % 250u);
    CettaSpaceFileFact *facts = calloc(count ? count : 1u, sizeof(*facts));
    CettaSpaceFileField *fields = calloc((count ? count : 1u) * MAX_ARITY, sizeof(*fields));
    random_facts(facts, fields, count);

    uint32_t o0[1] = {0u};
    uint32_t o01[2] = {0u, 1u};
    uint32_t o02[2] = {0u, 2u};
    uint32_t o012[3] = {0u, 1u, 2u};
    CettaSpaceFileOrder orders[4] = {{o0, 1u}, {o01, 2u}, {o02, 2u}, {o012, 3u}};

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, facts, count, orders, 4u)) {
        fail("multi-order random file written");
        goto done;
    }
    CettaSpaceFile *file = cetta_space_file_open(path, NULL);
    if (!file) {
        fail("multi-order random file opens");
        goto done;
    }

    uint64_t *got = calloc(count ? count : 1u, sizeof(*got));
    uint64_t *want = calloc(count ? count : 1u, sizeof(*want));
    for (int trial = 0; trial < 20; trial++) {
        int s0 = (int)(rng() % ALPHABET);
        int s1 = (int)(rng() % ALPHABET);
        CettaSpaceFileField pfx[2] = {
            {alphabet_bytes[s0], alphabet_length[s0]},
            {alphabet_bytes[s1], alphabet_length[s1]}
        };
        /* Test both exact [0,2] (order 2) and partial [0,1] on [0,1,2] (order 3). */
        for (int which = 0; which < 2; which++) {
            uint64_t ord = which == 0 ? 2u : 3u;
            uint32_t col1 = which == 0 ? 2u : 1u;
            size_t want_n = 0u;
            for (size_t i = 0u; i < count; i++) {
                if (facts[i].arity > col1 &&
                    field_equal(facts[i].fields[0], pfx[0].bytes, pfx[0].length) &&
                    field_equal(facts[i].fields[col1], pfx[1].bytes, pfx[1].length))
                    want[want_n++] = (uint64_t)i;
            }
            uint64_t auth_cnt = 0u;
            if (!cetta_space_file_prefix_count_validated(file, ord, pfx, 2u, &auth_cnt) ||
                auth_cnt != want_n) {
                fail("multi-order authoritative count matches scan");
                break;
            }
            CettaSpaceFileCursor cur;
            (void)cetta_space_file_seek_prefix(file, ord, pfx, 2u, &cur);
            size_t got_n = 0u;
            if (!cetta_space_file_cursor_collect_ordered(&cur, got, count ? count : 1u, &got_n) ||
                got_n != want_n ||
                (want_n > 0u && memcmp(got, want, want_n * sizeof(*want)) != 0)) {
                fail("multi-order collect_ordered matches scan in source order");
                break;
            }
        }
    }
    free(got);
    free(want);
    cetta_space_file_close(file);
done:
    unlink(path);
    free(facts);
    free(fields);
}

/* Every small word over the source positions is a possible proposal.
 * Compare with a count at each position, then cross word boundaries. */
static void check_orders(void) {
    CettaMamOrder order;
    for (unsigned n = 0u; n <= 6u; ++n) {
        unsigned words = 1u;
        for (unsigned i = 0u; i < n; ++i) words *= n;
        for (unsigned word = 0u; word < words; ++word) {
            unsigned visits[6] = {0};
            unsigned rest = word;
            if (!cetta_mam_order_begin(&order, n)) {
                fail("small order");
                return;
            }
            for (unsigned i = 0u; i < n; ++i) {
                unsigned next = rest % n;
                ++visits[next];
                (void)cetta_mam_order_take(&order, next);
                rest /= n;
            }
            bool valid = true;
            for (unsigned i = 0u; i < n; ++i)
                if (visits[i] != 1u) valid = false;
            if (cetta_mam_order_finish(&order) != valid)
                fail("order and visit counts");
        }
    }
    const unsigned widths[] = {0, 1, 63, 64, 65, 127, 128, 129, 4097};
    for (size_t w = 0; w < sizeof(widths) / sizeof(*widths); ++w) {
        unsigned n = widths[w];
        for (unsigned mode = 0u; mode != 4u; ++mode) {
            if (!cetta_mam_order_begin(&order, n)) {
                fail("order allocation");
                return;
            }
            for (unsigned i = n; i > 0u; --i) {
                if (mode == 1u && i == n) continue;
                if (!cetta_mam_order_take(&order, i - 1u)) fail("descending order");
            }
            if (mode == 2u && cetta_mam_order_take(&order, n ? n - 1u : n)) fail("repeated position");
            if (mode == 3u && cetta_mam_order_take(&order, UINT64_MAX)) fail("outside order");
            bool expected = !mode || (mode == 1u && !n);
            if (cetta_mam_order_finish(&order) != expected) fail("incomplete order");
        }
    }
}

static bool callback_block_even(const void *ctx, uint64_t fact_id) {
    uint64_t limit = *(const uint64_t *)ctx;
    return fact_id < limit && (fact_id % 2u) == 0u;
}

typedef struct {
    const CettaSpaceFileFact *facts;
    const uint32_t *cols;
    const CettaSpaceFileField *vals;
    uint32_t n;
} TailCallbackCtx;

static bool callback_tail_match(const void *raw, size_t idx) {
    const TailCallbackCtx *c = raw;
    const CettaSpaceFileFact *f = &c->facts[idx];
    for (uint32_t j = 0u; j < c->n; j++) {
        if (c->cols[j] >= f->arity)
            return false;
        if (!field_equal(f->fields[c->cols[j]], c->vals[j].bytes, c->vals[j].length))
            return false;
    }
    return true;
}

static bool ref_mask_blocked(const CettaSpaceFileMask *mask, uint64_t fid) {
    if (!mask)
        return false;
    if (mask->blocked_bits && fid < mask->blocked_bits_limit &&
        ((mask->blocked_bits[fid >> 6] >> (fid & 63u)) & 1u) != 0u)
        return true;
    for (size_t i = 0u; mask->blocked_sorted && i < mask->blocked_sorted_count; i++) {
        if (mask->blocked_sorted[i] == fid)
            return true;
    }
    if (mask->is_blocked && mask->is_blocked(mask->ctx, fid))
        return true;
    return false;
}

static bool ref_fact_matches(const CettaSpaceFileFact *f, const uint32_t *cols,
                             const CettaSpaceFileField *vals, uint32_t n) {
    for (uint32_t j = 0u; j < n; j++) {
        if (cols[j] >= f->arity ||
            !field_equal(f->fields[cols[j]], vals[j].bytes, vals[j].length))
            return false;
    }
    return true;
}

/* Exercises caller-owned read observer, monotonic handle identity, and the
 * ordered selective visible cursor (FileOccurrences.layered): single-copy
 * consumption vs remove-all, partial-prefix heap (>32 rows) exact source order,
 * residual filtering, absent file symbol found in live tail, re-added copy
 * after tombstone, mid-stream clone/close, and first result without decoding
 * remaining records. */
static void check_visible_cursor_and_observers(void) {
    /* 120 facts: (edge a v_i) in descending col-2 order so [0,1,2] reverses source order,
     * plus duplicates at 0, 10, 20 and another head (other x y). */
    enum { NF = 124 };
    char val_buf[NF][16];
    CettaSpaceFileField fields[NF * 3];
    CettaSpaceFileFact facts[NF];
    for (size_t i = 0u; i < 120u; i++) {
        size_t rev = (i == 10u || i == 20u) ? 119u : (119u - i);
        int len = snprintf(val_buf[i], sizeof(val_buf[i]), "v_%03zu", rev);
        fields[i * 3 + 0] = (CettaSpaceFileField){"edge", 4u};
        fields[i * 3 + 1] = (CettaSpaceFileField){"a", 1u};
        fields[i * 3 + 2] = (CettaSpaceFileField){val_buf[i], (uint32_t)len};
        facts[i] = (CettaSpaceFileFact){&fields[i * 3], 3u};
    }
    for (size_t i = 120u; i < NF; i++) {
        int len = snprintf(val_buf[i], sizeof(val_buf[i]), "o_%zu", i);
        fields[i * 3 + 0] = (CettaSpaceFileField){"other", 5u};
        fields[i * 3 + 1] = (CettaSpaceFileField){"x", 1u};
        fields[i * 3 + 2] = (CettaSpaceFileField){val_buf[i], (uint32_t)len};
        facts[i] = (CettaSpaceFileFact){&fields[i * 3], 3u};
    }

    /* Deliberately provide ONLY [0,1,2] and [0,2] (no [0,1]) so seeking [0,1]
     * exercises the heap-backed (>32) partial-prefix min-heap path! */
    uint32_t o012[3] = {0u, 1u, 2u};
    uint32_t o02[2] = {0u, 2u};
    CettaSpaceFileOrder orders[2] = {{o012, 3u}, {o02, 2u}};

    char path[256];
    temp_path(path, sizeof(path));
    if (!cetta_space_file_write_ordered(path, facts, NF, orders, 2u)) {
        fail("visible cursor test file written");
        unlink(path);
        return;
    }

    /* Check monotonic handle identity & caller-owned ReadObserver vs TLS. */
    CettaSpaceFile *v1 = cetta_space_file_open_view(path, NULL);
    CettaSpaceFile *f1 = cetta_space_file_open(path, NULL);
    if (!v1 || !f1 || cetta_space_file_identity(v1) == 0u ||
        cetta_space_file_identity(f1) <= cetta_space_file_identity(v1)) {
        fail("handle identities are nonzero and strictly increasing");
        cetta_space_file_close(v1);
        cetta_space_file_close(f1);
        unlink(path);
        return;
    }

    /* Visible cursor MUST refuse unvalidated open_view! */
    CettaSpaceFileVisibleCursor vcur;
    uint32_t q01[2] = {0u, 1u};
    CettaSpaceFileField p01[2] = {{"edge", 4u}, {"a", 1u}};
    if (cetta_space_file_visible_cursor_open(v1, q01, p01, 2u, NULL, NULL, &vcur))
        fail("visible cursor refuses unvalidated open_view");
    cetta_space_file_close(v1);

    /* Caller-owned observer tracks observed reads exactly; unobserved fact
     * reads and place reads remain pure and never touch the observer. */
    CettaSpaceFileReadObserver obs = {0u};
    CettaSpaceFileField dec[3];
    uint32_t arity = 0u;
    if (!cetta_space_file_fact(f1, 0u, dec, 3u, &arity) || arity != 3u ||
        obs.records_read != 0u ||
        !cetta_space_file_fact_observed(f1, 0u, dec, 3u, &arity, &obs) ||
        obs.records_read != 1u ||
        !cetta_space_file_fact_observed(f1, 1u, dec, 3u, &arity, NULL) ||
        obs.records_read != 1u)
        fail("fact_observed updates only its caller-owned observer and pure fact leaves it untouched");

    /* 1. Single-copy consumption vs remove-all on duplicates (0, 10, 20 all hold (edge a v_119)):
     *    block ONLY physical row 0 (one take) via sparse sorted mask -> rows 10 and 20 survive! */
    uint64_t take_one[1] = {0u};
    CettaSpaceFileMask mask_one = {.blocked_sorted = take_one, .blocked_sorted_count = 1u};
    uint32_t q012[3] = {0u, 1u, 2u};
    CettaSpaceFileField p_dup[3] = {{"edge", 4u}, {"a", 1u}, {"v_119", 5u}};
    if (!cetta_space_file_visible_cursor_open(f1, q012, p_dup, 3u, &mask_one, NULL, &vcur))
        fail("visible cursor opens for single-copy take");
    CettaSpaceFileVisibleItem item;
    CettaSpaceFileColumns columns = {.arity=3, .wanted=8};
    if (cetta_space_file_selected_next(&vcur, &item, &columns))
        fail("invalid projection consumes a row");
    columns.wanted = 5;
    columns.fields[1] = (CettaSpaceFileField){"untouched",9};
    if (!cetta_space_file_selected_next(&vcur, &item, &columns) ||
        !field_equal(columns.fields[0], "edge", 4) ||
        !field_equal(columns.fields[1], "untouched", 9) ||
        !field_equal(columns.fields[2], "v_119", 5) ||
        item.source != CETTA_SPACE_FILE_ITEM_FILE || item.index != 10u ||
        !cetta_space_file_visible_cursor_next(&vcur, &item) ||
        item.source != CETTA_SPACE_FILE_ITEM_FILE || item.index != 20u ||
        cetta_space_file_visible_cursor_next(&vcur, &item))
        fail("blocking one numbered row leaves the other duplicate copies visible in order");
    cetta_space_file_visible_cursor_close(&vcur);

    /* Now remove-all copies (block 0, 10, 20 via bitset) + re-add one copy in live tail! */
    uint64_t bits[2] = {(1ull << 0u) | (1ull << 10u) | (1ull << 20u), 0ull};
    CettaSpaceFileMask mask_all = {.blocked_bits = bits, .blocked_bits_limit = NF};
    static CettaSpaceFileField t0[3] = {{"edge", 4u}, {"a", 1u}, {"v_119", 5u}};
    static CettaSpaceFileField t1[3] = {{"edge", 4u}, {"brand_new", 9u}, {"v_new", 5u}};
    static CettaSpaceFileField t2[3] = {{"other", 5u}, {"x", 1u}, {"v_other", 7u}};
    CettaSpaceFileFact tail_facts[3] = {{t0, 3u}, {t1, 3u}, {t2, 3u}};
    CettaSpaceFileTail tail = {.facts = tail_facts, .count = 3u};

    if (!cetta_space_file_visible_cursor_open(f1, q012, p_dup, 3u, &mask_all, &tail, &vcur))
        fail("visible cursor opens for remove-all + re-add tail");
    if (!cetta_space_file_visible_cursor_next(&vcur, &item) ||
        item.source != CETTA_SPACE_FILE_ITEM_TAIL || item.index != 0u ||
        cetta_space_file_visible_cursor_next(&vcur, &item))
        fail("remove-all hides all 3 file copies while re-added tail copy appears");
    cetta_space_file_visible_cursor_close(&vcur);

    /* 2. Brand-new symbol absent from file dictionary still yields matching live tail! */
    CettaSpaceFileField p_new[2] = {{"edge", 4u}, {"brand_new", 9u}};
    if (!cetta_space_file_visible_cursor_open(f1, q01, p_new, 2u, &mask_all, &tail, &vcur))
        fail("visible cursor opens for absent file symbol with live tail");
    uint64_t ub = 99u;
    if (!cetta_space_file_visible_cursor_file_upper_bound(&vcur, &ub) || ub != 0u ||
        !cetta_space_file_visible_cursor_next(&vcur, &item) ||
        item.source != CETTA_SPACE_FILE_ITEM_TAIL || item.index != 1u ||
        cetta_space_file_visible_cursor_next(&vcur, &item))
        fail("absent file symbol yields matching tail entry");
    cetta_space_file_visible_cursor_close(&vcur);

    /* 3. Partial prefix [0,1] on wider [0,1,2] (120 rows > 32 inline -> heap min-heap!)
     *    with dense bitset mask (0, 10, 20 blocked) + live tail:
     *    verify first result decodes 0 records, exact strictly ascending fact_id order,
     *    and mid-stream clone + independent close! */
    if (!cetta_space_file_visible_cursor_open(f1, q01, p01, 2u, &mask_all, &tail, &vcur))
        fail("visible cursor opens for 120-row partial prefix");
    if (!cetta_space_file_visible_cursor_next(&vcur, &item) ||
        item.source != CETTA_SPACE_FILE_ITEM_FILE || item.index != 1u ||
        item.place.syntax != 1u || item.place.context != 0u)
        fail("first result of 120-row partial prefix is fact_id 1");

    /* Clone right after 1st result, close original early, then drain clone! */
    CettaSpaceFileVisibleCursor clone;
    if (!cetta_space_file_visible_cursor_clone(&vcur, &clone))
        fail("clone of heap-backed partial-prefix cursor succeeds");
    cetta_space_file_visible_cursor_close(&vcur);

    uint64_t expected_next = 2u;
    size_t file_seen = 1u, tail_seen = 0u;
    while (cetta_space_file_visible_cursor_next(&clone, &item)) {
        if (item.source == CETTA_SPACE_FILE_ITEM_FILE) {
            while (expected_next == 10u || expected_next == 20u)
                expected_next++;
            if (item.index != expected_next || item.place.syntax != expected_next) {
                fail("cloned partial-prefix cursor yields exact strictly ascending unblocked fact_ids");
                break;
            }
            expected_next++;
            file_seen++;
        } else {
            if (file_seen != 117u || item.index != 0u) {
                fail("tail items follow all surviving file items in exact tail order");
                break;
            }
            tail_seen++;
        }
    }
    if (file_seen != 117u || tail_seen != 1u)
        fail("cloned partial-prefix cursor drained all 117 file + 1 tail items");
    cetta_space_file_visible_cursor_close(&clone);

    /* 4. Permuted columns [2, 0] matches exact-width [0, 2] order (direct slice, 0 allocs)
     *    and residual-column query [1] (no order starts at col 1) still returns exact source order! */
    uint32_t q20[2] = {2u, 0u};
    CettaSpaceFileField p20[2] = {{"v_119", 5u}, {"edge", 4u}};
    if (!cetta_space_file_visible_cursor_open(f1, q20, p20, 2u, &mask_one, NULL, &vcur))
        fail("permuted [2,0] visible cursor opens");
    if (!cetta_space_file_visible_cursor_next(&vcur, &item) || item.index != 10u ||
        !cetta_space_file_visible_cursor_next(&vcur, &item) || item.index != 20u ||
        cetta_space_file_visible_cursor_next(&vcur, &item))
        fail("permuted [2,0] matches exact [0,2] order in source order");
    cetta_space_file_visible_cursor_close(&vcur);

    uint32_t q1[1] = {1u};
    CettaSpaceFileField p1[1] = {{"x", 1u}};
    if (!cetta_space_file_visible_cursor_open(f1, q1, p1, 1u, NULL, &tail, &vcur))
        fail("residual-column [1] visible cursor opens");
    size_t res_n = 0u;
    while (cetta_space_file_visible_cursor_next(&vcur, &item)) {
        if (res_n < 4u) {
            if (item.source != CETTA_SPACE_FILE_ITEM_FILE || item.index != 120u + res_n)
                fail("residual scan yields exact source order file facts");
        } else if (res_n == 4u) {
            if (item.source != CETTA_SPACE_FILE_ITEM_TAIL || item.index != 2u)
                fail("residual scan appends matching tail entry");
        }
        res_n++;
    }
    if (res_n != 5u)
        fail("residual scan found all 4 file + 1 tail matches");
    cetta_space_file_visible_cursor_close(&vcur);

    /* 5. Randomized differential check against brute-force FileOccurrences.layered (40 rounds). */
    cetta_space_file_close(f1);
    unlink(path);

    for (int round = 0; round < 40; round++) {
        size_t n = round == 0 ? 0u : (size_t)(rng() % 180u);
        size_t nt = (size_t)(rng() % 25u);
        CettaSpaceFileFact *rf = calloc(n ? n : 1u, sizeof(*rf));
        CettaSpaceFileField *rfl = calloc((n ? n : 1u) * MAX_ARITY, sizeof(*rfl));
        CettaSpaceFileFact *tf = calloc(nt ? nt : 1u, sizeof(*tf));
        CettaSpaceFileField *tfl = calloc((nt ? nt : 1u) * MAX_ARITY, sizeof(*tfl));
        random_facts(rf, rfl, n);
        random_facts(tf, tfl, nt);

        uint32_t r012[3] = {0u, 1u, 2u};
        uint32_t r02[2] = {0u, 2u};
        CettaSpaceFileOrder rords[2] = {{r012, 3u}, {r02, 2u}};
        temp_path(path, sizeof(path));
        if (!cetta_space_file_write_ordered(path, rf, n, rords, 2u)) {
            fail("random visible file written");
            goto next_round;
        }
        CettaSpaceFile *file = cetta_space_file_open(path, NULL);
        if (!file) {
            fail("random visible file opened");
            goto next_round;
        }

        uint64_t rbits[4] = {0};
        uint64_t sorted_blk[16];
        size_t sorted_n = 0u;
        for (size_t i = 0u; i < n && i < 256u; i++) {
            if ((rng() % 5u) == 0u)
                rbits[i >> 6] |= 1ull << (i & 63u);
        }
        for (size_t i = 0u; i < n && sorted_n < 16u; i++) {
            if ((rng() % 13u) == 0u)
                sorted_blk[sorted_n++] = (uint64_t)i;
        }
        uint64_t cb_limit = (uint64_t)(n / 3u);
        CettaSpaceFileMask rmask = {
            .blocked_bits = (round % 3 == 0 || round % 3 == 2) ? rbits : NULL,
            .blocked_bits_limit = n,
            .blocked_sorted = (round % 3 == 1 || round % 3 == 2) ? sorted_blk : NULL,
            .blocked_sorted_count = (round % 3 == 1 || round % 3 == 2) ? sorted_n : 0u,
            .is_blocked = (round % 4 == 0) ? callback_block_even : NULL,
            .ctx = &cb_limit
        };

        /* Try prefix_len 0, 1 ([0]), 2 ([0,1] partial on [0,1,2], [0,2] exact, [1,2] residual). */
        uint32_t col_sets[5][2] = {{0u, 0u}, {0u, 0u}, {0u, 1u}, {0u, 2u}, {1u, 2u}};
        uint32_t col_lens[5] = {0u, 1u, 2u, 2u, 2u};
        for (int q = 0; q < 5; q++) {
            uint32_t plen = col_lens[q];
            int s0 = (int)(rng() % ALPHABET);
            int s1 = (int)(rng() % ALPHABET);
            CettaSpaceFileField qv[2] = {
                {alphabet_bytes[s0], alphabet_length[s0]},
                {alphabet_bytes[s1], alphabet_length[s1]}
            };
            TailCallbackCtx tcb = {tf, col_sets[q], qv, plen};
            CettaSpaceFileTail rtail = (round & 1)
                ? (CettaSpaceFileTail){.facts = NULL, .count = nt, .matches = callback_tail_match, .ctx = &tcb}
                : (CettaSpaceFileTail){.facts = tf, .count = nt, .matches = NULL, .ctx = NULL};

            CettaSpaceFileVisibleCursor cur, cl;
            if (!cetta_space_file_visible_cursor_open(file, col_sets[q], qv, plen, &rmask, &rtail, &cur)) {
                fail("random visible cursor open");
                break;
            }
            bool cloned = false;
            size_t want_f = 0u, want_t = 0u;
            uint64_t expected_src[300], expected_idx[300];
            size_t expected_n = 0u;
            for (size_t i = 0u; i < n; i++) {
                if (!ref_mask_blocked(&rmask, (uint64_t)i) &&
                    ref_fact_matches(&rf[i], col_sets[q], qv, plen)) {
                    expected_src[expected_n] = CETTA_SPACE_FILE_ITEM_FILE;
                    expected_idx[expected_n++] = (uint64_t)i;
                    want_f++;
                }
            }
            for (size_t i = 0u; i < nt; i++) {
                if (ref_fact_matches(&tf[i], col_sets[q], qv, plen)) {
                    expected_src[expected_n] = CETTA_SPACE_FILE_ITEM_TAIL;
                    expected_idx[expected_n++] = (uint64_t)i;
                    want_t++;
                }
            }
            (void)want_f; (void)want_t;
            for (uint32_t w = 0; w <= 5; ++w) {
                uint64_t end = w % 2 ? n : n / 2;
                uint64_t got = 0, examined = 0, expected = 0;
                for (size_t j = 0; j < want_f; ++j)
                    if (expected_idx[j] < end && rf[expected_idx[j]].arity == w) ++expected;
                if (!cetta_space_file_count(file, end, w, col_sets[q], qv,
                                            plen, &rmask, &got, &examined) ||
                    got != expected || examined > n)
                    fail("ordered candidates and unordered multiplicities agree");
            }

            size_t pos = 0u, clone_at = expected_n / 2u;
            while (cetta_space_file_visible_cursor_next(&cur, &item)) {
                if (pos >= expected_n || (uint64_t)item.source != expected_src[pos] ||
                    item.index != expected_idx[pos]) {
                    fail("random visible cursor matches FileOccurrences.layered exactly");
                    break;
                }
                pos++;
                if (!cloned && pos == clone_at) {
                    if (!cetta_space_file_visible_cursor_clone(&cur, &cl)) {
                        fail("random visible cursor clone");
                        break;
                    }
                    cloned = true;
                }
            }
            if (pos != expected_n)
                fail("random visible cursor count matches reference");
            cetta_space_file_visible_cursor_close(&cur);

            if (cloned) {
                size_t cpos = clone_at;
                while (cetta_space_file_visible_cursor_next(&cl, &item)) {
                    if (cpos >= expected_n || (uint64_t)item.source != expected_src[cpos] ||
                        item.index != expected_idx[cpos]) {
                        fail("random cloned cursor suffix matches reference");
                        break;
                    }
                    cpos++;
                }
                if (cpos != expected_n)
                    fail("random cloned cursor suffix count matches reference");
                cetta_space_file_visible_cursor_close(&cl);
            }
        }
        cetta_space_file_close(file);
    next_round:
        unlink(path);
        free(rf); free(rfl); free(tf); free(tfl);
    }
}

int main(void) {
    check_orders();
    make_alphabet();
    for (int round = 0; round < 60; round++)
        check_round(round);
    for (int round = 0; round < 40; round++)
        check_compaction();
    for (int round = 0; round < 30; round++)
        check_multi_order_random(round);
    check_controls();
    check_duplicates_and_places();
    check_partial_prefix_source_order();
    check_absent_and_malformed_elision();
    check_immutability_during_held_view();
    check_visible_cursor_and_observers();
    if (failures)
        return 1;
    printf("PASS: CETTASF1 space files pass full laws (60 rounds), compaction (40 rounds), multi-order scans (30 rounds), 11 malformed controls, duplicate fact IDs, partial-prefix vs exact source order, absent/elided-hit validation guards, CettaMamPlace, immutability during held views, and ordered visible overlay cursors (40 differential rounds)\n");
    return 0;
}
