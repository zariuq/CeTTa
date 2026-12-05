#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#include "mork_space_bridge_runtime.h"

enum {
    CTBR_MAGIC = 0x43544252u,
    CTBR_VERSION = 10u,
    CTBR_EXACT_ATOMS_FLAGS = 0u,
    CTBR_QUERY_ATOMS_FLAGS = 0u,
    CTBR_OPEN_REF_EXACT = 0u,
    CTBR_OPEN_REF_QUERY_SLOT = 1u,
    CTBR_OPEN_REF_MATCHED_EXACT = 2u,
    BRIDGE_EXPR_TAG_ARITY = 0x00u,
    BRIDGE_EXPR_TAG_NEWVAR = 0x02u,
};

static uint32_t read_u32_be(const uint8_t *data, size_t offset) {
    return ((uint32_t)data[offset] << 24) |
           ((uint32_t)data[offset + 1] << 16) |
           ((uint32_t)data[offset + 2] << 8) |
           (uint32_t)data[offset + 3];
}

static uint16_t read_u16_be(const uint8_t *data, size_t offset) {
    return (uint16_t)(((uint16_t)data[offset] << 8) |
                      (uint16_t)data[offset + 1]);
}

static uint64_t read_u64_be(const uint8_t *data, size_t offset) {
    return ((uint64_t)data[offset] << 56) |
           ((uint64_t)data[offset + 1] << 48) |
           ((uint64_t)data[offset + 2] << 40) |
           ((uint64_t)data[offset + 3] << 32) |
           ((uint64_t)data[offset + 4] << 24) |
           ((uint64_t)data[offset + 5] << 16) |
           ((uint64_t)data[offset + 6] << 8) |
           (uint64_t)data[offset + 7];
}

static void fail_bridge(const char *ctx) {
    fprintf(stderr, "error: %s: %s\n", ctx, cetta_mork_bridge_last_error());
    assert(0);
}

static bool error_contains(const char *needle) {
    const char *err = cetta_mork_bridge_last_error();
    return err != NULL && strstr(err, needle) != NULL;
}

static void add_text(CettaMorkSpaceHandle *space, const char *text) {
    uint64_t added = 0;
    if (!cetta_mork_bridge_space_add_sexpr(
            space, (const uint8_t *)text, strlen(text), &added)) {
        fail_bridge("cetta_mork_bridge_space_add_sexpr");
    }
    assert(added == 1);
}

static void remove_text(CettaMorkSpaceHandle *space, const char *text) {
    uint64_t removed = 0;
    if (!cetta_mork_bridge_space_remove_sexpr(
            space, (const uint8_t *)text, strlen(text), &removed)) {
        fail_bridge("cetta_mork_bridge_space_remove_sexpr");
    }
    assert(removed == 1);
}

static void assert_dump_contains(CettaMorkSpaceHandle *space,
                                 const char *needle,
                                 bool expected) {
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    char *text = NULL;
    bool found = false;

    if (!cetta_mork_bridge_space_dump(space, &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_dump");
    (void)atom_count;
    text = (char *)malloc(len + 1);
    assert(text != NULL);
    memcpy(text, packet, len);
    text[len] = '\0';
    found = strstr(text, needle) != NULL;
    free(text);
    cetta_mork_bridge_bytes_free(packet, len);
    assert(found == expected);
}

static void dump_act(CettaMorkSpaceHandle *space, const char *path) {
    uint64_t saved = 0;
    if (!cetta_mork_bridge_space_dump_act_file(
            space, (const uint8_t *)path, strlen(path), &saved)) {
        fail_bridge("cetta_mork_bridge_space_dump_act_file");
    }
    (void)saved;
}

static void cleanup_act_artifact(const char *path) {
    char sidecar[512];
    snprintf(sidecar, sizeof(sidecar), "%s.copies", path);
    remove(sidecar);
    remove(path);
}

static bool file_exists(const char *path) {
    struct stat st;
    return stat(path, &st) == 0;
}

static void write_text_file(const char *path, const char *text) {
    FILE *f = fopen(path, "wb");
    size_t len = strlen(text);
    assert(f != NULL);
    assert(fwrite(text, 1, len, f) == len);
    assert(fclose(f) == 0);
}

static void add_contextual_edge_xx(CettaMorkSpaceHandle *space) {
    uint64_t changed = 0;
    const uint8_t expr[] = {
        0x03,                         /* (edge $slot0 $slot0) */
        0xC4, 'e', 'd', 'g', 'e',
        0xC0,
        0x80,
    };
    const uint8_t context[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x12, 0x34,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'x',
    };

    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context, sizeof(context), &changed));
    assert(changed == 1);
}

static void assert_contextual_exact_dump_succeeds(CettaMorkSpaceHandle *space) {
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;

    if (!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_dump_contextual_exact_atoms");
    assert(packet != NULL);
    assert(len > 0);
    assert(atom_count == 1);
    cetta_mork_bridge_bytes_free(packet, len);
}

static void assert_contextual_exact_dump_missing_context(CettaMorkSpaceHandle *space) {
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;

    assert(!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count));
    assert(error_contains("opening context"));
    assert(packet == NULL);
    assert(len == 0);
    assert(atom_count == 0);
}

static void test_ground_counted_exact_atoms(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    uint32_t expr_len = 0;

    assert(space != NULL);
    add_text(space, "(dup a)");
    add_text(space, "(dup a)");
    add_text(space, "(dup a)");

    if (!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_dump_contextual_exact_atoms");

    assert(atom_count == 1);
    assert(packet != NULL);
    assert(len >= 37);
    assert(read_u32_be(packet, 0) == CTBR_MAGIC);
    assert(read_u16_be(packet, 4) == CTBR_VERSION);
    assert(read_u16_be(packet, 6) == CTBR_EXACT_ATOMS_FLAGS);
    assert(read_u64_be(packet, 8) == 1);
    assert(read_u32_be(packet, 16) == 1);
    assert(read_u32_be(packet, 20) == 0);
    assert(read_u32_be(packet, 24) == 0);
    assert(read_u32_be(packet, 28) == 0);
    assert(read_u32_be(packet, 32) == 3);
    expr_len = read_u32_be(packet, 36);
    assert(len == 40u + (size_t)expr_len);
    assert(packet[40] == BRIDGE_EXPR_TAG_ARITY);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_variable_atoms_require_opening_context(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    const char *err = NULL;

    assert(space != NULL);
    add_text(space, "(edge $x $x)");

    assert(!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count));
    err = cetta_mork_bridge_last_error();
    assert(err != NULL);
    assert(strstr(err, "opening context") != NULL);
    assert(packet == NULL);
    assert(len == 0);
    assert(atom_count == 0);

    cetta_mork_bridge_space_free(space);
}

static void test_variable_atoms_with_opening_context(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    size_t off = 0;
    uint32_t expr_len = 0;
    uint64_t added = 0;
    const uint8_t expr[] = {
        0x03,                         /* (edge $x $x) */
        0xC4, 'e', 'd', 'g', 'e',
        0xC0,
        0x80,
    };
    const uint8_t context[] = {
        0x00, 0x00, 0x00, 0x01,       /* one entry */
        0x00, 0x00,                   /* slot 0 */
        CTBR_OPEN_REF_EXACT, 0x00,    /* exact, reserved */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x12, 0x34,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,       /* spelling length */
        '$', 'x',
    };

    assert(space != NULL);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context, sizeof(context), &added));
    assert(added == 1);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context, sizeof(context), &added));
    assert(added == 1);

    if (!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_dump_contextual_exact_atoms");

    assert(atom_count == 1);
    assert(packet != NULL);
    assert(len >= 78);
    assert(read_u32_be(packet, 0) == CTBR_MAGIC);
    assert(read_u16_be(packet, 4) == CTBR_VERSION);
    assert(read_u16_be(packet, 6) == CTBR_QUERY_ATOMS_FLAGS);
    assert(read_u64_be(packet, 8) == 1);
    assert(read_u32_be(packet, 16) == 1);

    off = 20;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(packet[off++] == CTBR_OPEN_REF_EXACT);
    assert(packet[off++] == 0);
    assert(read_u64_be(packet, off) == 0x1234u); off += 8;
    assert(read_u64_be(packet, off) == 0u); off += 8;
    assert(read_u32_be(packet, off) == 2); off += 4;
    assert(packet[off++] == '$');
    assert(packet[off++] == 'x');

    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 2); off += 4;
    expr_len = read_u32_be(packet, off); off += 4;
    assert(off + expr_len == len);
    assert(packet[off] == BRIDGE_EXPR_TAG_ARITY);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_contextual_exact_remove_keeps_requested_identity(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    size_t off = 0;
    uint32_t expr_len = 0;
    uint64_t changed = 0;
    const uint8_t expr[] = {
        0x03,                         /* (edge $slot0 $slot0) */
        0xC4, 'e', 'd', 'g', 'e',
        0xC0,
        0x80,
    };
    const uint8_t context_x[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x12, 0x34,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'x',
    };
    const uint8_t context_y[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x56, 0x78,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'y',
    };

    assert(space != NULL);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_x, sizeof(context_x), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_x, sizeof(context_x), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_y, sizeof(context_y), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_remove_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_x, sizeof(context_x), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_remove_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_x, sizeof(context_x), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_remove_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_x, sizeof(context_x), &changed));
    assert(changed == 0);

    if (!cetta_mork_bridge_space_dump_contextual_exact_atoms(space, &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_dump_contextual_exact_atoms");

    assert(atom_count == 1);
    assert(packet != NULL);
    assert(read_u64_be(packet, 8) == 1);
    assert(read_u32_be(packet, 16) == 1);

    off = 20;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(packet[off++] == CTBR_OPEN_REF_EXACT);
    assert(packet[off++] == 0);
    assert(read_u64_be(packet, off) == 0x5678u); off += 8;
    assert(read_u64_be(packet, off) == 0u); off += 8;
    assert(read_u32_be(packet, off) == 2); off += 4;
    assert(packet[off++] == '$');
    assert(packet[off++] == 'y');

    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    expr_len = read_u32_be(packet, off); off += 4;
    assert(off + expr_len == len);
    assert(packet[off] == BRIDGE_EXPR_TAG_ARITY);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_text_remove_clears_contextual_exact_opening_context(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();

    assert(space != NULL);
    add_contextual_edge_xx(space);
    assert_contextual_exact_dump_succeeds(space);

    remove_text(space, "(edge $x $x)");
    add_text(space, "(edge $x $x)");
    assert_contextual_exact_dump_missing_context(space);

    cetta_mork_bridge_space_free(space);
}

static void test_contextual_query_atoms_open_exact_value_refs(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    size_t off = 0;
    uint32_t expr_len = 0;
    uint64_t changed = 0;
    const char *query = "(edge $x)";
    const uint8_t expr[] = {
        0x02,                         /* (edge $stored) */
        0xC4, 'e', 'd', 'g', 'e',
        0xC0,
    };
    const uint8_t context[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x9A, 0xBC,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'v',
    };

    assert(space != NULL);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context, sizeof(context), &changed));
    assert(changed == 1);

    if (!cetta_mork_bridge_space_query_contextual_solutions(
            space, (const uint8_t *)query, strlen(query), &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_query_contextual_solutions");

    assert(atom_count == 1);
    assert(packet != NULL);
    assert(len >= 69);
    assert(read_u32_be(packet, 0) == CTBR_MAGIC);
    assert(read_u16_be(packet, 4) == CTBR_VERSION);
    assert(read_u16_be(packet, 6) == CTBR_QUERY_ATOMS_FLAGS);
    assert(read_u64_be(packet, 8) == 1);
    assert(read_u32_be(packet, 16) == 1);

    off = 20;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(packet[off++] == CTBR_OPEN_REF_MATCHED_EXACT);
    assert(packet[off++] == 0);
    assert(packet[off++] == 1);
    assert(packet[off++] == 0);
    assert(read_u64_be(packet, off) == 0x9ABCu); off += 8;
    assert(read_u64_be(packet, off) == 0u); off += 8;
    assert(read_u32_be(packet, off) == 2); off += 4;
    assert(packet[off++] == '$');
    assert(packet[off++] == 'v');

    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 0); off += 4;
    expr_len = read_u32_be(packet, off); off += 4;
    assert(expr_len == 1);
    assert(off + expr_len == len);
    assert(packet[off] == BRIDGE_EXPR_TAG_NEWVAR);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_contextual_query_atoms_split_exact_presentations(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    size_t off = 0;
    uint32_t expr_len = 0;
    uint64_t changed = 0;
    const char *query = "(edge $x)";
    const uint8_t expr[] = {
        0x02,                         /* (edge $slot0) */
        0xC4, 'e', 'd', 'g', 'e',
        0xC0,
    };
    const uint8_t context_a[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x11, 0x11,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'a',
    };
    const uint8_t context_b[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x22, 0x22,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'b',
    };

    assert(space != NULL);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_a, sizeof(context_a), &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context_b, sizeof(context_b), &changed));
    assert(changed == 1);

    if (!cetta_mork_bridge_space_query_contextual_solutions(
            space, (const uint8_t *)query, strlen(query), &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_query_contextual_solutions");

    assert(atom_count == 2);
    assert(packet != NULL);
    assert(read_u32_be(packet, 0) == CTBR_MAGIC);
    assert(read_u16_be(packet, 4) == CTBR_VERSION);
    assert(read_u16_be(packet, 6) == CTBR_QUERY_ATOMS_FLAGS);
    assert(read_u64_be(packet, 8) == 2);
    assert(read_u32_be(packet, 16) == 2);

    off = 20;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(packet[off++] == CTBR_OPEN_REF_MATCHED_EXACT);
    assert(packet[off++] == 0);
    assert(packet[off++] == 1);
    assert(packet[off++] == 0);
    assert(read_u64_be(packet, off) == 0x1111u); off += 8;
    assert(read_u64_be(packet, off) == 0u); off += 8;
    assert(read_u32_be(packet, off) == 2); off += 4;
    assert(packet[off++] == '$');
    assert(packet[off++] == 'a');

    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(packet[off++] == CTBR_OPEN_REF_MATCHED_EXACT);
    assert(packet[off++] == 0);
    assert(packet[off++] == 1);
    assert(packet[off++] == 0);
    assert(read_u64_be(packet, off) == 0x2222u); off += 8;
    assert(read_u64_be(packet, off) == 0u); off += 8;
    assert(read_u32_be(packet, off) == 2); off += 4;
    assert(packet[off++] == '$');
    assert(packet[off++] == 'b');

    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(read_u32_be(packet, off) == 0); off += 4;
    assert(read_u32_be(packet, off) == 0); off += 4;
    expr_len = read_u32_be(packet, off); off += 4;
    assert(expr_len == 1);
    assert(packet[off++] == BRIDGE_EXPR_TAG_NEWVAR);

    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u16_be(packet, off) == 0); off += 2;
    assert(read_u32_be(packet, off) == 1); off += 4;
    assert(read_u32_be(packet, off) == 0); off += 4;
    expr_len = read_u32_be(packet, off); off += 4;
    assert(expr_len == 1);
    assert(packet[off++] == BRIDGE_EXPR_TAG_NEWVAR);
    assert(off == len);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_contextual_query_atoms_emit_query_slot_refs(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;
    size_t off = 0;
    bool found_query_ref = false;
    const char *query = "(pair $x (wrap $y))";
    uint64_t changed = 0;
    const uint8_t expr[] = {
        0x03,                         /* (pair $slot0 $slot0) */
        0xC4, 'p', 'a', 'i', 'r',
        0xC0,
        0x80,
    };
    const uint8_t context[] = {
        0x00, 0x00, 0x00, 0x01,
        0x00, 0x00,
        CTBR_OPEN_REF_EXACT, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x77, 0x77,       /* VarId base */
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,       /* frame identity: none */
        0x00, 0x00, 0x00, 0x02,
        '$', 'z',
    };

    assert(space != NULL);
    assert(cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
        space, expr, sizeof(expr), context, sizeof(context), &changed));
    assert(changed == 1);

    if (!cetta_mork_bridge_space_query_contextual_solutions(
            space, (const uint8_t *)query, strlen(query), &packet, &len, &atom_count))
        fail_bridge("cetta_mork_bridge_space_query_contextual_solutions");

    assert(packet != NULL);
    assert(atom_count >= 1);
    assert(len >= 16);
    assert(read_u32_be(packet, 0) == CTBR_MAGIC);
    assert(read_u16_be(packet, 4) == CTBR_VERSION);
    assert(read_u16_be(packet, 6) == CTBR_QUERY_ATOMS_FLAGS);

    off = 20;
    {
        uint32_t context_count = read_u32_be(packet, 16);
        for (uint32_t ci = 0; ci < context_count; ci++) {
            uint32_t entry_count = 0;
            assert(off + 8 <= len);
            /* context_id */
            (void)read_u32_be(packet, off);
            off += 4;
            entry_count = read_u32_be(packet, off);
            off += 4;
            for (uint32_t ei = 0; ei < entry_count; ei++) {
                uint8_t kind = 0;
                uint8_t reserved = 0;
                assert(off + 4 <= len);
                /* slot */
                (void)read_u16_be(packet, off);
                off += 2;
                kind = packet[off++];
                reserved = packet[off++];
                assert(reserved == 0);
                if (kind == CTBR_OPEN_REF_EXACT) {
                    uint32_t spelling_len = 0;
                    assert(off + 20 <= len);
                    /* var_id: base, then frame identity */
                    off += 16;
                    spelling_len = read_u32_be(packet, off);
                    off += 4;
                    assert(off + spelling_len <= len);
                    off += spelling_len;
                } else if (kind == CTBR_OPEN_REF_MATCHED_EXACT) {
                    uint32_t spelling_len = 0;
                    assert(off + 22 <= len);
                    assert(packet[off++] != 0);
                    assert(packet[off++] == 0);
                    off += 16;
                    spelling_len = read_u32_be(packet, off);
                    off += 4;
                    assert(off + spelling_len <= len);
                    off += spelling_len;
                } else if (kind == CTBR_OPEN_REF_QUERY_SLOT) {
                    assert(off + 2 <= len);
                    (void)read_u16_be(packet, off);
                    off += 2;
                    found_query_ref = true;
                } else {
                    assert(0 && "unknown contextual open-ref kind");
                }
            }
        }
    }

    assert(found_query_ref);
    assert(off <= len);

    cetta_mork_bridge_bytes_free(packet, len);
    cetta_mork_bridge_space_free(space);
}

static void test_clone_preserves_contextual_exact_atoms(void) {
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *clone = NULL;

    assert(space != NULL);
    add_contextual_edge_xx(space);
    clone = cetta_mork_bridge_space_clone(space);
    assert(clone != NULL);

    assert_contextual_exact_dump_succeeds(space);
    assert_contextual_exact_dump_succeeds(clone);

    cetta_mork_bridge_space_free(clone);
    cetta_mork_bridge_space_free(space);
}

static void test_structural_algebra_invalidates_contextual_exact_atoms(void) {
    CettaMorkSpaceHandle *join_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *join_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *meet_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *meet_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *sub_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *sub_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *restrict_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *restrict_rhs = cetta_mork_bridge_space_new_pathmap();
    uint64_t size = 0;

    assert(join_lhs != NULL);
    assert(join_rhs != NULL);
    assert(meet_lhs != NULL);
    assert(meet_rhs != NULL);
    assert(sub_lhs != NULL);
    assert(sub_rhs != NULL);
    assert(restrict_lhs != NULL);
    assert(restrict_rhs != NULL);

    add_contextual_edge_xx(join_lhs);
    add_text(join_rhs, "(other row)");
    assert_contextual_exact_dump_succeeds(join_lhs);
    assert(cetta_mork_bridge_space_join_into(join_lhs, join_rhs));
    assert(cetta_mork_bridge_space_size(join_lhs, &size));
    assert(size == 2);
    assert_contextual_exact_dump_missing_context(join_lhs);

    add_contextual_edge_xx(meet_lhs);
    add_text(meet_rhs, "(edge $x $x)");
    assert_contextual_exact_dump_succeeds(meet_lhs);
    assert(cetta_mork_bridge_space_meet_into(meet_lhs, meet_rhs));
    assert(cetta_mork_bridge_space_size(meet_lhs, &size));
    assert(size == 1);
    assert_contextual_exact_dump_missing_context(meet_lhs);

    add_contextual_edge_xx(sub_lhs);
    add_text(sub_rhs, "(other row)");
    assert_contextual_exact_dump_succeeds(sub_lhs);
    assert(cetta_mork_bridge_space_subtract_into(sub_lhs, sub_rhs));
    assert(cetta_mork_bridge_space_size(sub_lhs, &size));
    assert(size == 1);
    assert_contextual_exact_dump_missing_context(sub_lhs);

    add_contextual_edge_xx(restrict_lhs);
    add_text(restrict_rhs, "(edge $x $x)");
    assert_contextual_exact_dump_succeeds(restrict_lhs);
    assert(cetta_mork_bridge_space_restrict_into(restrict_lhs, restrict_rhs));
    assert(cetta_mork_bridge_space_size(restrict_lhs, &size));
    assert(size == 1);
    assert_contextual_exact_dump_missing_context(restrict_lhs);

    cetta_mork_bridge_space_free(restrict_rhs);
    cetta_mork_bridge_space_free(restrict_lhs);
    cetta_mork_bridge_space_free(sub_rhs);
    cetta_mork_bridge_space_free(sub_lhs);
    cetta_mork_bridge_space_free(meet_rhs);
    cetta_mork_bridge_space_free(meet_lhs);
    cetta_mork_bridge_space_free(join_rhs);
    cetta_mork_bridge_space_free(join_lhs);
}

static void test_counted_structural_algebra_canonicalizes_support(void) {
    CettaMorkSpaceHandle *join_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *join_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *meet_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *meet_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *sub_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *sub_rhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *restrict_lhs = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *restrict_rhs = cetta_mork_bridge_space_new_pathmap();
    uint64_t size = 0;

    assert(join_lhs != NULL);
    assert(join_rhs != NULL);
    assert(meet_lhs != NULL);
    assert(meet_rhs != NULL);
    assert(sub_lhs != NULL);
    assert(sub_rhs != NULL);
    assert(restrict_lhs != NULL);
    assert(restrict_rhs != NULL);

    add_text(join_lhs, "(dup a)");
    add_text(join_lhs, "(dup a)");
    add_text(join_rhs, "(dup a)");
    add_text(join_rhs, "(dup a)");
    add_text(join_rhs, "(dup a)");
    assert(cetta_mork_bridge_space_join_into(join_lhs, join_rhs));
    assert(cetta_mork_bridge_space_size(join_lhs, &size));
    assert(size == 1);
    add_text(join_lhs, "(dup a)");
    assert(cetta_mork_bridge_space_size(join_lhs, &size));
    assert(size == 2);
    assert_contextual_exact_dump_succeeds(join_lhs);

    add_text(meet_lhs, "(dup a)");
    add_text(meet_lhs, "(dup a)");
    add_text(meet_rhs, "(dup a)");
    add_text(meet_rhs, "(dup a)");
    add_text(meet_rhs, "(dup a)");
    assert(cetta_mork_bridge_space_meet_into(meet_lhs, meet_rhs));
    assert(cetta_mork_bridge_space_size(meet_lhs, &size));
    assert(size == 1);
    add_text(meet_lhs, "(dup a)");
    assert(cetta_mork_bridge_space_size(meet_lhs, &size));
    assert(size == 2);
    assert_contextual_exact_dump_succeeds(meet_lhs);

    add_text(sub_lhs, "(dup a)");
    add_text(sub_lhs, "(dup a)");
    add_text(sub_rhs, "(dup a)");
    add_text(sub_rhs, "(dup a)");
    add_text(sub_rhs, "(dup a)");
    assert(cetta_mork_bridge_space_subtract_into(sub_lhs, sub_rhs));
    assert(cetta_mork_bridge_space_size(sub_lhs, &size));
    assert(size == 0);
    add_text(sub_lhs, "(dup a)");
    assert(cetta_mork_bridge_space_size(sub_lhs, &size));
    assert(size == 1);
    assert_contextual_exact_dump_succeeds(sub_lhs);

    add_text(restrict_lhs, "(dup a)");
    add_text(restrict_lhs, "(dup a)");
    add_text(restrict_rhs, "(dup a)");
    add_text(restrict_rhs, "(dup a)");
    add_text(restrict_rhs, "(dup a)");
    assert(cetta_mork_bridge_space_restrict_into(restrict_lhs, restrict_rhs));
    assert(cetta_mork_bridge_space_size(restrict_lhs, &size));
    assert(size == 1);
    add_text(restrict_lhs, "(dup a)");
    assert(cetta_mork_bridge_space_size(restrict_lhs, &size));
    assert(size == 2);
    assert_contextual_exact_dump_succeeds(restrict_lhs);

    cetta_mork_bridge_space_free(restrict_rhs);
    cetta_mork_bridge_space_free(restrict_lhs);
    cetta_mork_bridge_space_free(sub_rhs);
    cetta_mork_bridge_space_free(sub_lhs);
    cetta_mork_bridge_space_free(meet_rhs);
    cetta_mork_bridge_space_free(meet_lhs);
    cetta_mork_bridge_space_free(join_rhs);
    cetta_mork_bridge_space_free(join_lhs);
}

static void test_logical_atom_transfer_between_raw_and_counted_spaces(void) {
    CettaMorkSpaceHandle *raw_src = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *counted_dst = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *counted_src = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *raw_dst = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *context_src = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *context_dst = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *context_raw_dst = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *raw_self = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *counted_self = cetta_mork_bridge_space_new_pathmap();
    CettaMorkSpaceHandle *context_self = cetta_mork_bridge_space_new_pathmap();
    uint64_t changed = 0;
    uint64_t size = 0;
    uint8_t *packet = NULL;
    size_t len = 0;
    uint64_t atom_count = 0;

    assert(raw_src != NULL);
    assert(counted_dst != NULL);
    assert(counted_src != NULL);
    assert(raw_dst != NULL);
    assert(context_src != NULL);
    assert(context_dst != NULL);
    assert(context_raw_dst != NULL);
    assert(raw_self != NULL);
    assert(counted_self != NULL);
    assert(context_self != NULL);

    add_text(raw_src, "(raw edge)");
    add_text(raw_src, "(raw node)");
    assert(cetta_mork_bridge_space_add_logical_atoms_from(counted_dst, raw_src, &changed));
    assert(changed == 2);
    assert(cetta_mork_bridge_space_size(counted_dst, &size));
    assert(size == 2);
    if (!cetta_mork_bridge_space_dump_contextual_exact_atoms(
            counted_dst, &packet, &len, &atom_count)) {
        fail_bridge("raw-to-counted contextual exact dump");
    }
    assert(atom_count == 2);
    cetta_mork_bridge_bytes_free(packet, len);

    add_text(counted_src, "(dup item)");
    add_text(counted_src, "(dup item)");
    add_text(counted_src, "(other item)");
    assert(cetta_mork_bridge_space_add_logical_atoms_from(raw_dst, counted_src, &changed));
    assert(changed == 3);
    assert(cetta_mork_bridge_space_size(raw_dst, &size));
    assert(size == 2);
    if (!cetta_mork_bridge_space_dump_expr_atoms(raw_dst, &packet, &len, &atom_count))
        fail_bridge("counted-to-raw expr row dump");
    assert(atom_count == 2);
    cetta_mork_bridge_bytes_free(packet, len);

    add_contextual_edge_xx(context_src);
    assert(cetta_mork_bridge_space_add_logical_atoms_from(
        context_dst, context_src, &changed));
    assert(changed == 1);
    assert_contextual_exact_dump_succeeds(context_dst);

    assert(cetta_mork_bridge_space_add_logical_atoms_from(
        context_raw_dst, context_src, &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_size(context_raw_dst, &size));
    assert(size == 1);
    assert(!cetta_mork_bridge_space_dump_contextual_exact_atoms(
        context_raw_dst, &packet, &len, &atom_count));
    assert(error_contains("opening context"));

    add_text(raw_self, "(raw self a)");
    add_text(raw_self, "(raw self b)");
    assert(cetta_mork_bridge_space_add_logical_atoms_from(raw_self, raw_self, &changed));
    assert(changed == 2);
    assert(cetta_mork_bridge_space_size(raw_self, &size));
    assert(size == 2);

    add_text(counted_self, "(counted self)");
    add_text(counted_self, "(counted self)");
    assert(cetta_mork_bridge_space_add_logical_atoms_from(
        counted_self, counted_self, &changed));
    assert(changed == 2);
    assert(cetta_mork_bridge_space_size(counted_self, &size));
    assert(size == 4);

    add_contextual_edge_xx(context_self);
    assert(cetta_mork_bridge_space_add_logical_atoms_from(
        context_self, context_self, &changed));
    assert(changed == 1);
    assert(cetta_mork_bridge_space_size(context_self, &size));
    assert(size == 2);
    assert_contextual_exact_dump_succeeds(context_self);

    cetta_mork_bridge_space_free(context_self);
    cetta_mork_bridge_space_free(counted_self);
    cetta_mork_bridge_space_free(raw_self);
    cetta_mork_bridge_space_free(context_raw_dst);
    cetta_mork_bridge_space_free(context_dst);
    cetta_mork_bridge_space_free(context_src);
    cetta_mork_bridge_space_free(raw_dst);
    cetta_mork_bridge_space_free(counted_src);
    cetta_mork_bridge_space_free(counted_dst);
    cetta_mork_bridge_space_free(raw_src);
}

static void test_low_level_load_act_replaces_existing_state(void) {
    const char *path = "runtime/test_mork_bridge_load_act_replace.act";
    CettaMorkSpaceHandle *src = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *dst = cetta_mork_bridge_space_new();
    uint64_t loaded = 0;
    uint64_t size = 0;

    assert(src != NULL);
    assert(dst != NULL);
    cleanup_act_artifact(path);

    add_text(src, "(loaded a)");
    add_text(src, "(loaded b)");
    dump_act(src, path);

    add_text(dst, "(keep row)");
    assert(cetta_mork_bridge_space_load_act_file(
        dst, (const uint8_t *)path, strlen(path), &loaded));
    assert(loaded == 2);
    assert(cetta_mork_bridge_space_size(dst, &size));
    assert(size == 2);
    assert_dump_contains(dst, "(loaded a)", true);
    assert_dump_contains(dst, "(loaded b)", true);
    assert_dump_contains(dst, "(keep row)", false);

    cleanup_act_artifact(path);
    cetta_mork_bridge_space_free(dst);
    cetta_mork_bridge_space_free(src);
}

static void test_low_level_load_act_missing_path_preserves_state(void) {
    const char *path = "runtime/test_mork_bridge_load_act_missing.act";
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new();
    uint64_t loaded = 99;
    uint64_t size = 0;

    assert(space != NULL);
    cleanup_act_artifact(path);

    add_text(space, "(keep row)");
    assert(!cetta_mork_bridge_space_load_act_file(
        space, (const uint8_t *)path, strlen(path), &loaded));
    assert(cetta_mork_bridge_space_size(space, &size));
    assert(size == 1);
    assert_dump_contains(space, "(keep row)", true);

    cetta_mork_bridge_space_free(space);
}

static void test_low_level_load_act_sidecar_read_failure_preserves_state(void) {
    const char *path = "runtime/test_mork_bridge_load_act_sidecar_failure.act";
    char sidecar[512];
    CettaMorkSpaceHandle *src = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *dst = cetta_mork_bridge_space_new();
    uint64_t loaded = 0;
    uint64_t size = 0;

    assert(src != NULL);
    assert(dst != NULL);
    cleanup_act_artifact(path);
    snprintf(sidecar, sizeof(sidecar), "%s.copies", path);

    add_text(src, "(loaded row)");
    dump_act(src, path);
    assert(mkdir(sidecar, 0700) == 0);

    add_text(dst, "(keep row)");
    assert(!cetta_mork_bridge_space_load_act_file(
        dst, (const uint8_t *)path, strlen(path), &loaded));
    assert(cetta_mork_bridge_space_size(dst, &size));
    assert(size == 1);
    assert_dump_contains(dst, "(keep row)", true);
    assert_dump_contains(dst, "(loaded row)", false);

    cleanup_act_artifact(path);
    cetta_mork_bridge_space_free(dst);
    cetta_mork_bridge_space_free(src);
}

static void test_low_level_load_act_legacy_sidecar_rejects_and_preserves_state(void) {
    const char *path = "runtime/test_mork_bridge_load_act_legacy_sidecar.act";
    char sidecar[512];
    CettaMorkSpaceHandle *src = cetta_mork_bridge_space_new();
    CettaMorkSpaceHandle *dst = cetta_mork_bridge_space_new();
    uint64_t loaded = 0;
    uint64_t size = 0;

    assert(src != NULL);
    assert(dst != NULL);
    cleanup_act_artifact(path);
    snprintf(sidecar, sizeof(sidecar), "%s.copies", path);

    add_text(src, "(loaded row)");
    dump_act(src, path);
    write_text_file(sidecar, "legacy row copies are unsupported now\n");

    add_text(dst, "(keep row)");
    assert(!cetta_mork_bridge_space_load_act_file(
        dst, (const uint8_t *)path, strlen(path), &loaded));
    assert(error_contains("legacy ACT copy sidecars are no longer supported"));
    assert(cetta_mork_bridge_space_size(dst, &size));
    assert(size == 1);
    assert_dump_contains(dst, "(keep row)", true);
    assert_dump_contains(dst, "(loaded row)", false);

    cleanup_act_artifact(path);
    cetta_mork_bridge_space_free(dst);
    cetta_mork_bridge_space_free(src);
}

static void test_low_level_dump_act_removes_stale_sidecar(void) {
    const char *path = "runtime/test_mork_bridge_dump_act_sidecar_cleanup.act";
    char sidecar[512];
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new();

    assert(space != NULL);
    cleanup_act_artifact(path);
    snprintf(sidecar, sizeof(sidecar), "%s.copies", path);

    add_text(space, "(saved row)");
    write_text_file(sidecar, "stale sidecar\n");
    assert(file_exists(sidecar));
    dump_act(space, path);
    assert(file_exists(path));
    assert(!file_exists(sidecar));

    cleanup_act_artifact(path);
    cetta_mork_bridge_space_free(space);
}

static void test_low_level_dump_act_publish_failure_restores_stale_sidecar(void) {
    const char *path = "runtime/test_mork_bridge_dump_act_publish_failure.act";
    char sidecar[512];
    struct stat st;
    CettaMorkSpaceHandle *space = cetta_mork_bridge_space_new();

    assert(space != NULL);
    cleanup_act_artifact(path);
    snprintf(sidecar, sizeof(sidecar), "%s.copies", path);

    add_text(space, "(saved row)");
    write_text_file(sidecar, "stale sidecar\n");
    assert(file_exists(sidecar));
    assert(mkdir(path, 0700) == 0);

    {
        uint64_t saved = 0;
        assert(!cetta_mork_bridge_space_dump_act_file(
            space, (const uint8_t *)path, strlen(path), &saved));
    }

    assert(file_exists(sidecar));
    assert(stat(path, &st) == 0);
    assert(S_ISDIR(st.st_mode));

    cleanup_act_artifact(path);
    cetta_mork_bridge_space_free(space);
}

int main(void) {
    test_ground_counted_exact_atoms();
    test_variable_atoms_require_opening_context();
    test_variable_atoms_with_opening_context();
    test_contextual_exact_remove_keeps_requested_identity();
    test_text_remove_clears_contextual_exact_opening_context();
    test_contextual_query_atoms_open_exact_value_refs();
    test_contextual_query_atoms_split_exact_presentations();
    test_contextual_query_atoms_emit_query_slot_refs();
    test_clone_preserves_contextual_exact_atoms();
    test_structural_algebra_invalidates_contextual_exact_atoms();
    test_counted_structural_algebra_canonicalizes_support();
    test_logical_atom_transfer_between_raw_and_counted_spaces();
    test_low_level_load_act_replaces_existing_state();
    test_low_level_load_act_missing_path_preserves_state();
    test_low_level_load_act_sidecar_read_failure_preserves_state();
    test_low_level_load_act_legacy_sidecar_rejects_and_preserves_state();
    test_low_level_dump_act_removes_stale_sidecar();
    test_low_level_dump_act_publish_failure_restores_stale_sidecar();
    printf("PASS: mork bridge contextual exact rows\n");
    return 0;
}
