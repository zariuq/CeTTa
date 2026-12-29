/* Run the recording program. Only a Q-DAG stream crosses from its pool
 * into the checker, which runs the same Transform evaluator. */
#include "tcalc_binder.h"
#include "tcalc_memory.h"
#include "tcalc_pool.h"
#include "tcalc_qdag.h"
#include "tcalc_records.h"
#include "tcalc_syntax.h"
#include "../mam/cetta_qdag_frame.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char *bytes; size_t length; } Packet;

static Packet write_term(TcTerms *terms, TcTerm term, TcSpelling occurrence) {
    Packet packet = {0};
    FILE *out = tc_text_open(&packet.bytes, &packet.length);
    assert(out && tc_qdag_write(terms, term, occurrence, out) && tc_text_close(out));
    return packet;
}

static TcTerm read_term(TcTerms *terms, Packet packet, TcSpelling *occurrence) {
    FILE *in = fmemopen(packet.bytes, packet.length, "rb");
    assert(in);
    TcTerm root = tc_qdag_read(terms, in, occurrence);
    assert(!fclose(in));
    return root;
}

static TcTerm round_trip(TcTerms *target, Packet packet, TcSpelling *occurrence) {
    TcTerm root = read_term(target, packet, occurrence);
    assert(root);
    Packet again = write_term(target, root, *occurrence);
    assert(packet.length == again.length && !memcmp(packet.bytes, again.bytes, packet.length));
    free(again.bytes);
    return root;
}

static TcProgram *program(TcTerms *t, const char *path, const char *last) {
    char *text = NULL;
    size_t length = 0;
    FILE *out = tc_text_open(&text, &length);
    assert(out);
    if (path) {
        FILE *in = fopen(path, "r");
        assert(in);
        int c;
        while ((c = fgetc(in)) != EOF) fputc(c, out);
        assert(!ferror(in) && !fclose(in));
    }
    fprintf(out, "\n%s\n", last);
    assert(tc_text_close(out));
    TcSyntaxError error;
    TcDeclarations d;
    TcProgram *p = tc_read_program(t, text, length, &d, &error);
    if (!p) fprintf(stderr, "%zu:%zu %s\n", error.line, error.column, error.message);
    assert(p && !d.judgments && !d.goal.sort && !d.proof_claim && (!d.has_step || d.step == TC_STEP_ONE));
    free(d.region);
    free(text);
    return p;
}

static TcOutcomes *execute(TcProgram *p) {
    const TcInterpretation how = {.step = TC_STEP_ONE, .budget = 2000000, .shortcuts = TC_SHORTCUTS_CHECKED};
    TcOutcomes *results = tc_explore(p, &how);
    assert(results && tc_outcomes_finished(results) && tc_outcomes_complete_memory(results) &&
           !tc_outcomes_shortcuts_disagreed(results) && !tc_outcomes_decider_failed(results));
    return results;
}

static TcTerm single_atom(TcProgram *p) {
    size_t count;
    const TcTerm *atoms = tc_program_atoms(p, &count);
    assert(count == 1);
    return atoms[0];
}

/* Build (goal (P PROOF ARG ...) (@ (accepted))) without printing the
 * restored term, opening any binder or reparsing a copy of the proof. */
static bool replay(const char *checker, const char *claim, Packet packet) {
    TcTerms *terms = tc_terms_new();
    TcProgram *p = program(terms, checker, "");
    /* Read the claim as an operand. Its predicate may also spell a
     * top-level declaration, for example "admit" or "step". */
    char *text = NULL;
    size_t length = 0;
    FILE *out = tc_text_open(&text, &length);
    assert(out && fprintf(out, "(checked-operand %s)", claim) > 0 && tc_text_close(out));
    TcProgram *request = program(terms, NULL, text);
    free(text);
    TcTerm wrapper = single_atom(request);
    assert(tc_length(terms, wrapper) == 2);
    TcTerm goal = tc_item(terms, wrapper, 1);
    tc_program_free(request);
    TcSpelling spelling;
    TcTerm proof = round_trip(terms, packet, &spelling);
    uint32_t n = tc_length(terms, goal);
    assert(n && n < UINT32_MAX);
    TcTerm *items = calloc(n + 1, sizeof *items);
    assert(items);
    items[0] = tc_item(terms, goal, 0);
    items[1] = proof;
    for (uint32_t i = 1; i < n; ++i) items[i + 1] = tc_item(terms, goal, i);
    TcTerm call = tc_expression(terms, items, n + 1);
    free(items);
    TcTerm success = tc_symbol(terms, "accepted", 8);
    TcTerm accepted = tc_expression(terms, &success, 1);
    TcTerm reply = tc_binding_form(terms, TC_BINDER_QUOTE, &accepted, 1);
    TcTerm atom = tc_expression(terms, (TcTerm[]){tc_symbol(terms, "goal", 4), call, reply}, 3);
    assert(atom && tc_program_add_atom(p, atom));
    TcOutcomes *results = execute(p);
    bool ok = false;
    for (size_t i = 0; i < tc_outcomes_count(results); ++i) {
        size_t count;
        const TcTerm *atoms = tc_outcome_atoms(results, i, &count);
        if (count == 1 && atoms[0] == accepted) ok = true;
    }
    tc_outcomes_free(results);
    tc_program_free(p);
    tc_terms_free(terms);
    return ok;
}

static void recorded_goals(const char *recorder, const char *checker, const char *request, const char *claim) {
    TcTerms *terms = tc_terms_new();
    TcProgram *p = program(terms, recorder, request);
    TcTerm answer = tc_symbol(terms, "answer", 6);
    TcOutcomes *results = execute(p);
    size_t checked = 0, proofs = 0;
    for (size_t i = 0; i < tc_outcomes_count(results); ++i) {
        size_t count;
        const TcTerm *atoms = tc_outcome_atoms(results, i, &count);
        if (count != 1 || tc_length(terms, atoms[0]) < 2 || tc_item(terms, atoms[0], 0) != answer) continue;
        TcSpelling labels = tc_listed_spellings(terms, results, i, false);
        TcSpelling view = tc_spell_get(terms, labels, atoms[0], 0, tc_spelling(terms, atoms[0]));
        Packet packet = write_term(terms, tc_item(terms, atoms[0], 1), tc_spell_child(terms, view, 1));
        checked += replay(checker, claim, packet);
        free(packet.bytes);
        ++proofs;
    }
    printf("checked %zu of %zu\n", checked, proofs);
    tc_outcomes_free(results);
    tc_program_free(p);
    tc_terms_free(terms);
}

static void names(void) {
    static const char *const text = "(answer (x. (y. x)) (a. (b. a)) (@apply (z. z) F) (@ p) (* p))";
    TcTerms *t = tc_terms_new();
    TcProgram *p = program(t, NULL, text);
    TcTerm atom = single_atom(p);
    assert(tc_item(t, atom, 1) == tc_item(t, atom, 2));
    Packet packet = write_term(t, atom, tc_spelling(t, atom));
    tc_program_free(p);
    tc_terms_free(t);

    t = tc_terms_new();
    assert(tc_symbol(t, "unrelated", 9));
    TcSpelling spelling;
    TcTerm root = round_trip(t, packet, &spelling);
    assert(tc_item(t, root, 1) == tc_item(t, root, 2));
    assert(tc_spell_child(t, spelling, 1) != tc_spell_child(t, spelling, 2));
    char *written;
    size_t length;
    FILE *out = tc_text_open(&written, &length);
    assert(out);
    tc_print_spelling(t, root, spelling, out);
    assert(tc_text_close(out) && !strcmp(text, written));
    free(written);
    free(packet.bytes);
    tc_terms_free(t);
}

static void literals(void) {
    TcTerms *t = tc_terms_new();
    TcTerm empty = 0;
    TcTerm items[] = {
        tc_expression(t, &empty, 0), tc_string(t, "a\0b", 3), tc_symbol(t, "a\0b", 3),
        tc_integer(t, INT64_MIN), tc_integer(t, -1), tc_integer(t, INT64_MAX), tc_integer(t, 0),
        tc_number(t, "9223372036854775808", 19), tc_number(t, "-9223372036854775809", 20),
        tc_symbol(t, "@", 1), tc_symbol(t, "*", 1)
    };
    TcTerm root = tc_expression(t, items, sizeof items / sizeof *items);
    Packet packet = write_term(t, root, 0);
    TcSpelling spelling = UINT32_MAX;
    assert(round_trip(t, packet, &spelling) == root && !spelling);
    free(packet.bytes);
    tc_terms_free(t);
}

/* At each level there are twice as many leaves in the unfolded tree.
 * Its last use releases the one bank slot in time for the parent. */
static void repeated(uint32_t depth) {
    TcTerms *terms = tc_terms_new();
    TcTerm root = tc_symbol(terms, "a", 1);
    for (uint32_t i = 0; i < depth; ++i) root = tc_expression(terms, (TcTerm[]){root, root}, 2);
    Packet packet = write_term(terms, root, 0);
    tc_terms_free(terms);
    const uint8_t *header = (const uint8_t *)packet.bytes;
    assert(cetta_qdag_get_u32le(header + 56) == 2 && cetta_qdag_get_u32le(header + 64) == 1);
    assert(packet.length < 5u * depth + 128);
    terms = tc_terms_new();
    TcTerm restored = read_term(terms, packet, NULL);
    assert(restored && tc_terms_live(terms) <= depth + 2);
    for (uint32_t i = 0; i < depth; ++i) {
        assert(tc_length(terms, restored) == 2 && tc_item(terms, restored, 0) == tc_item(terms, restored, 1));
        restored = tc_item(terms, restored, 0);
    }
    assert(restored == tc_symbol(terms, "a", 1));
    tc_terms_free(terms);
    free(packet.bytes);
}

/* More than a bitmap word of live slots. After the KEEP pass every
 * second last read makes a hole, reclaimed by a different definition. */
static void wide(void) {
    enum { WIDTH = 137 };
    TcTerms *terms = tc_terms_new();
    TcTerm fields[5 * WIDTH];
    for (uint32_t i = 0; i < WIDTH; ++i) {
        uint32_t slot = (2 * i) % WIDTH;
        fields[i] = tc_integer(terms, i);
        fields[WIDTH + i] = tc_integer(terms, WIDTH - i - 1);
        fields[2 * WIDTH + 2 * i] = tc_integer(terms, slot);
        fields[2 * WIDTH + 2 * i + 1] = tc_integer(terms, WIDTH + i);
        fields[4 * WIDTH + i] = tc_integer(terms, WIDTH + slot);
    }
    TcTerm root = tc_expression(terms, fields, 5 * WIDTH);
    Packet packet = write_term(terms, root, 0);
    const uint8_t *header = (const uint8_t *)packet.bytes;
    assert(cetta_qdag_get_u32le(header + 64) == WIDTH);
    TcSpelling spelling;
    assert(round_trip(terms, packet, &spelling) == root && !spelling);
    free(packet.bytes);
    tc_terms_free(terms);
}

static void refuse(TcTerms *t, Packet packet) {
    size_t before = tc_terms_live(t);
    TcSpelling spelling = UINT32_MAX;
    assert(!read_term(t, packet, &spelling) && !spelling && before == tc_terms_live(t));
}

static Packet framed(const uint8_t *body, size_t length, uint64_t records,
                     uint32_t stack, uint32_t slots) {
    CettaQdagHeader h = {.version = CETTA_QDAG_VERSION, .nsorts = 2, .profile_id = "TCTERM01",
                         .max_stack = {stack}, .max_slots = {slots}};
    Packet packet = {0};
    FILE *out = tc_text_open(&packet.bytes, &packet.length);
    CettaQdagFrameWriter frames;
    assert(out && cetta_qdag_fw_open(&frames, out, &h, 1));
    cetta_qdag_fw_put(&frames, body, length);
    assert(cetta_qdag_fw_close(&frames, records) && tc_text_close(out));
    return packet;
}

static void refused_body(TcTerms *t, const uint8_t *body, size_t length, uint64_t records,
                         uint32_t stack, uint32_t slots) {
    Packet packet = framed(body, length, records, stack, slots);
    refuse(t, packet);
    free(packet.bytes);
}

static void controls(void) {
    TcTerms *t = tc_terms_new();
    /* The three uses are a definition and a KEEP and TAKE from slot 0.
     * Each byte lies in its own frame, independent of record boundaries. */
    uint8_t body[] = {0x81, 1, 'a', 12, 0, 12, 1, 6, 3};
    Packet packet = framed(body, sizeof body, 4, 3, 1);
    TcTerm root = read_term(t, packet, NULL);
    assert(root && tc_length(t, root) == 3 && tc_item(t, root, 2) == tc_symbol(t, "a", 1));
    for (size_t i = 0; i < packet.length; ++i) {
        packet.bytes[i] ^= 1;
        refuse(t, packet);
        packet.bytes[i] ^= 1;
    }
    refuse(t, (Packet){packet.bytes, packet.length - 1});
    refuse(t, (Packet){packet.bytes, packet.length + 1}); /* includes the stream's trailing NUL */
    free(packet.bytes);
    /* Each of the following has correct frame and trailer hashes. */
    refused_body(t, body, sizeof body, 3, 3, 1); /* false record count */
    refused_body(t, body, sizeof body, 4, 2, 1); /* stack ceiling */
    refused_body(t, body, sizeof body, 4, 3, 0); /* no slot */
    body[4] = 1;
    refused_body(t, body, sizeof body, 4, 3, 1); /* use after TAKE */
    body[4] = body[6] = 0;
    refused_body(t, body, sizeof body, 4, 3, 1); /* unreleased slot */
    refused_body(t, (uint8_t[]){0x1f}, 1, 1, 1, 0); /* unknown opcode */
    refused_body(t, (uint8_t[]){1, 0xff, 0xff, 0xff, 0xff, 0x0f}, 6, 1, 1, 0); /* no such payload */
    refused_body(t, (uint8_t[]){8, 0}, 2, 1, 1, 0); /* loose index */
    refused_body(t, (uint8_t[]){8, 1, 7}, 3, 2, 1, 0); /* one binder short */
    refused_body(t, (uint8_t[]){7}, 1, 1, 1, 0); /* stack underflow */
    refused_body(t, (uint8_t[]){12, 1}, 2, 1, 1, 1); /* forward reference */
    refused_body(t, (uint8_t[]){3, 0x80, 0}, 3, 1, 1, 0); /* nonminimal integer */
    refused_body(t, (uint8_t[]){3, 1, 3, 2}, 4, 2, 2, 0); /* extra root */
    refused_body(t, (uint8_t[]){5, 1, '7'}, 3, 1, 1, 0); /* small integer claimed large */
    refused_body(t, (uint8_t[]){6, 0xff, 0xff, 0xff, 0xff, 0x0f}, 6, 1, 1, 0); /* impossible arity */

    /* A recipe for splicing a clause list is not the stored tuple. */
    const uint8_t recipe[] = {0x81, 7, 'c','l','a','u','s','e','s', 1, 5, '@','r','e','s','t',
                              12, 1, 6, 1, 6, 2, 6, 2};
    refused_body(t, recipe, sizeof recipe, 6, 3, 1);
    TcTerm index = tc_integer(t, 0);
    TcTerm invalid[] = {0, tc_local(t, 1), tc_unknown(t, 1), tc_issue_name(t, &t->issued),
                        tc_binding_form(t, TC_BINDER_INDEX, &index, 1),
                        tc_binding_form(t, TC_BINDER_NAME, &index, 1),
                        tc_binding(t, TC_BINDER_LAMBDA), tc_binding_form(t, TC_BINDER_LAMBDA, NULL, 0)};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        char *bytes;
        size_t length;
        FILE *out = tc_text_open(&bytes, &length);
        assert(out && !tc_qdag_write(t, invalid[i], 0, out) && tc_text_close(out));
        free(bytes);
    }
    tc_terms_free(t);
}

/* Send a legal native stream to a client with a bounded text display. */
static void display_limit(bool deep) {
    TcTerms *terms = tc_terms_new();
    TcTerm root = tc_symbol(terms, "a", 1);
    for (unsigned i = 0; i < (deep ? 1024u : 64u); ++i)
        root = tc_expression(terms, (TcTerm[]){root, root}, deep ? 1 : 2);
    assert(tc_qdag_write(terms, root, 0, stdout));
    tc_terms_free(terms);
}

int main(int argc, char **argv) {
    if (argc == 5) recorded_goals(argv[1], argv[2], argv[3], argv[4]);
    else if (argc == 2 && !strcmp(argv[1], "--deep")) display_limit(true);
    else if (argc == 2 && !strcmp(argv[1], "--shared")) display_limit(false);
    else if (argc == 1) {
        names();
        literals();
        wide();
        repeated(512);
        repeated(70000);
        controls();
        puts("Transform Q-DAG: binding, spelling, sharing, scope, frame and slot controls passed");
    } else return 2;
    return 0;
}
