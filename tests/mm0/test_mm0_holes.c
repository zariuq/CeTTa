/* Proofs with holes: what a theory keeps of a proof that uses `Sorry` or a row
 * without a proof, which axioms and open holes each theorem rests on, and what
 * changes when a hole is filled.
 *
 * Built twice: with the verifier alone, and with MM0_WITH_ENGINES, where the
 * engines made from the two language definitions read the same files. */
#include "mm0.h"
#include "mm0_internal.h"
#include "mm0_kernel.h"
#include "mm0_program.h"
#include "mm0_semantic.h"
#include "mmb_file.h"
#include "native/rule_module/rc_hole_ledger.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int checks, failures;
static const char *engine_name = "native";
static const CettaProofProgram *engine;      /* NULL: the verifier's own commands */

#define CHECK(cond, ...) do { \
    ++checks; \
    if (!(cond)) { ++failures; fprintf(stderr, "FAIL %s:%d (%s): ", __FILE__, __LINE__, engine_name); \
        fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

/* ---- loading and asking -------------------------------------------------- */

static Mm0Theory *theory_with_holes(void) {
    Mm0Theory *th = mm0_theory_new();
    if (!th || mm0_theory_permit_holes(th) != MM0_OK) abort();
    return th;
}

/* Without a specification when `spec` is NULL. */
static Mm0Status load(Mm0Theory *th, const Buf *file, const char *spec, Mm0Error *error) {
    Mm0Options options;
    mm0_options_init(&options);
    options.without_spec = !spec;
    size_t size = spec ? strlen(spec) : 0;
    if (!engine) return mm0_load_mmb(th, file->data, file->len, spec, size, &options, error);
    return mm0_load_mmb_with((Mm0Verification){.program = engine}, th,
                             (Mm0Source){.bytes = file->data, .size = file->len},
                             (Mm0Source){.bytes = (const uint8_t *)spec, .size = size}, &options, error);
}
/* The same file, read piece by piece. */
static Mm0Status load_stream(Mm0Theory *th, const Buf *file, Mm0Error *error) {
    Mm0Options options;
    mm0_options_init(&options);
    options.without_spec = true;
    FILE *stream = tmpfile();
    if (!stream || fwrite(file->data, 1, file->len, stream) != file->len) abort();
    rewind(stream);
    Mm0Status status = mm0_load_mmb_with((Mm0Verification){.program = engine}, th, (Mm0Source){.stream = stream},
                                         (Mm0Source){0}, &options, error);
    fclose(stream);
    return status;
}

static Mm0Theory *loaded(Buf file, const char *spec) {
    Mm0Theory *th = theory_with_holes();
    Mm0Error error;
    Mm0Status status = load(th, &file, spec, &error);
    CHECK(status == MM0_OK, "a file with holes loads (%s: %s at %lld, %s)", mm0_status_name(status),
          error.reason ? error.reason : "", (long long)error.offset, error.decl);
    free(file.data);
    return th;
}

/* The file is refused with this reason, and the theory is as empty as before. */
static void refused(const char *what, Buf file, const char *reason) {
    Mm0Theory *th = theory_with_holes();
    Mm0Error error;
    Mm0Status status = load(th, &file, NULL, &error);
    CHECK(status == MM0_REFUSED, "%s: %s", what, mm0_status_name(status));
    CHECK(error.reason && strstr(error.reason, reason), "%s: the reason is '%s'", what,
          error.reason ? error.reason : "");
    CHECK(!th->norder && !rc_hole_ledger_len(mm0_theory_holes(th)), "%s: nothing is left behind", what);
    mm0_theory_free(th);
    free(file.data);
}

static uint32_t open_holes(const Mm0Theory *th) { return rc_hole_ledger_open_count(mm0_theory_holes(th)); }
static uint32_t all_holes(const Mm0Theory *th) { return rc_hole_ledger_len(mm0_theory_holes(th)); }

static bool same_ids(const uint32_t *have, uint32_t nhave, size_t n, const uint32_t *want) {
    return nhave == n && (!n || !memcmp(have, want, n * sizeof *want));
}
#define IDS(...) sizeof (uint32_t[]){__VA_ARGS__} / sizeof(uint32_t), (uint32_t[]){__VA_ARGS__}
#define NONE 0, NULL

/* The verdict on a theorem, and exactly the axioms and open holes below it. */
static bool rests_on(Mm0Theory *th, uint32_t thm, Mm0ThmVerdict verdict, size_t naxioms,
                     const uint32_t *axioms, size_t nholes, const uint32_t *holes) {
    Mm0Basis b;
    if (mm0_theorem_basis(th, thm, &b) != MM0_OK) return false;
    bool ok = mm0_theorem_verdict(th, thm) == verdict && same_ids(b.axioms, b.naxioms, naxioms, axioms) &&
              same_ids(b.holes, b.nholes, nholes, holes);
    mm0_basis_free(&b);
    return ok;
}

/* An expression as text: x3 is variable 3, (2 x0 x1) is term 2 applied. */
static size_t show_at(char *out, size_t size, size_t at, const Mm0Expr *e) {
#define PRINT(...) at += (size_t)snprintf(out + (at < size ? at : size), at < size ? size - at : 0, __VA_ARGS__)
    if (!e) { PRINT("-"); return at; }
    if (e->var) { PRINT("x%u", (unsigned)e->head); return at; }
    PRINT("(%u", (unsigned)e->head);
    for (uint32_t i = 0; i < e->nargs; ++i) {
        PRINT(" ");
        at = show_at(out, size, at, e->args[i]);
    }
    PRINT(")");
#undef PRINT
    return at;
}
static bool shows(const Mm0Expr *e, const char *want) {
    char text[256];
    show_at(text, sizeof text, 0, e);
    if (!strcmp(text, want)) return true;
    fprintf(stderr, "the expression is %s\n", text);
    return false;
}

/* ---- proofs of a theorem without variables or hypotheses ------------------ */

static Mm0Decl *claim(Mm0Theory *th, uint32_t term) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) abort();
    Mm0Node *e = mm0_decl_app(d, term, NULL, 0);
    if (e) mm0_decl_concl(d, e);
    return d;
}
static uint32_t cite(Mm0Decl *d, uint32_t thm) {
    uint32_t row = UINT32_MAX;
    mm0_row_thm(d, thm, NULL, 0, NULL, 0, NULL, &row);
    return row;
}
static uint32_t leave(Mm0Decl *d, uint32_t term) {
    uint32_t row = UINT32_MAX;
    mm0_row_hole(d, mm0_decl_app(d, term, NULL, 0), &row);
    return row;
}
/* Finish a builder and return the theorem's index. */
static uint32_t admit(Mm0Decl *d, const char *name, uint32_t root) {
    uint32_t thm = UINT32_MAX;
    Mm0Status status = mm0_decl_finish_theorem(d, name, root, &thm);
    CHECK(status == MM0_OK, "%s is admitted (%s: %s)", name ? name : "a theorem without a name",
          mm0_status_name(status), mm0_decl_error(d)->reason);
    mm0_decl_free(d);
    return thm;
}
static bool ends(Mm0Decl *d, Mm0Status status, const char *reason) {
    const Mm0Error *error = mm0_decl_error(d);
    bool ok = error->status == status && (!reason || (error->reason && strstr(error->reason, reason)));
    if (!ok) fprintf(stderr, "the builder ends with %s: %s\n", mm0_status_name(error->status),
                     error->reason ? error->reason : "");
    mm0_decl_free(d);
    return ok;
}
/* Fill a hole that claims `term` with the theorem `thm`. */
static bool fills(Mm0Theory *th, uint32_t hole, uint32_t term, uint32_t thm, Mm0Status status, const char *reason) {
    Mm0Decl *d = claim(th, term);
    mm0_decl_fill_hole(d, hole, cite(d, thm));
    return ends(d, status, reason);
}

/* ---- a file with one hole ------------------------------------------------- */

enum { A0, T1, T2, T3 };   /* theorems of the file below */

static Buf one_hole(void) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, SORRY));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, THM, T1));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, THM, A0));
    return finish(&f);
}
static const char one_hole_spec[] =
    "provable sort wff; term p: wff; axiom A0: $ p $;"
    "theorem T1: $ p $; theorem T2: $ p $; theorem T3: $ p $;";

/* Unless holes are permitted before the first declaration, no incomplete proof
 * is accepted and no question about holes is answered. */
static void test_permission(void) {
    Buf file = one_hole();
    Mm0Error error;
    Mm0Theory *th = mm0_theory_new();
    if (!th) abort();
    CHECK(load(th, &file, NULL, &error) == MM0_REFUSED, "Sorry is refused: %s", mm0_status_name(error.status));
    CHECK(error.reason && strstr(error.reason, "Sorry"), "the reason names Sorry: %s", error.reason);
    CHECK(!th->norder && !mm0_theory_holes(th), "nothing is left behind");
    File complete = {0};
    uint32_t wff = add_sort(&complete, MM0_SORT_PROVABLE), p = add_term(&complete, wff, TYPES(over(wff, 0)));
    add_thm(&complete, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p));
    add_thm(&complete, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, THM, 0));
    Buf good = finish(&complete);
    CHECK(load(th, &good, NULL, &error) == MM0_OK, "a complete file loads");
    CHECK(mm0_theory_permit_holes(th) == MM0_MALFORMED && !mm0_theory_holes(th),
          "holes are not permitted after the first declaration");
    CHECK(mm0_theorem_verdict(th, 0) == MM0_VERDICT_AXIOM && mm0_theorem_verdict(th, 1) == MM0_VERDICT_VERIFIED &&
          mm0_theorem_verdict(th, 2) == MM0_VERDICT_ABSENT, "each proof of a strict theory is complete");
    Mm0Basis basis;
    CHECK(mm0_theorem_basis(th, 1, &basis) == MM0_MALFORMED && !basis.naxioms && !basis.nholes,
          "a strict theory does not know what its proofs use");
    Mm0Decl *d = claim(th, p);
    leave(d, p);
    CHECK(ends(d, MM0_REFUSED, "does not permit holes"), "a row without a proof is refused");
    CHECK(fills(th, 0, p, 0, MM0_MALFORMED, "unknown hole"), "there is no hole to fill");
    mm0_theory_free(th);
    free(good.data);

    /* A refused file takes its holes with it: the names are free again. */
    th = theory_with_holes();
    CHECK(mm0_theory_permit_holes(th) == MM0_OK, "holes may be permitted twice");
    Buf broken = {0};
    put(&broken, file.data, file.len);
    broken.data[broken.len - 6] = MMB_PROOF_SORRY;   /* the last command of the last proof */
    CHECK(load(th, &broken, NULL, &error) != MM0_OK && !th->norder && !all_holes(th),
          "a file that fails after a hole leaves no hole");
    CHECK(load(th, &file, one_hole_spec, &error) == MM0_OK && all_holes(th) == 1, "the theory loads the next file");
    Mm0Options only;
    mm0_options_init(&only);
    only.check_only = only.without_spec = true;
    Mm0Theory *empty = theory_with_holes();
    CHECK(mm0_load_mmb(empty, file.data, file.len, NULL, 0, &only, &error) == MM0_REFUSED,
          "a load that keeps nothing keeps no holes");
    mm0_theory_free(empty);
    mm0_theory_free(th);
    free(broken.data);
    free(file.data);
}

static void test_life_of_a_hole(void) {
    Mm0Theory *th = loaded(one_hole(), one_hole_spec);
    const uint32_t p = 0;
    RcHoleView hole = {0};
    CHECK(all_holes(th) == 1 && open_holes(th) == 1 && rc_hole_ledger_get(mm0_theory_holes(th), 0, &hole) &&
          hole.owner_id == T1 && !strcmp(hole.owner, "T1") && !strcmp(hole.name, "T1.hole.0") &&
          !strcmp(hole.kind, "sorry") && hole.line, "the file has one hole, of T1");
    CHECK(rests_on(th, A0, MM0_VERDICT_AXIOM, IDS(A0), NONE), "an axiom rests on itself");
    CHECK(rests_on(th, T1, MM0_VERDICT_ADMITTED, NONE, IDS(0)), "T1 has the hole");
    CHECK(rests_on(th, T2, MM0_VERDICT_DEPENDENT, NONE, IDS(0)), "T2 uses T1");
    CHECK(rests_on(th, T3, MM0_VERDICT_VERIFIED, IDS(A0), NONE), "T3 uses the axiom only");
    CHECK(mm0_theorem_verdict(th, 4) == MM0_VERDICT_ABSENT, "there is no fifth theorem");

    /* a later theorem that is admitted without a proof */
    Mm0Decl *d = claim(th, p);
    uint32_t t4 = admit(d, "T4", leave(d, p));
    CHECK(t4 == 4 && open_holes(th) == 2 && rests_on(th, t4, MM0_VERDICT_ADMITTED, NONE, IDS(1)), "T4 is admitted");
    CHECK(rc_hole_ledger_get(mm0_theory_holes(th), 1, &hole) && !strcmp(hole.name, "T4.hole.0") &&
          !strcmp(hole.kind, "admit"), "its hole is named after it");

    CHECK(fills(th, 0, p, T1, MM0_REFUSED, "rests on the hole"), "a hole is not filled with its own theorem");
    CHECK(fills(th, 0, p, T2, MM0_REFUSED, "rests on the hole"), "nor with one that uses its theorem");
    CHECK(open_holes(th) == 2, "a refused proof fills nothing");
    CHECK(fills(th, 0, p, t4, MM0_OK, NULL), "it is filled with a theorem that has another hole");
    CHECK(open_holes(th) == 1 && rests_on(th, T1, MM0_VERDICT_DEPENDENT, NONE, IDS(1)) &&
          rests_on(th, T2, MM0_VERDICT_DEPENDENT, NONE, IDS(1)), "then everything rests on that one");
    CHECK(fills(th, 1, p, T2, MM0_REFUSED, "rests on the hole"), "two holes do not fill each other");
    CHECK(fills(th, 1, p, T3, MM0_OK, NULL), "the last hole is filled");
    CHECK(!open_holes(th) && rc_hole_ledger_filled_count(mm0_theory_holes(th)) == 2, "no hole is open");
    CHECK(rests_on(th, T1, MM0_VERDICT_VERIFIED, IDS(A0), NONE) && rests_on(th, T2, MM0_VERDICT_VERIFIED, IDS(A0), NONE) &&
          rests_on(th, t4, MM0_VERDICT_VERIFIED, IDS(A0), NONE), "now everything rests on the axiom");
    CHECK(fills(th, 1, p, T3, MM0_REFUSED, "filled already"), "a hole is filled once");
    CHECK(fills(th, 2, p, T3, MM0_MALFORMED, "unknown hole"), "there is no third hole");
    mm0_theory_free(th);
}

/* ---- where a hole may not be --------------------------------------------- */

static void test_refusals(void) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, SORRY));
    add_def(&f, wff, TYPES(over(wff, 0)), CMDS(U_TERM, p), CMDS(TERM, p, SORRY));
    refused("Sorry in a definition", finish(&f), "Sorry");

    wff = add_sort(&f, MM0_SORT_PROVABLE);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, SORRY));
    refused("Sorry in an axiom", finish(&f), "Sorry");

    wff = add_sort(&f, MM0_SORT_PROVABLE);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(SORRY));
    refused("Sorry without a claim", finish(&f), "underflow");

    wff = add_sort(&f, MM0_SORT_PROVABLE);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, SORRY, SORRY));
    refused("Sorry for a proved claim", finish(&f), "stack slot");

    /* The conclusion has the right sort again, by a conversion that is
     * missing as well. */
    wff = add_sort(&f, MM0_SORT_PROVABLE);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    uint32_t set = add_sort(&f, 0), c = add_term(&f, set, TYPES(over(set, 0)));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, TERM, c, SORRY, CONV, SORRY));
    refused("a claim of a sort without proofs", finish(&f), "provable sort");

    /* A hole does not hide a fault beside it.  Two copies of p are not the
     * same expression, so Refl does not discharge the obligation. */
    wff = add_sort(&f, MM0_SORT_PROVABLE);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p, TERM, p, SORRY, CONV, REFL));
    refused("Sorry, then a wrong Refl", finish(&f), "Refl");

    /* The axiom has a not depending on x; the proof uses it where a does. */
    wff = add_sort(&f, MM0_SORT_PROVABLE);
    set = add_sort(&f, 0);
    p = add_term(&f, wff, TYPES(over(wff, 0)));
    uint32_t any = add_thm(&f, MMB_STMT_AXIOM, TYPES(bound(set, 0), over(wff, 0)), CMDS(U_REF, 1), CMDS(REF, 1));
    add_thm(&f, MMB_STMT_THM, TYPES(bound(set, 0), over(wff, 1)), CMDS(U_REF, 1),
            CMDS(TERM, p, SORRY, REF, 0, REF, 1, REF, 1, THM, any));
    refused("Sorry, then variables that are not disjoint", finish(&f), "disjoint variable violation");
}

/* ---- a hole under variables, hypotheses and dummies ----------------------- */

enum { WFF, SET };                  /* sorts */
enum { ALL, IMP };                  /* {x: set} (a: wff x): wff; (a b: wff): wff */
enum { ANY, CUT, FIRST, SECOND };   /* theorems: two axioms, two with holes */

/* A file that begins with these sorts, terms and axioms. */
static File with_cut(void) {
    File f = {0};
    add_sort(&f, MM0_SORT_PROVABLE);
    add_sort(&f, 0);
    add_term(&f, WFF, TYPES(bound(SET, 0), over(WFF, 1), over(WFF, 0)));
    add_term(&f, WFF, TYPES(over(WFF, 0), over(WFF, 0), over(WFF, 0)));
    /* any (a: wff): $ a $;  cut (a b: wff): $ a $ > $ a -> b $ > $ b $ */
    add_thm(&f, MMB_STMT_AXIOM, TYPES(over(WFF, 0)), CMDS(U_REF, 0), CMDS(REF, 0));
    add_thm(&f, MMB_STMT_AXIOM, TYPES(over(WFF, 0), over(WFF, 0)),
            CMDS(U_REF, 1, U_HYP, U_TERM, IMP, U_REF, 0, U_REF, 1, U_HYP, U_REF, 0),
            CMDS(REF, 0, HYP, REF, 0, REF, 1, TERM, IMP, HYP, REF, 1));
    return f;
}

static Buf in_context(void) {
    File f = with_cut();
    /* first {x: set} (a: wff x) (b: wff): $ a $ > $ b $, by the cut with
     * !y b for a new variable y; both premises are missing */
    add_thm(&f, MMB_STMT_THM, TYPES(bound(SET, 0), over(WFF, 1), over(WFF, 0)),
            CMDS(U_REF, 2, U_HYP, U_REF, 1),
            CMDS(REF, 1, HYP, DUMMY, SET, REF, 2, SAVED_TERM, ALL, SORRY,
                 REF, 5, REF, 2, TERM, IMP, SORRY, REF, 5, REF, 2, REF, 2, THM, CUT));
    /* second (a b: wff): $ a $ > $ b $ > $ b $, by the cut with a; a -> b is
     * missing, and one hypothesis is not stated before that */
    add_thm(&f, MMB_STMT_THM, TYPES(over(WFF, 0), over(WFF, 0)), CMDS(U_REF, 1, U_HYP, U_REF, 1, U_HYP, U_REF, 0),
            CMDS(REF, 0, HYP, REF, 2, REF, 0, REF, 1, TERM, IMP, SORRY,
                 REF, 1, HYP, REF, 0, REF, 1, REF, 1, THM, CUT));
    return finish(&f);
}

static bool has_dummy(const Mm0Hole *h) {
    const Mm0Binder *y = h->statement.nargs == 4 ? &h->statement.args[3] : NULL;
    return y && y->sort == SET && y->bound && y->ordinal == 1 && y->deps[0] == 2 && h->statement.nbound == 2;
}

/* A builder for the first hole of `first`, with one thing changed. */
enum Change { AS_STATED, NO_DUMMY, MORE_VARS, OTHER_SORT, NOT_BOUND, OTHER_DEPS, NO_HYP, MORE_HYPS, OTHER_HYP,
              OTHER_CLAIM, OTHER_ROW, OPEN_PROOF };
static Mm0Decl *first_hole(Mm0Theory *th, enum Change change, uint32_t *root) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) abort();
    const uint32_t x = 0;
    mm0_decl_binder(d, "x", SET, true, NULL, 0);
    mm0_decl_binder(d, "a", WFF, false, &x, change == OTHER_DEPS ? 0 : 1);
    mm0_decl_binder(d, "b", change == OTHER_SORT ? SET : WFF, false, NULL, 0);
    if (change != NO_DUMMY) mm0_decl_binder(d, "y", SET, change != NOT_BOUND, NULL, 0);
    if (change == MORE_VARS) mm0_decl_binder(d, "z", SET, false, NULL, 0);
    Mm0Node *a = mm0_decl_var(d, 1), *b = change == OTHER_SORT ? a : mm0_decl_var(d, 2);
    Mm0Node *y = mm0_decl_var(d, change == NO_DUMMY || change == NOT_BOUND || change == OTHER_CLAIM ? 0 : 3);
    Mm0Node *all[] = {y, b}, *goal = mm0_decl_app(d, ALL, all, 2);
    if (change != NO_HYP) mm0_decl_hyp(d, change == OTHER_HYP ? b : a);
    if (change == MORE_HYPS) mm0_decl_hyp(d, a);
    mm0_decl_concl(d, goal);
    if (change == OPEN_PROOF) mm0_row_hole(d, goal, root);
    else if (change == OTHER_ROW) mm0_row_hyp(d, 0, NULL, root);
    else mm0_row_thm(d, ANY, &goal, 1, NULL, 0, NULL, root);
    return d;
}

static void test_stream(void) {
    Buf file = in_context();
    Mm0Theory *read = theory_with_holes();
    Mm0Error error;
    CHECK(load_stream(read, &file, &error) == MM0_OK, "a stream with holes loads: %s", error.reason);
    Mm0Theory *th = loaded(file, NULL);
    CHECK(all_holes(read) == 3 && all_holes(th) == 3, "it has the holes of the file");
    for (uint32_t i = 0; i < all_holes(th) && i < all_holes(read); ++i)
        CHECK(mm0_theory_hole(read, i)->position == mm0_theory_hole(th, i)->position, "hole %u is where it was", (unsigned)i);
    CHECK(rests_on(read, FIRST, MM0_VERDICT_ADMITTED, IDS(CUT), IDS(0, 1)) &&
          rests_on(read, SECOND, MM0_VERDICT_ADMITTED, IDS(CUT), IDS(2)), "and they belong to the same theorems");
    mm0_theory_free(read);
    mm0_theory_free(th);
}

static void test_statements_of_holes(void) {
    Mm0Theory *th = loaded(in_context(), NULL);
    CHECK(all_holes(th) == 3, "the file has three holes");
    const Mm0Hole *h0 = mm0_theory_hole(th, 0), *h1 = mm0_theory_hole(th, 1), *h2 = mm0_theory_hole(th, 2);
    if (!h0 || !h1 || !h2) { mm0_theory_free(th); return; }
    CHECK(!mm0_theory_hole(th, 3), "a fourth hole is not found");
    CHECK(has_dummy(h0) && h0->statement.nhyps == 1 && shows(h0->statement.hyps[0], "x1") &&
          shows(h0->statement.concl, "(0 x3 x2)") && !h0->right, "the first hole is under the hypothesis and the dummy");
    CHECK(has_dummy(h1) && h1->statement.nhyps == 1 && shows(h1->statement.concl, "(1 (0 x3 x2) x2)"),
          "so is the second");
    CHECK(h2->statement.nargs == 2 && !h2->statement.nbound && h2->statement.nhyps == 1 &&
          shows(h2->statement.hyps[0], "x0") && shows(h2->statement.concl, "(1 x0 x1)"),
          "a later hypothesis does not belong to a hole");
    CHECK(h0->position < h1->position && h1->position < h2->position, "each hole has its place in the file");
    RcHoleView view = {0};
    CHECK(rc_hole_ledger_get(mm0_theory_holes(th), 1, &view) && view.index == 1 && view.owner_id == FIRST &&
          !strcmp(view.name, "#thm2:hole.1"), "a theorem without a name goes by its number");
    CHECK(rests_on(th, FIRST, MM0_VERDICT_ADMITTED, IDS(CUT), IDS(0, 1)) &&
          rests_on(th, SECOND, MM0_VERDICT_ADMITTED, IDS(CUT), IDS(2)), "the holes belong to their theorems");

    static const struct { enum Change change; const char *reason, *what; } wrong[] = {
        {NO_DUMMY, "variables", "a variable less"}, {MORE_VARS, "variables", "a variable more"},
        {OTHER_SORT, "variables", "a variable of another sort"},
        {NOT_BOUND, "variables", "a variable that is not bound"}, {OTHER_DEPS, "variables", "another dependency"},
        {NO_HYP, "hypotheses", "a hypothesis less"}, {MORE_HYPS, "hypotheses", "a hypothesis more"},
        {OTHER_HYP, "statement", "another hypothesis"}, {OTHER_CLAIM, "statement", "another conclusion"},
        {OTHER_ROW, "conclude", "a proof of something else"}, {OPEN_PROOF, "no holes of its own", "a proof with a hole"},
    };
    uint32_t root = 0;
    for (size_t i = 0; i < sizeof wrong / sizeof *wrong; ++i) {
        Mm0Decl *d = first_hole(th, wrong[i].change, &root);
        mm0_decl_fill_hole(d, 0, root);
        CHECK(ends(d, MM0_REFUSED, wrong[i].reason) && open_holes(th) == 3, "%s does not fill the hole", wrong[i].what);
    }
    Mm0Decl *d = first_hole(th, AS_STATED, &root);
    mm0_decl_fill_hole(d, 0, root + 1);
    CHECK(ends(d, MM0_MALFORMED, "root row") && open_holes(th) == 3, "a proof without its last row is none");
    d = first_hole(th, AS_STATED, &root);
    Mm0Conv conv = {0};
    mm0_conv_refl(d, mm0_row_concl(d, root), &conv);
    mm0_decl_fill_conversion(d, 0, &conv);
    CHECK(ends(d, MM0_REFUSED, "not a conversion") && open_holes(th) == 3, "a conversion does not fill a claim");
    d = first_hole(th, AS_STATED, &root);
    mm0_decl_fill_hole(d, 0, root);
    CHECK(ends(d, MM0_OK, NULL) && rests_on(th, FIRST, MM0_VERDICT_ADMITTED, IDS(ANY, CUT), IDS(1)),
          "a proof of the statement fills it");
    mm0_theory_free(th);

    /* late (b: wff): $ b $, by the cut with b, where b -> b comes by the cut
     * with !y b; the first of three holes comes before y. */
    File f = with_cut();
    uint32_t late = add_thm(&f, MMB_STMT_THM, TYPES(over(WFF, 0)), CMDS(U_REF, 0),
                            CMDS(REF, 0, SORRY, DUMMY, SET, REF, 0, SAVED_TERM, ALL, SORRY,
                                 REF, 2, REF, 0, REF, 0, SAVED_TERM, IMP, TERM, IMP, SORRY,
                                 REF, 2, REF, 3, REF, 3, THM, CUT, REF, 0, REF, 0, REF, 0, THM, CUT));
    th = loaded(finish(&f), NULL);
    h0 = mm0_theory_hole(th, 0);
    h1 = mm0_theory_hole(th, 1);
    CHECK(rests_on(th, late, MM0_VERDICT_ADMITTED, IDS(CUT), IDS(0, 1, 2)) && h0 && h0->statement.nargs == 1 &&
          !h0->statement.nbound && shows(h0->statement.concl, "x0"), "a later dummy does not belong to a hole");
    CHECK(h1 && h1->statement.nargs == 2 && h1->statement.nbound == 1 && h1->statement.args[1].bound &&
          h1->statement.args[1].sort == SET && shows(h1->statement.concl, "(0 x1 x0)"), "an earlier one does");
    mm0_theory_free(th);
}

/* ---- a missing conversion -------------------------------------------------- */

static void test_missing_conversion(void) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    uint32_t q = add_def(&f, wff, TYPES(over(wff, 0)), CMDS(U_TERM, p), CMDS(TERM, p));
    uint32_t ax = add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p));
    /* q from p; why q is p is missing */
    uint32_t t = add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, q), CMDS(TERM, q, TERM, p, THM, ax, CONV, SORRY));
    Buf file = finish(&f);
    Mm0Theory *strict = mm0_theory_new();
    Mm0Error error;
    CHECK(strict && load(strict, &file, NULL, &error) == MM0_REFUSED, "a strict theory refuses it");
    mm0_theory_free(strict);

    Mm0Theory *th = loaded(file, NULL);
    const Mm0Hole *h = mm0_theory_hole(th, 0);
    CHECK(h && shows(h->statement.concl, "(1)") && shows(h->right, "(0)"), "the hole has the two sides");
    CHECK(rests_on(th, t, MM0_VERDICT_ADMITTED, IDS(ax), IDS(0)), "the theorem rests on the axiom and the hole");
    CHECK(fills(th, 0, p, ax, MM0_REFUSED, "is a conversion"), "a proof of the right side does not fill it");
    Mm0Decl *d = claim(th, q);
    Mm0Conv unfold = {0}, other = {0};
    uint32_t row = 0;
    mm0_conv_unfold(d, q, NULL, 0, NULL, 0, &unfold);
    mm0_conv_symm(d, &unfold, &other);
    mm0_row_conv(d, &other, cite(d, ax), NULL, &row);
    mm0_decl_fill_hole(d, 0, row);
    CHECK(ends(d, MM0_REFUSED, "is a conversion") && open_holes(th) == 1, "nor does a proof of the left side");
    static const struct { Mm0Status status; const char *what; } wrong[] = {
        {MM0_REFUSED, "from the right side to the left"}, {MM0_REFUSED, "from the left side to itself"},
        {MM0_REFUSED, "from the right side to itself"}, {MM0_FOREIGN, "that was never issued"},
    };
    for (size_t i = 0; i < sizeof wrong / sizeof *wrong; ++i) {
        d = mm0_decl_new(th, NULL);
        if (!d) abort();
        Mm0Node *left = mm0_decl_app(d, q, NULL, 0), *right = mm0_decl_app(d, p, NULL, 0);
        other = (Mm0Conv){0};
        mm0_conv_unfold(d, q, NULL, 0, NULL, 0, &unfold);
        if (i == 0) mm0_conv_symm(d, &unfold, &other);
        else if (i < 3) mm0_conv_refl(d, i == 1 ? left : right, &other);
        mm0_decl_fill_conversion(d, 0, &other);
        CHECK(ends(d, wrong[i].status, NULL) && open_holes(th) == 1, "a conversion %s is refused", wrong[i].what);
    }
    d = mm0_decl_new(th, NULL);
    if (!d) abort();
    mm0_conv_unfold(d, q, NULL, 0, NULL, 0, &unfold);
    mm0_decl_fill_conversion(d, 0, &unfold);
    CHECK(ends(d, MM0_OK, NULL) && rests_on(th, t, MM0_VERDICT_VERIFIED, IDS(ax), NONE), "the definition fills it");

    /* q by the definition from p, which is left out */
    d = claim(th, q);
    mm0_conv_unfold(d, q, NULL, 0, NULL, 0, &unfold);
    mm0_conv_symm(d, &unfold, &other);
    mm0_row_conv(d, &other, leave(d, p), NULL, &row);
    t = admit(d, "converted", row);
    CHECK(rests_on(th, t, MM0_VERDICT_ADMITTED, NONE, IDS(1)), "a hole stays one below a conversion");
    mm0_theory_free(th);
}

/* ---- proofs given as data -------------------------------------------------- */

static void test_rows(void) {
    Mm0Theory *th = theory_with_holes();
    uint32_t p = 0, q = 0, axiom = 0, both = 0, t = 0;
    mm0_add_sort(th, "wff", MM0_SORT_PROVABLE, NULL);
    mm0_add_sort(th, "set", 0, NULL);
    Mm0Decl *d = mm0_decl_new(th, NULL);
    mm0_decl_finish_term(d, "p", 0, NULL, 0, &p);
    mm0_decl_free(d);
    d = mm0_decl_new(th, NULL);
    mm0_decl_finish_term(d, "q", 1, NULL, 0, &q);
    mm0_decl_free(d);
    d = claim(th, p);
    mm0_decl_finish_axiom(d, "p.ax", &axiom);
    mm0_decl_free(d);
    d = mm0_decl_new(th, NULL);
    for (unsigned i = 0; i < 2; ++i) mm0_decl_hyp(d, mm0_decl_app(d, p, NULL, 0));
    mm0_decl_concl(d, mm0_decl_app(d, p, NULL, 0));
    mm0_decl_finish_axiom(d, "both", &both);
    mm0_decl_free(d);

    /* one row without a proof, used twice, is one hole; two rows are two */
    d = claim(th, p);
    uint32_t hole = leave(d, p), other = leave(d, p), row = 0;
    mm0_row_thm(d, both, NULL, 0, (uint32_t[]){hole, hole}, 2, NULL, &row);
    mm0_row_thm(d, both, NULL, 0, (uint32_t[]){row, other}, 2, NULL, &row);
    t = admit(d, "twice", row);
    CHECK(all_holes(th) == 2 && rests_on(th, t, MM0_VERDICT_ADMITTED, IDS(both), IDS(0, 1)), "two rows are two holes");

    /* only what the last row depends on belongs to the proof */
    d = claim(th, p);
    leave(d, p);
    cite(d, t);
    uint32_t complete = admit(d, "complete", cite(d, axiom));
    CHECK(all_holes(th) == 2 && rests_on(th, complete, MM0_VERDICT_VERIFIED, IDS(axiom), NONE),
          "rows that the proof does not use leave it complete");
    d = claim(th, p);
    leave(d, p);
    mm0_decl_fill_hole(d, 0, cite(d, axiom));
    CHECK(ends(d, MM0_OK, NULL) && rests_on(th, t, MM0_VERDICT_ADMITTED, IDS(axiom, both), IDS(1)),
          "nor do they stand against filling a hole");

    d = claim(th, p);
    uint32_t user = admit(d, NULL, cite(d, t));
    CHECK(rests_on(th, user, MM0_VERDICT_DEPENDENT, IDS(axiom, both), IDS(1)), "a proof by an incomplete theorem is incomplete");
    d = claim(th, p);
    uint32_t unnamed = admit(d, NULL, leave(d, p));
    RcHoleView view = {0};
    CHECK(rests_on(th, unnamed, MM0_VERDICT_ADMITTED, NONE, IDS(2)) &&
          rc_hole_ledger_get(mm0_theory_holes(th), 2, &view) && !strcmp(view.name, "#thm5:hole.0"),
          "a hole of a theorem without a name");
    d = claim(th, p);
    uint32_t refusal = leave(d, q);
    CHECK(refusal == UINT32_MAX && ends(d, MM0_REFUSED, "provable sort"), "a claim has a provable sort");
    d = claim(th, p);
    mm0_decl_finish_theorem(d, "twice", leave(d, p), NULL);
    CHECK(ends(d, MM0_REFUSED, NULL) && all_holes(th) == 3, "a refused theorem opens no hole");

    /* What is asked about a theorem is forgotten with it. */
    size_t declarations = th->norder;
    Mm0ArenaMark mark = mm0_arena_mark(&th->arena);
    d = claim(th, p);
    t = admit(d, "taken.back", cite(d, axiom));
    CHECK(mm0_theorem_verdict(th, t) == MM0_VERDICT_VERIFIED, "a complete theorem");
    mm0_theory_rollback(th, declarations, mark);
    CHECK(mm0_theorem_verdict(th, t) == MM0_VERDICT_ABSENT, "that is taken back");
    Mm0ThmDecl unproved = {.name = "unproved", .depw = 1, .concl = th->thms[axiom].concl};
    CHECK(!mm0_theory_push_thm(th, &unproved, NULL) && th->nthms == t, "a theorem comes with what its proof uses");
    d = claim(th, p);
    CHECK(admit(d, "taken.back", leave(d, p)) == t && rests_on(th, t, MM0_VERDICT_ADMITTED, NONE, IDS(3)),
          "another theorem in its place");
    mm0_theory_free(th);
}

/* A claim may mention dummies; the hole then has them as variables. */
static void test_rows_with_dummies(void) {
    Mm0Theory *th = loaded(in_context(), NULL);
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) abort();
    mm0_decl_binder(d, "b", WFF, false, NULL, 0);
    mm0_decl_dummy(d, "y", SET);
    Mm0Node *b = mm0_decl_var(d, 0);
    mm0_decl_concl(d, b);
    Mm0Node *all_args[] = {mm0_decl_var(d, 1), b}, *all = mm0_decl_app(d, ALL, all_args, 2);
    Mm0Node *imp_args[] = {all, b}, *imp = mm0_decl_app(d, IMP, imp_args, 2);
    uint32_t premises[2] = {0}, root = 0;
    mm0_row_hole(d, all, &premises[0]);
    mm0_row_hole(d, imp, &premises[1]);
    mm0_row_thm(d, CUT, imp_args, 2, premises, 2, NULL, &root);
    uint32_t t = admit(d, "by.dummy", root);
    const Mm0Hole *h = mm0_theory_hole(th, 3);
    CHECK(t == 4 && all_holes(th) == 5 && h && h->statement.nargs == 2 && h->statement.args[1].bound &&
          h->statement.var_names[1] && !strcmp(h->statement.var_names[1], "y") && shows(h->statement.concl, "(0 x1 x0)"),
          "the dummy is a variable of the hole");
    CHECK(t < th->nthms && th->thms[t].nargs == 1, "and not of the theorem");
    d = mm0_decl_new(th, NULL);
    if (!d) abort();
    mm0_decl_binder(d, "b", WFF, false, NULL, 0);
    mm0_decl_binder(d, "z", SET, true, NULL, 0);
    all_args[0] = mm0_decl_var(d, 1);
    all_args[1] = mm0_decl_var(d, 0);
    all = mm0_decl_app(d, ALL, all_args, 2);
    mm0_decl_concl(d, all);
    mm0_row_thm(d, ANY, &all, 1, NULL, 0, NULL, &root);
    mm0_decl_fill_hole(d, 3, root);
    CHECK(ends(d, MM0_OK, NULL) && rests_on(th, t, MM0_VERDICT_ADMITTED, IDS(ANY, CUT), IDS(4)),
          "names of variables do not matter");
    mm0_theory_free(th);
}

/* ---- every verdict against a calculation by the definition ---------------- */

/* Theorems of random files prove p from up to three earlier theorems and leave
 * up to two holes.  The test keeps its own list of what each proof uses and
 * follows it afresh for every question. */
enum { AXIOMS = 6, THEOREMS = 40, MOST = 3, MOST_HOLES = 2 };
typedef struct { uint32_t cites[MOST]; uint32_t ncites, holes[MOST_HOLES], nholes; } Uses;
typedef struct {
    Uses thms[AXIOMS + THEOREMS];
    uint32_t filled_with[THEOREMS * MOST_HOLES];   /* a theorem, or 0: axiom 0 fills nothing */
} Record;
typedef struct { uint64_t axioms, holes[2]; } Below;

static uint32_t draw(uint32_t *state, uint32_t n) {
    *state = *state * UINT32_C(1664525) + UINT32_C(1013904223);
    return (*state >> 8) % n;
}
static void below(const Record *r, uint32_t thm, Below *b) {
    const Uses *u = &r->thms[thm];
    if (thm < AXIOMS) b->axioms |= UINT64_C(1) << thm;
    for (uint32_t i = 0; i < u->ncites; ++i) below(r, u->cites[i], b);
    for (uint32_t i = 0; i < u->nholes; ++i) {
        uint32_t h = u->holes[i];
        if (r->filled_with[h]) below(r, r->filled_with[h], b);
        else b->holes[h / 64] |= UINT64_C(1) << (h % 64);
    }
}
static bool is_set(const uint32_t *ids, uint32_t n, const uint64_t *bits, uint32_t limit) {
    uint32_t i = 0;
    for (uint32_t k = 0; k < limit; ++k)
        if ((bits[k / 64] >> (k % 64)) & 1 && (i == n || ids[i++] != k)) return false;
    return i == n;
}
static bool agrees(Mm0Theory *th, const Record *r, uint32_t thm) {
    Below want = {0};
    below(r, thm, &want);
    Mm0ThmVerdict verdict = want.holes[0] | want.holes[1] ? MM0_VERDICT_DEPENDENT : MM0_VERDICT_VERIFIED;
    for (uint32_t i = 0; i < r->thms[thm].nholes; ++i)
        if (!r->filled_with[r->thms[thm].holes[i]]) verdict = MM0_VERDICT_ADMITTED;
    if (thm < AXIOMS) verdict = MM0_VERDICT_AXIOM;
    Mm0Basis have;
    if (mm0_theorem_basis(th, thm, &have) != MM0_OK) return false;
    bool ok = mm0_theorem_verdict(th, thm) == verdict && is_set(have.axioms, have.naxioms, &want.axioms, AXIOMS) &&
              is_set(have.holes, have.nholes, want.holes, 128);
    mm0_basis_free(&have);
    return ok;
}

static void test_against_definition(uint32_t seed) {
    uint32_t state = seed, nholes = 0;
    static Record r;
    memset(&r, 0, sizeof r);
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    /* axiom 0 joins two proofs: every theorem below uses it */
    add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p, U_HYP, U_TERM, p, U_HYP, U_TERM, p),
            CMDS(TERM, p, HYP, TERM, p, HYP, TERM, p));
    for (uint32_t i = 1; i < AXIOMS; ++i)
        add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p));
    for (uint32_t i = AXIOMS; i < AXIOMS + THEOREMS; ++i) {
        Uses *u = &r.thms[i];
        Buf proof = {0};
        uint32_t ncites = 1 + draw(&state, MOST - 1);
        for (uint32_t c = 0; c < ncites; ++c) {
            u->cites[c] = 1 + draw(&state, i - 1);
            command(&proof, TERM, p);
            command(&proof, THM, u->cites[c]);
        }
        u->nholes = draw(&state, 4) ? 0 : 1 + draw(&state, MOST_HOLES);
        for (uint32_t h = 0; h < u->nholes; ++h) {
            u->holes[h] = nholes++;
            command(&proof, TERM, p);
            command(&proof, SORRY);
        }
        for (uint32_t joins = ncites + u->nholes; joins > 1; --joins) {
            command(&proof, TERM, p);
            command(&proof, THM, 0);
        }
        if (ncites + u->nholes > 1) u->cites[ncites++] = 0;
        u->ncites = ncites;
        add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), proof);
    }
    Mm0Theory *th = loaded(finish(&f), NULL);
    CHECK(all_holes(th) == nholes, "seed %u: %u holes", (unsigned)seed, (unsigned)nholes);
    unsigned wrong = 0, accepted = 0, refusals = 0;
    for (uint32_t t = 0; t < AXIOMS + THEOREMS; ++t) wrong += !agrees(th, &r, t);
    for (uint32_t turn = 0; nholes && turn < 4 * nholes; ++turn) {
        uint32_t h = draw(&state, nholes), t = 1 + draw(&state, AXIOMS + THEOREMS - 1);
        if (r.filled_with[h]) continue;
        Below b = {0};
        below(&r, t, &b);
        bool rests = (b.holes[h / 64] >> (h % 64)) & 1;
        if (!fills(th, h, p, t, rests ? MM0_REFUSED : MM0_OK, NULL)) ++wrong;
        if (rests) ++refusals;
        else { r.filled_with[h] = t; ++accepted; }
        for (uint32_t k = 0; k < AXIOMS + THEOREMS; ++k) wrong += !agrees(th, &r, k);
    }
    CHECK(!wrong, "seed %u: %u of the verdicts differ from the definition", (unsigned)seed, wrong);
    CHECK(accepted > 0, "seed %u fills a hole (%u refused)", (unsigned)seed, refusals);
    mm0_theory_free(th);
}

/* ---- growth ----------------------------------------------------------------- */

/* n theorems, each by the one before and a hole of its own: the holes below
 * them are n(n+1)/2. */
static Buf chain(uint32_t n) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p, U_HYP, U_TERM, p, U_HYP, U_TERM, p),
            CMDS(TERM, p, HYP, TERM, p, HYP, TERM, p));
    add_thm(&f, MMB_STMT_AXIOM, NO_ARGS, CMDS(U_TERM, p), CMDS(TERM, p));
    for (uint32_t i = 2; i < n; ++i)
        add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p),
                CMDS(TERM, p, THM, i - 1, TERM, p, SORRY, TERM, p, THM, 0));
    return finish(&f);
}

/* One theorem with n hypotheses and n holes.  Claim k + 1 contains claim k. */
static Buf nest(uint32_t n) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    uint32_t imp = add_term(&f, wff, TYPES(over(wff, 0), over(wff, 0), over(wff, 0)));
    /* p > a > p for every a */
    uint32_t drop = add_thm(&f, MMB_STMT_AXIOM, TYPES(over(wff, 0)),
                            CMDS(U_TERM, p, U_HYP, U_REF, 0, U_HYP, U_TERM, p),
                            CMDS(TERM, p, HYP, REF, 0, HYP, TERM, p));
    Buf pattern = {0}, proof = {0};
    command(&pattern, U_TERM, p);
    command(&proof, SAVED_TERM, p);       /* heap 0; the hypotheses are 1 to n */
    for (uint32_t i = 0; i < n; ++i) {
        command(&pattern, U_HYP);
        command(&pattern, U_TERM, p);
        if (i) command(&proof, REF, 0);
        command(&proof, HYP);
    }
    command(&proof, REF, 1);
    for (uint32_t i = 0; i < n; ++i) {
        command(&proof, REF, i ? n + i : 0);
        command(&proof, REF, 0);
        command(&proof, SAVED_TERM, imp); /* heap n + 1 + i */
        command(&proof, SORRY);
        command(&proof, REF, n + 1 + i);
        command(&proof, REF, 0);
        command(&proof, THM, drop);
    }
    add_thm(&f, MMB_STMT_THM, NO_ARGS, pattern, proof);
    return finish(&f);
}

/* Claims in which each part occurs twice in the next: 2^depth parts as a tree. */
static Buf doubling(uint32_t depth) {
    File f = {0};
    uint32_t wff = add_sort(&f, MM0_SORT_PROVABLE), p = add_term(&f, wff, TYPES(over(wff, 0)));
    uint32_t imp = add_term(&f, wff, TYPES(over(wff, 0), over(wff, 0), over(wff, 0)));
    uint32_t drop = add_thm(&f, MMB_STMT_AXIOM, TYPES(over(wff, 0)),
                            CMDS(U_TERM, p, U_HYP, U_REF, 0), CMDS(REF, 0, HYP, TERM, p));
    Buf proof = {0};
    command(&proof, SAVED_TERM, p);
    for (uint32_t i = 0; i < depth; ++i) {
        command(&proof, REF, i);          /* once more what is on the stack */
        command(&proof, SAVED_TERM, imp); /* heap i + 1 */
    }
    command(&proof, SORRY);
    command(&proof, REF, depth);
    command(&proof, REF, 0);
    command(&proof, THM, drop);
    add_thm(&f, MMB_STMT_THM, NO_ARGS, CMDS(U_TERM, p), proof);
    return finish(&f);
}

static size_t bytes_for(Buf file) {
    Mm0Theory *th = loaded(file, NULL);
    size_t bytes = mm0_theory_stats(th).bytes;
    mm0_theory_free(th);
    return bytes;
}

/* Processor time for the verdicts of all theorems of a chain, first with every
 * hole open and then with one filled; the best of five runs. */
static double verdict_time(uint32_t n) {
    Mm0Theory *th = loaded(chain(n), NULL);
    double best = 0;
    for (unsigned run = 0; run < 5; ++run) {
        /* only a filling makes the verdicts out of date */
        CHECK(fills(th, run, 0, 1, MM0_OK, NULL), "hole %u is filled", run);
        clock_t begin = clock();
        unsigned open = 0;
        for (uint32_t t = 0; t < n; ++t) open += mm0_theorem_verdict(th, t) == MM0_VERDICT_ADMITTED;
        double time = (double)(clock() - begin) + 1;
        CHECK(open == n - 2 - (run + 1), "%u theorems have an open hole", open);
        if (!run || time < best) best = time;
    }
    mm0_theory_free(th);
    return best;
}

static void test_growth(void) {
    /* Tables double, so four times the size may take five times the room. */
    size_t small = bytes_for(chain(1000)), large = bytes_for(chain(4000));
    CHECK(large < 5 * small, "a chain of theorems: %zu bytes, then %zu", small, large);
    small = bytes_for(nest(500));
    large = bytes_for(nest(2000));
    CHECK(large < 5 * small, "a theorem with many holes: %zu bytes, then %zu", small, large);
    small = bytes_for(doubling(10));
    large = bytes_for(doubling(20));
    CHECK(large < 5 * small, "claims with common parts: %zu bytes, then %zu", small, large);
    /* Eight times the theorems: 8 when the time is proportional, 64 when each
     * verdict looks at all the theorems below. */
    double few = verdict_time(4000), many = verdict_time(32000);
    CHECK(many < 24 * few, "verdicts: %.0f ticks, then %.0f", few, many);
}

/* ---- the entry kernel.mm0 of checked execution ------------------------------ */

#ifndef MM0_WITH_ENGINES
/* Runs last: it changes the entry's mode, and a mode set again starts its counts afresh. */
static void test_mode_controls(void) {
    RcKernelMode initial = mm0_kernel_get_mode();
    CHECK(initial == RC_KERNEL_COMPILED || initial == RC_KERNEL_DIFF || initial == RC_KERNEL_NATIVE_ORACLE,
          "current kernel mode is valid");
    FILE *quiet = tmpfile();
    CHECK(quiet != NULL, "a stream for the refusals");
    if (!quiet) return;
    CHECK(!cetta_check_configure("kernel.mm0=native", "test", quiet), "kernel.mm0=native refused");
    CHECK(!cetta_check_configure("kernel.mm0=compiled", "test", quiet), "kernel.mm0=compiled refused");
    CHECK(!cetta_check_configure("kernel.mm0=diff", "test", quiet), "kernel.mm0=diff refused");
    CHECK(!cetta_check_configure("kernel.mm0=native-oracle", "test", quiet), "kernel.mm0=native-oracle refused");
    CHECK(!cetta_check_configure("kernel.mm0=sampled:2", "test", quiet), "kernel.mm0 is never sampled");
    CHECK(mm0_kernel_get_mode() == initial, "a refused setting changes nothing");
    CHECK(cetta_check_configure("kernel.mm0=checked", "test", quiet) && mm0_kernel_get_mode() == RC_KERNEL_DIFF,
          "kernel.mm0=checked runs both kernels");
    CHECK(cetta_check_configure("kernel.mm0=fast", "test", quiet) &&
          mm0_kernel_get_mode() == RC_KERNEL_NATIVE_ORACLE, "kernel.mm0=fast runs the native kernel alone");
    CHECK(cetta_check_configure("kernel.mm0=reference", "test", quiet) &&
          mm0_kernel_get_mode() == RC_KERNEL_COMPILED, "kernel.mm0=reference runs the compiled kernel");
    fclose(quiet);
    const char *restore = initial == RC_KERNEL_DIFF ? "kernel.mm0=checked"
                        : initial == RC_KERNEL_NATIVE_ORACLE ? "kernel.mm0=fast" : "kernel.mm0=reference";
    CHECK(cetta_check_configure(restore, "test", stderr) && mm0_kernel_get_mode() == initial,
          "the mode the run started with is restored");
}
#endif

/* ----------------------------------------------------------------------------- */

/* What depends on reading a file; every engine gives the same answers. */
static void test_files(void) {
    test_permission();
    test_life_of_a_hole();
    test_refusals();
    test_stream();
    test_statements_of_holes();
    test_missing_conversion();
    for (uint32_t seed = 1; seed <= 20; ++seed) test_against_definition(seed);
    test_growth();
}

int main(void) {
    test_files();
    test_rows();
    test_rows_with_dummies();
#ifdef MM0_WITH_ENGINES
    static const struct { CettaProofEngine engine; const char *name; } engines[] = {
        {CETTA_ENGINE_METTA, "metta"}, {CETTA_ENGINE_DERIVED, "derived"}
    };
    for (size_t i = 0; i < sizeof engines / sizeof *engines; ++i) {
        CettaProofProgram program = {0};
        engine_name = engines[i].name;
        if (!cetta_proof_program_open(&program, CETTA_CHECK_KERNEL_MM0, engines[i].engine, &mm0_instructions)) {
            CHECK(false, "the engine opens");
            continue;
        }
        engine = &program;
        test_files();
        engine = NULL;
        cetta_proof_program_close(&program);
    }
#else
    test_mode_controls();
#endif
    printf("Mm0HolesSummary %d %d\n", checks, failures);
    return failures != 0;
}
