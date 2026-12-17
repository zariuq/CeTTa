/* Tests of the native MM0 core: MMB loading, the semantic route and
 * declaration admission.  Usage: test_mm0 HOL.MMB HOL.MM0 */
#include "mm0.h"
#include "mm0_internal.h"
#include "mm0_program.h"
#include "mm0_semantic.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int checks, failures;
#define CHECK(cond, ...) do { \
    ++checks; \
    if (!(cond)) { ++failures; fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); \
        fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

static unsigned char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *buf = malloc((size_t)n + 1);
    if (buf && fread(buf, 1, (size_t)n, f) != (size_t)n) { free(buf); buf = NULL; }
    fclose(f);
    if (buf) { buf[n] = 0; *len = (size_t)n; }
    return buf;
}

/* A poll function that asks to stop at its third call. */
static bool stop_after_three(void *context) {
    long *calls = context;
    return ++*calls >= 3;
}

/* ---- a small s-expression reader for test statements ---------------------
 * Symbols are variables of the builder; (f a b) applies term f.  Variable
 * names are the builder's binder names. */
typedef struct { Mm0Decl *d; Mm0Theory *th; const char **names; uint32_t nnames; } Reader;

static void skip(const char **p) { while (**p == ' ' || **p == '\n') ++*p; }

static Mm0Node *read_expr(Reader *r, const char **p) {
    skip(p);
    if (**p == '(') {
        ++*p;
        skip(p);
        const char *start = *p;
        while (**p && **p != ' ' && **p != ')' && **p != '(') ++*p;
        uint32_t term;
        if (!mm0_names_get(&r->th->term_names, start, (size_t)(*p - start), &term)) return NULL;
        Mm0Node *args[16];
        uint32_t n = 0;
        for (;;) {
            skip(p);
            if (**p == ')') { ++*p; break; }
            if (n == 16 || !**p) return NULL;
            if (!(args[n++] = read_expr(r, p))) return NULL;
        }
        return mm0_decl_app(r->d, term, args, n);
    }
    const char *start = *p;
    while (**p && **p != ' ' && **p != ')' && **p != '(' && **p != '\n') ++*p;
    for (uint32_t i = 0; i < r->nnames; ++i)
        if (strlen(r->names[i]) == (size_t)(*p - start) && !strncmp(r->names[i], start, (size_t)(*p - start)))
            return mm0_decl_var(r->d, i);
    return NULL;
}

static Mm0Node *expr(Reader *r, const char *text) {
    const char *p = text;
    return read_expr(r, &p);
}

static uint32_t sort_of(Mm0Theory *th, const char *name) {
    uint32_t s = UINT32_MAX;
    mm0_names_get(&th->sort_names, name, strlen(name), &s);
    return s;
}
static uint32_t term_of(Mm0Theory *th, const char *name) {
    uint32_t t = UINT32_MAX;
    mm0_names_get(&th->term_names, name, strlen(name), &t);
    return t;
}
static uint32_t thm_of(Mm0Theory *th, const char *name) {
    uint32_t t = UINT32_MAX;
    mm0_names_get(&th->thm_names, name, strlen(name), &t);
    return t;
}

/* ---- MMB loading --------------------------------------------------------- */

/* Neither interruption nor an incomplete specification can publish a
 * partial theory, even after a prefix was retained by the caller. */
static void stream_hol(const char *binary, const char *source, size_t bytes) {
    FILE *p = fopen(binary, "rb"), *s = fopen(source, "rb");
    Mm0Theory *th = mm0_theory_new();
    if (!th || !p || !s) abort();
    Mm0TheoryStats counts = {0};
    uint64_t read = 0;
    Mm0Verification check = {.counts=&counts, .bytes_read=&read};
    Mm0Source proof = {.stream=p}, spec = {.stream=s};
    Mm0Options opt;
    mm0_options_init(&opt);
    long polls = 0;
    opt.poll = stop_after_three;
    opt.poll_context = &polls;
    Mm0Error err;
    CHECK(mm0_load_mmb_with(check, th, proof, spec, &opt, &err) == MM0_INTERRUPTED && polls == 3,
          "interrupted proof and specification");
    CHECK(!th->norder && !counts.sorts && !read, "interrupted streams publish no counts or theory");
    rewind(p);
    FILE *short_spec = tmpfile();
    if (!short_spec || ftell(s) <= 0) abort();
    rewind(s);
    int byte;
    do {
        byte = fgetc(s);
        if (byte == EOF || fputc(byte, short_spec) == EOF) abort();
    } while (byte != ';');
    rewind(short_spec);
    CHECK(mm0_load_mmb_with(check, th, proof, (Mm0Source){.stream=short_spec}, NULL, &err)
          == MM0_REFUSED && err.line, "short specification on a stream");
    fclose(short_spec);
    CHECK(!th->norder && !counts.sorts && !read, "short input publishes no counts or theory");
    rewind(p);
    rewind(s);
    CHECK(mm0_load_mmb_with(check, th, proof, spec, NULL, &err) == MM0_OK, "reload after interruption");
    fclose(p);
    fclose(s);
    CHECK(read == bytes && counts.sorts == 3 && counts.terms == 34 && counts.theorems == 127,
          "exact counts including optional index");
    CHECK(thm_of(th, "syl") != UINT32_MAX && thm_of(th, "TRUTH") != UINT32_MAX,
          "admitted statement names survive both streams");
    mm0_theory_free(th);
}

static Mm0Theory *load_hol(const char *mmb_path, const char *spec_path) {
    size_t mlen, slen;
    unsigned char *mmb = slurp(mmb_path, &mlen), *spec = slurp(spec_path, &slen);
    CHECK(mmb && spec, "read hol files");
    if (!mmb || !spec) exit(2);
    stream_hol(mmb_path, spec_path, mlen);
    Mm0Theory *th = mm0_theory_new();
    Mm0Error err;
    Mm0Status st = mm0_load_mmb(th, mmb, mlen, (const char *)spec, slen, NULL, &err);
    CHECK(st == MM0_OK, "hol loads: %s %s", mm0_status_name(st), err.reason ? err.reason : "");
    Mm0TheoryStats stats = mm0_theory_stats(th);
    CHECK(stats.sorts == 3 && stats.terms == 34 && stats.theorems == 127, "hol table sizes");
    CHECK(thm_of(th, "syl") != UINT32_MAX && thm_of(th, "TRUTH") != UINT32_MAX, "spec names retained");

    /* a loaded theory is not reloaded */
    st = mm0_load_mmb(th, mmb, mlen, (const char *)spec, slen, NULL, &err);
    CHECK(st == MM0_REFUSED, "second load into a nonempty theory is refused");
    CHECK(mm0_theory_stats(th).theorems == 127, "refused load leaves the theory");

    /* budgets and interrupts stop the load and leave the target empty */
    Mm0Options opt;
    mm0_options_init(&opt);
    opt.budget = 1000;
    Mm0Theory *limited = mm0_theory_new();
    st = mm0_load_mmb(limited, mmb, mlen, (const char *)spec, slen, &opt, &err);
    CHECK(st == MM0_LIMIT, "budget stops the load");
    CHECK(mm0_theory_stats(limited).sorts == 0 && limited->norder == 0, "limited load is all or nothing");
    mm0_theory_free(limited);
    /* the caller's poll function interrupts (it runs once per window of
     * steps): INTERRUPTED, distinct from LIMIT, and nothing retained */
    long polls = 0;
    mm0_options_init(&opt);
    opt.poll = stop_after_three;
    opt.poll_context = &polls;
    Mm0Theory *stopped = mm0_theory_new();
    st = mm0_load_mmb(stopped, mmb, mlen, (const char *)spec, slen, &opt, &err);
    CHECK(st == MM0_INTERRUPTED && polls == 3, "the poll function interrupts the load (%s, %ld polls)",
          mm0_status_name(st), polls);
    CHECK(mm0_theory_stats(stopped).sorts == 0 && stopped->norder == 0, "an interrupted load is all or nothing");
    CHECK(mm0_load_mmb(stopped, mmb, mlen, (const char *)spec, slen, NULL, &err) == MM0_OK,
          "the theory loads after the interruption");
    mm0_theory_free(stopped);

    /* truncation before the proof stream's final END: never accepted.
     * (What follows it is the index, which is advisory.) */
    size_t end = mm0_le32(mmb + 24);
    while (end < mlen && mmb[end] != 0) end += mmb_cmd(mmb + end).data;
    CHECK(end < mlen, "found the end of the proof stream");
    int accepted = 0;
    for (size_t cut = 0; cut <= end; cut += 97) {
        Mm0Theory *t = mm0_theory_new();
        if (mm0_load_mmb(t, mmb, cut, (const char *)spec, slen, NULL, &err) == MM0_OK) ++accepted;
        mm0_theory_free(t);
    }
    CHECK(accepted == 0, "no truncated file verifies");

    /* a specification that stops early, or continues past the file */
    Mm0Theory *t = mm0_theory_new();
    st = mm0_load_mmb(t, mmb, mlen, (const char *)spec, slen / 2, NULL, &err);
    CHECK(st == MM0_REFUSED && err.line > 0, "short specification refused with a position");
    mm0_theory_free(t);
    size_t extra_len = slen + 64;
    char *extra = malloc(extra_len + 1);
    memcpy(extra, spec, slen);
    strcpy(extra + slen, "\ntheorem extra (P: wff): $ P |- P $;\n");
    t = mm0_theory_new();
    st = mm0_load_mmb(t, mmb, mlen, extra, strlen(extra), NULL, &err);
    CHECK(st == MM0_REFUSED, "specification beyond the file refused");
    mm0_theory_free(t);
    free(extra);

    /* mm0.md syntax repairs, byte-level blanks/UTF-8 front end, and unsupported commands */
    {
        /* Helper lambda-style checks via local macro */
        #define CHECK_SPEC_CASE(buf, blen, want_st, want_sub, label) do { \
            Mm0Theory *ct_ = mm0_theory_new(); \
            Mm0Error ce_ = {0}; \
            const char *sub_ = (want_sub); \
            Mm0Status cs_ = mm0_load_mmb(ct_, mmb, mlen, (buf), (blen), NULL, &ce_); \
            CHECK(cs_ == (want_st) && (sub_ == NULL || (ce_.reason && strstr(ce_.reason, sub_) != NULL)), \
                  "%s (got %s: %s)", (label), mm0_status_name(cs_), ce_.reason ? ce_.reason : "(none)"); \
            mm0_theory_free(ct_); \
        } while (0)

        /* 1. Sort modifiers out of order and repeated */
        const char *old_sort = "strict provable sort wff;";
        const char *hit_sort = strstr((const char *)spec, old_sort);
        CHECK(hit_sort != NULL, "hol.mm0 has strict provable sort wff");
        if (hit_sort) {
            size_t pre = (size_t)(hit_sort - (const char *)spec);
            size_t suf = slen - pre - strlen(old_sort);
            const char *rep_order = "provable strict sort wff;";
            char *b1 = malloc(pre + strlen(rep_order) + suf + 1);
            memcpy(b1, spec, pre);
            memcpy(b1 + pre, rep_order, strlen(rep_order));
            memcpy(b1 + pre + strlen(rep_order), hit_sort + strlen(old_sort), suf);
            CHECK_SPEC_CASE(b1, pre + strlen(rep_order) + suf, MM0_REFUSED,
                            "sort modifiers out of order or repeated", "spec sort modifiers out of order refused");
            free(b1);

            const char *rep_dup = "strict strict provable sort wff;";
            char *b2 = malloc(pre + strlen(rep_dup) + suf + 1);
            memcpy(b2, spec, pre);
            memcpy(b2 + pre, rep_dup, strlen(rep_dup));
            memcpy(b2 + pre + strlen(rep_dup), hit_sort + strlen(old_sort), suf);
            CHECK_SPEC_CASE(b2, pre + strlen(rep_dup) + suf, MM0_REFUSED,
                            "sort modifiers out of order or repeated", "spec repeated sort modifier refused");
            free(b2);
        }

        /* 2. Leading zero in precedence (prec 01) */
        const char *old_prec = "prec 1;";
        const char *hit_prec = strstr((const char *)spec, old_prec);
        CHECK(hit_prec != NULL, "hol.mm0 has prec 1;");
        if (hit_prec) {
            size_t pre = (size_t)(hit_prec - (const char *)spec);
            size_t suf = slen - pre - strlen(old_prec);
            const char *rep_prec = "prec 01;";
            char *bp = malloc(pre + strlen(rep_prec) + suf + 1);
            memcpy(bp, spec, pre);
            memcpy(bp + pre, rep_prec, strlen(rep_prec));
            memcpy(bp + pre + strlen(rep_prec), hit_prec + strlen(old_prec), suf);
            CHECK_SPEC_CASE(bp, pre + strlen(rep_prec) + suf, MM0_REFUSED,
                            "leading zero", "spec leading zero in precedence refused");
            free(bp);
        }

        /* 3. Identifier character as delimiter */
        {
            const char *pfx = "delimiter $ b $;\n";
            char *bd = malloc(strlen(pfx) + slen);
            memcpy(bd, pfx, strlen(pfx));
            memcpy(bd + strlen(pfx), spec, slen);
            CHECK_SPEC_CASE(bd, strlen(pfx) + slen, MM0_REFUSED,
                            "delimiter must not be an identifier character", "spec identifier delimiter refused");
            free(bd);
        }

        /* 4. Stray keywords after last statement */
        {
            const char *tail_max = "\nmax\n";
            char *bm = malloc(slen + strlen(tail_max));
            memcpy(bm, spec, slen);
            memcpy(bm + slen, tail_max, strlen(tail_max));
            CHECK_SPEC_CASE(bm, slen + strlen(tail_max), MM0_REFUSED,
                            "invalid command keyword", "spec stray trailing keyword max refused");
            free(bm);

            const char *tail_prec = "\nprec\n";
            char *bpr = malloc(slen + strlen(tail_prec));
            memcpy(bpr, spec, slen);
            memcpy(bpr + slen, tail_prec, strlen(tail_prec));
            CHECK_SPEC_CASE(bpr, slen + strlen(tail_prec), MM0_REFUSED,
                            "invalid command keyword", "spec stray trailing keyword prec refused");
            free(bpr);
        }

        /* 5. Byte-level blanks and UTF-8 front end */
        {
            static const struct { const char *name; const char *bytes; size_t blen; const char *sub; } bad_bytes[] = {
                {"spec NUL byte refused", "\0", 1, "Null character"},
                {"spec tab byte refused", "\t", 1, "forbidden whitespace"},
                {"spec CR byte refused", "\r", 1, "forbidden whitespace"},
                {"spec FF byte refused", "\f", 1, "forbidden whitespace"},
                {"spec VT byte refused", "\v", 1, "forbidden whitespace"},
                {"spec invalid UTF-8 0xFF refused", "-- \xff\n", 5, "invalid UTF-8"},
                {"spec overlong UTF-8 refused", "-- \xc0\xaf\n", 6, "invalid UTF-8"},
                {"spec UTF-8 surrogate refused", "-- \xed\xa0\x80\n", 7, "invalid UTF-8"},
            };
            for (size_t i = 0; i < sizeof bad_bytes / sizeof bad_bytes[0]; ++i) {
                char *bb = malloc(slen + bad_bytes[i].blen);
                memcpy(bb, spec, slen);
                memcpy(bb + slen, bad_bytes[i].bytes, bad_bytes[i].blen);
                CHECK_SPEC_CASE(bb, slen + bad_bytes[i].blen, MM0_MALFORMED,
                                bad_bytes[i].sub, bad_bytes[i].name);
                free(bb);
            }
            /* Positive control: valid multi-byte UTF-8 inside a comment is accepted */
            const char *good_utf8 = "-- valid UTF-8: \xc3\xa9 \xe2\x8a\xa2 \xf0\x9d\x90\x80\n";
            size_t glen = strlen(good_utf8);
            char *bg = malloc(slen + glen);
            memcpy(bg, spec, slen);
            memcpy(bg + slen, good_utf8, glen);
            CHECK_SPEC_CASE(bg, slen + glen, MM0_OK, NULL, "spec valid UTF-8 comment accepted");
            free(bg);
        }

        /* 6. Unsupported input, output, and import statements */
        {
            const char *imp = "import \"other.mm0\";\n";
            char *bi = malloc(strlen(imp) + slen);
            memcpy(bi, imp, strlen(imp));
            memcpy(bi + strlen(imp), spec, slen);
            CHECK_SPEC_CASE(bi, strlen(imp) + slen, MM0_UNSUPPORTED,
                            "import statements", "spec import refused as unsupported");
            free(bi);

            const char *inp = "input string: $ a $;\n";
            char *bin = malloc(strlen(inp) + slen);
            memcpy(bin, inp, strlen(inp));
            memcpy(bin + strlen(inp), spec, slen);
            CHECK_SPEC_CASE(bin, strlen(inp) + slen, MM0_UNSUPPORTED,
                            "input and output", "spec input refused as unsupported");
            free(bin);

            const char *outp = "output string: $ a $;\n";
            char *bout = malloc(strlen(outp) + slen);
            memcpy(bout, outp, strlen(outp));
            memcpy(bout + strlen(outp), spec, slen);
            CHECK_SPEC_CASE(bout, strlen(outp) + slen, MM0_UNSUPPORTED,
                            "input and output", "spec output refused as unsupported");
            free(bout);
        }

        /* 7. Phase D.0 mm0.md secondary-parsing tightenings:
         *    (1) lv tracking for infix left operands (`$ [ P ] -> A $` refused; `$ A -> [ P ] $` accepted),
         *    (2) exact role disjointness (prefix/notation head vs infix/infixy, declared const as var),
         *    (3) ab check on bound arguments and coercion parameters. */
        {
            /* Helper: replace first occurrence of needle in spec with rep */
            #define REPLACE_ONCE(needle, rep, out_buf, out_len) do { \
                const char *hit_ = strstr((const char *)spec, (needle)); \
                CHECK(hit_ != NULL, "hol.mm0 contains %s", (needle)); \
                if (hit_) { \
                    size_t pre_ = (size_t)(hit_ - (const char *)spec); \
                    size_t nlen_ = strlen(needle); \
                    size_t rlen_ = strlen(rep); \
                    size_t suf_ = slen - pre_ - nlen_; \
                    (out_len) = pre_ + rlen_ + suf_; \
                    (out_buf) = malloc((out_len) + 1); \
                    memcpy((out_buf), spec, pre_); \
                    memcpy((out_buf) + pre_, (rep), rlen_); \
                    memcpy((out_buf) + pre_ + rlen_, hit_ + nlen_, suf_); \
                } else { (out_buf) = NULL; (out_len) = 0; } \
            } while (0)

            /* (1) lv tracking for infix left operand: closed prec-25 notation `[ P ]` on LHS of prec-25 infixr `->` */
            {
                const char *anchor =
                    "term tydef: term > type;\n"
                    "term abs: term > term;\n"
                    "term rep: term > term;\n"
                    "axiom absT (G: wff) (A: type) (P t: term):\n"
                    "  $ T |- P: A -> bool $ > $ G |- P @ t $ >\n"
                    "  $ G |- abs P: A -> tydef P $;";
                const char *bad_lhs =
                    "term tydef: term > type;\n"
                    "notation tydef (a: term): type = ($[$:25) a ($]$:0);\n"
                    "term abs: term > term;\n"
                    "term rep: term > term;\n"
                    "axiom absT (G: wff) (A: type) (P t: term):\n"
                    "  $ T |- P: A -> bool $ > $ G |- P @ t $ >\n"
                    "  $ G |- abs P: [ P ] -> A $;";
                const char *good_rhs =
                    "term tydef: term > type;\n"
                    "notation tydef (a: term): type = ($[$:25) a ($]$:0);\n"
                    "term abs: term > term;\n"
                    "term rep: term > term;\n"
                    "axiom absT (G: wff) (A: type) (P t: term):\n"
                    "  $ T |- P: A -> bool $ > $ G |- P @ t $ >\n"
                    "  $ G |- abs P: A -> [ P ] $;";
                char *b1 = NULL, *b2 = NULL;
                size_t l1 = 0, l2 = 0;
                REPLACE_ONCE(anchor, bad_lhs, b1, l1);
                if (b1) {
                    CHECK_SPEC_CASE(b1, l1, MM0_REFUSED, "infix left operand, precedence mismatch",
                                    "spec D.0 (1) closed prec-25 notation on LHS of prec-25 infixr refused");
                    free(b1);
                }
                REPLACE_ONCE(anchor, good_rhs, b2, l2);
                if (b2) {
                    CHECK_SPEC_CASE(b2, l2, MM0_OK, NULL,
                                    "spec D.0 (1) closed prec-25 notation on RHS of prec-25 infixr accepted");
                    free(b2);
                }
            }

            /* (2) Exact role disjointness: prefix head vs infix, infix vs notation head,
             *     prefix head vs infixy, infixy vs notation head, declared constant as var */
            {
                const char *im_line = "term im: wff > wff > wff; infixr im: $|-$ prec 0;";
                const char *bad_pi = "term im: wff > wff > wff; infixr im: $|-$ prec 0;\nprefix im: $|-$ prec 0;";
                char *b1 = NULL; size_t l1 = 0;
                REPLACE_ONCE(im_line, bad_pi, b1, l1);
                if (b1) {
                    CHECK_SPEC_CASE(b1, l1, MM0_REFUSED, "token role conflict",
                                    "spec D.0 (2a) prefix head colliding with infix refused");
                    free(b1);
                }

                const char *lam_line = "notation lam {x: term} (t: type) (e: term x): term =\n  ($\\$:20) x ($:$:2) t ($.$:0) e;";
                const char *bad_ip = "notation lam {x: term} (t: type) (e: term x): term =\n  ($\\$:20) x ($:$:2) t ($.$:0) e;\ninfixr app: $\\$ prec 20;";
                char *b2 = NULL; size_t l2 = 0;
                REPLACE_ONCE(lam_line, bad_ip, b2, l2);
                if (b2) {
                    CHECK_SPEC_CASE(b2, l2, MM0_REFUSED, "token role conflict",
                                    "spec D.0 (2b) infix colliding with notation head refused");
                    free(b2);
                }

                const char *eqc_line = "notation eqc (A: type) (e1 e2: term): term =\n  ($=[$:50) A ($]$:0) e1 ($=$:50) e2;";
                const char *bad_piny = "notation eqc (A: type) (e1 e2: term): term =\n  ($=[$:50) A ($]$:0) e1 ($=$:50) e2;\nprefix eq: $=$ prec 50;";
                char *b3 = NULL; size_t l3 = 0;
                REPLACE_ONCE(eqc_line, bad_piny, b3, l3);
                if (b3) {
                    CHECK_SPEC_CASE(b3, l3, MM0_REFUSED, "token role conflict",
                                    "spec D.0 (2c) prefix head colliding with infixy constant refused");
                    free(b3);
                }

                const char *bad_inyp = "notation eqc (A: type) (e1 e2: term): term =\n  ($=[$:50) A ($]$:0) e1 ($\\$:20) e2;";
                char *b4 = NULL; size_t l4 = 0;
                REPLACE_ONCE(eqc_line, bad_inyp, b4, l4);
                if (b4) {
                    CHECK_SPEC_CASE(b4, l4, MM0_REFUSED, "token role conflict",
                                    "spec D.0 (2d) infixy constant colliding with notation head refused");
                    free(b4);
                }

                const char *id_line = "axiom id (P: wff): $ P |- P $;";
                const char *bad_cvar = "infixl an: $tok_const$ prec 1;\naxiom id (tok_const: wff): $ tok_const |- tok_const $;";
                char *b5 = NULL; size_t l5 = 0;
                REPLACE_ONCE(id_line, bad_cvar, b5, l5);
                if (b5) {
                    CHECK_SPEC_CASE(b5, l5, MM0_REFUSED, "unrecognized token",
                                    "spec D.0 (2e) declared notation constant as variable refused");
                    free(b5);
                }
            }

            /* (3) ab check on bound arguments and coercion parameters */
            {
                const char *lamt_line = "$ G; x: A |- t: B $ > $ G |- \\ x: A. t: A -> B $;";
                const char *bad_reg_arg = "$ G; x: A |- t: B $ > $ G |- \\ t: A. t: A -> B $;";
                const char *bad_app_arg = "$ G; x: A |- t: B $ > $ G |- \\ (x @ t): A. t: A -> B $;";
                char *b1 = NULL, *b2 = NULL; size_t l1 = 0, l2 = 0;
                REPLACE_ONCE(lamt_line, bad_reg_arg, b1, l1);
                if (b1) {
                    CHECK_SPEC_CASE(b1, l1, MM0_REFUSED, "expecting bound variable",
                                    "spec D.0 (3a) regular variable passed for bound binder refused");
                    free(b1);
                }
                REPLACE_ONCE(lamt_line, bad_app_arg, b2, l2);
                if (b2) {
                    CHECK_SPEC_CASE(b2, l2, MM0_REFUSED, "expecting bound variable",
                                    "spec D.0 (3b) compound expression passed for bound binder refused");
                    free(b2);
                }

                /* Coercion whose single parameter is bound `{x: s0}` -> refused with coercion type mismatch */
                static const unsigned char bcoe_mmb[92] = {
                    0x4d, 0x4d, 0x30, 0x42, 0x01, 0x02, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                    0x30, 0x00, 0x00, 0x00, 0x38, 0x00, 0x00, 0x00, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                    0x01, 0x00, 0x01, 0x00, 0x38, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
                    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0xc4, 0x05, 0x00, 0x00, 0x00, 0xc4, 0x05, 0x00,
                    0x00, 0x00, 0xc5, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
                };
                const char *bcoe_ok_spec = "sort s0; sort s1; term f {x: s0}: s1;\n";
                const char *bcoe_bad_spec = "sort s0; sort s1; term f {x: s0}: s1; coercion f: s0 > s1;\n";
                Mm0Theory *ct_ok = mm0_theory_new();
                Mm0Error ce_ok = {0};
                Mm0Status cs_ok = mm0_load_mmb(ct_ok, bcoe_mmb, sizeof bcoe_mmb,
                                               bcoe_ok_spec, strlen(bcoe_ok_spec), NULL, &ce_ok);
                CHECK(cs_ok == MM0_OK, "spec D.0 (3c) bound unary term without coercion accepted (%s: %s)",
                      mm0_status_name(cs_ok), ce_ok.reason ? ce_ok.reason : "(none)");
                mm0_theory_free(ct_ok);

                Mm0Theory *ct_bad = mm0_theory_new();
                Mm0Error ce_bad = {0};
                Mm0Status cs_bad = mm0_load_mmb(ct_bad, bcoe_mmb, sizeof bcoe_mmb,
                                                bcoe_bad_spec, strlen(bcoe_bad_spec), NULL, &ce_bad);
                CHECK(cs_bad == MM0_REFUSED && ce_bad.reason && strstr(ce_bad.reason, "coercion type mismatch") != NULL,
                      "spec D.0 (3d) coercion with bound parameter refused (got %s: %s)",
                      mm0_status_name(cs_bad), ce_bad.reason ? ce_bad.reason : "(none)");
                mm0_theory_free(ct_bad);

                /* D.3a binder tightenings matching mm0.md */
                {
                    /* (1) '._' dummy blank identifier refused */
                    const char *eqc_def = "def eqc (A: type) (e1 e2: term): term = $ eq A @ e1 @ e2 $;";
                    const char *bad_dot_blank = "def eqc (A: type) (e1 e2: term) (._: type): term = $ eq A @ e1 @ e2 $;";
                    char *bd1 = NULL; size_t ld1 = 0;
                    REPLACE_ONCE(eqc_def, bad_dot_blank, bd1, ld1);
                    if (bd1) {
                        CHECK_SPEC_CASE(bd1, ld1, MM0_REFUSED, "expecting an identifier, not '_'",
                                        "spec D.3a (1) '._' dummy blank refused");
                        free(bd1);
                    }

                    /* (2) '{_: s}' blank bound binder outside def refused */
                    const char *blank_bound_spec = "sort s0; sort s1; term f {_: s0}: s1;\n";
                    Mm0Theory *ct_bb = mm0_theory_new();
                    Mm0Error ce_bb = {0};
                    Mm0Status cs_bb = mm0_load_mmb(ct_bb, bcoe_mmb, sizeof bcoe_mmb,
                                                   blank_bound_spec, strlen(blank_bound_spec), NULL, &ce_bb);
                    CHECK(cs_bb == MM0_REFUSED && ce_bb.reason &&
                          strstr(ce_bb.reason, "expecting an identifier, not '_'") != NULL,
                          "spec D.3a (2) blank bound binder outside def refused (got %s: %s)",
                          mm0_status_name(cs_bb), ce_bb.reason ? ce_bb.reason : "(none)");
                    mm0_theory_free(ct_bb);

                    /* (3) empty variable group '(: s)' after hypothesis refused (and had_hyp preserved) */
                    const char *syl_line = "axiom syl (P Q R: wff): $ P |- Q $ > $ Q |- R $ > $ P |- R $;";
                    const char *bad_empty_after_hyp =
                        "axiom syl (P Q R: wff) (h1: $ P |- Q $) (: wff) (h2: $ Q |- R $): $ P |- R $;";
                    const char *bad_var_after_empty_after_hyp =
                        "axiom syl (P Q: wff) (h1: $ P |- Q $) (: wff) (R: wff) (h2: $ Q |- R $): $ P |- R $;";
                    char *bd3a = NULL, *bd3b = NULL; size_t ld3a = 0, ld3b = 0;
                    REPLACE_ONCE(syl_line, bad_empty_after_hyp, bd3a, ld3a);
                    if (bd3a) {
                        CHECK_SPEC_CASE(bd3a, ld3a, MM0_REFUSED, "hypotheses must follow variables",
                                        "spec D.3a (3a) empty variable group after hypothesis refused");
                        free(bd3a);
                    }
                    REPLACE_ONCE(syl_line, bad_var_after_empty_after_hyp, bd3b, ld3b);
                    if (bd3b) {
                        CHECK_SPEC_CASE(bd3b, ld3b, MM0_REFUSED, "hypotheses must follow variables",
                                        "spec D.3a (3b) variable group after empty group after hypothesis refused");
                        free(bd3b);
                    }
                }
            }
            #undef REPLACE_ONCE
        }
        #undef CHECK_SPEC_CASE
    }

    free(mmb);
    free(spec);
    return th;
}

/* ---- the semantic route on hol ------------------------------------------- */

static void hol_semantic(Mm0Theory *th) {
    uint32_t wff = sort_of(th, "wff"), term = sort_of(th, "term");
    size_t before = th->nthms;

    /* swap (P Q: wff): $ P; Q |- Q; P $  from ian, anr, anl */
    const char *names[] = {"P", "Q"};
    Mm0Decl *d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    mm0_decl_binder(d, "Q", wff, false, NULL, 0);
    Reader r = {d, th, names, 2};
    mm0_decl_concl(d, expr(&r, "(im (an P Q) (an Q P))"));
    uint32_t r1, r2, r3, idx;
    Mm0Node *pq = expr(&r, "(an P Q)"), *P = mm0_decl_var(d, 0), *Q = mm0_decl_var(d, 1);
    Mm0Node *a_anr[] = {P, Q}, *a_anl[] = {P, Q}, *a_ian[] = {pq, Q, P};
    mm0_row_thm(d, thm_of(th, "anr"), a_anr, 2, NULL, 0, NULL, &r1);
    mm0_row_thm(d, thm_of(th, "anl"), a_anl, 2, NULL, 0, NULL, &r2);
    uint32_t parents[] = {r1, r2};
    mm0_row_thm(d, thm_of(th, "ian"), a_ian, 3, parents, 2, NULL, &r3);
    Mm0Status st = mm0_decl_finish_theorem(d, "swap", r3, &idx);
    CHECK(st == MM0_OK, "swap proved: %s", mm0_decl_error(d)->reason ? mm0_decl_error(d)->reason : "");
    CHECK(th->nthms == before + 1 && thm_of(th, "swap") == idx, "swap admitted under its name");
    mm0_decl_free(d);

    /* an interrupted declaration admits nothing */
    long polls = 0;
    Mm0Options stop;
    mm0_options_init(&stop);
    stop.poll = stop_after_three;
    stop.poll_context = &polls;
    d = mm0_decl_new(th, &stop);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    mm0_decl_binder(d, "Q", wff, false, NULL, 0);
    r.d = d;
    mm0_decl_concl(d, expr(&r, "(im (an P Q) (an Q P))"));
    Mm0Node *s_pq[] = {mm0_decl_var(d, 0), mm0_decl_var(d, 1)};   /* nodes belong to their builder */
    for (int i = 0; i < 100000 && mm0_decl_error(d)->status == MM0_OK; ++i)
        mm0_row_thm(d, thm_of(th, "anr"), s_pq, 2, NULL, 0, NULL, &r1);
    CHECK(mm0_decl_error(d)->status == MM0_INTERRUPTED, "the poll function interrupts a declaration (%s)",
          mm0_status_name(mm0_decl_error(d)->status));
    CHECK(mm0_decl_finish_theorem(d, "swap_stopped", r1, &idx) == MM0_INTERRUPTED &&
          thm_of(th, "swap_stopped") == UINT32_MAX, "an interrupted declaration admits nothing");
    mm0_decl_free(d);

    /* parents in the wrong order are refused, and the theory is unchanged */
    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    mm0_decl_binder(d, "Q", wff, false, NULL, 0);
    r.d = d;
    mm0_decl_concl(d, expr(&r, "(im (an P Q) (an Q P))"));
    pq = expr(&r, "(an P Q)"); P = mm0_decl_var(d, 0); Q = mm0_decl_var(d, 1);
    Mm0Node *b_anr[] = {P, Q}, *b_anl[] = {P, Q}, *b_ian[] = {pq, Q, P};
    mm0_row_thm(d, thm_of(th, "anr"), b_anr, 2, NULL, 0, NULL, &r1);
    mm0_row_thm(d, thm_of(th, "anl"), b_anl, 2, NULL, 0, NULL, &r2);
    uint32_t swapped[] = {r2, r1};
    st = mm0_row_thm(d, thm_of(th, "ian"), b_ian, 3, swapped, 2, NULL, &r3);
    CHECK(st == MM0_REFUSED, "parents are ordered premises");
    st = mm0_decl_finish_theorem(d, "swap2", r3, &idx);
    CHECK(st == MM0_REFUSED && th->nthms == before + 1, "failed proof admits nothing");
    mm0_decl_free(d);

    /* a duplicated parent is two uses of one row: ian with G = P;P from id */
    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    r.d = d; r.nnames = 1;
    mm0_decl_concl(d, expr(&r, "(im P (an P P))"));
    P = mm0_decl_var(d, 0);
    Mm0Node *c_id[] = {P}, *c_ian[] = {P, P, P};
    mm0_row_thm(d, thm_of(th, "id"), c_id, 1, NULL, 0, NULL, &r1);
    uint32_t twice[] = {r1, r1};
    mm0_row_thm(d, thm_of(th, "ian"), c_ian, 3, twice, 2, NULL, &r2);
    st = mm0_decl_finish_theorem(d, "dup", r2, &idx);
    CHECK(st == MM0_OK, "a row cited twice");
    mm0_decl_free(d);

    /* conversion: from G |- a <=> b to G |- =[bool] a = b by unfolding bi */
    const char *cn[] = {"G", "a", "b"};
    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "G", wff, false, NULL, 0);
    mm0_decl_binder(d, "a", term, false, NULL, 0);
    mm0_decl_binder(d, "b", term, false, NULL, 0);
    r = (Reader){d, th, cn, 3};
    mm0_decl_hyp(d, expr(&r, "(im G (thm (bi a b)))"));
    mm0_decl_concl(d, expr(&r, "(im G (thm (eqc (bool) a b)))"));
    Mm0Node *ab[] = {mm0_decl_var(d, 1), mm0_decl_var(d, 2)};
    Mm0Conv unf = {0}, in_thm = {0}, refl_g = {0}, whole = {0};
    bool ok = mm0_conv_unfold(d, term_of(th, "bi"), ab, 2, NULL, 0, &unf) &&
              mm0_conv_cong(d, term_of(th, "thm"), &unf, 1, &in_thm) &&
              mm0_conv_refl(d, mm0_decl_var(d, 0), &refl_g);
    Mm0Conv parts[2] = {refl_g, in_thm};
    ok = ok && mm0_conv_cong(d, term_of(th, "im"), parts, 2, &whole);
    CHECK(ok, "conversion witnesses check");
    mm0_row_hyp(d, 0, NULL, &r1);
    mm0_row_conv(d, &whole, r1, NULL, &r2);
    st = mm0_decl_finish_theorem(d, "bi_eq", r2, &idx);
    CHECK(st == MM0_OK, "unfolding conversion proves the statement");
    mm0_decl_free(d);

    /* the conversion in the wrong direction does not match the parent */
    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "G", wff, false, NULL, 0);
    mm0_decl_binder(d, "a", term, false, NULL, 0);
    mm0_decl_binder(d, "b", term, false, NULL, 0);
    r.d = d;
    mm0_decl_hyp(d, expr(&r, "(im G (thm (bi a b)))"));
    mm0_decl_concl(d, expr(&r, "(im G (thm (eqc (bool) a b)))"));
    Mm0Node *ab2[] = {mm0_decl_var(d, 1), mm0_decl_var(d, 2)};
    mm0_conv_unfold(d, term_of(th, "bi"), ab2, 2, NULL, 0, &unf);
    mm0_conv_cong(d, term_of(th, "thm"), &unf, 1, &in_thm);
    mm0_conv_refl(d, mm0_decl_var(d, 0), &refl_g);
    Mm0Conv parts2[2] = {refl_g, in_thm};
    mm0_conv_cong(d, term_of(th, "im"), parts2, 2, &whole);
    Mm0Conv back;
    mm0_conv_symm(d, &whole, &back);
    mm0_row_hyp(d, 0, NULL, &r1);
    st = mm0_row_conv(d, &back, r1, NULL, &r2);
    CHECK(st == MM0_REFUSED, "reversed conversion refused");
    mm0_decl_free(d);

    /* out-of-range parent row indices at exact boundary (parent == nrows) */
    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    P = mm0_decl_var(d, 0);
    Mm0Conv c_p;
    mm0_conv_refl(d, P, &c_p);
    CHECK(mm0_row_conv(d, &c_p, 0, NULL, &r1) == MM0_MALFORMED, "conv parent row at nrows refused");
    mm0_decl_free(d);

    d = mm0_decl_new(th, NULL);
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    P = mm0_decl_var(d, 0);
    Mm0Node *d_id[] = {P}, *d_ian[] = {P, P, P};
    mm0_row_thm(d, thm_of(th, "id"), d_id, 1, NULL, 0, NULL, &r1);
    uint32_t oob[] = {r1, 1};
    CHECK(mm0_row_thm(d, thm_of(th, "ian"), d_ian, 3, oob, 2, NULL, &r2) == MM0_MALFORMED,
          "thm parent row at nrows refused");
    mm0_decl_free(d);
}

/* ---- binding, dependency and dummy cases --------------------------------- */

typedef struct { Mm0Theory *th; uint32_t wff, set, wi, wal, weq, z, ax5, isz, f2, f1; } Bind;

static Bind binding_theory(void) {
    Bind b = {0};
    b.th = mm0_theory_new();
    Mm0Error err;
    mm0_add_sort(b.th, "wff", MM0_SORT_STRICT | MM0_SORT_PROVABLE, &err);
    mm0_add_sort(b.th, "set", 0, &err);
    b.wff = 0; b.set = 1;
    Mm0Decl *d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.wff, false, NULL, 0);
    mm0_decl_binder(d, "b", b.wff, false, NULL, 0);
    CHECK(mm0_decl_finish_term(d, "wi", b.wff, NULL, 0, &b.wi) == MM0_OK, "term wi");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    uint32_t dep0[] = {0};
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    mm0_decl_binder(d, "a", b.wff, false, dep0, 1);
    CHECK(mm0_decl_finish_term(d, "wal", b.wff, NULL, 0, &b.wal) == MM0_OK, "term wal");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, false, NULL, 0);
    mm0_decl_binder(d, "b", b.set, false, NULL, 0);
    CHECK(mm0_decl_finish_term(d, "weq", b.wff, NULL, 0, &b.weq) == MM0_OK, "term weq");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_finish_term(d, "z", b.set, NULL, 0, &b.z) == MM0_OK, "term z");
    mm0_decl_free(d);
    /* axiom ax5 {x: set} (a: wff): $ a -> A. x a $ */
    const char *n5[] = {"x", "a"};
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    mm0_decl_binder(d, "a", b.wff, false, NULL, 0);
    Reader r = {d, b.th, n5, 2};
    mm0_decl_concl(d, expr(&r, "(wi a (wal x a))"));
    CHECK(mm0_decl_finish_axiom(d, "ax5", &b.ax5) == MM0_OK, "axiom ax5");
    mm0_decl_free(d);
    /* def isz {x: set}: wff x = $ x = z $ (its value depends on x) */
    const char *nz[] = {"x"};
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    r = (Reader){d, b.th, nz, 1};
    uint32_t ret0[] = {0};
    CHECK(mm0_decl_finish_def(d, "isz", b.wff, ret0, 1, expr(&r, "(weq x (z))"), &b.isz) == MM0_OK,
          "def isz with a declared dependency");
    mm0_decl_free(d);
    /* def f2 {.d1 .d2: set}: wff = $ A. d1 A. d2 d1 = d2 $ */
    const char *nf[] = {"d1", "d2"};
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_dummy(d, "d1", b.set);
    mm0_decl_dummy(d, "d2", b.set);
    r = (Reader){d, b.th, nf, 2};
    CHECK(mm0_decl_finish_def(d, "f2", b.wff, NULL, 0, expr(&r, "(wal d1 (wal d2 (weq d1 d2)))"), &b.f2) == MM0_OK,
          "def f2 with two dummies");
    mm0_decl_free(d);
    /* def f1 {.d .unused: set}: wff = $ A. d A. d d = d $ */
    const char *n1[] = {"d", "unused"};
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_dummy(d, "d", b.set);
    mm0_decl_dummy(d, "unused", b.set);
    r = (Reader){d, b.th, n1, 2};
    CHECK(mm0_decl_finish_def(d, "f1", b.wff, NULL, 0, expr(&r, "(wal d (wal d (weq d d)))"), &b.f1) == MM0_OK,
          "def f1 with an unused dummy");
    mm0_decl_free(d);
    return b;
}

/* Apply ax5 to (x, a) in a fresh builder with binders {y z: set} (p: wff)
 * and return the status. */
static Mm0Status apply_ax5(Bind *b, const char *x, const char *a) {
    const char *names[] = {"y", "w", "p"};
    Mm0Decl *d = mm0_decl_new(b->th, NULL);
    mm0_decl_binder(d, "y", b->set, true, NULL, 0);
    mm0_decl_binder(d, "w", b->set, true, NULL, 0);
    mm0_decl_binder(d, "p", b->wff, false, NULL, 0);
    Reader r = {d, b->th, names, 3};
    Mm0Node *args[] = {expr(&r, x), expr(&r, a)};
    uint32_t row;
    Mm0Status st = args[0] && args[1] ? mm0_row_thm(d, b->ax5, args, 2, NULL, 0, NULL, &row)
                                      : mm0_decl_error(d)->status;
    mm0_decl_free(d);
    return st;
}

static void binding_cases(void) {
    Bind b = binding_theory();
    CHECK(apply_ax5(&b, "y", "p") == MM0_OK, "ax5 with a fresh formula");
    CHECK(apply_ax5(&b, "y", "(weq w w)") == MM0_OK, "ax5 where the formula avoids x");
    CHECK(apply_ax5(&b, "y", "(weq y y)") == MM0_REFUSED, "ax5 where the formula uses x");
    /* the definition's value depends on its bound argument: mm0-c's
     * theorem-mode variable set drops it and accepts this */
    CHECK(apply_ax5(&b, "y", "(isz y)") == MM0_REFUSED, "ax5 with isz x: dependency through a bound argument");
    /* mm0.md Vars counts binder positions too, as mm0-rs does */
    CHECK(apply_ax5(&b, "y", "(wal y (weq w w))") == MM0_REFUSED, "x in a binder position of the formula");
    CHECK(apply_ax5(&b, "(z)", "p") == MM0_REFUSED, "a bound binder needs a bound variable");
    CHECK(apply_ax5(&b, "p", "p") == MM0_REFUSED, "a sort mismatch");

    /* definitions: undeclared free variables and dummy sorts */
    Mm0Error err;
    Mm0Decl *d = mm0_decl_new(b.th, NULL);
    const char *nx[] = {"x"};
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    Reader r = {d, b.th, nx, 1};
    CHECK(mm0_decl_finish_def(d, "undeclared", b.wff, NULL, 0, expr(&r, "(weq x x)"), NULL) == MM0_REFUSED,
          "a free variable missing from the return dependencies");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    const char *ny[] = {"y"};
    mm0_decl_dummy(d, "y", b.set);
    r = (Reader){d, b.th, ny, 1};
    CHECK(mm0_decl_finish_def(d, "free_dummy", b.wff, NULL, 0, expr(&r, "(weq y y)"), NULL) == MM0_REFUSED,
          "a dummy free in the body");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_dummy(d, "y", b.set);
    r = (Reader){d, b.th, ny, 1};
    CHECK(mm0_decl_finish_def(d, "closed", b.wff, NULL, 0, expr(&r, "(wal y (weq y y))"), NULL) == MM0_OK,
          "a dummy bound in the body");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_dummy(d, "q", b.wff) == MM0_REFUSED, "a dummy of a strict sort");
    mm0_decl_free(d);
    CHECK(mm0_add_sort(b.th, "fsort", MM0_SORT_FREE, &err) == MM0_OK, "free sort");
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_dummy(d, "q", sort_of(b.th, "fsort")) == MM0_REFUSED, "a dummy of a free sort");
    mm0_decl_free(d);
    CHECK(mm0_add_sort(b.th, "psort", MM0_SORT_PURE, &err) == MM0_OK, "pure sort");
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_finish_term(d, "in_pure", sort_of(b.th, "psort"), NULL, 0, NULL) == MM0_REFUSED,
          "a term in a pure sort");
    mm0_decl_free(d);
    CHECK(mm0_add_sort(b.th, "wff", 0, &err) == MM0_REFUSED, "duplicate sort");

    /* unfolding needs distinct fresh dummy images (FreshDummies.lean) */
    const char *nu[] = {"a", "c", "p"};
    uint32_t a = 0, c = 1;
    Mm0Conv out;
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, true, NULL, 0);
    mm0_decl_binder(d, "c", b.set, true, NULL, 0);
    mm0_decl_binder(d, "p", b.wff, false, NULL, 0);
    r = (Reader){d, b.th, nu, 3};
    uint32_t distinct[] = {a, c}, same[] = {a, a};
    CHECK(mm0_conv_unfold(d, b.f2, NULL, 0, distinct, 2, &out), "f2 unfolds with distinct images");
    CHECK(mm0_conv_right(d, out) == expr(&r, "(wal a (wal c (weq a c)))"), "the unfolding substitutes the images");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, true, NULL, 0);
    mm0_decl_binder(d, "c", b.set, true, NULL, 0);
    CHECK(!mm0_conv_unfold(d, b.f2, NULL, 0, same, 2, &out) &&
          mm0_decl_error(d)->status == MM0_REFUSED, "two dummies may not share one image");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, true, NULL, 0);
    mm0_decl_binder(d, "c", b.set, true, NULL, 0);
    CHECK(mm0_conv_unfold(d, b.f1, NULL, 0, distinct, 2, &out), "an unused dummy still takes an image");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, true, NULL, 0);
    uint32_t one[] = {a};
    CHECK(!mm0_conv_unfold(d, b.f1, NULL, 0, one, 1, &out), "too few images");
    mm0_decl_free(d);
    /* an image must be fresh for the arguments: isz x unfolded with x free */
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.set, true, NULL, 0);
    mm0_decl_dummy(d, "y", b.set);
    Mm0Node *arg = mm0_decl_var(d, 0);
    CHECK(mm0_conv_unfold(d, b.isz, &arg, 1, NULL, 0, &out), "isz has no dummies");
    mm0_decl_free(d);

    /* proof dummies: usable in rows, not in the statement */
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "p", b.wff, false, NULL, 0);
    mm0_decl_dummy(d, "y", b.set);
    const char *np[] = {"p", "y"};
    r = (Reader){d, b.th, np, 2};
    CHECK(mm0_decl_concl(d, expr(&r, "(wi p (wal y p))")) == MM0_REFUSED, "a statement may not use a proof dummy");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "p", b.wff, false, NULL, 0);
    mm0_decl_dummy(d, "y", b.set);
    r = (Reader){d, b.th, np, 2};
    mm0_decl_hyp(d, expr(&r, "(wi p (wal y p))"));
    CHECK(mm0_decl_error(d)->status == MM0_REFUSED, "nor a hypothesis");
    mm0_decl_free(d);

    /* binders */
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_binder(d, "q", b.wff, true, NULL, 0) == MM0_REFUSED, "a bound variable of a strict sort");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "p", b.wff, false, NULL, 0);
    uint32_t bad_dep[] = {0};
    CHECK(mm0_decl_binder(d, "q", b.wff, false, bad_dep, 1) == MM0_REFUSED, "a dependency on a regular variable");
    mm0_decl_free(d);
    mm0_theory_free(b.th);
}

/* ---- one control per check of the semantic route ------------------------- */

static const char *ctl_names[] = {"x", "y", "p", "s"};

/* A builder over the binding theory with binders {x y: set} (p: wff) (s: set). */
static Mm0Decl *controls_builder(Bind *b, Reader *r) {
    Mm0Decl *d = mm0_decl_new(b->th, NULL);
    mm0_decl_binder(d, "x", b->set, true, NULL, 0);
    mm0_decl_binder(d, "y", b->set, true, NULL, 0);
    mm0_decl_binder(d, "p", b->wff, false, NULL, 0);
    mm0_decl_binder(d, "s", b->set, false, NULL, 0);
    *r = (Reader){d, b->th, ctl_names, 4};
    return d;
}

static bool refused(const Mm0Decl *d) { return mm0_decl_error(d)->status == MM0_REFUSED; }

static void semantic_controls(void) {
    Bind b = binding_theory();
    Reader r;
    Mm0Conv c1, c2, out;
    uint32_t row, row2, idx;
    Mm0Error err;

    /* expressions */
    Mm0Decl *d = controls_builder(&b, &r);
    CHECK(!expr(&r, "(weq p p)") && refused(d), "an argument of the wrong sort");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    Mm0Node *one[] = {mm0_decl_var(d, 2)};
    CHECK(!mm0_decl_app(d, b.wi, one, 1) && refused(d), "an application with too few arguments");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    uint32_t dep_x[] = {0};
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    CHECK(mm0_decl_binder(d, "q", b.set, true, dep_x, 1) == MM0_REFUSED, "a bound variable with dependencies");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    CHECK(mm0_decl_concl(d, mm0_decl_var(d, 3)) == MM0_REFUSED, "a statement whose sort is not provable");
    mm0_decl_free(d);

    /* conversion witnesses */
    d = controls_builder(&b, &r);
    bool ok = mm0_conv_refl(d, expr(&r, "(weq x x)"), &c1) && mm0_conv_refl(d, expr(&r, "(weq x x)"), &c2);
    CHECK(ok && mm0_conv_trans(d, &c1, &c2, &out), "transitivity through one middle expression");
    ok = mm0_conv_refl(d, expr(&r, "(weq y y)"), &c2);
    CHECK(ok && !mm0_conv_trans(d, &c1, &c2, &out) && refused(d), "transitivity with different middle expressions");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    Mm0Node *two[] = {mm0_decl_var(d, 2), mm0_decl_var(d, 2)};
    CHECK(!mm0_conv_unfold(d, b.wi, two, 2, NULL, 0, &out) && refused(d), "only definitions unfold");
    mm0_decl_free(d);
    /* dummy images are bound variables of the dummy's sort, also for a
     * dummy that the body leaves unused (f1's second) */
    uint32_t x_s[] = {0, 3};
    d = controls_builder(&b, &r);
    CHECK(!mm0_conv_unfold(d, b.f1, NULL, 0, x_s, 2, &out) && refused(d), "a regular variable as a dummy image");
    mm0_decl_free(d);
    CHECK(mm0_add_sort(b.th, "nat", 0, &err) == MM0_OK, "sort nat");
    d = controls_builder(&b, &r);
    mm0_decl_binder(d, "n", sort_of(b.th, "nat"), true, NULL, 0);
    uint32_t x_n[] = {0, 4};
    CHECK(!mm0_conv_unfold(d, b.f1, NULL, 0, x_n, 2, &out) && refused(d), "a dummy image of another sort");
    mm0_decl_free(d);

    /* rows */
    d = controls_builder(&b, &r);
    Mm0Node *y_p[] = {mm0_decl_var(d, 1), mm0_decl_var(d, 2)};
    CHECK(mm0_row_thm(d, b.ax5, y_p, 2, NULL, 0, expr(&r, "(wi p (wal y p))"), &row) == MM0_OK,
          "a row with its own conclusion as the claim");
    CHECK(mm0_row_thm(d, b.ax5, y_p, 2, NULL, 0, expr(&r, "(wi p (wal x p))"), &row2) == MM0_REFUSED,
          "a row claiming another conclusion");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    CHECK(mm0_row_hyp(d, 3, NULL, &row) == MM0_REFUSED, "a row for a missing hypothesis");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    Mm0Node *y_p2[] = {mm0_decl_var(d, 1), mm0_decl_var(d, 2)};
    mm0_row_thm(d, b.ax5, y_p2, 2, NULL, 0, NULL, &row);
    uint32_t extra[] = {row};
    CHECK(mm0_row_thm(d, b.ax5, y_p2, 2, extra, 1, NULL, &row2) == MM0_REFUSED,
          "a parent for a theorem without hypotheses");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    mm0_decl_concl(d, expr(&r, "(wi p (wal x p))"));
    Mm0Node *y_p3[] = {mm0_decl_var(d, 1), mm0_decl_var(d, 2)};
    mm0_row_thm(d, b.ax5, y_p3, 2, NULL, 0, NULL, &row);
    CHECK(mm0_decl_finish_theorem(d, "wrong_root", row, &idx) == MM0_REFUSED, "a root row proving another statement");
    mm0_decl_free(d);

    /* the side condition also covers a regular binder before the bound one
     * (mm0.md:379 names only binders after it): axiom ax5r (a: wff) {x: set}:
     * $ a -> A. x a $ with a := x = y */
    d = mm0_decl_new(b.th, NULL);
    mm0_decl_binder(d, "a", b.wff, false, NULL, 0);
    mm0_decl_binder(d, "x", b.set, true, NULL, 0);
    const char *n5r[] = {"a", "x"};
    Reader r5 = {d, b.th, n5r, 2};
    mm0_decl_concl(d, expr(&r5, "(wi a (wal x a))"));
    uint32_t ax5r = 0;
    CHECK(mm0_decl_finish_axiom(d, "ax5r", &ax5r) == MM0_OK, "axiom ax5r, its regular binder first");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    Mm0Node *dv_bad[] = {expr(&r, "(weq x y)"), mm0_decl_var(d, 0)};
    CHECK(mm0_row_thm(d, ax5r, dv_bad, 2, NULL, 0, NULL, &row) == MM0_REFUSED,
          "a bound argument inside an earlier regular argument");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    Mm0Node *dv_ok[] = {expr(&r, "(weq y y)"), mm0_decl_var(d, 0)};
    CHECK(mm0_row_thm(d, ax5r, dv_ok, 2, NULL, 0, NULL, &row) == MM0_OK, "the same with a formula avoiding x");
    mm0_decl_free(d);

    /* declarations */
    d = controls_builder(&b, &r);
    uint32_t ret_p[] = {2};
    CHECK(mm0_decl_finish_def(d, "dep_on_regular", b.wff, ret_p, 1, expr(&r, "(weq s s)"), NULL) == MM0_REFUSED,
          "a return dependency on a regular variable");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    CHECK(mm0_decl_finish_def(d, "set_valued", b.wff, NULL, 0, mm0_decl_var(d, 3), NULL) == MM0_REFUSED,
          "a definition whose value has another sort");
    mm0_decl_free(d);
    d = controls_builder(&b, &r);
    mm0_decl_concl(d, expr(&r, "(wi p (wal x p))"));
    CHECK(mm0_decl_finish_axiom(d, "ax5", &idx) == MM0_REFUSED, "a theorem name already in use");
    mm0_decl_free(d);
    d = mm0_decl_new(b.th, NULL);
    CHECK(mm0_decl_finish_term(d, "z", b.set, NULL, 0, &idx) == MM0_REFUSED, "a term name already in use");
    mm0_decl_free(d);
    mm0_theory_free(b.th);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: test_mm0 HOL.MMB HOL.MM0\n");
        return 2;
    }
    Mm0Theory *hol = load_hol(argv[1], argv[2]);
    hol_semantic(hol);
    mm0_theory_free(hol);
    binding_cases();
    semantic_controls();
    printf("Mm0CoreSummary %d %d\n", checks, failures);
    return failures != 0;
}
