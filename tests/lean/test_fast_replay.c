/* Differential replay of proof hints. Decode the input on each term table
 * independently. For ordinary declaration types and bodies reconstruct
 * elementary justifications on TcTerms and replay them before installation.
 * The receiver checks structural declarations with its own admission code.
 * This is a test of the two implementations, not a file admission API. */
#define _GNU_SOURCE
#include "lean_fast.h"
#include "lean_trace_replay.h"
#include "lean_kernel.h"
#include "lean_history.h"
#include "symbol.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Forward declaration of our replay hook replacing lean_admit inside stock lean_input.c */
static bool stock_replay_admit(LeanKernel *k, LeanBlock *block);

/* Compile stock native/lean/lean_input.c UNCHANGED, intercepting ONLY lean_admit! */
#define lean_admit stock_replay_admit
#include "native/lean/lean_input.c"
#undef lean_admit

/* =========================================================================
 * 1. Trace Archive (per-declaration trace bytes produced by FastKernel)
 * ========================================================================= */

typedef struct {
    uint8_t  kind;
    uint32_t decl_index;
    uint8_t *ty_data;
    size_t   ty_len;
    uint8_t *val_data;
    size_t   val_len;
} TraceRecord;

typedef struct {
    TraceRecord *items;
    size_t       count;
    size_t       cap;
    size_t       cursor;
    uint64_t     total_bytes;
    uint64_t     replayed_decls;
    uint64_t     replayed_steps;
    uint64_t     replay_ok;
    uint64_t     replay_fail;
    bool         oom;
    bool         save_only;
    FILE        *stream_fp;   /* when non-NULL: stream directly to/from disk (O(1) RAM!) */
    TraceRecord  stream_rec;
} TraceArchive;

static void archive_free(TraceArchive *a) {
    if (a->items) {
        for (size_t i = 0; i < a->count; ++i) {
            free(a->items[i].ty_data);
            free(a->items[i].val_data);
        }
        free(a->items);
    }
    free(a->stream_rec.ty_data);
    free(a->stream_rec.val_data);
    if (a->stream_fp) fclose(a->stream_fp);
    *a = (TraceArchive){0};
}

static bool archive_push(TraceArchive *a, uint8_t kind, uint32_t decl_idx,
                         const uint8_t *ty, size_t ty_len,
                         const uint8_t *val, size_t val_len) {
    if (a->oom) return false;
    if (a->count == a->cap) {
        size_t ncap = a->cap ? a->cap * 2u : 1024u;
        TraceRecord *ni = realloc(a->items, ncap * sizeof(*ni));
        if (!ni) { a->oom = true; return false; }
        a->items = ni; a->cap = ncap;
    }
    uint8_t *tc = ty_len ? malloc(ty_len) : NULL;
    uint8_t *vc = val_len ? malloc(val_len) : NULL;
    if ((ty_len && !tc) || (val_len && !vc)) {
        free(tc); free(vc); a->oom = true; return false;
    }
    if (ty_len) memcpy(tc, ty, ty_len);
    if (val_len) memcpy(vc, val, val_len);
    a->items[a->count++] = (TraceRecord){kind, decl_idx, tc, ty_len, vc, val_len};
    a->total_bytes += ty_len + val_len;
    return true;
}

static bool audit_record_cb(void *ctx, size_t decl_index, const FastDecl *d,
                            const uint8_t *ty, size_t ty_len,
                            const uint8_t *val, size_t val_len) {
    TraceArchive *a = ctx;
    if (a->stream_fp) {
        uint64_t meta[4] = {(uint64_t)d->kind, (uint64_t)decl_index, (uint64_t)ty_len, (uint64_t)val_len};
        if (fwrite(meta, sizeof(uint64_t), 4, a->stream_fp) != 4 ||
            (ty_len && fwrite(ty, 1, ty_len, a->stream_fp) != ty_len) ||
            (val_len && fwrite(val, 1, val_len, a->stream_fp) != val_len)) {
            a->oom = true;
            return false;
        }
        ++a->count;
        a->total_bytes += ty_len + val_len;
        return true;
    }
    return archive_push(a, (uint8_t)d->kind, (uint32_t)decl_index, ty, ty_len, val, val_len);
}

static bool g_run_neg_tests = false;
static TraceArchive *g_active_archive = NULL;
static unsigned      g_neg_pass = 0, g_neg_fail = 0;

static void check_neg(bool cond, const char *msg) {
    if (cond) ++g_neg_pass;
    else { ++g_neg_fail; fprintf(stderr, "NEG FAIL: %s\n", msg); }
}

static bool stock_replay_admit(LeanKernel *k, LeanBlock *block) {
    if (!k || k->status || !block || !block->decls || !block->size) return false;
    LeanDecl *d = block->decls;
    /* Structural blocks (inductive/quotient): admit via stock lean_admit */
    if (d->kind == LD_FAMILY || d->kind == LD_QUOT)
        return lean_admit(k, block);

    TraceArchive *a = g_active_archive;
    if (!a || a->cursor >= a->count) {
        return lean_fail(k, LEAN_FAULT, "missing trace record");
    }
    TraceRecord *rec = NULL;
    if (a->stream_fp) {
        free(a->stream_rec.ty_data); a->stream_rec.ty_data = NULL;
        free(a->stream_rec.val_data); a->stream_rec.val_data = NULL;
        uint64_t meta[4] = {0};
        if (fread(meta, sizeof(uint64_t), 4, a->stream_fp) != 4)
            return lean_fail(k, LEAN_FAULT, "truncated trace stream header");
        size_t tl = (size_t)meta[2], vl = (size_t)meta[3];
        uint8_t *td = tl ? malloc(tl) : NULL;
        uint8_t *vd = vl ? malloc(vl) : NULL;
        if ((tl && (!td || fread(td, 1, tl, a->stream_fp) != tl)) ||
            (vl && (!vd || fread(vd, 1, vl, a->stream_fp) != vl))) {
            free(td); free(vd);
            return lean_fail(k, LEAN_FAULT, "truncated trace stream body");
        }
        a->stream_rec = (TraceRecord){(uint8_t)meta[0], (uint32_t)meta[1], td, tl, vd, vl};
        a->total_bytes += tl + vl;
        ++a->cursor;
        rec = &a->stream_rec;
    } else {
        rec = &a->items[a->cursor++];
    }
    if (rec->kind != (uint8_t)d->kind)
        return lean_fail(k, LEAN_FAULT, "trace declaration kind mismatch");

    size_t before = k->count;
    uint8_t quot = k->quot_seen;

    if (lean_find(k, d->name)) return lean_fail(k, LEAN_REFUSE, "duplicate declaration");
    if (lean_quotient_name(k, d->name)) return lean_fail(k, LEAN_REFUSE, "reserved quotient name");
    lean_begin(k, d->params);

    if (!lean_closed(k, d->type)) { lean_restore(k, before, quot); return false; }

    /* Independent search-free replay + stock lean_replay() of declaration type! */
    LeanTerm sort_lvl = 0;
    if (!lean_trace_type(k, d->type, rec->ty_data, rec->ty_len, &sort_lvl, &a->replayed_steps)) {
        ++a->replay_fail;
        fprintf(stderr, "REPLAY TYPE FAIL at decl %zu (stock line %zu, ty_len=%zu)\n",
                a->cursor - 1u, k->line, rec->ty_len);
        lean_restore(k, before, quot);
        return lean_fail(k, LEAN_FAULT, "independent type trace replay failed");
    }
    if (d->kind == LD_THM && !lean_level_eq(k, sort_lvl, k->zero)) {
        lean_restore(k, before, quot);
        return lean_fail(k, LEAN_REFUSE, "theorem outside Prop");
    }

    /* Independent search-free replay + stock lean_replay() of declaration value! */
    if (d->kind != LD_AXIOM) {
        if (!lean_closed(k, d->value)) { lean_restore(k, before, quot); return false; }
        /* Adversarial negative trace tests on the first non-trivial declaration with val_len >= 4! */
        if (g_run_neg_tests && g_neg_pass == 0 && rec->val_len >= 4) {
            /* 1. Empty trace -> MUST reject */
            check_neg(!lean_trace_check(k, d->value, d->type, rec->val_data, 0, NULL),
                      "empty val trace rejected");
            /* 2. Truncated traces (len-1, len/2) -> MUST reject */
            check_neg(!lean_trace_check(k, d->value, d->type, rec->val_data, rec->val_len - 1u, NULL),
                      "truncated (len-1) val trace rejected");
            check_neg(!lean_trace_check(k, d->value, d->type, rec->val_data, rec->val_len / 2u, NULL),
                      "truncated (len/2) val trace rejected");
            /* 3. Overlong traces (+1 byte: 0x00, FTR_END, FTC_EXACT) -> MUST reject */
            uint8_t *over = malloc(rec->val_len + 1u);
            if (over) {
                memcpy(over, rec->val_data, rec->val_len);
                over[rec->val_len] = 0x00;
                check_neg(!lean_trace_check(k, d->value, d->type, over, rec->val_len + 1u, NULL),
                          "overlong (+0x00) val trace rejected");
                over[rec->val_len] = FTC_EXACT;
                check_neg(!lean_trace_check(k, d->value, d->type, over, rec->val_len + 1u, NULL),
                          "overlong (+FTC_EXACT) val trace rejected");
                free(over);
            }
            /* 4. Forged opcodes (corrupt byte 0, byte 1, last byte) -> MUST reject */
            uint8_t *forged = malloc(rec->val_len);
            if (forged) {
                memcpy(forged, rec->val_data, rec->val_len);
                forged[0] = (forged[0] == FTC_EXACT) ? FTC_CONV : FTC_EXACT;
                check_neg(!lean_trace_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged byte 0 rejected");
                memcpy(forged, rec->val_data, rec->val_len);
                forged[1] ^= 0xffu;
                check_neg(!lean_trace_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged byte 1 rejected");
                memcpy(forged, rec->val_data, rec->val_len);
                forged[rec->val_len - 1u] ^= 0x5au;
                check_neg(!lean_trace_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged last byte rejected");
                free(forged);
            }
            /* 5. Mismatched statement (wrong expected type: Sort 0) -> MUST reject */
            if (d->type != k->prop) {
                check_neg(!lean_trace_check(k, d->value, k->prop, rec->val_data, rec->val_len, NULL),
                          "valid trace against mismatched statement rejected");
            }
            /* Reset any non-fatal status if a forged test tripped anything */
            if (k->status) { k->status = LEAN_ACCEPT; k->reason = NULL; }
        }
        if (!lean_trace_check(k, d->value, d->type, rec->val_data, rec->val_len, &a->replayed_steps)) {
            ++a->replay_fail;
            fprintf(stderr, "REPLAY VAL FAIL at decl %zu (stock line %zu, val_len=%zu)\n",
                    a->cursor - 1u, k->line, rec->val_len);
            lean_restore(k, before, quot);
            return lean_fail(k, LEAN_FAULT, "independent value trace replay failed");
        }
        if (k->graph.capacity > 4u * 1024u * 1024u) {
            free(k->graph.nodes); k->graph.nodes = NULL; k->graph.capacity = 0; k->graph.size = 0;
            free(k->graph.inputs); k->graph.inputs = NULL; k->graph.input_room = 0; k->graph.input_count = 0;
        }
    }

    if (!lean_install(k, d)) { lean_restore(k, before, quot); return false; }
    if (d->kind == LD_DEF) {
        LeanDecl *inst = &k->decls[k->count - 1u];
        lean_recognize_arithmetic(k, inst);
        lean_recognize_lookup(k, inst);
    }
    ++a->replayed_decls;
    ++a->replay_ok;
    free(rec->ty_data); rec->ty_data = NULL;
    free(rec->val_data); rec->val_data = NULL;
    return k->status == LEAN_ACCEPT;
}

/* =========================================================================
 * 4. Standalone Adversarial Rollback + Reused-LevelParams Replay Test
 * ========================================================================= */

static void run_adversarial_replay_tests(void) {
    /* Verify:
     * (A) Rollback + redeclare at same name/index invalidates prior trace!
     * (B) Reused expression with different levelParams fails independent replay! */
    SymbolTable syms;
    symbol_table_init(&syms);
    symbol_table_init_builtins(&syms, &g_builtin_syms);
    g_symbols = &syms;

    CettaLeanCliOpts opts = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = UINT64_MAX};
    LeanHistory h;
    if (!lean_history_open(&h, &opts)) {
        check_neg(false, "adv lean_history_open");
        goto done_syms;
    }
    LeanKernel *sk = &h.kernel;

    /* Build FastKernel side independently */
    CettaLeanStrategy fst = fk_default_strategy();
    fst.emit_trace = true;
    FastKernel fk;
    check_neg(fk_init(&fk, &fst), "adv fk_init");

    /* Admit `foo : Prop -> Prop := λp. p` on BOTH kernels */
    FName fn_foo = fk_name_cstr(&fk, "foo");
    FExpr f_pp = fk_mk_pi(&fk, fk.e_prop, fk.e_prop, 0);
    FExpr f_id = fk_mk_lam(&fk, fk.e_prop, fk_mk_bvar(&fk, 0, 0), 0);
    FastDecl fd_foo1 = {.kind = LD_DEF, .name = fn_foo, .type = f_pp, .value = f_id};
    check_neg(fk_admit_decl(&fk, &fd_foo1), "adv fk admit foo v1");

    LeanTerm sn_foo = lean_name(sk, "foo");
    LeanTerm s_pp = pi(sk, sk->prop, lift(sk, sk->prop, 1));
    LeanTerm s_id = lam(sk, sk->prop, var(sk, 0));
    size_t sk_before = sk->count;
    uint8_t sk_quot = sk->quot_seen;
    LeanDecl sd_foo1 = {.kind = LD_DEF, .name = sn_foo, .params = sk->nil, .type = s_pp, .value = s_id};
    lean_begin(sk, sk->nil);
    check_neg(lean_install(sk, &sd_foo1), "adv sk install foo v1");

    /* Prove `use_foo : (∀ p : Prop, p) -> foo (∀ p : Prop, p) := λ h. h` under foo v1!
     * FastKernel emits a valid trace using FTR_DELTA on `foo (∀ p, p)`! */
    FExpr f_bot = fk_mk_pi(&fk, fk.e_prop, fk_mk_bvar(&fk, 0, 0), 0);
    FExpr f_app = fk_mk_app(&fk, fk_mk_const(&fk, fn_foo, NULL, 0, 0), f_bot, 0);
    FExpr f_ty  = fk_mk_pi(&fk, f_bot, f_app, 0);
    FExpr f_val = fk_mk_lam(&fk, f_bot, fk_mk_bvar(&fk, 0, 0), 0);
    TraceArchive tr_v1 = {0};
    fk.audit_fn = audit_record_cb;
    fk.audit_ctx = &tr_v1;
    FastDecl fd_use = {.kind = LD_DEF, .name = fk_name_cstr(&fk, "use_foo"), .type = f_ty, .value = f_val};
    check_neg(fk_admit_decl(&fk, &fd_use) && tr_v1.count == 1, "adv fk emit trace under foo v1");

    LeanTerm s_bot = pi(sk, sk->prop, var(sk, 0));
    LeanTerm s_app = app(sk, mono(sk, sn_foo), s_bot);
    LeanTerm s_ty  = pi(sk, s_bot, lift(sk, s_app, 1));
    LeanTerm s_val = lam(sk, s_bot, var(sk, 0));
    lean_begin(sk, sk->nil);
    /* Under foo v1, trace MUST replay cleanly! */
    check_neg(lean_trace_check(sk, s_val, s_ty, tr_v1.items[0].val_data, tr_v1.items[0].val_len, NULL),
              "adv trace replays cleanly under foo v1");

    /* Now ROLLBACK sk and REDECLARE foo at SAME index & name with DIFFERENT body: λp. (p -> p)! */
    lean_restore(sk, sk_before, sk_quot);
    LeanTerm s_imp = lam(sk, sk->prop, pi(sk, var(sk, 0), var(sk, 1)));
    LeanDecl sd_foo2 = {.kind = LD_DEF, .name = sn_foo, .params = sk->nil, .type = s_pp, .value = s_imp};
    lean_begin(sk, sk->nil);
    check_neg(lean_install(sk, &sd_foo2), "adv sk redeclare foo v2 after rollback");
    /* Replaying foo v1's trace after rollback+redeclare MUST FAIL! */
    check_neg(!lean_trace_check(sk, s_val, s_ty, tr_v1.items[0].val_data, tr_v1.items[0].val_len, NULL),
              "adv stale trace from before rollback+redeclare REJECTED");
    if (sk->status) { sk->status = LEAN_ACCEPT; sk->reason = NULL; }

    /* (B) Reused expr with different levelParams: prove id.{u}, try replaying under levelParams=[v]! */
    FName fn_u = fk_name_cstr(&fk, "u");
    uint32_t fp_u = fk_push_names(&fk, &fn_u, 1);
    FLevel fl_u = fk_lvl_param(&fk, fn_u);
    FExpr f_su = fk_mk_sort(&fk, fl_u, 0);
    FExpr f_id_ty = fk_mk_pi(&fk, f_su, fk_mk_pi(&fk, fk_mk_bvar(&fk, 0, 0), fk_mk_bvar(&fk, 1, 0), 0), 0);
    FExpr f_id_vl = fk_mk_lam(&fk, f_su, fk_mk_lam(&fk, fk_mk_bvar(&fk, 0, 0), fk_mk_bvar(&fk, 0, 0), 0), 0);
    FastDecl fd_id = {.kind = LD_DEF, .name = fk_name_cstr(&fk, "id_u"),
                      .params_off = fp_u, .params_count = 1, .type = f_id_ty, .value = f_id_vl};
    check_neg(fk_admit_decl(&fk, &fd_id) && tr_v1.count == 2, "adv fk emit polymorphic id.{u} trace");

    LeanTerm sn_u = lean_name(sk, "u"), sn_v = lean_name(sk, "v");
    LeanTerm sl_u = LEAN_NODE(sk, L_PARAM, sn_u);
    LeanTerm s_su = sort(sk, sl_u);
    LeanTerm s_id_ty = pi(sk, s_su, pi(sk, var(sk, 0), var(sk, 1)));
    LeanTerm s_id_vl = lam(sk, s_su, lam(sk, var(sk, 0), var(sk, 0)));
    /* Under [u], replays cleanly */
    lean_begin(sk, LEAN_TUPLE(sk, sn_u));
    check_neg(lean_closed(sk, s_id_ty) &&
              lean_trace_type(sk, s_id_ty, tr_v1.items[1].ty_data, tr_v1.items[1].ty_len, NULL, NULL) &&
              lean_trace_check(sk, s_id_vl, s_id_ty, tr_v1.items[1].val_data, tr_v1.items[1].val_len, NULL),
              "adv polymorphic id.{u} replays cleanly under [u]");
    /* Under [v] (reused expr with wrong levelParams), lean_closed MUST REFUSE! */
    lean_begin(sk, LEAN_TUPLE(sk, sn_v));
    check_neg(!lean_closed(sk, s_id_ty), "adv reused expr under wrong levelParams [v] REJECTED");

    archive_free(&tr_v1);
    fk_destroy(&fk);
    lean_history_close(&h);
done_syms:
    g_symbols = NULL;
    symbol_table_free(&syms);
}

/* =========================================================================
 * 5. Main Driver
 * ========================================================================= */

typedef struct {
    const char   *path;
    const char   *trace_file;
    bool          emit_only;
    bool          replay_only;
    bool          neg_tests;
    int           rc;
} ReplayJob;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return 1000.0 * (double)ts.tv_sec + 1e-6 * (double)ts.tv_nsec;
}

static void *replay_worker(void *arg) {
    ReplayJob *job = arg;
    TraceArchive arch = {0};
    double t_p1 = 0, t_p2 = 0;

    if (!job->replay_only) {
        if (job->trace_file) {
            arch.stream_fp = fopen(job->trace_file, "wb");
            if (!arch.stream_fp) { fprintf(stderr, "fopen(%s, wb) failed\n", job->trace_file); job->rc = 1; return NULL; }
            uint64_t hdr[2] = {0x464B545241434531ULL, 0};
            if (fwrite(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2) { archive_free(&arch); job->rc = 1; return NULL; }
        }
        double t0 = now_ms();
        CettaLeanStrategy st = fk_default_strategy();
        st.hash_input = false;
        st.emit_trace = true;
        FastKernel fk;
        if (!fk_init(&fk, &st)) { fprintf(stderr, "fk_init failed\n"); archive_free(&arch); job->rc = 1; return NULL; }
        fk.stack_budget = (size_t)224u * 1024u * 1024u;
        fk.audit_fn = audit_record_cb;
        fk.audit_ctx = &arch;
        bool ok = fk_check_file(&fk, job->path);
        t_p1 = now_ms() - t0;
        if (!ok || arch.oom) {
            fprintf(stderr, "PASS1 (FastKernel trace emit) FAILED: status=%d line=%zu reason=%s\n",
                    fk.status, fk.line, fk.reason ? fk.reason : "?");
            fk_destroy(&fk);
            archive_free(&arch);
            job->rc = 1;
            return NULL;
        }
        fprintf(stderr, "[REPLAY_P1] decls=%zu traced=%zu bytes=%" PRIu64 " wall=%.2fms\n",
                fk.checked, arch.count, arch.total_bytes, t_p1);
        fk_destroy(&fk);
        if (arch.stream_fp) {
            uint64_t hdr[2] = {0x464B545241434531ULL, (uint64_t)arch.count};
            if (fseek(arch.stream_fp, 0, SEEK_SET) != 0 ||
                fwrite(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
                fclose(arch.stream_fp) != 0) {
                arch.stream_fp = NULL;
                fprintf(stderr, "stream finalize(%s) failed\n", job->trace_file);
                archive_free(&arch);
                job->rc = 1;
                return NULL;
            }
            arch.stream_fp = NULL;
        }
        if (job->emit_only) {
            archive_free(&arch);
            job->rc = 0;
            return NULL;
        }
        if (job->trace_file) {
            arch.stream_fp = fopen(job->trace_file, "rb");
            uint64_t hdr[2] = {0};
            if (!arch.stream_fp || fread(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
                hdr[0] != 0x464B545241434531ULL) {
                fprintf(stderr, "stream reopen(%s) failed\n", job->trace_file);
                archive_free(&arch);
                job->rc = 1;
                return NULL;
            }
            arch.count = (size_t)hdr[1];
            arch.total_bytes = 0;
        }
    } else {
        arch.stream_fp = fopen(job->trace_file, "rb");
        uint64_t hdr[2] = {0};
        if (!arch.stream_fp || fread(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
            hdr[0] != 0x464B545241434531ULL) {
            fprintf(stderr, "archive_open(%s) failed\n", job->trace_file);
            archive_free(&arch);
            job->rc = 1;
            return NULL;
        }
        arch.count = (size_t)hdr[1];
    }

    /* Pass 2: Independent Stock lean_input.c Decode + Search-Free Elementary Replayer + Stock lean_replay()! */
    double t2 = now_ms();
    g_active_archive = &arch;
    g_run_neg_tests = job->neg_tests;

    SymbolTable syms;
    symbol_table_init(&syms);
    symbol_table_init_builtins(&syms, &g_builtin_syms);
    g_symbols = &syms;

    CettaLeanCliOpts opts = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = UINT64_MAX};
    LeanHistory h;
    bool ok2 = false;
    if (lean_history_open(&h, &opts)) {
        h.kernel.stack_budget = (size_t)224u * 1024u * 1024u;
        FILE *f = fopen(job->path, "rb");
        if (f) {
            LeanVerdict v = lean_history_read(&h, f, &opts);
            fclose(f);
            ok2 = (v == LEAN_ACCEPT) && (arch.cursor == arch.count) && (arch.replay_fail == 0);
            if (!ok2) {
                fprintf(stderr, "PASS2 (Independent Replay) FAILED: v=%d line=%zu reason=%s cursor=%zu/%zu fail=%" PRIu64 "\n",
                        v, h.kernel.line, h.kernel.reason ? h.kernel.reason : "?",
                        arch.cursor, arch.count, arch.replay_fail);
            }
        }
        lean_history_close(&h);
    }
    g_symbols = NULL;
    symbol_table_free(&syms);
    g_active_archive = NULL;
    t_p2 = now_ms() - t2;

    if (ok2 && job->neg_tests) {
        run_adversarial_replay_tests();
        fprintf(stderr, "[REPLAY_NEG] pass=%u fail=%u\n", g_neg_pass, g_neg_fail);
        if (g_neg_fail || g_neg_pass < 14) ok2 = false;
    }

    fprintf(stderr, "[REPLAY_P2] status=%s replayed=%" PRIu64 "/%zu steps=%" PRIu64 " bytes=%" PRIu64 " wall=%.2fms\n",
            ok2 ? "PASS" : "FAIL", arch.replayed_decls, arch.count, arch.replayed_steps, arch.total_bytes, t_p2);

    archive_free(&arch);
    job->rc = ok2 ? 0 : 1;
    return NULL;
}

int main(int argc, char **argv) {
    ReplayJob job = {0};
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--emit-only")) job.emit_only = true;
        else if (!strcmp(argv[i], "--neg-tests")) job.neg_tests = true;
        else if (!strcmp(argv[i], "--save-traces") && i + 1 < argc) {
            job.emit_only = true;
            job.trace_file = argv[++i];
        } else if (!strcmp(argv[i], "--stream-file") && i + 1 < argc) {
            job.trace_file = argv[++i];
        } else if (!strcmp(argv[i], "--replay-traces") && i + 1 < argc) {
            job.replay_only = true;
            job.trace_file = argv[++i];
        } else {
            job.path = argv[i];
        }
    }
    if (!job.path) {
        fprintf(stderr, "usage: %s [--emit-only|--neg-tests|--save-traces F|--replay-traces F] <file.ndjson>\n", argv[0]);
        return 2;
    }
    pthread_t th;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) == 0 &&
        pthread_attr_setstacksize(&attr, (size_t)256u * 1024u * 1024u) == 0 &&
        pthread_create(&th, &attr, replay_worker, &job) == 0) {
        pthread_join(th, NULL);
        pthread_attr_destroy(&attr);
    } else {
        replay_worker(&job);
    }
    return job.rc;
}
