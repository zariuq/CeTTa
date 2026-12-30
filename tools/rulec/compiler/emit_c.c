/* emit_c.c - see rulec.h */
#include "rulec.h"

bool pat_has_var(const Pat *p) {
    if (p->var >= 0) return true;
    for (int i = 0; i < p->n; i++) if (pat_has_var(p->k[i])) return true;
    return false;
}

/* ---- a judgment written as a block of its one caller (plan_blocks) ----
 * The code being written is a procedure's (depth 0) or a block's: a judgment's DAG and rules written where
 * its one call is.  In a block its arguments are names the caller holds (arg_nm), its locals carry the
 * suffix _<depth> (so they never hide those names), its value goes to the caller's local (ret_var) and on
 * after the block (ret_lab), or is the caller's own value where the call was the caller's last (a tail
 * call: the block returns what the call would), and its failure is the label f<judgment>. */
static int block_depth;
static char lsx[16];                 /* the locals' suffix */
static char (*arg_nm)[48];           /* the arguments' names (NULL: a0, a1, ...) */
static char ret_var[48], ret_lab[24];/* where a value goes ("": returned) */
static char fail_lab[24] = "f";
static const char *argn(int a) {
    static char buf[8][48]; static int k;
    if (arg_nm) return arg_nm[a];
    k = (k + 1) & 7;
    snprintf(buf[k], sizeof buf[k], "a%d", a);
    return buf[k];
}
/* a value given back: returned, or in a block stored for the caller */
static void ret_open(FILE *o) { if (ret_var[0]) fprintf(o, "{ %s = ", ret_var); else fputs("return ", o); }
static void ret_close(FILE *o) { if (ret_var[0]) fprintf(o, "; goto %s; }", ret_lab); else fputc(';', o); }
static void ret_str(char *buf, size_t cap, const char *expr) {
    if (ret_var[0]) snprintf(buf, cap, "{ %s = %s; goto %s; }", ret_var, expr, ret_lab);
    else snprintf(buf, cap, "return %s;", expr);
}

/* View-macro suffix for a sort in generated C: intern and bytes sorts get per-sort
 * s_<Sort> wrappers defaulting to RC_*_intern / RC_*_bytes so a kernel host can bind
 * RC_HOST_VIEW_<Sort> to read/build its own hash-consed store directly (zero-copy). */
static const char *view_rep(int s, char *buf, size_t cap) {
    int r = sorts[s].native;
    if (r == RC_REP_INTERN || r == RC_REP_BYTES) {
        char id[200];
        c_ident(id, sizeof id, sorts[s].name);
        snprintf(buf, cap, "s_%s", id);
        return buf;
    }
    return sort_rep(s);
}

/* ---- generic unboxed symbolic return, flattened products & multi-field state ---- */
#define RC_UNBOX_MAX 6
#define RC_PROD_MAX 4
static int *sort_max_arity;       /* max flat slots across data ctors of sort s */
static int *sort_only_ctor;       /* sole data ctor of non-promise sort s, else -1 */
static int *sort_prod_ctor;       /* sole data ctor P of symbolic sort s (2..RC_PROD_MAX, non-rec), else -1 */
static bool *sort_has_flat;       /* true if any data ctor of sort s flattens a product-sort field */
static int *ctor_flat_n;          /* flat slot count of data ctor d */
static int (*ctor_field_off)[8];  /* starting flat slot of logical field i of data ctor d */
static int (*ctor_field_prod)[8]; /* product ctor P >= 0 if field i of data ctor d is flattened, else -1 */
static bool *sort_unboxable;
static bool *unbox_ret_elig;
static uint16_t *unbox_arg_elig;
static uint16_t *prod_arg_elig;
static bool *need_u;
static uint16_t *need_ua, *need_uau;
static uint16_t *need_pa, *need_pau;
typedef struct { int ctor; bool ret_u; int ua, pa; } UpapEntry;
static UpapEntry *upap_list;
static int nupap, upap_cap;
static bool add_upap(int ctor, bool ret_u, int ua, int pa) {
    for (int i = 0; i < nupap; i++)
        if (upap_list[i].ctor == ctor && upap_list[i].ret_u == ret_u &&
            upap_list[i].ua == ua && upap_list[i].pa == pa) return false;
    if (nupap == upap_cap) {
        upap_cap = upap_cap ? upap_cap * 2 : 16;
        upap_list = xrealloc(upap_list, (size_t)upap_cap * sizeof(UpapEntry));
    }
    upap_list[nupap++] = (UpapEntry){ctor, ret_u, ua, pa};
    return true;
}
static bool any_unbox;
static bool cur_ret_unbox;
static bool cur_no_unbox;
static int cur_ua_pos = -1;
static int cur_pa_pos = -1;
static bool cur_prem_unbox[512];
typedef struct { int ctor; char expr[RC_PROD_MAX][32]; } VarProd;
static VarProd *cur_var_prod;
static bool *self_loop_elig;
static int *ctor_call_sites;
static bool *leaf_small_proc;
static bool *scc_cont_inline;
static bool *peel_elig;
static bool cur_no_peel;
static bool cur_self_loop;
static bool cur_self_loop_used;

static void occ_expr_at(char *out, size_t cap, int occ, int ua_ctor) {
    Occ *x = &occs[occ];
    char tmp[8192];
    int start = 1;
    if (cur_pa_pos >= 0 && x->p[0] == cur_pa_pos && x->len >= 2) {
        snprintf(out, cap, "a%d_k%d", cur_pa_pos, x->p[1]);
        start = 2;
    } else if (cur_ua_pos >= 0 && x->p[0] == cur_ua_pos && x->len >= 2) {
        if (ua_ctor >= 0 && ctor_field_prod && ctor_field_prod[ua_ctor][x->p[1]] >= 0 && x->len >= 3) {
            snprintf(out, cap, "a%d_k%d", cur_ua_pos, ctor_field_off[ua_ctor][x->p[1]] + x->p[2]);
            start = 3;
        } else {
            int off = (ua_ctor >= 0 && ctor_field_off) ? ctor_field_off[ua_ctor][x->p[1]] : x->p[1];
            snprintf(out, cap, "a%d_k%d", cur_ua_pos, off);
            start = 2;
        }
    } else {
        snprintf(out, cap, "%s", argn(x->p[0]));
    }
    for (int l = start; l < x->len; l++) {
        char vr[220];
        snprintf(tmp, sizeof tmp, "RC_KID_%s(%s, %d)", view_rep(x->s[l - 1], vr, sizeof vr), out, x->p[l]);
        snprintf(out, cap, "%s", tmp);
    }
}
void occ_expr(char *out, size_t cap, int occ) { occ_expr_at(out, cap, occ, -1); }

/* With --cache-constants, a ground data term (no variable, at least one child) of a right side or of
 * a call's arguments is a kept constant: built at its first use and kept until the native store is
 * freed (rc_reset_constants clears it).  Only sorts whose values never change are kept: symbolic,
 * interned and immediate representations. */
static int nground;
static bool ground_keepable(const Pat *p) {
    if (p->var != -1 || p->ctor < 0 || ctors[p->ctor].defined) return false;
    int r = sorts[ctors[p->ctor].sort].native;
    if (!(r == RC_REP_SYMBOLIC || r == RC_REP_INTERN || r == RC_REP_BYTES || REP_IMMNAT(r) || r == RC_REP_WORD || r == RC_REP_BINARY || r == RC_REP_SLICES))
        return false;
    for (int i = 0; i < p->n; i++) if (!ground_keepable(p->k[i])) return false;
    return true;
}
static void ground_mark(Pat *p) {
    if (p->var != -1 || p->ctor < 0 || p->sterm) return;
    if (!ctors[p->ctor].defined && p->n > 0 && ground_keepable(p)) { if (!p->ground) p->ground = ++nground; return; }
    for (int i = 0; i < p->n; i++) ground_mark(p->k[i]);
}
void number_ground(void) {
    nground = 0;
    if (!cache_constants) return;
    for (int i = 0; i < nrules; i++) {
        Rule *r = &rules[i];
        ground_mark(r->rhs);
        for (int j = 0; j < r->np; j++) {
            if (r->p[j].relation) { for (int a = 0; a < r->p[j].nrel; a++) ground_mark(r->p[j].rel[a]); continue; }
            ground_mark(r->p[j].src);
        }
    }
}
/* A data term the rule already holds is not built again: a subterm of the right side (or of a call's
 * arguments) equal to a subpattern of the left side, or of the target of an earlier premise, is that
 * matched value (values are immutable, and a matched value is the value of its pattern).  Not for
 * sorts whose values are cells updated in place (tables, external representations). */
static const Rule *occ_rule;   /* the rule being emitted (NULL: no reuse) */
static int occ_upto;           /* the premises whose targets are bound */
static bool pat_same(const Pat *x, const Pat *y) {
    if (x->var >= 0 || y->var >= 0) return x->var == y->var;
    if (x->var != -1 || y->var != -1 || x->ctor != y->ctor || x->n != y->n || x->boolv != y->boolv) return false;
    for (int i = 0; i < x->n; i++) if (!pat_same(x->k[i], y->k[i])) return false;
    return true;
}
static bool occ_in(const Pat *s, const Pat *p, const char *e, char *out, size_t cap) {
    if (s->var != -1 || s->ctor < 0) return false;
    if (pat_same(s, p)) { snprintf(out, cap, "%s", e); return true; }
    for (int i = 0; i < s->n; i++) {
        char sub[4096], vr[220];
        snprintf(sub, sizeof sub, "RC_KID_%s(%s, %d)", view_rep(s->sort, vr, sizeof vr), e, i);
        if (occ_in(s->k[i], p, sub, out, cap)) return true;
    }
    return false;
}
static bool occ_reusable(const Pat *p) {
    if (p->var != -1 || p->ctor < 0 || ctors[p->ctor].defined || p->n == 0) return false;
    int r = sorts[ctors[p->ctor].sort].native;
    return !(r == RC_REP_TABLE || r == RC_REP_SYMMAP || r == RC_REP_RECORDS);
}
static bool occ_find(const Rule *r, int upto, const Pat *p, char *out, size_t cap) {
    if (!r || !occ_reusable(p)) return false;
    for (int a = 0; a < r->lhs->n; a++) {
        if (a == cur_pa_pos) {
            const Pat *lp = r->lhs->k[a];
            if (lp->var == -1) {
                for (int i = 0; i < lp->n; i++) {
                    char e[32];
                    snprintf(e, sizeof e, "a%d_k%d", a, i);
                    if (occ_in(lp->k[i], p, e, out, cap)) return true;
                }
            }
            continue;
        }
        if (a == cur_ua_pos) {
            const Pat *lp = r->lhs->k[a];
            if (lp->var == -1) {
                int d = lp->ctor;
                for (int i = 0; i < lp->n; i++) {
                    int off = ctor_field_off ? ctor_field_off[d][i] : i;
                    int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
                    if (P >= 0) {
                        if (lp->k[i]->var == -1) {
                            for (int m = 0; m < lp->k[i]->n; m++) {
                                char e[32];
                                snprintf(e, sizeof e, "a%d_k%d", a, off + m);
                                if (occ_in(lp->k[i]->k[m], p, e, out, cap)) return true;
                            }
                        }
                    } else {
                        char e[32];
                        snprintf(e, sizeof e, "a%d_k%d", a, off);
                        if (occ_in(lp->k[i], p, e, out, cap)) return true;
                    }
                }
            }
            continue;
        }
        char e[48];
        snprintf(e, sizeof e, "%s", argn(a));
        if (occ_in(r->lhs->k[a], p, e, out, cap)) return true;
    }
    for (int j = 0; j < upto && j < r->np; j++) {
        if (r->p[j].relation || (j < 512 && cur_prem_unbox[j])) continue;
        char e[32];
        snprintf(e, sizeof e, "t%d%s", j, lsx);
        if (occ_in(r->p[j].tgt, p, e, out, cap)) return true;
    }
    return false;
}
/* the variables a build reads, skipping subterms that are reused */
static int *var_nread;   /* per variable of the rule being written: the places its code reads it */
static void mark_used_build(const Rule *r, int upto, const Pat *p) {
    char e[8192];
    if (p->sterm || occ_find(r, upto, p, e, sizeof e)) return;
    if (p->var >= 0) { var_used[p->var] = true; if (var_nread) var_nread[p->var]++; return; }
    for (int i = 0; i < p->n; i++) mark_used_build(r, upto, p->k[i]);
}
static void emit_build_now(FILE *o, const Pat *p);
static void c_int64(FILE *o, int64_t v);
static const char *vname(int v);
/* The string literals of an atoms sort are data: static terms in arrays, one per padded size (a term's
 * header, then its bytes), each literal at an index of its size's array (lit_pad, lit_idx: per
 * constructor, planned by plan_literals) */
static int *lit_pad, *lit_idx;
static void plan_literals(void) {
    if (lit_pad) return;
    lit_pad = xcalloc((size_t)(nctors ? nctors : 1), sizeof(int));
    lit_idx = xcalloc((size_t)(nctors ? nctors : 1), sizeof(int));
    int count[1024] = {0};
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].lit != LIT_STRING) continue;
        int pad = (ctors[c].slen + 8) & ~7;
        if (pad / 8 >= 1024) die("%s: a string literal of more than 8183 bytes", ctors[c].name);
        lit_pad[c] = pad;
        lit_idx[c] = count[pad / 8]++;
    }
}
/* a nullary constructor of an atoms sort, built where it is written: a literal is the integer (an
 * immediate when it fits) or the string it names (its static term), any other the constructor's
 * static header (rc_atoms.h) */
static void emit_atoms_nul(FILE *o, int c) {
    const Ctor *k = &ctors[c];
    if (k->lit == LIT_INT) {
        if (k->ival >= -(INT64_C(1) << 62) && k->ival < (INT64_C(1) << 62)) { fputs("RC_ATOMS_IMM(", o); c_int64(o, k->ival); fputc(')', o); }
        else { fprintf(o, "rc_atoms_int(%d, ", sorts[k->sort].rp[0]); c_int64(o, k->ival); fputc(')', o); }
    } else if (k->lit == LIT_STRING) { plan_literals(); fprintf(o, "((T *)(void *)&rc_lits%d_%d[%d])", k->sort, lit_pad[c], lit_idx[c]); }
    else if (k->lit == LIT_EMPTY) fprintf(o, "RC_NUL_symbolic(%d)", sorts[k->sort].rp[3]);
    else fprintf(o, "RC_NUL_symbolic(%d)", c);
}
static void emit_sterm_ref(FILE *o, const Pat *p);
void emit_build(FILE *o, const Pat *p) {
    char e[8192];
    if (p->sterm) { emit_sterm_ref(o, p); return; }
    if (p->boolv) { fprintf(o, "((T *)(void *)&rc_bools[%d])", p->boolv - 1); return; }
    if (!p->ground && occ_find(occ_rule, occ_upto, p, e, sizeof e)) { fputs(e, o); return; }
    if (p->ground) {
        fprintf(o, "(__builtin_expect(rc_ground[%d] != (T *)0, 1) ? rc_ground[%d] : (rc_ground[%d] = rc_make_static(", p->ground - 1, p->ground - 1, p->ground - 1);
        emit_build_now(o, p);
        fputs(")))", o);
        return;
    }
    emit_build_now(o, p);
}
static void emit_build_now(FILE *o, const Pat *p) {
    if (p->var >= 0) { fputs(vname(p->var), o); return; }
    const Ctor *c = &ctors[p->ctor];
    int rep = sorts[c->sort].native;
    if (rep == RC_REP_RECORDS) die("rule builds %s, but its sort is read through the record cursor", c->name);
    char vr[220];
    const char *vrep = view_rep(c->sort, vr, sizeof vr);
    if (p->n == 0 && rep == RC_REP_ATOMS) { emit_atoms_nul(o, p->ctor); return; }
    if (p->n == 0) { fprintf(o, "RC_NUL_%s(%d)", vrep, p->ctor); return; }
    if (p->n > 16 || (rep != 0 && rep != RC_REP_ATOMS && rep != RC_REP_PROMISE && p->n > 8)) {
        /* more than sixteen children (or non-symbolic > 8): the representation's array form */
        fprintf(o, "RC_MKV_%s(%d, %d, ((T *[]){", vrep, p->ctor, p->n);
        for (int i = 0; i < p->n; i++) { if (i) fputs(", ", o); emit_build(o, p->k[i]); }
        fputs("}))", o);
        return;
    }
    fprintf(o, "RC_MK%d_%s(%d", p->n, vrep, p->ctor);
    for (int i = 0; i < p->n; i++) { fputs(", ", o); emit_build(o, p->k[i]); }
    fputc(')', o);
}

/* variables the code reads: those of premise sources and of the right side (a tail call's result
 * is returned directly, so its target variable is never read) */
bool *var_used;
/* The rule's variables as C expressions: a variable bound to a value the code already holds in a local
 * or a parameter (an argument, a call's result) is written as that name wherever it is used; a local
 * is declared only for a value computed (a child read out of a term) or built.  var_expr: per
 * variable of the rule being emitted, that name, or empty for a local v<N> of its own (NULL: every
 * variable has its own, as in a nondet procedure's continuations, which carry them by name) */
#define VX 200   /* the longest expression a variable is written as */
static char (*var_expr)[VX];
static const char *vname(int v) {
    static char buf[8][24]; static int k;
    if (var_expr && var_expr[v][0]) return var_expr[v];
    k = (k + 1) & 7;
    snprintf(buf[k], sizeof buf[k], "v%d%s", v, lsx);
    return buf[k];
}
static bool c_name(const char *e) {   /* an identifier: a local or a parameter */
    if (!*e || !(isalpha((unsigned char)*e) || *e == '_')) return false;
    for (; *e; e++) if (!(isalnum((unsigned char)*e) || *e == '_')) return false;
    return true;
}
/* variable v bound to the value of expression e: its name when e names one, else a local of its own */
/* whether expression e only reads children of values held in names (a symbolic term's or an atoms term's
 * child is a field: RC_KID_<rep> a field read for those representations, an unboxed value's field) */
static bool kid_is_field(const char *rep, size_t n) {
    if (n == 8 && !strncmp(rep, "symbolic", 8)) return true;
    for (int s = 0; s < nsorts; s++)
        if (sorts[s].native == RC_REP_ATOMS && !sorts[s].source && sorts[s].repname && strlen(sorts[s].repname) == n && !strncmp(rep, sorts[s].repname, n))
            return true;
    return false;
}
static bool field_read(const char *e) {
    if (c_name(e)) return true;
    const char *q = e;
    if (*q == 'u' && isdigit((unsigned char)q[1])) {   /* u<j>.k[<i>] */
        for (q++; isdigit((unsigned char)*q); q++) {}
        if (strncmp(q, ".k[", 3)) return false;
        for (q += 3; isdigit((unsigned char)*q); q++) {}
        return q[0] == ']' && !q[1];
    }
    if (strncmp(e, "RC_KID_", 7)) return false;
    const char *op = strchr(e + 7, '(');
    size_t n = strlen(e);
    if (!op || n < 4 || e[n - 1] != ')' || !kid_is_field(e + 7, (size_t)(op - (e + 7)))) return false;
    const char *cm = e + n - 2;
    while (cm > op && isdigit((unsigned char)*cm)) cm--;
    if (cm <= op + 1 || cm[0] != ' ' || cm[-1] != ',' || cm == e + n - 2) return false;
    char inner[VX];
    size_t m = (size_t)(cm - 1 - (op + 1));
    if (m >= sizeof inner) return false;
    memcpy(inner, op + 1, m); inner[m] = 0;
    return field_read(inner);
}
static int n_reads_inlined;
static void bind_var(FILE *o, int v, const char *e) {
    if (var_expr && c_name(e) && strlen(e) < sizeof var_expr[0]) { snprintf(var_expr[v], sizeof var_expr[0], "%s", e); return; }
    /* a child its code reads once: written where it is read (a field read: nothing it reads changes, and
     * nothing moves what it reads, in between: a collection moves values only at a rule's last call, whose
     * roots are names) */
    if (var_expr && var_nread && var_nread[v] == 1 && strlen(e) < sizeof var_expr[0] && field_read(e)) {
        snprintf(var_expr[v], sizeof var_expr[0], "%s", e);
        n_reads_inlined++;
        return;
    }
    fprintf(o, "        T *v%d%s = %s;\n", v, lsx, e);
}
bool pat_has_used_var(const Pat *p) {
    if (p->var >= 0) return var_used[p->var];
    for (int i = 0; i < p->n; i++) if (pat_has_used_var(p->k[i])) return true;
    return false;
}
void mark_used(const Pat *p) {
    if (p->var >= 0) { var_used[p->var] = true; return; }
    for (int i = 0; i < p->n; i++) mark_used(p->k[i]);
}

static int pat_count_used_vars(const Pat *p) {
    if (p->var >= 0) return var_used[p->var] ? 1 : 0;
    int n = 0;
    for (int i = 0; i < p->n; i++) n += pat_count_used_vars(p->k[i]);
    return n;
}
static int lhs_tmpno;
void emit_lhs_bind(FILE *o, const Pat *p, const char *e) {
    if (p->var >= 0) { if (var_used[p->var]) bind_var(o, p->var, e); return; }
    for (int i = 0; i < p->n; i++) {
        int nu = pat_count_used_vars(p->k[i]);
        if (!nu) continue;
        char sub[8192], vr[220];
        snprintf(sub, sizeof sub, "RC_KID_%s(%s, %d)", view_rep(p->sort, vr, sizeof vr), e, i);
        if (p->k[i]->var == -1 && nu >= 2) {
            int t = lhs_tmpno++;
            fprintf(o, "        T *lb%d_ = %s;\n", t, sub);
            char lv[32];
            snprintf(lv, sizeof lv, "lb%d_", t);
            emit_lhs_bind(o, p->k[i], lv);
        } else {
            emit_lhs_bind(o, p->k[i], sub);
        }
    }
}

int tmpno;
const bool *cur_eqv;   /* variables of the current premise's target that are equality tests */
/* what failing code does: a rule alone at its leaf returns the failure (with its trace event); a
 * candidate of a trial leaf goes on to the next candidate; the last candidate ends the trial and
 * returns the failure */
static char fail_target_act[256], fail_call_act[256], fail_row_act[256];
static void set_fail_actions(int judgment, const char *next, const char *trial_end) {
    if (next) {
        snprintf(fail_target_act, sizeof fail_target_act, "goto %s;", next);
        snprintf(fail_call_act, sizeof fail_call_act, "goto %s;", next);
        snprintf(fail_row_act, sizeof fail_row_act, "goto %s;", next);
    } else if (cur_ret_unbox) {
        int rma = sort_max_arity[ctors[judgment].sort];
        snprintf(fail_target_act, sizeof fail_target_act, "return (rc_fail_target(%d), rc_unbox%d_fail());", judgment, rma);
        snprintf(fail_call_act, sizeof fail_call_act, "return rc_unbox%d_fail();", rma);
        snprintf(fail_row_act, sizeof fail_row_act, "return (rc_no_row(%d), rc_unbox%d_fail());", judgment, rma);
    } else if (trial_end) {
        snprintf(fail_target_act, sizeof fail_target_act, "{ %s return rc_fail_target(%d); }", trial_end, judgment);
        snprintf(fail_call_act, sizeof fail_call_act, "{ %s return (T *)0; }", trial_end);
        snprintf(fail_row_act, sizeof fail_row_act, "{ %s return rc_no_row(%d); }", trial_end, judgment);
    } else {
        char e[64];
        snprintf(e, sizeof e, "rc_fail_target(%d)", judgment); ret_str(fail_target_act, sizeof fail_target_act, e);
        ret_str(fail_call_act, sizeof fail_call_act, "(T *)0");
        snprintf(e, sizeof e, "rc_no_row(%d)", judgment); ret_str(fail_row_act, sizeof fail_row_act, e);
    }
}
static void emit_tgt_match_unbox(FILE *o, const Pat *p, int j, int judgment) {
    if (!irrefutable(p))
        fprintf(o, "        if (u%d.tag != %d) %s\n", j, p->ctor, fail_target_act);
    int d = p->ctor;
    for (int i = 0; i < p->n; i++) {
        int off = ctor_field_off ? ctor_field_off[d][i] : i;
        int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
        const Pat *ki = p->k[i];
        if (P >= 0) {
            int K = ctors[P].arity;
            if (ki->var >= 0 && !(cur_eqv && cur_eqv[ki->var])) {
                if (var_used[ki->var]) {
                    fprintf(o, "        T *v%d = RC_MK%d_symbolic(%d", ki->var, K, P);
                    for (int m = 0; m < K; m++) fprintf(o, ", u%d.k%d", j, off + m);
                    fputs(");\n", o);
                }
            } else if (ki->var == -1 && ki->ctor == P) {
                for (int m = 0; m < K; m++) {
                    if (!pat_has_used_var(ki->k[m]) && irrefutable(ki->k[m]) && !pat_tests_bound(ki->k[m], cur_eqv)) continue;
                    int t = tmpno++;
                    fprintf(o, "        T *m%d = u%d.k%d;\n", t, j, off + m);
                    char sub[64];
                    snprintf(sub, sizeof sub, "m%d", t);
                    emit_tgt_match(o, ki->k[m], sub, judgment);
                }
            } else if (ki->var >= 0) {
                int t = tmpno++;
                fprintf(o, "        T *m%d = RC_MK%d_symbolic(%d", t, K, P);
                for (int m = 0; m < K; m++) fprintf(o, ", u%d.k%d", j, off + m);
                fputs(");\n", o);
                char sub[64];
                snprintf(sub, sizeof sub, "m%d", t);
                emit_tgt_match(o, ki, sub, judgment);
            }
            continue;
        }
        if (!pat_has_used_var(ki) && irrefutable(ki) && !pat_tests_bound(ki, cur_eqv)) continue;
        int t = tmpno++;
        fprintf(o, "        T *m%d = u%d.k%d;\n", t, j, off);
        char sub[64];
        snprintf(sub, sizeof sub, "m%d", t);
        emit_tgt_match(o, ki, sub, judgment);
    }
}
void emit_tgt_match(FILE *o, const Pat *p, const char *e, int judgment) {
    (void)judgment;
    if (p->var >= 0) {
        /* an equality test: by identity or structure, or through the views for a sort whose equal
         * values may differ as words (byte strings as slices, or mixed host/intern views) */
        int pr = sorts[p->sort].native;
        if (cur_eqv && cur_eqv[p->var] && pr == RC_REP_SLICES)
            fprintf(o, "        if (!rc_value_equal(%d, %s, %s)) %s\n", p->sort, e, vname(p->var), fail_target_act);
        else if (cur_eqv && cur_eqv[p->var] && pr == RC_REP_ATOMS)
            fprintf(o, "        if (!rc_atoms_equal(%s, %s)) %s\n", e, vname(p->var), fail_target_act);
        else if (cur_eqv && cur_eqv[p->var] && (pr == RC_REP_INTERN || pr == RC_REP_BYTES)) {
            char vr[220];
            fprintf(o, "        if (!RC_EQ_%s(%s, %s)) %s\n", view_rep(p->sort, vr, sizeof vr), e, vname(p->var), fail_target_act);
        }
        else if (cur_eqv && cur_eqv[p->var]) fprintf(o, "        if (!rc_term_equal(%s, %s)) %s\n", e, vname(p->var), fail_target_act);
        else if (var_used[p->var]) bind_var(o, p->var, e);
        return;
    }
    char vr[220];
    const char *vrep = view_rep(p->sort, vr, sizeof vr);
    if (!irrefutable(p))
        fprintf(o, "        if (RC_TAG_%s(%s) != %d) %s\n", vrep, e, p->ctor, fail_target_act);
    for (int i = 0; i < p->n; i++) {
        if (!pat_has_used_var(p->k[i]) && irrefutable(p->k[i]) && !pat_tests_bound(p->k[i], cur_eqv)) continue;
        char sub[8192];
        if (p->k[i]->var >= 0) {
            snprintf(sub, sizeof sub, "RC_KID_%s(%s, %d)", vrep, e, i);
            emit_tgt_match(o, p->k[i], sub, judgment);
            continue;
        }
        int t = tmpno++;
        fprintf(o, "        T *m%d = RC_KID_%s(%s, %d);\n", t, vrep, e, i);
        snprintf(sub, sizeof sub, "m%d", t);
        emit_tgt_match(o, p->k[i], sub, judgment);
    }
}

const char *target_label(int child, char *buf, size_t cap) {
    Node *x = &nodes[child];
    if (x->kind == N_LEAF && x->ncand > 1) snprintf(buf, cap, "l%d", child);
    else if (x->kind == N_LEAF) snprintf(buf, cap, "r%d", x->rule);
    else if (x->kind == N_FAIL) snprintf(buf, cap, "%s", fail_lab);
    else snprintf(buf, cap, "n%d", child);
    return buf;
}

void emit_params(FILE *o, int arity) {
    fputc('(', o);
    if (!arity) fputs("void", o);
    for (int a = 0; a < arity; a++) fprintf(o, "%sT *a%d", a ? ", " : "", a);
    fputc(')', o);
}
/* the parameters of a nondet procedure: the arguments and the success continuation */
void emit_params_k(FILE *o, int arity) {
    fputc('(', o);
    for (int a = 0; a < arity; a++) fprintf(o, "T *a%d, ", a);
    fputs("const RcK *k_)", o);
}

/* the path of variable v in a left side */
static bool var_path(const Pat *p, int v, int *path, int *len) {
    if (p->var == v) return true;
    for (int i = 0; i < p->n; i++) {
        path[(*len)++] = i;
        if (var_path(p->k[i], v, path, len)) return true;
        (*len)--;
    }
    return false;
}
/* two premise sources that are the same call on every input of a leaf: the same constructors, and
 * variables bound at the same paths of the arguments */
static bool src_same(const Pat *x, const Rule *rx, const Pat *y, const Rule *ry) {
    if ((x->var >= 0) != (y->var >= 0)) return false;
    if (x->var >= 0) {
        int px[256], py[256], lx = 0, ly = 0;
        if (!var_path(rx->lhs, x->var, px, &lx) || !var_path(ry->lhs, y->var, py, &ly)) return false;
        return lx == ly && !memcmp(px, py, (size_t)lx * sizeof(int));
    }
    if (x->ctor != y->ctor || x->n != y->n) return false;
    for (int i = 0; i < x->n; i++) if (!src_same(x->k[i], rx, y->k[i], ry)) return false;
    return true;
}

static int relation_id(const char *name);
/* the code of rule r: bind the left side's variables, run the premises in order, build the right
 * side.  shared: premise 0's value is s_ (computed once for the leaf); trial: the rule is a
 * candidate of a trial leaf (its success ends the trial; RC_RULE's event was reserved at the
 * trial's start) */
/* Tail recursion modulo a wrapper.  A rule alone at its leaf whose last two steps are t := J(...)
 * (J in the rule's own recursion, compiled from rules) and the tail call W(..., t, ...), t a variable
 * used only there as a whole argument, pushes the frame (W, t's position, W's other arguments) and
 * tail-calls J instead (rc_rt.h: pending wrappers).  Every call that is not a tail call then applies
 * the frames its callee left (rc_pend_unwind), and so does the host's entry. */
static int *trmc_w, *trmc_k;
static bool *may_pend;   /* per rule: the wrapper and t's position, or -1 */
int n_trmc = -1;
int pat_count_var(const Pat *p, int v) {
    if (p->var >= 0) return p->var == v;
    int n = 0;
    for (int i = 0; i < p->n; i++) n += pat_count_var(p->k[i], v);
    return n;
}
void number_trmc(void) {
    if (n_trmc >= 0) return;
    trmc_w = xmalloc((size_t)(nrules ? nrules : 1) * sizeof(int));
    trmc_k = xmalloc((size_t)(nrules ? nrules : 1) * sizeof(int));
    for (int i = 0; i < nrules; i++) trmc_w[i] = trmc_k[i] = -1;
    n_trmc = 0;
    bool *seen = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    int *order = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined || native_op_of(c) >= 0) continue;
        int no = 0;
        memset(seen, 0, (size_t)nnodes);
        dag_reach(ctors[c].dag_root, seen, order, &no);
        for (int i = 0; i < no; i++) {
            Node *x = &nodes[order[i]];
            if (x->kind != N_LEAF || x->ncand != 1) continue;
            const Rule *r = &rules[x->rule];
            if (!r->tail || r->np < 2) continue;
            const Prem *pj = &r->p[r->np - 2], *pw = &r->p[r->np - 1];
            if (pj->relation || pw->relation) continue;
            int t = pj->tgt->var, J = pj->src->ctor, W = pw->src->ctor;
            if (t < 0 || (pj->eqv && pj->eqv[t])) continue;
            /* a call into the safepoint (which must be one), or the recursion of the safepoint's own
             * loop: the loop over the records needs no C stack and keeps no record on it.  Elsewhere
             * recursion stays on the C stack (a pushed frame and its later application cost more
             * than the call they replace) */
            bool loop = safepoint_ctor >= 0 && ctors[c].scc == ctors[safepoint_ctor].scc && ctors[J].scc == ctors[c].scc &&
                        native_op_of(J) < 0;
            if (!(pend_required && pend_required[r->id]) && !loop) continue;
            if (W == safepoint_ctor || ctors[W].arity > 8) continue;
            int k = -1;
            for (int a = 0; a < pw->src->n; a++) if (pw->src->k[a]->var == t) k = a;
            if (k < 0 || pat_count_var(pw->src, t) != 1) continue;
            trmc_w[r->id] = W;
            trmc_k[r->id] = k;
            n_trmc++;
        }
    }
    free(seen);
    free(order);
    for (int i = 0; pend_required && i < nrules; i++)
        if (pend_required[i] && trmc_w[i] < 0)
            die("rule %s: its call into the safepoint cannot be made a pending wrapper (the rule shares its leaf)", rules[i].label);
    /* the judgments whose calls may return with frames pending: a rule that pushes one, or a tail call
     * into such a judgment (a fixed point) */
    may_pend = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    for (bool changed = n_trmc > 0; changed;) {
        changed = false;
        for (int i = 0; i < nrules; i++) {
            const Rule *r = &rules[i];
            if (may_pend[r->head]) continue;
            bool leaves = trmc_w[r->id] >= 0;
            if (!leaves && r->tail && r->np > 0 && !r->p[r->np - 1].relation) leaves = may_pend[r->p[r->np - 1].src->ctor];
            if (leaves) { may_pend[r->head] = true; changed = true; }
        }
    }
}
/* Collection at tail calls (rc_rt.h: rc_tail_collect).  The judgments regions reach collect at their
 * tail calls; every call that is not a tail call of one of them sets a mark (RC_TC_CALL), and so do
 * the region's wrapper and the host's entry.  None of them reaches the safepoint or a memo (rulec
 * checks regions), so no pending frame and no kept result points into what they allocate; a module
 * with a judgment of several results collects nowhere (its continuations keep terms on the C stack). */
static bool *tc_in;   /* per judgment: reached from a region */
static int n_tc = -1;
static void plan_tail_collection(void) {
    if (n_tc >= 0) return;
    n_tc = 0;
    tc_in = xcalloc((size_t)(nctors ? nctors : 1), 1);
    bool any = false;
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].defined && ctors[c].nondet) return;
        if (ctors[c].defined && ctors[c].region) { tc_in[c] = true; any = true; }
    }
    if (!any) return;
    for (bool changed = true; changed;) {
        changed = false;
        for (int i = 0; i < nrules; i++) {
            const Rule *r = &rules[i];
            if (!tc_in[r->head]) continue;
            for (int j = 0; j < r->np; j++) {
                if (r->p[j].relation) continue;
                int callee = r->p[j].src->ctor;
                if (tc_in[callee] || native_op_of(callee) >= 0) continue;
                tc_in[callee] = true;
                changed = true;
            }
        }
    }
    for (int c = 0; c < nctors; c++) if (tc_in[c]) n_tc++;
}
/* whether a call of CALLEE (not a tail call; C the caller, -1 the host) sets a mark: every call of a
 * judgment regions reach does, whoever makes it, so whatever its chain collects is younger than what
 * the caller holds */
static bool tc_marks(int c, int callee) {
    (void)c;
    return n_tc > 0 && tc_in[callee] && native_op_of(callee) < 0;
}
/* whether judgment C's tail call of CALLEE (N roots: its arguments, a handed-off value's fields for
 * the argument it stands for) may collect first */
static bool tc_collects(int c, int callee, int n) {
    return n_tc > 0 && tc_in[c] && native_op_of(callee) < 0 && n <= 64 && !ctors[callee].memo;
}

/* Unboxed values at collection points.  A value held unboxed is a constructor's tag and fields in C
 * locals, never allocated; its fields are references into the heap like any other.  Every reference
 * live across a point where young terms are moved or freed must be a root there.  The emitted sites
 * where the two meet, counted per module (--collection-report):
 *   live across a collection (its fields must be roots):
 *     a handoff into a collecting tail call (the fields are the call's arguments: rc_tail_collect's
 *     roots), and a region whose value is returned unboxed (rc_region_end_roots' roots);
 *   safe without roots:
 *     an unboxed result or a handoff at a call under its own mark (the fields are older than the
 *     mark), an unboxed return through a collecting tail call (the value comes back after the
 *     collection), a collecting tail call of a procedure with an unboxed argument (the fields are read
 *     into the arguments before the collection), a region with an unboxed argument (the fields are
 *     older than the region). */
static int cr_handoff_collect, cr_region_unboxed_value, cr_rooted;
static int cr_marked_unboxed, cr_unboxed_return_collect, cr_unboxed_arg_collect, cr_region_unboxed_arg;
static int cr_unboxed_procs;
/* the name of the procedure a call of CALLEE goes to: boxed or unboxed value, argument IN_POS handed
 * off or not */
static void emit_callee_name(FILE *o, int callee, int in_pos, bool want_u) {
    if (in_pos >= 0 && want_u) fprintf(o, "uap%d_%d_u(", callee, in_pos);
    else if (in_pos >= 0) fprintf(o, "uap%d_%d(", callee, in_pos);
    else if (want_u) fprintf(o, "up%d(", callee);
    else fprintf(o, "p%d(", callee);
}

/* the wrapper of a call that is not a tail call: RC_CLOSED when the callee may leave frames */
static const char *closed(int callee) { return may_pend && may_pend[callee] ? "RC_CLOSED" : ""; }
/* a call that is not a tail call: the frames its callee leaves are applied to its result
 * (RC_CLOSED, defined in the generated code), when it may leave any */
static void emit_call_open(FILE *o, int callee) { fprintf(o, "%s(", closed(callee)); }
static void emit_call_close(FILE *o) { fputc(')', o); }

static int rule_find_handoff(const Rule *r, int j, bool tail, bool trial, bool shared) {
    if (!unbox_ret_elig || trial || (shared && j == 0) || j + 1 >= r->np || j >= 511) return -1;
    if (trmc_w && trmc_w[r->id] >= 0 && j >= r->np - 2) return -1;
    const Prem *pj = &r->p[j], *pn = &r->p[j + 1];
    if (pj->relation || pn->relation) return -1;
    if (!unbox_ret_elig[pj->src->ctor]) return -1;
    int v = pj->tgt->var;
    if (v < 0 || (pj->eqv && pj->eqv[v])) return -1;
    int C = pn->src->ctor;
    if (!unbox_arg_elig[C]) return -1;
    int pos = -1;
    for (int a = 0; a < pn->src->n; a++)
        if (pn->src->k[a]->var == v) { pos = a; break; }
    if (pos < 0 || pos >= 16 || !(unbox_arg_elig[C] & (1u << pos))) return -1;
    if (pat_count_var(pn->src, v) != 1) return -1;
    if (pn->eqv && pn->eqv[v]) return -1;
    for (int m = j + 2; m < r->np; m++) {
        if (r->p[m].relation) {
            for (int a = 0; a < r->p[m].nrel; a++) if (pat_count_var(r->p[m].rel[a], v)) return -1;
        } else {
            if (pat_count_var(r->p[m].src, v)) return -1;
            if (r->p[m].eqv && r->p[m].eqv[v]) return -1;
        }
    }
    if (!(tail && j + 1 == r->np - 1) && pat_count_var(r->rhs, v)) return -1;
    return pos;
}

static void rule_prem_plan(const Rule *r, bool tail, bool trial, bool shared, int *handoff_pos, bool *prem_unbox) {
    for (int j = 0; j < r->np && j < 512; j++) { handoff_pos[j] = -1; prem_unbox[j] = false; }
    if (!unbox_ret_elig || trial || cur_no_unbox) return;
    for (int j = 0; j < r->np && j < 512; j++) {
        if (r->p[j].relation || (shared && j == 0)) continue;
        if (j == r->np - 1 && tail) continue;
        if (trmc_w && trmc_w[r->id] >= 0 && j == r->np - 2) continue;
        int callee = r->p[j].src->ctor;
        if (!unbox_ret_elig[callee]) continue;
        int hp = rule_find_handoff(r, j, tail, trial, shared);
        if (hp >= 0) { handoff_pos[j] = hp; prem_unbox[j] = true; }
        else if (r->p[j].tgt->var == -1) { prem_unbox[j] = true; }
    }
}

static bool comp_glue_inline(const NativeOp *b) {
    if (!b || !b->comp) return false;
    const char *kind = b->comp->v[0]->s;
    return !strcmp(kind, "equal") || !strcmp(kind, "nat-order") || !strcmp(kind, "nat-lt") ||
           !strcmp(kind, "nat-le") || !strcmp(kind, "nat-succ") || !strcmp(kind, "nat-pred") ||
           !strcmp(kind, "nat-add") || !strcmp(kind, "nat-push-bit") || !strcmp(kind, "nat-or") ||
           !strcmp(kind, "nat-and") || !strcmp(kind, "nat-andnot") || !strcmp(kind, "nat-max") ||
           !strcmp(kind, "word-to-nat") || !strcmp(kind, "bytes-length") ||
           !strcmp(kind, "table-get") || !strcmp(kind, "table-next") ||
           !strcmp(kind, "table-put") || !strcmp(kind, "table-set") || !strcmp(kind, "table-empty") ||
           !strcmp(kind, "symmap-get") || !strcmp(kind, "symmap-put");
}

static bool comp_unbox_ret(int nop) {
    if (nop < 0 || !native_ops[nop].comp) return false;
    const Sx *x = native_ops[nop].comp;
    const char *kind = x->v[0]->s;
    if (!strcmp(kind, "tagged-le2")) {
        int dc = map_get(&ctor_map, x->v[1]->s);
        return dc >= 0 && ctors[dc].arity == 3 && sort_unboxable[ctors[native_ops[nop].ctor].sort];
    }
    return (!strcmp(kind, "bytes-span") || !strcmp(kind, "bytes-take")) &&
           sort_unboxable[ctors[native_ops[nop].ctor].sort];
}

static void emit_err_expr(FILE *o, const Sx *node, const char *rr) {
    if (node->k != SX_LIST) {
        int c = map_get(&ctor_map, node->s);
        fprintf(o, "RC_NUL_%s(%d)", rr, c);
    } else {
        int ec = map_get(&ctor_map, node->v[0]->s);
        int rc = map_get(&ctor_map, node->v[1]->s);
        char rb[220];
        const char *er = view_rep(ctors[ec].asort[0], rb, sizeof rb);
        fprintf(o, "RC_MK1_%s(%d, RC_NUL_%s(%d))", rr, ec, er, rc);
    }
}

static void emit_mask_scan(FILE *o, const Sx *x) {
    uint64_t m[4];
    for (int i = 0; i < 4; i++) m[i] = strtoull(x->v[i + 1]->s, NULL, 0);
    int nexcl = 0, stop_byte = -1;
    for (int w = 0; w < 4; w++) {
        uint64_t inv = ~m[w];
        while (inv) {
            int bit = __builtin_ctzll(inv);
            stop_byte = (w << 6) | bit;
            nexcl++;
            inv &= inv - 1ull;
        }
    }
    if (nexcl == 1)
        fprintf(o, "    size_t i_ = rc_sl_find_byte(a0, (uint8_t)%du);\n", stop_byte);
    else
        fprintf(o, "    static const uint64_t m_[4] = {0x%llxull, 0x%llxull, 0x%llxull, 0x%llxull};\n"
                   "    size_t i_ = rc_sl_span_mask(a0, m_);\n",
                (unsigned long long)m[0], (unsigned long long)m[1],
                (unsigned long long)m[2], (unsigned long long)m[3]);
}

static bool pat_can_unbox_prod_ctor(const Pat *p, int P, const int *vp_ctor) {
    if (P < 0) return false;
    if (p->var == -1 && p->ctor == P) return true;
    if (p->var >= 0 && vp_ctor && vp_ctor[p->var] == P) return true;
    return false;
}

static void rule_compute_vp(const Rule *r, int c, int ua_pos, int pa_pos,
                            const bool *prem_unbox, const int *handoff_pos,
                            int *vp_ctor, VarProd *vp_full) {
    for (int v = 0; v < r->nv; v++) {
        vp_ctor[v] = -1;
        if (vp_full) vp_full[v].ctor = -1;
    }
    if (pa_pos >= 0 && r->lhs->k[pa_pos]->var >= 0) {
        int v = r->lhs->k[pa_pos]->var;
        int P = sort_prod_ctor[ctors[c].asort[pa_pos]];
        int K = ctors[P].arity;
        vp_ctor[v] = P;
        if (vp_full) {
            vp_full[v].ctor = P;
            for (int m = 0; m < K; m++) snprintf(vp_full[v].expr[m], sizeof vp_full[v].expr[m], "a%d_k%d", pa_pos, m);
        }
    }
    if (ua_pos >= 0 && r->lhs->k[ua_pos]->var == -1) {
        const Pat *lp = r->lhs->k[ua_pos];
        int d = lp->ctor;
        for (int i = 0; i < lp->n; i++) {
            int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
            if (P >= 0 && lp->k[i]->var >= 0) {
                int v = lp->k[i]->var, off = ctor_field_off[d][i], K = ctors[P].arity;
                vp_ctor[v] = P;
                if (vp_full) {
                    vp_full[v].ctor = P;
                    for (int m = 0; m < K; m++) snprintf(vp_full[v].expr[m], sizeof vp_full[v].expr[m], "a%d_k%d", ua_pos, off + m);
                }
            }
        }
    }
    for (int j = 0; j < r->np && j < 512; j++) {
        if (r->p[j].relation || !prem_unbox[j] || handoff_pos[j] >= 0 || r->p[j].tgt->var != -1) continue;
        const Pat *tp = r->p[j].tgt;
        int d = tp->ctor;
        for (int i = 0; i < tp->n; i++) {
            int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
            if (P >= 0 && tp->k[i]->var >= 0) {
                int v = tp->k[i]->var;
                if (r->p[j].eqv && r->p[j].eqv[v]) continue;
                int off = ctor_field_off[d][i], K = ctors[P].arity;
                vp_ctor[v] = P;
                if (vp_full) {
                    vp_full[v].ctor = P;
                    for (int m = 0; m < K; m++) snprintf(vp_full[v].expr[m], sizeof vp_full[v].expr[m], "u%d.k%d", j, off + m);
                }
            }
        }
    }
}

static int rule_find_call_pa(int callee, const Pat *src, int in_pos, const int *vp_ctor) {
    if (!prod_arg_elig || !prod_arg_elig[callee]) return -1;
    for (int a = 0; a < src->n && a < 16; a++) {
        if (a == in_pos || !(prod_arg_elig[callee] & (1u << a))) continue;
        int P = sort_prod_ctor[ctors[callee].asort[a]];
        if (pat_can_unbox_prod_ctor(src->k[a], P, vp_ctor)) return a;
    }
    return -1;
}

static void compute_ua_node_ctors_go(int id, int ua_pos, int d, int *node_ctor) {
    if (id < 0) return;
    if (node_ctor[id] == -3) node_ctor[id] = d;
    else if (node_ctor[id] == d || node_ctor[id] == -2) return;
    else node_ctor[id] = -2;
    const Node *x = &nodes[id];
    if (x->kind != N_SWITCH) return;
    const Occ *oc = &occs[x->occ];
    if (oc->len == 1 && oc->p[0] == ua_pos) {
        for (int j = 0; j < x->ncase; j++) compute_ua_node_ctors_go(x->cchild[j], ua_pos, x->cctor[j], node_ctor);
        if (x->dflt >= 0) compute_ua_node_ctors_go(x->dflt, ua_pos, -1, node_ctor);
    } else {
        int nd = node_ctor[id];
        for (int j = 0; j < x->ncase; j++) compute_ua_node_ctors_go(x->cchild[j], ua_pos, nd, node_ctor);
        if (x->dflt >= 0) compute_ua_node_ctors_go(x->dflt, ua_pos, nd, node_ctor);
    }
}

static void compute_ua_node_ctors(int c, int ua_pos, int *node_ctor) {
    for (int i = 0; i < nnodes; i++) node_ctor[i] = -3;
    compute_ua_node_ctors_go(ctors[c].dag_root, ua_pos, -1, node_ctor);
}

static void emit_unbox_call(FILE *o, int s) {
    if (sort_has_flat && sort_has_flat[s]) fprintf(o, "rc_unbox_s%d(", s);
    else fprintf(o, "rc_unbox%d(", sort_max_arity[s]);
}

static void emit_prod_arg_fields(FILE *o, const Pat *p, int P) {
    int K = ctors[P].arity;
    if (p->var == -1 && p->ctor == P) {
        for (int m = 0; m < K; m++) {
            if (m) fputs(", ", o);
            emit_build(o, p->k[m]);
        }
    } else {
        for (int m = 0; m < K; m++) {
            if (m) fputs(", ", o);
            fputs(cur_var_prod[p->var].expr[m], o);
        }
    }
}

static void analyze_unbox(void) {
    sort_max_arity = xmalloc((size_t)(nsorts ? nsorts : 1) * sizeof(int));
    sort_only_ctor = xmalloc((size_t)(nsorts ? nsorts : 1) * sizeof(int));
    sort_prod_ctor = xmalloc((size_t)(nsorts ? nsorts : 1) * sizeof(int));
    sort_has_flat = xcalloc((size_t)(nsorts ? nsorts : 1), sizeof(bool));
    sort_unboxable = xcalloc((size_t)(nsorts ? nsorts : 1), sizeof(bool));
    ctor_flat_n = xcalloc((size_t)(nctors ? nctors : 1), sizeof(int));
    ctor_field_off = xcalloc((size_t)(nctors ? nctors : 1), sizeof(*ctor_field_off));
    ctor_field_prod = xmalloc((size_t)(nctors ? nctors : 1) * sizeof(*ctor_field_prod));
    for (int c = 0; c < nctors; c++)
        for (int i = 0; i < 8; i++) ctor_field_prod[c][i] = -1;

    /* identify single-constructor sorts and symbolic product sorts (2..RC_PROD_MAX, non-recursive) */
    int *s_count = xcalloc((size_t)(nsorts ? nsorts : 1), sizeof(int));
    int *s_only = xmalloc((size_t)(nsorts ? nsorts : 1) * sizeof(int));
    for (int s = 0; s < nsorts; s++) { sort_max_arity[s] = -1; sort_only_ctor[s] = -1; sort_prod_ctor[s] = -1; s_only[s] = -1; }
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].defined) continue;
        int s = ctors[c].sort;
        s_count[s]++;
        s_only[s] = c;
    }
    for (int s = 0; s < nsorts; s++) {
        if (s_count[s] != 1) continue;
        int P = s_only[s];
        if (sorts[s].native != RC_REP_PROMISE) sort_only_ctor[s] = P;
        if (sorts[s].native != RC_REP_SYMBOLIC) continue;
        if (ctors[P].arity < 2 || ctors[P].arity > RC_PROD_MAX) continue;
        bool rec = false;
        for (int i = 0; i < ctors[P].arity; i++) if (ctors[P].asort[i] == s) rec = true;
        if (!rec) sort_prod_ctor[s] = P;
    }
    free(s_count); free(s_only);

    /* compute 1-level flat field layout for non-product symbolic constructors */
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].defined) continue;
        int s = ctors[c].sort;
        int ar = ctors[c].arity;
        if (sorts[s].native == RC_REP_SYMBOLIC && sort_prod_ctor[s] < 0 && ar >= 1 && ar <= 8) {
            int tot = ar;
            for (int i = 0; i < ar; i++) {
                int P = sort_prod_ctor[ctors[c].asort[i]];
                if (P >= 0 && tot - 1 + ctors[P].arity <= RC_UNBOX_MAX) {
                    ctor_field_prod[c][i] = P;
                    tot += ctors[P].arity - 1;
                    sort_has_flat[s] = true;
                }
            }
            int off = 0;
            for (int i = 0; i < ar; i++) {
                ctor_field_off[c][i] = off;
                off += ctor_field_prod[c][i] >= 0 ? ctors[ctor_field_prod[c][i]].arity : 1;
            }
            ctor_flat_n[c] = off;
        } else {
            for (int i = 0; i < ar && i < 8; i++) ctor_field_off[c][i] = i;
            ctor_flat_n[c] = ar;
        }
        if (ctor_flat_n[c] > sort_max_arity[s]) sort_max_arity[s] = ctor_flat_n[c];
    }
    for (int s = 0; s < nsorts; s++)
        sort_unboxable[s] = sorts[s].native == RC_REP_SYMBOLIC && sort_max_arity[s] >= 1 && sort_max_arity[s] <= RC_UNBOX_MAX;

    bool *reaches_sp = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    if (safepoint_ctor >= 0) reaches_sp[safepoint_ctor] = true;
    for (bool ch = safepoint_ctor >= 0; ch;) {
        ch = false;
        for (int i = 0; i < nrules; i++) {
            const Rule *r = &rules[i];
            if (reaches_sp[r->head]) continue;
            for (int j = 0; j < r->np; j++)
                if (!r->p[j].relation && reaches_sp[r->p[j].src->ctor]) { reaches_sp[r->head] = true; ch = true; break; }
        }
    }

    bool *has_trial = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    bool *has_self_tail = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    bool *seen = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    int *order = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
    int *node_ctor = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined || ctors[c].nondet) continue;
        int no = 0;
        memset(seen, 0, (size_t)nnodes);
        dag_reach(ctors[c].dag_root, seen, order, &no);
        for (int i = 0; i < no; i++)
            if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand > 1) { has_trial[c] = true; break; }
        for (int i = 0; i < ctors[c].nrules; i++) {
            const Rule *r = &rules[ctors[c].rules[i]];
            if (r->tail && r->np > 0 && !r->p[r->np - 1].relation && r->p[r->np - 1].src->ctor == c)
                has_self_tail[c] = true;
        }
    }

    free(self_loop_elig);
    self_loop_elig = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    free(ctor_call_sites);
    ctor_call_sites = xcalloc((size_t)(nctors ? nctors : 1), sizeof(int));
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        for (int j = 0; j < r->np; j++)
            if (!r->p[j].relation) ctor_call_sites[r->p[j].src->ctor]++;
    }
    unbox_ret_elig = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    unbox_arg_elig = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    prod_arg_elig = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    for (int c = 0; c < nctors; c++) {
        const Ctor *k = &ctors[c];
        if (!k->defined || k->nondet || k->memo || law_of(c) >= 0) continue;
        int nop = native_op_of(c);
        if (nop >= 0) {
            if (comp_unbox_ret(nop)) unbox_ret_elig[c] = true;
            if (has_self_tail[c] && !tc_in[c] && !(may_pend && may_pend[c]) && !has_trial[c] &&
                !(reaches_sp[c] && c != safepoint_ctor))
                self_loop_elig[c] = true;
            continue;
        }
        if (has_self_tail[c] && !tc_in[c] && !(may_pend && may_pend[c]) && !has_trial[c] &&
            !(reaches_sp[c] && c != safepoint_ctor) &&
            !(cache_constants && k->arity == 0 && c != safepoint_ctor))
            self_loop_elig[c] = true;
        if (compact_code) continue;
        if (c == safepoint_ctor || reaches_sp[c] || (may_pend && may_pend[c]) || has_trial[c]) continue;
        if (k->arity > 0 && sort_unboxable[k->sort]) unbox_ret_elig[c] = true;
        for (int pos = 0; pos < k->arity && pos < 16; pos++) {
            if (!tc_in[c] && sort_prod_ctor[k->asort[pos]] >= 0)
                prod_arg_elig[c] |= (uint16_t)(1u << pos);
        }
        if (has_self_tail[c]) continue;
        if (k->arity <= 12) {
            int no = 0;
            memset(seen, 0, (size_t)nnodes);
            dag_reach(k->dag_root, seen, order, &no);
            for (int pos = 0; pos < k->arity; pos++) {
                if (!sort_unboxable[k->asort[pos]]) continue;
                bool switches = false;
                for (int i = 0; i < no; i++) {
                    const Node *x = &nodes[order[i]];
                    if (x->kind == N_SWITCH && occs[x->occ].len == 1 && occs[x->occ].p[0] == pos) { switches = true; break; }
                }
                if (!switches) continue;
                bool ok = true;
                if (sort_has_flat[k->asort[pos]]) {
                    compute_ua_node_ctors(c, pos, node_ctor);
                    for (int i = 0; i < no && ok; i++) {
                        const Node *x = &nodes[order[i]];
                        if (x->kind != N_SWITCH) continue;
                        const Occ *oc = &occs[x->occ];
                        if (oc->len >= 2 && oc->p[0] == pos && node_ctor[order[i]] < 0) ok = false;
                    }
                }
                for (int i = 0; i < no && ok; i++) {
                    const Node *x = &nodes[order[i]];
                    if (x->kind != N_LEAF || x->ncand != 1) continue;
                    const Rule *r = &rules[x->rule];
                    int v = r->lhs->k[pos]->var;
                    if (v < 0) continue;
                    for (int j = 0; j < r->np && ok; j++) {
                        if (r->p[j].relation) {
                            for (int a = 0; a < r->p[j].nrel; a++) if (pat_count_var(r->p[j].rel[a], v)) ok = false;
                        } else {
                            if (pat_count_var(r->p[j].src, v)) ok = false;
                            if (r->p[j].eqv && r->p[j].eqv[v]) ok = false;
                        }
                    }
                    if (!r->tail && pat_count_var(r->rhs, v)) ok = false;
                }
                if (ok) unbox_arg_elig[c] |= (uint16_t)(1u << pos);
            }
        }
    }

    need_u = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    need_ua = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    need_uau = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    need_pa = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    need_pau = xcalloc((size_t)(nctors ? nctors : 1), sizeof(uint16_t));
    free(upap_list); upap_list = NULL; nupap = upap_cap = 0;
    bool changed = true;
    int hp[512]; bool pu[512];
    int max_vars=1;
    for (int i=0; i<nrules; ++i) if (rules[i].nv > max_vars) max_vars=rules[i].nv;
    int *vp_ctor=xmalloc((size_t)max_vars * sizeof *vp_ctor);
    while (changed) {
        changed = false;
        for (int c = 0; c < nctors; c++) {
            const Ctor *k = &ctors[c];
            if (!k->defined || k->nondet || native_op_of(c) >= 0) continue;
            int no = 0;
            memset(seen, 0, (size_t)nnodes);
            dag_reach(k->dag_root, seen, order, &no);
            /* collect all active (ret_u, ua_pos, pa_pos) variants of judgment c */
            typedef struct { bool ret_u; int ua, pa; } VarScan;
            VarScan vars[2 * (16 + 1) * (16 + 1)];
            int nvars = 0;
            vars[nvars++] = (VarScan){false, -1, -1};
            if (need_u[c]) vars[nvars++] = (VarScan){true, -1, -1};
            for (int pos = 0; pos < k->arity && pos < 16; pos++) {
                if (need_ua[c] & (1u << pos)) vars[nvars++] = (VarScan){false, pos, -1};
                if (need_uau[c] & (1u << pos)) vars[nvars++] = (VarScan){true, pos, -1};
                if (need_pa[c] & (1u << pos)) vars[nvars++] = (VarScan){false, -1, pos};
                if (need_pau[c] & (1u << pos)) vars[nvars++] = (VarScan){true, -1, pos};
            }
            for (int ui = 0; ui < nupap; ui++)
                if (upap_list[ui].ctor == c)
                    vars[nvars++] = (VarScan){upap_list[ui].ret_u, upap_list[ui].ua, upap_list[ui].pa};
            for (int vi = 0; vi < nvars; vi++) {
                bool ret_u = vars[vi].ret_u;
                int ua = vars[vi].ua, pa = vars[vi].pa;
                for (int i = 0; i < no; i++) {
                    const Node *x = &nodes[order[i]];
                    if (x->kind != N_LEAF || x->ncand != 1) continue;
                    const Rule *r = &rules[x->rule];
                    rule_prem_plan(r, r->tail, false, false, hp, pu);
                    rule_compute_vp(r, c, ua, pa, pu, hp, vp_ctor, NULL);
                    for (int j = 0; j < r->np && j < 512; j++) {
                        if (r->p[j].relation) continue;
                        int callee = r->p[j].src->ctor;
                        bool last_tail = (j == r->np - 1 && r->tail);
                        bool want_u = last_tail ? (ret_u && unbox_ret_elig[callee]) : pu[j];
                        int in_pos = j > 0 ? hp[j - 1] : -1;
                        bool skip_pa = r->tail && trmc_w && trmc_w[r->id] >= 0 && j >= r->np - 2;
                        int call_pa = skip_pa ? -1 : rule_find_call_pa(callee, r->p[j].src, in_pos, vp_ctor);
                        if (in_pos >= 0 && call_pa >= 0) {
                            if (add_upap(callee, want_u, in_pos, call_pa)) changed = true;
                        } else if (in_pos >= 0 && want_u) {
                            if (!(need_uau[callee] & (1u << in_pos))) { need_uau[callee] |= (uint16_t)(1u << in_pos); changed = true; }
                        } else if (in_pos >= 0) {
                            if (!(need_ua[callee] & (1u << in_pos))) { need_ua[callee] |= (uint16_t)(1u << in_pos); changed = true; }
                        } else if (call_pa >= 0 && want_u) {
                            if (!(need_pau[callee] & (1u << call_pa))) { need_pau[callee] |= (uint16_t)(1u << call_pa); changed = true; }
                        } else if (call_pa >= 0) {
                            if (!(need_pa[callee] & (1u << call_pa))) { need_pa[callee] |= (uint16_t)(1u << call_pa); changed = true; }
                        } else if (want_u) {
                            if (!need_u[callee]) { need_u[callee] = true; changed = true; }
                        }
                    }
                }
            }
        }
    }
    free(vp_ctor);
    any_unbox = nupap > 0;
    for (int c = 0; c < nctors && !any_unbox; c++)
        if (need_u[c] || need_ua[c] || need_uau[c] || need_pa[c] || need_pau[c]) any_unbox = true;

    /* bottom-up classification of true leaf tiny helpers, acyclic 1-caller SCC loop continuations,
     * and 1-level peels of tiny recursive base-case helpers */
    free(leaf_small_proc);
    leaf_small_proc = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    free(scc_cont_inline);
    scc_cont_inline = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    free(peel_elig);
    peel_elig = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
    if (!compact_code) {
        for (int c = 0; c < nctors; c++) {
            const Ctor *k = &ctors[c];
            if (!k->defined || k->nondet || k->memo || law_of(c) >= 0 || native_op_of(c) >= 0) continue;
            if (!k->recursive || c == safepoint_ctor || reaches_sp[c] || (may_pend && may_pend[c]) || self_loop_elig[c] || has_trial[c]) continue;
            if (k->nrules > 4 || ctor_call_sites[c] < 1 || ctor_call_sites[c] > 4) continue;
            int tot_np = 0, nbase = 0;
            bool ok = true;
            for (int i = 0; i < k->nrules && ok; i++) {
                const Rule *r = &rules[k->rules[i]];
                tot_np += r->np;
                if (r->np == 0) nbase++;
                for (int j = 0; j < r->np; j++) {
                    if (r->p[j].relation) { ok = false; break; }
                    int cal = r->p[j].src->ctor;
                    if (ctors[cal].scc == k->scc && cal != c) { ok = false; break; }
                }
            }
            if (ok && nbase > 0 && tot_np <= 2) peel_elig[c] = true;
        }
        for (bool ch = true; ch;) {
            ch = false;
            for (int c = 0; c < nctors; c++) {
                if (leaf_small_proc[c]) continue;
                const Ctor *k = &ctors[c];
                if (!k->defined || k->nondet || k->memo || law_of(c) >= 0 || native_op_of(c) >= 0) continue;
                if (c == safepoint_ctor || reaches_sp[c] || k->recursive || (may_pend && may_pend[c]) || self_loop_elig[c]) continue;
                if (cache_constants && k->arity == 0) continue;
                if (k->nrules > 8) continue;
                int tot_np = 0, max_np = 0;
                bool ok = true;
                for (int i = 0; i < k->nrules && ok; i++) {
                    const Rule *r = &rules[k->rules[i]];
                    tot_np += r->np;
                    if (r->np > max_np) max_np = r->np;
                    for (int j = 0; j < r->np && ok; j++) {
                        if (r->p[j].relation) { ok = false; break; }
                        int cal = r->p[j].src->ctor;
                        if (native_op_of(cal) < 0 && !leaf_small_proc[cal]) {
                            /* allow a single cold tail fallback in a tiny <=3-rule accessor (e.g. te-nargs) */
                            if (!(k->nrules <= 3 && r->np == 1 && r->tail && tot_np == 1))
                                ok = false;
                        }
                    }
                }
                if (ok && max_np <= 2 && tot_np <= 8) { leaf_small_proc[c] = true; ch = true; }
            }
        }
        /* Identify each recursive SCC's loop head(s): self_loop_elig, or the unique judgment with
         * the most rules in a non-self-looping SCC (e.g. mmb.run-unify) */
        bool *scc_head = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
        for (int c = 0; c < nctors; c++)
            if (ctors[c].defined && ctors[c].recursive && self_loop_elig[c]) scc_head[c] = true;
        for (int c = 0; c < nctors; c++) {
            if (!ctors[c].defined || !ctors[c].recursive || scc_head[c]) continue;
            int sc = ctors[c].scc;
            bool has_h = false;
            int best = c;
            for (int d = 0; d < nctors; d++) {
                if (!ctors[d].defined || !ctors[d].recursive || ctors[d].scc != sc) continue;
                if (scc_head[d]) { has_h = true; break; }
                if (ctors[d].nrules > ctors[best].nrules) best = d;
            }
            if (!has_h) scc_head[best] = true;
        }
        for (bool ch = true; ch;) {
            ch = false;
            for (int c = 0; c < nctors; c++) {
                if (scc_cont_inline[c] || scc_head[c]) continue;
                const Ctor *k = &ctors[c];
                if (!k->defined || k->nondet || k->memo || law_of(c) >= 0 || native_op_of(c) >= 0) continue;
                if (!k->recursive || c == safepoint_ctor || reaches_sp[c] || (may_pend && may_pend[c])) continue;
                if (ctor_call_sites[c] != 1 || k->nrules > 16) continue;
                int tot_np = 0;
                bool ok = true;
                for (int i = 0; i < k->nrules && ok; i++) {
                    const Rule *r = &rules[k->rules[i]];
                    tot_np += r->np;
                    for (int j = 0; j < r->np && ok; j++) {
                        if (r->p[j].relation) { ok = false; break; }
                        int cal = r->p[j].src->ctor;
                        if (ctors[cal].scc == k->scc) {
                            bool is_tail = (j == r->np - 1 && r->tail);
                            if (!is_tail || !(scc_head[cal] || scc_cont_inline[cal])) ok = false;
                        } else if (native_op_of(cal) < 0 && !leaf_small_proc[cal]) {
                            ok = false;
                        }
                    }
                }
                if (ok && tot_np <= 8) { scc_cont_inline[c] = true; ch = true; }
            }
        }
        free(scc_head);
    }
    free(reaches_sp); free(has_trial); free(has_self_tail); free(seen); free(order); free(node_ctor);
}

/* a ctor-different test against a constructor's skeleton: the value's tag compared with the
 * constructor, the skeleton never built (a constructor built has itself as its tag); the value, or NULL
 * for another premise */
static const Pat *tag_test_value(const Prem *p) {
    if (!p->relation || p->test < 0 || test_rows[p->test].kind != TEST_CTOR_DIFFERENT || p->nrel != 2 || p->rel[1]->var != -1)
        return NULL;
    return p->rel[0];
}
/* an argument that is a constant needing no allocation (a nullary constructor's static term, a string
 * literal, an immediate integer): written at the call, held in no local, a root nowhere (static terms
 * are never moved) */
static bool static_arg(const Pat *p) {
    if (p->sterm || p->boolv) return true;
    if (p->var != -1 || p->ctor < 0 || p->n || ctors[p->ctor].defined) return false;
    const Ctor *k = &ctors[p->ctor];
    int rep = sorts[k->sort].native;
    if (rep == RC_REP_ATOMS) return !(k->lit == LIT_INT && !(k->ival >= -(INT64_C(1) << 62) && k->ival < (INT64_C(1) << 62)));
    return rep == RC_REP_SYMBOLIC;
}
/* The truths, %false and %true: nullary constructors whose terms are static (rc_nul), and the native operations
 * that answer with one of them (rc_metta_ops.h: truth, same-truth).  A value one of them gives is a static term:
 * a root of no collection, and its constructor known to the C compiler (RC_TRUTH_FALSE, RC_TRUTH_TRUE) */
static int truth_ctors[2] = {-2, -2};
static bool module_truths(void) {
    if (truth_ctors[0] == -2) {
        truth_ctors[0] = map_get(&ctor_map, "%false");
        truth_ctors[1] = map_get(&ctor_map, "%true");
        for (int v = 0; v < 2; v++) {
            int c = truth_ctors[v];
            if (c < 0 || ctors[c].defined || ctors[c].arity != 0 || ctors[c].lit != LIT_NONE ||
                (sorts[ctors[c].sort].native != RC_REP_ATOMS && sorts[ctors[c].sort].native != RC_REP_SYMBOLIC))
                truth_ctors[0] = truth_ctors[1] = -1;
        }
    }
    return truth_ctors[0] >= 0;
}
static bool truth_op(int c) {
    int i = native_op_of(c);
    return i >= 0 && module_truths() && native_ops[i].fn && !native_ops[i].comp &&
           (!strcmp(native_ops[i].fn, "rc_metta_truth") || !strcmp(native_ops[i].fn, "rc_metta_same_truth"));
}
/* whether argument A of premise J of rule R is a variable an earlier premise bound to a truth */
static bool truth_bound(const Rule *r, int j, const Pat *a) {
    if (a->var < 0) return false;
    for (int jj = 0; jj < j && jj < r->np; jj++)
        if (!r->p[jj].relation && r->p[jj].tgt && r->p[jj].tgt->var == a->var && truth_op(r->p[jj].src->ctor)) return true;
    return false;
}
static void emit_tag_test(FILE *o, const Prem *p, const char *fail) {
    fprintf(o, "        if (!rc_test_%d_tag(", p->test);
    emit_build(o, p->rel[0]);
    fprintf(o, ", %d)) %s\n", p->rel[1]->ctor, fail);
}

/* ---- ground terms as static data ----
 * A ground data term of a rule (no variable, at least one child) of a sort held as symbolic terms or as
 * atoms, whose children are such terms, nullary constructors' static terms, string literals or immediate
 * integers, is a static term: written once (equal terms once), a header (its constructor, the static space,
 * its children's number) and its children, in a read-only array of the static terms of its depth and
 * arity (rc_gs<depth>_<arity>[]; a term's children are of smaller depth, so written before it).  Where a
 * rule builds it, the static term is its value: built never, held in no local, a root nowhere.  The
 * collector never copies, forwards or scans a static term (rc_rt.c: evacuate, the region's copy and the
 * tail collection leave the static space as it is), and a static term points only to static terms and
 * immediates: it is outside the collected heap, older than every mark and region. */
typedef struct { int depth, n, idx; const Pat *p; } STerm;
static STerm *sterms; static int nsterms, sterm_cap;
static Map sterm_map;
static int sterm_depth_max;
static bool sterm_rep(int ctor) { int r = sorts[ctors[ctor].sort].native; return r == RC_REP_SYMBOLIC || r == RC_REP_ATOMS; }
/* p's depth as a static term (0: a leaf, a nullary constructor's static term or an immediate), -1 when it
 * is not one; every static subterm of p gets its index */
static int sterm_plan(Pat *p) {
    if (p->var != -1 || p->ctor < 0 || ctors[p->ctor].defined) return -1;
    if (!p->n) return sterm_rep(p->ctor) && static_arg(p) ? 0 : -1;
    int d = 0; bool ok = sterm_rep(p->ctor);
    for (int i = 0; i < p->n; i++) { int e = sterm_plan(p->k[i]); if (e < 0) ok = false; else if (e > d) d = e; }
    if (!ok) return -1;
    if (p->sterm) return sterms[p->sterm - 1].depth;
    /* its key: the constructor and the children's (a leaf by its constructor, a static term by its index) */
    size_t cap = 32 + (size_t)p->n * 16, len = 0;
    char *key = xmalloc(cap);
    len += (size_t)snprintf(key + len, cap - len, "%d:", p->ctor);
    for (int i = 0; i < p->n; i++)
        len += (size_t)snprintf(key + len, cap - len, p->k[i]->n ? "S%d," : p->k[i]->boolv ? "B%d," : "L%d,",
                                p->k[i]->n ? p->k[i]->sterm - 1 : p->k[i]->boolv ? p->k[i]->boolv : p->k[i]->ctor);
    int id = map_get(&sterm_map, key);
    if (id < 0) {
        STerm t = {d + 1, p->n, -1, p};
        VEC_PUSH(sterms, nsterms, sterm_cap, t);
        id = nsterms - 1;
        map_put(&sterm_map, key, id);
        if (d + 1 > sterm_depth_max) sterm_depth_max = d + 1;
    }
    free(key);
    p->sterm = id + 1;
    return d + 1;
}
static int n_sterm_sites;
static void sterm_count(const Pat *p) {
    if (p->sterm) { n_sterm_sites++; return; }
    for (int i = 0; i < p->n; i++) sterm_count(p->k[i]);
}
static void plan_sterms(void) {
    for (int i = 0; i < nrules; i++) {
        Rule *r = &rules[i];
        sterm_plan(r->rhs);
        for (int j = 0; j < r->np; j++) {
            if (r->p[j].relation) { for (int a = 0; a < (tag_test_value(&r->p[j]) ? 1 : r->p[j].nrel); a++) sterm_plan(r->p[j].rel[a]); continue; }
            for (int a = 0; a < r->p[j].src->n; a++) sterm_plan(r->p[j].src->k[a]);
        }
    }
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        sterm_count(r->rhs);
        for (int j = 0; j < r->np; j++) {
            if (r->p[j].relation) { for (int a = 0; a < (tag_test_value(&r->p[j]) ? 1 : r->p[j].nrel); a++) sterm_count(r->p[j].rel[a]); continue; }
            for (int a = 0; a < r->p[j].src->n; a++) sterm_count(r->p[j].src->k[a]);
        }
    }
}
static void emit_sterm_ref(FILE *o, const Pat *p) {
    const STerm *t = &sterms[p->sterm - 1];
    fprintf(o, "((T *)(void *)&rc_gs%d_%d[%d])", t->depth, t->n, t->idx);
}
static void emit_sterms(FILE *o) {
    if (!nsterms) return;
    fprintf(o, "/* %d ground terms of the rules as static terms (%d places build one) */\n", nsterms, n_sterm_sites);
    for (int d = 1; d <= sterm_depth_max; d++) {
        int maxn = 0;
        for (int i = 0; i < nsterms; i++) if (sterms[i].depth == d && sterms[i].n > maxn) maxn = sterms[i].n;
        for (int n = 1; n <= maxn; n++) {
            int cnt = 0;
            for (int i = 0; i < nsterms; i++) if (sterms[i].depth == d && sterms[i].n == n) sterms[i].idx = cnt++;
            if (!cnt) continue;
            fprintf(o, "static const __attribute__((unused)) struct { TH h; T *k[%d]; } rc_gs%d_%d[%d] = {\n", n, d, n, cnt);
            int col = 0;   /* a few terms to a line */
            for (int i = 0; i < nsterms; i++) {
                if (sterms[i].depth != d || sterms[i].n != n) continue;
                const Pat *p = sterms[i].p;
                fprintf(o, "%s{{%d, RC_SPACE_STATIC, 0, %d}, {", col ? " " : "    ", p->ctor, n);
                for (int k = 0; k < n; k++) { if (k) fputs(", ", o); emit_build(o, p->k[k]); }
                fputs("}},", o);
                if (++col == (n <= 2 ? 4 : 1)) { fputc('\n', o); col = 0; }
            }
            fputs(col ? "\n};\n" : "};\n", o);
        }
    }
}

/* ---- the atoms representation's data operations evaluated on ground arguments ----
 * A premise t := J(args) whose judgment is one of the atoms representation's data operations (a fold row:
 * the expression of its arguments, append, cons, a boolean), whose arguments are ground and whose target is
 * a variable first bound there (and matched by no later premise), is evaluated here: wherever t is read its
 * value is written (a static term, as every ground term of the rules), and the premise is no code.  The value
 * is the runtime operation's, in its spelling: an expression whose first element is a symbol S and whose
 * other elements are N is the module's constructor (S N) when there is one, as the bridge reads it
 * (rc_cetta_bridge.h: rc_bridge_mk_flat_expr), else the representation's expression of its elements; the
 * empty expression is the expression constructor's static term; the elements of an application of (S N) are
 * S's nullary constructor and its children.  A cons cell's elements are written flat: the spelling a
 * compaction gives a chain of cells (rc_rt.c), the same sequence.  An operation the runtime refuses (append
 * or cons onto a value that is no expression) is left to run, and so is one whose value needs a term made at
 * run time (a symbol no nullary constructor spells, read as an application's first element). */
static int fold_atoms = -1;   /* the atoms sort */
static int n_folded, n_fold_rules;
static bool any_boolv;
/* a constructor the bridge reads as a term of the atoms sort (rc_bridge_term_ctor): data of the sort, none of
 * its four kinds of leaf, no literal */
static bool fold_term_ctor(int c) {
    const Ctor *k = &ctors[c];
    if (k->defined || k->sort != fold_atoms || k->lit == LIT_INT || k->lit == LIT_STRING) return false;
    for (int i = 0; i < 4; i++) if (c == sorts[fold_atoms].rp[i]) return false;
    return true;
}
/* the term constructor named NAME of ARITY children, or -1 */
static int fold_ctor_named(const char *name, int arity) {
    int c = map_get(&ctor_map, name);
    return c >= 0 && ctors[c].arity == arity && fold_term_ctor(c) ? c : -1;
}
/* whether constructor c is an expression constructor (S N): its name's form */
static bool fold_expr_ctor(int c) {
    const char *nm = ctors[c].name, *sp = strrchr(nm, ' ');
    return nm[0] == '(' && sp && sp > nm + 1 && fold_term_ctor(c);
}
static Pat *fold_pat(int ctor, int n, Pat *const *k) {
    Pat *p = xcalloc(1, sizeof *p);
    p->var = -1; p->ctor = ctor; p->n = n; p->sort = fold_atoms;
    if (n) { p->k = xmalloc((size_t)n * sizeof(Pat *)); memcpy(p->k, k, (size_t)n * sizeof(Pat *)); }
    return p;
}
static bool fold_ground(const Pat *p) {
    if (p->boolv) return true;
    if (p->var != -1 || p->ctor < 0 || ctors[p->ctor].defined || ctors[p->ctor].sort != fold_atoms) return false;
    for (int i = 0; i < p->n; i++) if (!fold_ground(p->k[i])) return false;
    return true;
}
/* the expression of the elements e[0..n): its spelling */
static Pat *fold_expression(Pat *const *e, int n) {
    int x = sorts[fold_atoms].rp[3];
    if (n == 0) return fold_pat(x, 0, NULL);
    const Pat *h = e[0];
    if (!h->boolv && !h->n && fold_term_ctor(h->ctor) && ctors[h->ctor].name[0] != '(') {
        char *nm = xmalloc(strlen(ctors[h->ctor].name) + 16);
        sprintf(nm, "(%s %d)", ctors[h->ctor].name, n - 1);
        int c = fold_ctor_named(nm, n - 1);
        free(nm);
        if (c >= 0) return fold_pat(c, n - 1, e + 1);
    }
    return fold_pat(x, n, e);
}
/* the elements of the ground value p into *out (n of them); false when p is no expression, or when an element
 * would be a term made at run time */
static bool fold_items(const Pat *p, Pat ***out, int *n) {
    *out = NULL; *n = 0;
    if (p->boolv) return false;
    const Ctor *k = &ctors[p->ctor];
    if (p->ctor == sorts[fold_atoms].rp[3] || k->lit == LIT_EMPTY) {
        if (p->n) { *out = xmalloc((size_t)p->n * sizeof(Pat *)); memcpy(*out, p->k, (size_t)p->n * sizeof(Pat *)); }
        *n = p->n;
        return true;
    }
    if (!fold_expr_ctor(p->ctor)) return false;
    const char *sp = strrchr(k->name, ' ');
    char *sym = xstrdup(k->name + 1);
    sym[sp - (k->name + 1)] = 0;
    int hc = fold_ctor_named(sym, 0);
    free(sym);
    if (hc < 0) return false;
    *out = xmalloc((size_t)(p->n + 1) * sizeof(Pat *));
    (*out)[0] = fold_pat(hc, 0, NULL);
    for (int i = 0; i < p->n; i++) (*out)[i + 1] = p->k[i];
    *n = p->n + 1;
    return true;
}
/* the value of operation KIND on the ground arguments a[0..n), or NULL when it is left to run */
static Pat *fold_eval(int kind, Pat *const *a, int n) {
    if (kind == FOLD_TRUE || kind == FOLD_FALSE) {
        Pat *p = fold_pat(sorts[fold_atoms].rp[0], 0, NULL);
        p->boolv = kind == FOLD_TRUE ? 2 : 1;
        any_boolv = true;
        return p;
    }
    if (kind == FOLD_EXPRESSION) return fold_expression(a, n);
    Pat **x, **y; int nx, ny;
    if (kind == FOLD_APPEND) {
        if (!fold_items(a[0], &x, &nx)) return NULL;
        if (!fold_items(a[1], &y, &ny)) { free(x); return NULL; }
    } else {
        if (!fold_items(a[1], &y, &ny)) return NULL;
        x = xmalloc(sizeof(Pat *)); x[0] = a[0]; nx = 1;
    }
    Pat **e = xmalloc((size_t)(nx + ny + 1) * sizeof(Pat *));
    if (nx) memcpy(e, x, (size_t)nx * sizeof(Pat *));
    if (ny) memcpy(e + nx, y, (size_t)ny * sizeof(Pat *));
    Pat *v = fold_expression(e, nx + ny);
    free(x); free(y); free(e);
    return v;
}
/* p with each variable that has a value (val) replaced by it */
static Pat *fold_subst(Pat *p, Pat *const *val) {
    if (p->var >= 0) return val[p->var] ? val[p->var] : p;
    for (int i = 0; i < p->n; i++) p->k[i] = fold_subst(p->k[i], val);
    return p;
}
static void fold_rules(void) {
    bool any = false;
    for (int c = 0; c < nctors; c++) if (ctors[c].fold) any = true;
    if (!any) return;
    for (int s = 0; s < nsorts; s++) if (sorts[s].native == RC_REP_ATOMS) fold_atoms = s;
    for (int i = 0; i < nrules; i++) {
        Rule *r = &rules[i];
        Pat **val = xcalloc((size_t)(r->nv ? r->nv : 1), sizeof(Pat *));
        int w = 0, folded = 0;
        for (int j = 0; j < r->np; j++) {
            Prem *p = &r->p[j];
            if (p->relation) { for (int a = 0; a < p->nrel; a++) p->rel[a] = fold_subst(p->rel[a], val); r->p[w++] = *p; continue; }
            for (int a = 0; a < p->src->n; a++) p->src->k[a] = fold_subst(p->src->k[a], val);
            int kind = ctors[p->src->ctor].fold, t = p->tgt->var;
            bool ok = kind && t >= 0 && !(p->eqv && p->eqv[t]);
            for (int a = 0; ok && a < p->src->n; a++) if (!fold_ground(p->src->k[a])) ok = false;
            for (int m = j + 1; ok && m < r->np; m++) if (!r->p[m].relation && pat_count_var(r->p[m].tgt, t)) ok = false;
            Pat *v = ok ? fold_eval(kind, p->src->k, p->src->n) : NULL;
            if (v) { val[t] = v; folded++; continue; }
            r->p[w++] = *p;
        }
        r->np = w;
        r->rhs = fold_subst(r->rhs, val);
        r->tail = r->np > 0 && !r->p[r->np - 1].relation && r->p[r->np - 1].tgt->var >= 0 && r->rhs->var >= 0 &&
                  r->rhs->var == r->p[r->np - 1].tgt->var && !r->p[r->np - 1].eqv[r->p[r->np - 1].tgt->var];
        if (folded) { n_folded += folded; n_fold_rules++; }
        free(val);
    }
}
static void emit_bools(FILE *o) {
    if (!any_boolv) return;
    int ic = sorts[fold_atoms].rp[0];
    fprintf(o, "/* the booleans (rc_atoms.h): an integer's constructor, the static space, the bytes of a boolean */\n"
               "static _Alignas(8) struct { TH h; uint8_t b[8]; } rc_bools[2] = {{{%d, RC_SPACE_STATIC, RC_FLAG_BYTES | RC_FLAG_BOOL, 1}, {0}}, "
               "{{%d, RC_SPACE_STATIC, RC_FLAG_BYTES | RC_FLAG_BOOL, 1}, {1}}};\n", ic, ic);
}

/* ---- what the dispatch has decided ----
 * Every input that reaches a node of a judgment's DAG has passed the switches above it: on a case edge
 * the tested occurrence's constructor is the case's, on the default edge it is none of the cases'.  What
 * holds on every path to a node (the meet over its incoming edges) is a set of facts, one per
 * occurrence: its constructor is one of P, or none of N.  A ctor-different test of a left side's variable
 * against a constructor C is decided where the facts at the variable's occurrence exclude C: it holds on
 * every input that reaches the rule's code, so it is not written (a test that holds records nothing).
 * Only occurrences whose sort's constructor view is a function of the value (not tables, record cursors or
 * promises) carry facts. */
typedef struct { int occ; bool pos; int n; int *c; } Fact;   /* pos: the constructor is in c[0..n); else it is not */
typedef struct { bool set; int n; Fact *f; } Facts;           /* set: some path reaches the node */
static const Facts *cur_facts;   /* the facts at the code being written (NULL: none) */
static int cmp_int(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }
static bool ints_has(const int *c, int n, int x) { return bsearch(&x, c, (size_t)n, sizeof(int), cmp_int) != NULL; }
static void facts_free(Facts *k) { for (int i = 0; i < k->n; i++) free(k->f[i].c); free(k->f); k->f = NULL; k->n = 0; k->set = false; }
static Facts facts_copy(const Facts *k) {
    Facts r = {k->set, k->n, xcalloc((size_t)(k->n ? k->n : 1), sizeof(Fact))};
    for (int i = 0; i < k->n; i++) {
        r.f[i] = k->f[i];
        r.f[i].c = xmalloc((size_t)(k->f[i].n ? k->f[i].n : 1) * sizeof(int));
        memcpy(r.f[i].c, k->f[i].c, (size_t)k->f[i].n * sizeof(int));
    }
    return r;
}
static bool occ_pure_view(int occ) {
    int r = sorts[occs[occ].s[occs[occ].len - 1]].native;
    return r != RC_REP_TABLE && r != RC_REP_SYMMAP && r != RC_REP_RECORDS && r != RC_REP_PROMISE;
}
/* k and the edge's fact at occurrence occ (the constructor in, or not in, the sorted set c[0..n)) */
static void facts_and(Facts *k, int occ, bool pos, const int *c, int n) {
    if (!occ_pure_view(occ)) return;
    Fact *f = NULL;
    for (int i = 0; i < k->n; i++) if (k->f[i].occ == occ) f = &k->f[i];
    if (!f) {
        k->f = xrealloc(k->f, (size_t)(k->n + 1) * sizeof(Fact));
        f = &k->f[k->n++];
        f->occ = occ; f->pos = pos; f->n = n; f->c = xmalloc((size_t)(n ? n : 1) * sizeof(int));
        memcpy(f->c, c, (size_t)n * sizeof(int));
        return;
    }
    int *out = xmalloc((size_t)(f->n + n + 1) * sizeof(int)), m = 0;
    if (f->pos && pos) { for (int i = 0; i < f->n; i++) if (ints_has(c, n, f->c[i])) out[m++] = f->c[i]; }        /* P and P' */
    else if (f->pos) { for (int i = 0; i < f->n; i++) if (!ints_has(c, n, f->c[i])) out[m++] = f->c[i]; }         /* P minus N' */
    else if (pos) { for (int i = 0; i < n; i++) if (!ints_has(f->c, f->n, c[i])) out[m++] = c[i]; f->pos = true; } /* P' minus N */
    else {                                                                                                         /* N or N' */
        for (int i = 0; i < f->n; i++) out[m++] = f->c[i];
        for (int i = 0; i < n; i++) if (!ints_has(f->c, f->n, c[i])) out[m++] = c[i];
        qsort(out, (size_t)m, sizeof(int), cmp_int);
    }
    free(f->c); f->c = out; f->n = m;
}
/* dst becomes what holds on dst's paths or on src's */
static void facts_meet(Facts *dst, const Facts *src) {
    if (!src->set) return;
    if (!dst->set) { facts_free(dst); *dst = facts_copy(src); return; }
    int keep = 0;
    for (int i = 0; i < dst->n; i++) {
        Fact *f = &dst->f[i];
        const Fact *g = NULL;
        for (int j = 0; j < src->n; j++) if (src->f[j].occ == f->occ) g = &src->f[j];
        if (!g) { free(f->c); continue; }
        int *out = xmalloc((size_t)(f->n + g->n + 1) * sizeof(int)), m = 0;
        bool pos;
        if (f->pos && g->pos) {   /* P or P' */
            pos = true;
            for (int k = 0; k < f->n; k++) out[m++] = f->c[k];
            for (int k = 0; k < g->n; k++) if (!ints_has(f->c, f->n, g->c[k])) out[m++] = g->c[k];
            qsort(out, (size_t)m, sizeof(int), cmp_int);
        } else if (!f->pos && !g->pos) { pos = false; for (int k = 0; k < f->n; k++) if (ints_has(g->c, g->n, f->c[k])) out[m++] = f->c[k]; }
        else {                    /* P or not N: not (N minus P) */
            const Fact *pp = f->pos ? f : g, *nn = f->pos ? g : f;
            pos = false;
            for (int k = 0; k < nn->n; k++) if (!ints_has(pp->c, pp->n, nn->c[k])) out[m++] = nn->c[k];
        }
        free(f->c);
        if (!pos && !m) { free(out); continue; }   /* nothing known */
        dst->f[keep].occ = f->occ; dst->f[keep].pos = pos; dst->f[keep].n = m; dst->f[keep].c = out; keep++;
    }
    dst->n = keep;
}
/* the facts at every node judgment c's DAG reaches (indexed by node; unset elsewhere) */
static void dag_post(int n, bool *seen, int *post, int *np) {
    if (seen[n]) return;
    seen[n] = true;
    const Node *x = &nodes[n];
    if (x->kind == N_SWITCH) {
        for (int i = 0; i < x->ncase; i++) dag_post(x->cchild[i], seen, post, np);
        if (x->dflt >= 0) dag_post(x->dflt, seen, post, np);
    }
    post[(*np)++] = n;
}
/* (the facts are kept per node the DAG reaches: fact_at[node] indexes them, -1 elsewhere) */
static int *fact_at;
static Facts *dag_facts(int c, int *nfacts) {
    if (!fact_at) { fact_at = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int)); for (int i = 0; i < nnodes; i++) fact_at[i] = -1; }
    bool *seen = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    int *post = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int)), np = 0;
    dag_post(ctors[c].dag_root, seen, post, &np);
    Facts *k = xcalloc((size_t)(np ? np : 1), sizeof(Facts));
    for (int i = 0; i < np; i++) fact_at[post[i]] = i;
    k[fact_at[ctors[c].dag_root]].set = true;
    for (int i = np - 1; i >= 0; i--) {   /* reverse postorder: a node after every node above it */
        const Node *x = &nodes[post[i]];
        if (x->kind != N_SWITCH || !k[i].set) continue;
        int *cs = xmalloc((size_t)(x->ncase ? x->ncase : 1) * sizeof(int));
        for (int j = 0; j < x->ncase; j++) {
            Facts e = facts_copy(&k[i]);
            facts_and(&e, x->occ, true, &x->cctor[j], 1);
            facts_meet(&k[fact_at[x->cchild[j]]], &e);
            facts_free(&e);
            cs[j] = x->cctor[j];
        }
        if (x->dflt >= 0) {
            qsort(cs, (size_t)x->ncase, sizeof(int), cmp_int);
            Facts e = facts_copy(&k[i]);
            facts_and(&e, x->occ, false, cs, x->ncase);
            facts_meet(&k[fact_at[x->dflt]], &e);
            facts_free(&e);
        }
        free(cs);
    }
    free(seen); free(post);
    *nfacts = np;
    return k;
}
/* premise p of rule r: a ctor-different test the facts decide (it holds wherever the code runs) */
static bool test_decided(const Rule *r, const Prem *p) {
    const Pat *v = tag_test_value(p);
    if (!cur_facts || !v || v->var < 0) return false;
    int path[256], len = 0;
    if (!var_path(r->lhs, v->var, path, &len) || len < 1) return false;
    int C = p->rel[1]->ctor;
    for (int i = 0; i < cur_facts->n; i++) {
        const Fact *f = &cur_facts->f[i];
        const Occ *x = &occs[f->occ];
        if (x->len != len || memcmp(x->p, path, (size_t)len * sizeof(int)) || x->s[len - 1] != test_rows[p->test].sort) continue;
        return f->pos ? !ints_has(f->c, f->n, C) : ints_has(f->c, f->n, C);
    }
    return false;
}
static int n_tests_decided, n_diff_tests_decided, n_guard_runs_collapsed, n_guard_tests_collapsed, n_det_checks_dropped;

/* Whether ground pattern g has a unique canonical constructor view under RC_TAG/RC_KID
 * matching rc_atoms_equal (excludes catch-all INT/STRING/SYMBOL/EXPRESSION tags and
 * LIT_EMPTY, where RC_FLAG_SEQ slices/texts can share equality with different tags). */
static bool pat_view_canonical(const Pat *g) {
    if (!g || g->var != -1 || g->ctor < 0 || g->boolv) return false;
    const Ctor *k = &ctors[g->ctor];
    if (k->defined) return false;
    int s = k->sort;
    int rep = sorts[s].native;
    if (rep != RC_REP_ATOMS && rep != RC_REP_SYMBOLIC) return false;
    if (rep == RC_REP_ATOMS) {
        if (g->ctor == sorts[s].rp[0] || g->ctor == sorts[s].rp[1] ||
            g->ctor == sorts[s].rp[2] || g->ctor == sorts[s].rp[3]) return false;
        if (k->lit == LIT_EMPTY) return false;
        if (k->lit != LIT_NONE && k->lit != LIT_INT && k->lit != LIT_STRING) return false;
        if (k->lit == LIT_INT) {
            for (int q = 0; q < g->ctor; q++)
                if (ctors[q].sort == s && ctors[q].lit == LIT_INT && ctors[q].ival == k->ival) return false;
        } else if (k->lit == LIT_STRING) {
            for (int q = 0; q < g->ctor; q++)
                if (ctors[q].sort == s && ctors[q].lit == LIT_STRING && ctors[q].slen == k->slen &&
                    (k->slen == 0 || !memcmp(ctors[q].sval, k->sval, (size_t)k->slen))) return false;
        }
    }
    if (g->n != k->arity) return false;
    for (int i = 0; i < g->n; i++)
        if (!pat_view_canonical(g->k[i])) return false;
    return true;
}

static bool diff_test_subject_pat(const Prem *p, int *subj_var, const Pat **pat_out) {
    if (!p->relation || p->test < 0 || test_rows[p->test].kind != TEST_DIFFERENT || p->nrel != 2) return false;
    if (p->rel[0]->var >= 0 && p->rel[1]->var == -1) {
        *subj_var = p->rel[0]->var; *pat_out = p->rel[1]; return true;
    }
    if (p->rel[1]->var >= 0 && p->rel[0]->var == -1) {
        *subj_var = p->rel[1]->var; *pat_out = p->rel[0]; return true;
    }
    return false;
}

/* Restricted DAG reachability: can an input with occurrence pv[0..lv) equal to canonical
 * ground pattern pat reach target_leaf (or any single-rule leaf of r when target_leaf < 0)? */
static bool diff_pat_reaches(int nid, const Rule *r, int target_leaf,
                             const int *pv, int lv, const Pat *pat, uint8_t *vis) {
    if (nid < 0 || vis[nid]) return false;
    vis[nid] = 1;
    const Node *x = &nodes[nid];
    if (x->kind == N_FAIL) return false;
    if (x->kind == N_LEAF) {
        if (target_leaf >= 0) return nid == target_leaf;
        return x->ncand == 1 && x->rule == r->id;
    }
    const Occ *oc = &occs[x->occ];
    if (occ_pure_view(x->occ) && oc->len >= lv && memcmp(oc->p, pv, (size_t)lv * sizeof(int)) == 0) {
        const Pat *sub = pat;
        bool ok = true;
        for (int d = lv; d < oc->len; d++) {
            int idx = oc->p[d];
            if (idx < 0 || idx >= sub->n) { ok = false; break; }
            sub = sub->k[idx];
        }
        if (ok && oc->s[oc->len - 1] == ctors[sub->ctor].sort) {
            int want = sub->ctor;
            for (int i = 0; i < x->ncase; i++)
                if (x->cctor[i] == want)
                    return diff_pat_reaches(x->cchild[i], r, target_leaf, pv, lv, pat, vis);
            return diff_pat_reaches(x->dflt, r, target_leaf, pv, lv, pat, vis);
        }
    }
    for (int i = 0; i < x->ncase; i++)
        if (diff_pat_reaches(x->cchild[i], r, target_leaf, pv, lv, pat, vis)) return true;
    return diff_pat_reaches(x->dflt, r, target_leaf, pv, lv, pat, vis);
}

static bool diff_test_decided(int c, int target_leaf, const Rule *r, const Prem *p) {
    int sv = -1;
    const Pat *pat = NULL;
    if (!diff_test_subject_pat(p, &sv, &pat)) return false;
    if (!pat_view_canonical(pat)) return false;
    if (ctors[pat->ctor].sort != test_rows[p->test].sort) return false;
    int pv[256], lv = 0;
    if (!var_path(r->lhs, sv, pv, &lv) || lv < 1) return false;
    int root = ctors[c].dag_root;
    if (root < 0) return false;
    uint8_t *vis = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    bool reaches = diff_pat_reaches(root, r, target_leaf, pv, lv, pat, vis);
    free(vis);
    return !reaches;
}

static bool pat_all_lhs_vars(const Rule *r, const Pat *p) {
    if (p->var >= 0) {
        int path[256], len = 0;
        return var_path(r->lhs, p->var, path, &len);
    }
    for (int i = 0; i < p->n; i++)
        if (!pat_all_lhs_vars(r, p->k[i])) return false;
    return true;
}

/* In a trial leaf, when an earlier candidate has a single pure TEST_EQUAL/TEST_DIFFERENT
 * premise over LHS-bound expressions and no other failure path, reaching a later candidate
 * guarantees the exact negation of that test (symmetric even under IEEE NaN). */
static bool trial_comp_decided(const Rule *r, const Prem *p, const int *prev_cands, int nprev) {
    if (!prev_cands || nprev <= 0) return false;
    if (!p->relation || p->test < 0 || p->nrel != 2) return false;
    int kind = test_rows[p->test].kind;
    if (kind != TEST_EQUAL && kind != TEST_DIFFERENT) return false;
    int want = kind == TEST_EQUAL ? TEST_DIFFERENT : TEST_EQUAL;
    int srt = test_rows[p->test].sort;
    for (int i = 0; i < nprev; i++) {
        const Rule *rp = &rules[prev_cands[i]];
        if (rp->np != 1) continue;
        const Prem *q = &rp->p[0];
        if (!q->relation || q->test < 0 || q->nrel != 2) continue;
        if (test_rows[q->test].kind != want || test_rows[q->test].sort != srt) continue;
        if (!pat_all_lhs_vars(rp, q->rel[0]) || !pat_all_lhs_vars(rp, q->rel[1])) continue;
        if ((src_same(p->rel[0], r, q->rel[0], rp) && src_same(p->rel[1], r, q->rel[1], rp)) ||
            (src_same(p->rel[0], r, q->rel[1], rp) && src_same(p->rel[1], r, q->rel[0], rp)))
            return true;
    }
    return false;
}

/* Finite-set guard collapse for a contiguous run of undecided TEST_DIFFERENT premises on the
 * same subject variable (atoms sort) with identical failure action. Preserves strict
 * constructor-tag disjointness, duplicates, signs, holes, high scalars, cursors and order. */
enum { FS_OTHER = 0, FS_UNARY_IMM = 1, FS_BARE_IMM = 2, FS_NULLARY = 3 };
typedef struct {
    int prem_idx;
    int kind;
    int tag;
    int64_t ival;
    bool var_first;
    const Pat *pat;
    bool emitted;
} FsGuardItem;

static bool atoms_imm_fits(int64_t v) {
    return v >= -(INT64_C(1) << 62) && v < (INT64_C(1) << 62);
}

static void classify_fs_item(const Prem *p, int prem_idx, int subj_var, int srt, FsGuardItem *it) {
    const Pat *pat = (p->rel[0]->var == subj_var) ? p->rel[1] : p->rel[0];
    it->prem_idx = prem_idx;
    it->kind = FS_OTHER;
    it->tag = -1;
    it->ival = 0;
    it->var_first = (p->rel[0]->var == subj_var);
    it->pat = pat;
    it->emitted = false;
    if (!pat || pat->var != -1 || pat->ctor < 0 || pat->boolv) return;
    const Ctor *k = &ctors[pat->ctor];
    if (k->defined || k->sort != srt) return;
    int exprc = sorts[srt].rp[3];
    if (pat->n == 0) {
        if (k->lit == LIT_INT && atoms_imm_fits(k->ival)) {
            it->kind = FS_BARE_IMM;
            it->ival = k->ival;
            return;
        }
        if (k->lit == LIT_NONE &&
            pat->ctor != sorts[srt].rp[0] && pat->ctor != sorts[srt].rp[1] &&
            pat->ctor != sorts[srt].rp[2] && pat->ctor != exprc) {
            it->kind = FS_NULLARY;
            it->tag = pat->ctor;
            return;
        }
        return;
    }
    if (pat->n == 1 && k->lit == LIT_NONE && pat->ctor != exprc) {
        const Pat *c0 = pat->k[0];
        if (c0 && c0->var == -1 && c0->n == 0 && c0->ctor >= 0 && !c0->boolv &&
            ctors[c0->ctor].sort == srt && ctors[c0->ctor].lit == LIT_INT &&
            atoms_imm_fits(ctors[c0->ctor].ival)) {
            it->kind = FS_UNARY_IMM;
            it->tag = pat->ctor;
            it->ival = ctors[c0->ctor].ival;
        }
    }
}

static void emit_imm_window_check(FILE *o, const char *val_expr, int fgi, int wi,
                                  int64_t base, uint64_t span, const uint64_t mask[4],
                                  const char *fail) {
    uint64_t words = (span + 63u) >> 6;
    fprintf(o, "            { uint64_t fgo%d_%d_ = (uint64_t)%s - (uint64_t)", fgi, wi, val_expr);
    c_int64(o, base);
    fputs(";\n", o);
    if (words == 1u) {
        fprintf(o, "              if (fgo%d_%d_ < %lluULL && ((UINT64_C(0x%016llx) >> fgo%d_%d_) & UINT64_C(1))) { %s }\n            }\n",
                fgi, wi, (unsigned long long)span, (unsigned long long)mask[0], fgi, wi, fail);
    } else {
        fprintf(o, "              static const uint64_t fgm%d_%d_[%llu] = {", fgi, wi, (unsigned long long)words);
        for (uint64_t w = 0; w < words; w++)
            fprintf(o, "%sUINT64_C(0x%016llx)", w ? ", " : "", (unsigned long long)mask[w]);
        fprintf(o, "};\n              if (fgo%d_%d_ < %lluULL && ((fgm%d_%d_[fgo%d_%d_ >> 6] >> (fgo%d_%d_ & 63u)) & UINT64_C(1))) { %s }\n            }\n",
                fgi, wi, (unsigned long long)span, fgi, wi, fgi, wi, fgi, wi, fail);
    }
}

static int try_emit_diff_guard_run(FILE *o, const Rule *r, int j_start,
                                   const bool *decided, const char *fail) {
    const Prem *p0 = &r->p[j_start];
    int subj_var = -1;
    const Pat *pat0 = NULL;
    if (!diff_test_subject_pat(p0, &subj_var, &pat0)) return -1;
    int srt = test_rows[p0->test].sort;
    if (sorts[srt].native != RC_REP_ATOMS) return -1;

    int j_end = j_start;
    int count = 0;
    for (int k = j_start; k < r->np; k++) {
        if (decided && decided[k]) { j_end = k + 1; continue; }
        int sv = -1;
        const Pat *pt = NULL;
        if (!diff_test_subject_pat(&r->p[k], &sv, &pt) || sv != subj_var ||
            test_rows[r->p[k].test].sort != srt) break;
        j_end = k + 1;
        count++;
    }
    if (count < 2) return -1;

    FsGuardItem *items = xcalloc((size_t)count, sizeof *items);
    int ni = 0;
    for (int k = j_start; k < j_end; k++) {
        if (decided && decided[k]) continue;
        classify_fs_item(&r->p[k], k, subj_var, srt, &items[ni++]);
    }

    /* Verify at least one bucket actually collapses >= 2 checks before rewriting the run. */
    bool useful = false;
    int nullary_cnt = 0;
    for (int i = 0; i < ni; i++) {
        if (items[i].kind == FS_NULLARY) {
            nullary_cnt++;
            if (nullary_cnt >= 2) { useful = true; break; }
        } else if (items[i].kind == FS_UNARY_IMM || items[i].kind == FS_BARE_IMM) {
            for (int q = i + 1; q < ni; q++) {
                if (items[q].kind == items[i].kind && items[q].tag == items[i].tag) {
                    int64_t lo = items[i].ival < items[q].ival ? items[i].ival : items[q].ival;
                    int64_t hi = items[i].ival > items[q].ival ? items[i].ival : items[q].ival;
                    if ((uint64_t)hi - (uint64_t)lo < 256u) { useful = true; break; }
                }
            }
            if (useful) break;
        }
    }
    if (!useful) { free(items); return -1; }

    int fgi = tmpno++;
    int wi = 0;
    int collapsed = 0;
    fprintf(o, "        { T *fg%d_ = %s;\n", fgi, vname(subj_var));

    /* 1. Unary-constructor-of-immediate buckets (grouped by exact tag and 256-wide value window). */
    for (int i = 0; i < ni; i++) {
        if (items[i].emitted || items[i].kind != FS_UNARY_IMM) continue;
        int tag = items[i].tag;
        bool has_floor = false;
        int64_t floor_v = 0;
        for (;;) {
            int64_t min_v = 0;
            bool found = false;
            for (int q = i; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_UNARY_IMM || items[q].tag != tag) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                if (!found || items[q].ival < min_v) { min_v = items[q].ival; found = true; }
            }
            if (!found) break;
            int in_win = 0;
            int64_t max_v = min_v;
            for (int q = i; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_UNARY_IMM || items[q].tag != tag) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                if ((uint64_t)items[q].ival - (uint64_t)min_v < 256u) {
                    in_win++;
                    if (items[q].ival > max_v) max_v = items[q].ival;
                }
            }
            if (in_win < 2) { has_floor = true; floor_v = min_v; continue; }
            uint64_t mask[4] = {0, 0, 0, 0};
            for (int q = i; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_UNARY_IMM || items[q].tag != tag) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                uint64_t off = (uint64_t)items[q].ival - (uint64_t)min_v;
                if (off < 256u) {
                    mask[off >> 6] |= UINT64_C(1) << (off & 63u);
                    items[q].emitted = true;
                    collapsed++;
                }
            }
            uint64_t span = ((uint64_t)max_v - (uint64_t)min_v) + 1u;
            fprintf(o, "          if (RC_IS_HEAP(fg%d_) && !(fg%d_->flags & (RC_FLAG_BYTES | RC_FLAG_ATOM_SUBTYPE | RC_FLAG_SEQ)) && "
                       "fg%d_->tag == %d && fg%d_->n == 1u && RC_IS_IMM(fg%d_->k[0])) {\n",
                    fgi, fgi, fgi, tag, fgi, fgi);
            char vexpr[64];
            snprintf(vexpr, sizeof vexpr, "RC_ATOMS_INT(fg%d_->k[0])", fgi);
            emit_imm_window_check(o, vexpr, fgi, wi++, min_v, span, mask, fail);
            fputs("          }\n", o);
        }
    }

    /* 2. Bare immediate integer buckets (256-wide value windows). */
    {
        bool has_floor = false;
        int64_t floor_v = 0;
        for (;;) {
            int64_t min_v = 0;
            bool found = false;
            for (int q = 0; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_BARE_IMM) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                if (!found || items[q].ival < min_v) { min_v = items[q].ival; found = true; }
            }
            if (!found) break;
            int in_win = 0;
            int64_t max_v = min_v;
            for (int q = 0; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_BARE_IMM) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                if ((uint64_t)items[q].ival - (uint64_t)min_v < 256u) {
                    in_win++;
                    if (items[q].ival > max_v) max_v = items[q].ival;
                }
            }
            if (in_win < 2) { has_floor = true; floor_v = min_v; continue; }
            uint64_t mask[4] = {0, 0, 0, 0};
            for (int q = 0; q < ni; q++) {
                if (items[q].emitted || items[q].kind != FS_BARE_IMM) continue;
                if (has_floor && items[q].ival <= floor_v) continue;
                uint64_t off = (uint64_t)items[q].ival - (uint64_t)min_v;
                if (off < 256u) {
                    mask[off >> 6] |= UINT64_C(1) << (off & 63u);
                    items[q].emitted = true;
                    collapsed++;
                }
            }
            uint64_t span = ((uint64_t)max_v - (uint64_t)min_v) + 1u;
            fprintf(o, "          if (RC_IS_IMM(fg%d_)) {\n", fgi);
            char vexpr[64];
            snprintf(vexpr, sizeof vexpr, "RC_ATOMS_INT(fg%d_)", fgi);
            emit_imm_window_check(o, vexpr, fgi, wi++, min_v, span, mask, fail);
            fputs("          }\n", o);
        }
    }

    /* 3. Nullary non-literal constructor bucket (deduplicated tag switch). */
    int n_nul = 0;
    for (int q = 0; q < ni; q++) if (!items[q].emitted && items[q].kind == FS_NULLARY) n_nul++;
    if (n_nul >= 2) {
        fprintf(o, "          if (RC_IS_HEAP(fg%d_) && !(fg%d_->flags & (RC_FLAG_BYTES | RC_FLAG_ATOM_SUBTYPE | RC_FLAG_SEQ)) && fg%d_->n == 0u) {\n"
                   "            switch (fg%d_->tag) {\n", fgi, fgi, fgi, fgi);
        for (int q = 0; q < ni; q++) {
            if (items[q].emitted || items[q].kind != FS_NULLARY) continue;
            bool dup = false;
            for (int z = 0; z < q; z++)
                if (items[z].kind == FS_NULLARY && items[z].tag == items[q].tag && items[z].emitted) { dup = true; break; }
            items[q].emitted = true;
            collapsed++;
            if (!dup) fprintf(o, "            case %d:\n", items[q].tag);
        }
        fprintf(o, "              { %s }\n            default: break;\n            }\n          }\n", fail);
    }

    /* 4. Any uncollapsed remainders (singletons, high scalars, compound terms, catch-all tags). */
    for (int q = 0; q < ni; q++) {
        if (items[q].emitted) continue;
        const Prem *pk = &r->p[items[q].prem_idx];
        occ_upto = items[q].prem_idx;
        fprintf(o, "          if (!rc_test_%d(", pk->test);
        if (items[q].var_first) {
            fprintf(o, "fg%d_, ", fgi);
            emit_build(o, items[q].pat);
        } else {
            emit_build(o, items[q].pat);
            fprintf(o, ", fg%d_", fgi);
        }
        fprintf(o, ")) %s\n", fail);
    }
    fputs("        }\n", o);
    n_guard_runs_collapsed++;
    n_guard_tests_collapsed += collapsed;
    free(items);
    return j_end - 1;
}
/* a call whose callee always gives a value (a det judgment of rules: its DAG covers every input and each
 * rule's premises are det calls with irrefutable targets) needs no failure check after it */
static bool call_always_gives(int callee) { return ctors[callee].det && native_op_of(callee) < 0; }
static void emit_rules_body_to(FILE *o, int c);
static bool ident_in(const char *body, const char *id);
/* premise j's value: the call EXPR named t<j> and its failure (the rule's failure action when it has none)
 * in one statement line, or without a check where the callee always gives a value.  (A macro carrying the
 * check costs the C compiler the tracking of every expansion: +127 MB of memory for the host's 13.7k) */
static void emit_let(FILE *o, int j, const char *expr, bool check) {
    if (!check) { fprintf(o, "        T *t%d%s = %s;\n", j, lsx, expr); n_det_checks_dropped++; return; }
    fprintf(o, "        T *t%d%s = %s; if (!t%d%s) %s\n", j, lsx, expr, j, lsx, fail_call_act);
}
static int *block_site;   /* per judgment: rule * 512 + premise of the one call it is written into, or -1 */
static bool *frame_noinline;   /* per judgment: kept a procedure of its own where a recursive caller calls it */
static bool *shared_noinline;  /* per judgment: one procedure its several callers call (plan_blocks) */
/* judgment J written where premise j calls it (TAIL: the caller's last, its value the caller's): its
 * arguments named (a variable's name, else a local the block computes), the caller's state kept
 * aside while J's DAG and rules are written, then restored.  The block's first line names J and its
 * arguments (rulec_validate reads it) */
/* MARKED: the call sets its own mark (RC_TC_CALL): the block runs under a mark of its own, the caller's
 * put back after it (its arguments are computed before, as a marked call's are).  GIVEN: the names the
 * caller already gave the arguments (a collecting tail call's roots), or NULL */
static void emit_block(FILE *o, int J, const Pat *src, bool tail, int j, bool marked, char (*given)[40]) {
    int n = src->n;
    char (*names)[48] = xcalloc((size_t)(n ? n : 1), sizeof *names);
    bool *local = xcalloc((size_t)(n ? n : 1), 1);
    for (int a = 0; a < n; a++) {
        if (given && given[a][0]) snprintf(names[a], sizeof names[a], "%s", given[a]);
        else if (src->k[a]->var >= 0 && c_name(vname(src->k[a]->var))) snprintf(names[a], sizeof names[a], "%s", vname(src->k[a]->var));
        else { snprintf(names[a], sizeof names[a], "b%d_%d_", J, a); local[a] = true; }
        for (int q = 0; q < a && !local[a]; q++)   /* one value passed twice: the second a local of its own */
            if (!strcmp(names[q], names[a])) { snprintf(names[a], sizeof names[a], "b%d_%d_", J, a); local[a] = true; }
    }
    /* the caller's state */
    bool *s_var_used = var_used; char (*s_var_expr)[VX] = var_expr; const Rule *s_occ_rule = occ_rule; int *s_var_nread = var_nread;
    int s_occ_upto = occ_upto, s_tmpno = tmpno; const bool *s_cur_eqv = cur_eqv;
    bool s_prem_unbox[512]; memcpy(s_prem_unbox, cur_prem_unbox, sizeof s_prem_unbox);
    char s_ft[256], s_fc[256], s_fr[256]; memcpy(s_ft, fail_target_act, 256); memcpy(s_fc, fail_call_act, 256); memcpy(s_fr, fail_row_act, 256);
    char s_lsx[16], s_ret_var[48], s_ret_lab[24], s_fail_lab[24]; char (*s_arg_nm)[48] = arg_nm;
    memcpy(s_lsx, lsx, sizeof lsx); memcpy(s_ret_var, ret_var, sizeof ret_var); memcpy(s_ret_lab, ret_lab, sizeof ret_lab); memcpy(s_fail_lab, fail_lab, sizeof fail_lab);
    char tv[48];
    snprintf(tv, sizeof tv, "t%d%s", j, lsx);
    /* J's code */
    VarProd *saved_products=cur_var_prod;
    block_depth++;
    snprintf(lsx, sizeof lsx, "_%d", block_depth);
    arg_nm = names;
    if (!tail) { snprintf(ret_var, sizeof ret_var, "%s", tv); snprintf(ret_lab, sizeof ret_lab, "e%d", J); }
    snprintf(fail_lab, sizeof fail_lab, "f%d", J);
    var_used = NULL; var_expr = NULL; occ_rule = NULL; cur_eqv = NULL; var_nread = NULL;
    char *body = NULL; size_t blen = 0;
    FILE *b = open_memstream(&body, &blen);
    if (!b) die("out of memory");
    emit_rules_body_to(b, J);
    fclose(b);
    block_depth--;
    cur_var_prod=saved_products;
    memcpy(lsx, s_lsx, sizeof lsx); memcpy(ret_var, s_ret_var, sizeof ret_var); memcpy(ret_lab, s_ret_lab, sizeof ret_lab); memcpy(fail_lab, s_fail_lab, sizeof fail_lab);
    arg_nm = s_arg_nm;
    var_used = s_var_used; var_expr = s_var_expr; occ_rule = s_occ_rule; occ_upto = s_occ_upto; tmpno = s_tmpno; cur_eqv = s_cur_eqv; var_nread = s_var_nread;
    memcpy(cur_prem_unbox, s_prem_unbox, sizeof s_prem_unbox);
    memcpy(fail_target_act, s_ft, 256); memcpy(fail_call_act, s_fc, 256); memcpy(fail_row_act, s_fr, 256);
    /* the arguments the block computes (an argument it never reads is not built) */
    if (!tail) fprintf(o, "        T *%s;\n", tv);
    for (int a = 0; a < n; a++) {
        if (!local[a] || !ident_in(body, names[a])) continue;
        fprintf(o, "        T *%s = ", names[a]); emit_build(o, src->k[a]); fputs(";\n", o);
    }
    if (marked) fprintf(o, "        RcTailMark m%d_ = rc_tc; rc_tc_enter();\n", J);
    fprintf(o, "    { /* b%d %s:", J, ctors[J].name);
    for (int a = 0; a < n; a++) fprintf(o, " a%d=%s", a, names[a]);
    fprintf(o, " */\n%s    } /* end b%d */\n", body, J);
    if (!tail) fprintf(o, marked ? "e%d: rc_tc = m%d_;\n" : "e%d: ;\n", J, J);
    free(body); free(names); free(local);
}
static void emit_rule_code(FILE *o, int c, const Rule *r, bool shared, bool trial, bool may_tail,
                           int target_leaf, const int *prev_cands, int nprev) {
    Ctor *k = &ctors[c];
    var_used = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    var_expr = xcalloc((size_t)(r->nv ? r->nv : 1), sizeof *var_expr);
    var_nread = xcalloc((size_t)(r->nv ? r->nv : 1), sizeof *var_nread);
    bool tail = r->tail && may_tail;
    int handoff_pos[512];
    rule_prem_plan(r, tail, trial, shared, handoff_pos, cur_prem_unbox);
    size_t variables=(size_t)(r->nv ? r->nv : 1);
    int *vp_ctor=xmalloc(variables * sizeof *vp_ctor);
    VarProd *vp_full=xmalloc(variables * sizeof *vp_full);
    rule_compute_vp(r, c, cur_ua_pos, cur_pa_pos, cur_prem_unbox, handoff_pos, vp_ctor, vp_full);
    cur_var_prod = vp_full;
    int call_pa_arr[512];
    for (int j = 0; j < r->np && j < 512; j++) {
        call_pa_arr[j] = -1;
        if (r->p[j].relation || (shared && j == 0)) continue;
        if (tail && !trial && trmc_w && trmc_w[r->id] >= 0 && j >= r->np - 2) continue;
        int in_pos = j > 0 ? handoff_pos[j - 1] : -1;
        if (!trial && !cur_no_unbox && !tc_in[c])
            call_pa_arr[j] = rule_find_call_pa(r->p[j].src->ctor, r->p[j].src, in_pos, vp_ctor);
    }
    bool *decided = xcalloc((size_t)(r->np ? r->np : 1), 1);
    for (int j = 0; j < r->np; j++) {
        if (test_decided(r, &r->p[j])) { decided[j] = true; n_tests_decided++; }
        else if (diff_test_decided(c, target_leaf, r, &r->p[j])) { decided[j] = true; n_diff_tests_decided++; }
        else if (trial && !shared && trial_comp_decided(r, &r->p[j], prev_cands, nprev)) { decided[j] = true; n_diff_tests_decided++; }
    }
    for (int j = 0; j < r->np; j++) {
        if (decided[j]) continue;
        if (tag_test_value(&r->p[j])) { mark_used_build(r, j, r->p[j].rel[0]); continue; }
        if (r->p[j].relation) { for (int a = 0; a < r->p[j].nrel; a++) mark_used_build(r, j, r->p[j].rel[a]); continue; }
        int in_pos = (j > 0 && j < 512) ? handoff_pos[j - 1] : -1;
        int cpa = (j < 512) ? call_pa_arr[j] : -1;
        if (!(shared && j == 0)) {
            if (in_pos >= 0 || cpa >= 0) {
                int callee = r->p[j].src->ctor;
                int P = cpa >= 0 ? sort_prod_ctor[ctors[callee].asort[cpa]] : -1;
                for (int a = 0; a < r->p[j].src->n; a++) {
                    if (a == in_pos) continue;
                    if (a == cpa) {
                        const Pat *ap = r->p[j].src->k[a];
                        if (ap->var == -1 && ap->ctor == P)
                            for (int m = 0; m < ap->n; m++) mark_used_build(r, j, ap->k[m]);
                    } else {
                        mark_used_build(r, j, r->p[j].src->k[a]);
                    }
                }
            } else {
                mark_used_build(r, j, r->p[j].src);
            }
        }
        for (int v = 0; r->p[j].eqv && v < r->nv; v++) if (r->p[j].eqv[v]) { var_used[v] = true; var_nread[v]++; }   /* compared */
    }
    int ret_ma = cur_ret_unbox ? sort_max_arity[k->sort] : 0;
    if (!tail) {
        if (cur_ret_unbox && r->rhs->var == -1 && ctor_flat_n && ctor_flat_n[r->rhs->ctor] <= ret_ma) {
            int d = r->rhs->ctor;
            for (int i = 0; i < r->rhs->n; i++) {
                int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
                if (P >= 0) {
                    const Pat *kp = r->rhs->k[i];
                    if (kp->var == -1 && kp->ctor == P) {
                        for (int m = 0; m < kp->n; m++) mark_used_build(r, r->np, kp->k[m]);
                    } else if (kp->var >= 0 && vp_ctor[kp->var] == P) {
                        /* forwarded unboxed */
                    } else {
                        mark_used_build(r, r->np, kp);
                    }
                } else {
                    mark_used_build(r, r->np, r->rhs->k[i]);
                }
            }
        } else {
            mark_used_build(r, r->np, r->rhs);
        }
    }
    occ_rule = r;
    lhs_tmpno = 0;
    for (int a = 0; a < k->arity; a++) {
        if (a == cur_pa_pos) {
            const Pat *lp = r->lhs->k[a];
            int P = sort_prod_ctor[k->asort[a]], K = ctors[P].arity;
            if (lp->var == -1) {
                for (int i = 0; i < lp->n; i++) {
                    char sub[32];
                    snprintf(sub, sizeof sub, "a%d_k%d", a, i);
                    emit_lhs_bind(o, lp->k[i], sub);
                }
            } else if (lp->var >= 0 && var_used[lp->var]) {
                fprintf(o, "        T *v%d = RC_MK%d_symbolic(%d", lp->var, K, P);
                for (int m = 0; m < K; m++) fprintf(o, ", a%d_k%d", a, m);
                fputs(");\n", o);
            }
            continue;
        }
        if (a == cur_ua_pos) {
            const Pat *lp = r->lhs->k[a];
            if (lp->var == -1) {
                int d = lp->ctor;
                for (int i = 0; i < lp->n; i++) {
                    int off = ctor_field_off ? ctor_field_off[d][i] : i;
                    int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
                    if (P >= 0) {
                        int K = ctors[P].arity;
                        const Pat *ki = lp->k[i];
                        if (ki->var == -1 && ki->ctor == P) {
                            for (int m = 0; m < K; m++) {
                                char sub[32];
                                snprintf(sub, sizeof sub, "a%d_k%d", a, off + m);
                                emit_lhs_bind(o, ki->k[m], sub);
                            }
                        } else if (ki->var >= 0 && var_used[ki->var]) {
                            fprintf(o, "        T *v%d = RC_MK%d_symbolic(%d", ki->var, K, P);
                            for (int m = 0; m < K; m++) fprintf(o, ", a%d_k%d", a, off + m);
                            fputs(");\n", o);
                        }
                    } else {
                        char sub[32];
                        snprintf(sub, sizeof sub, "a%d_k%d", a, off);
                        emit_lhs_bind(o, lp->k[i], sub);
                    }
                }
            }
            continue;
        }
        emit_lhs_bind(o, r->lhs->k[a], argn(a));
    }
    if (!trial) fprintf(o, "        RC_RULE(%d);\n", r->id);
    tmpno = 0;
    for (int j = 0; j < r->np; j++) {
        Prem *p = &r->p[j];
        occ_upto = j;
        if (decided[j]) continue;
        if (tag_test_value(p)) { emit_tag_test(o, p, fail_row_act); continue; }
        if (p->relation && p->test >= 0) {
            int collapsed_end = try_emit_diff_guard_run(o, r, j, decided, fail_row_act);
            if (collapsed_end >= j) { j = collapsed_end; continue; }
            fprintf(o, "        if (!rc_test_%d(", p->test);
            for (int a = 0; a < p->nrel; a++) { if (a) fputs(", ", o); emit_build(o, p->rel[a]); }
            fprintf(o, ")) %s\n", fail_row_act);
            continue;
        }
        if (p->relation) {
            /* a query of a relation whose rows the host supplies; every argument is bound (a test) */
            if (p->binds) die("rule %s: a relation query that binds a variable is not compiled", r->label);
            fprintf(o, "        { T *q_[] = {");
            for (int a = 0; a < p->nrel; a++) { if (a) fputs(", ", o); emit_build(o, p->rel[a]); }
            fprintf(o, "%s}; if (!rc_relation_holds(%d, %d, q_)) %s }\n", p->nrel ? "" : "0", relation_id(p->relation), p->nrel, fail_row_act);
            continue;
        }
        int callee = p->src->ctor;
        bool last_tail = j == r->np - 1 && tail && !(shared && j == 0);
        int in_pos = (j > 0 && j < 512) ? handoff_pos[j - 1] : -1;
        int call_pa = (j < 512) ? call_pa_arr[j] : -1;
        bool want_u = last_tail ? (cur_ret_unbox && unbox_ret_elig && unbox_ret_elig[callee]) : (j < 512 && cur_prem_unbox[j]);
        /* a guaranteed tail call needs no more stack argument slots than the caller has (x86-64:
         * six arguments in registers); it is needed only where the call may recur (the callee in the
         * caller's component of the call graph) or enters or leaves the safepoint, and elsewhere the C
         * compiler may inline the callee */
        int caller_ca = k->arity + (cur_pa_pos >= 0 ? ctors[sort_prod_ctor[k->asort[cur_pa_pos]]].arity - 1 : 0);
        int callee_ca = ctors[callee].arity + (call_pa >= 0 ? ctors[sort_prod_ctor[ctors[callee].asort[call_pa]]].arity - 1 : 0);
        int caller_slots = caller_ca > 6 ? caller_ca - 6 : 0, callee_slots = callee_ca > 6 ? callee_ca - 6 : 0;
        bool recurs = ctors[callee].scc == k->scc || c == safepoint_ctor || callee == safepoint_ctor;
        bool self_loop = cur_self_loop && last_tail && callee == c && !trial && cur_ua_pos < 0 && in_pos < 0 && call_pa == cur_pa_pos;
        bool must = !no_musttail && !cur_no_peel && !cur_ret_unbox && cur_ua_pos < 0 && in_pos < 0 &&
                    !(scc_cont_inline && (scc_cont_inline[c] || scc_cont_inline[callee])) &&
                    callee_slots <= caller_slots && recurs;
        if (last_tail && !self_loop && !must && (c == safepoint_ctor || callee == safepoint_ctor))
            die("rule %s: the tail call into the safepoint cycle cannot be guaranteed", r->label);
        if (last_tail && trial) fprintf(o, "        if (RC_TRACE_ON()) rc_trial_end(tm_, %d);\n        RC_COUNT_RULE(%d);\n", r->id, r->id);
        if (shared && j == 0) fprintf(o, "        T *t0 = s_; (void)t0;\n");
        else if (tail && !trial && trmc_w && trmc_w[r->id] >= 0 && j == r->np - 2) {
            /* the wrapper's frame pushed (its other arguments built now: data only), then the tail call */
            const Prem *pw = &r->p[r->np - 1];
            int W = trmc_w[r->id], kk = trmc_k[r->id];
            occ_upto = r->np - 1;
            fputs("        { T *w_[] = {", o);
            for (int a = 0; a < pw->src->n; a++) {
                if (a) fputs(", ", o);
                if (a == kk) fputs("(T *)0", o); else emit_build(o, pw->src->k[a]);
            }
            fprintf(o, "}; rc_pend_push(%d, %d, %d, w_); }\n", W, kk, pw->src->n);
            fprintf(o, "        %sreturn p%d(", must ? "RC_TAIL " : "", callee);
            for (int a = 0; a < p->src->n; a++) { if (a) fputs(", ", o); emit_build(o, p->src->k[a]); }
            fputs(");\n", o);
            break;
        } else if (self_loop) {
            /* direct self-tail call compiled as a loop back to head_ (O(1) stack in every build) */
            cur_self_loop_used = true;
            if (p->src->n > 0) {
                fputs("        { ", o);
                for (int a = 0; a < p->src->n; a++) {
                    if (a == cur_pa_pos) {
                        int P = sort_prod_ctor[k->asort[a]], K = ctors[P].arity;
                        const Pat *ap = p->src->k[a];
                        for (int m = 0; m < K; m++) {
                            fprintf(o, "T *na%d_k%d_ = ", a, m);
                            if (ap->var == -1 && ap->ctor == P) emit_build(o, ap->k[m]);
                            else fputs(cur_var_prod[ap->var].expr[m], o);
                            fputs("; ", o);
                        }
                    } else {
                        fprintf(o, "T *na%d_ = ", a);
                        emit_build(o, p->src->k[a]);
                        fputs("; ", o);
                    }
                }
                for (int a = 0; a < p->src->n; a++) {
                    if (a == cur_pa_pos) {
                        int K = ctors[sort_prod_ctor[k->asort[a]]].arity;
                        for (int m = 0; m < K; m++) fprintf(o, "a%d_k%d = na%d_k%d_; ", a, m, a, m);
                    } else {
                        fprintf(o, "a%d = na%d_; ", a, a);
                    }
                }
                fputs("goto head_; }\n", o);
            } else {
                fputs("        goto head_;\n", o);
            }
            break;
        } else if (last_tail && tc_collects(c, callee, p->src->n + (in_pos >= 0 ? sort_max_arity[ctors[callee].asort[in_pos]] - 1 : 0))) {
            /* the arguments built, the chain's garbage collected when due, then the tail call.  A
             * handed-off value's fields are arguments: roots of the collection like the others */
            int n = p->src->n, ma = in_pos >= 0 ? sort_max_arity[ctors[callee].asort[in_pos]] : 0, nr = 0;
            char root[64][40], arg[64][40];
            for (int a = 0; a < n; a++) {
                if (a == in_pos) {
                    for (int qi = 0; qi < ma; qi++) snprintf(root[nr++], sizeof root[0], "u%d.k%d", j - 1, qi);
                    continue;
                }
                if (static_arg(p->src->k[a]) || truth_bound(r, j, p->src->k[a])) { arg[a][0] = 0; continue; }
                if (p->src->k[a]->var >= 0 && c_name(vname(p->src->k[a]->var))) snprintf(arg[a], sizeof arg[0], "%s", vname(p->src->k[a]->var));
                else {
                    snprintf(arg[a], sizeof arg[0], "x%d_%s", a, lsx);
                    fprintf(o, "        T *%s = ", arg[a]); emit_build(o, p->src->k[a]); fputs(";\n", o);
                }
                bool dup = false;   /* a value held in one place is one root */
                for (int q = 0; q < nr && !dup; q++) dup = !strcmp(root[q], arg[a]);
                if (!dup) snprintf(root[nr++], sizeof root[0], "%.39s", arg[a]);
            }
            if (nr) {
                fputs("        if (rc_tc_due()) {", o);
                for (int i = 0; i < nr; i++) fprintf(o, " rc_tc_args[%d] = %s;", i, root[i]);
                fprintf(o, " rc_tail_collect(%d);", nr);
                for (int i = 0; i < nr; i++) fprintf(o, " %s = rc_tc_args[%d];", root[i], i);
                fputs(" }\n", o);
            }
            if (in_pos >= 0) { cr_handoff_collect++; cr_rooted++; }
            if (cur_ret_unbox) cr_unboxed_return_collect++;
            if (cur_ua_pos >= 0) cr_unboxed_arg_collect++;
            if (block_site && block_site[callee] == r->id * 512 + j && in_pos < 0 && !want_u && !must && !cur_ret_unbox) {
                emit_block(o, callee, p->src, true, j, false, arg);
                break;
            }
            /* an unboxed return: the callee's value unboxed, or unboxed here */
            bool wrap = cur_ret_unbox && !want_u;
            if (must || wrap) { fprintf(o, "        %sreturn ", must ? "RC_TAIL " : ""); if (wrap) emit_unbox_call(o,k->sort); }
            else { fputs("        ", o); ret_open(o); }   /* in a block: the block's value */
            emit_callee_name(o, callee, in_pos, want_u);
            for (int a = 0; a < n; a++) {
                if (a) fputs(", ", o);
                if (a == in_pos) {
                    fprintf(o, "u%d.tag", j - 1);
                    for (int qi = 0; qi < ma; qi++) fprintf(o, ", u%d.k%d", j - 1, qi);
                } else if (arg[a][0]) fputs(arg[a], o);
                else emit_build(o, p->src->k[a]);
            }
            if (must || wrap) fputs(wrap ? "));\n" : ");\n", o);
            else { fputc(')', o); ret_close(o); fputc('\n', o); }
            break;
        } else if (!last_tail && tc_marks(c, callee)) {
            /* the arguments built first (they are the caller's), then the call under its own mark.  A
             * handed-off value's fields and an unboxed result need no roots: the fields are older than
             * the mark, the result is the call's */
            int n = p->src->n;
            if (block_site && block_site[callee] == r->id * 512 + j && in_pos < 0 && !want_u) {
                emit_block(o, callee, p->src, false, j, true, NULL);
                if (call_always_gives(callee)) n_det_checks_dropped++;
                else fprintf(o, "        if (!t%d%s) %s\n", j, lsx, fail_call_act);
                goto matched;
            }
            for (int a = 0; a < n; a++) {
                if (a == in_pos || p->src->k[a]->var >= 0 || static_arg(p->src->k[a])) continue;
                fprintf(o, "        T *y%d_%d_ = ", j, a); emit_build(o, p->src->k[a]); fputs(";\n", o);
            }
            char *cbuf = NULL; size_t clen = 0;
            FILE *ce = o;
            if (want_u) fprintf(o, "        RcBox%d u%d = RC_TC_CALL(", sort_max_arity[ctors[callee].sort], j);
            else {
                ce = open_memstream(&cbuf, &clen);
                if (!ce) die("out of memory");
                fprintf(ce, "RC_TC_CALL(%s%s", closed(callee), *closed(callee) ? "(" : "");
            }
            emit_callee_name(ce, callee, in_pos, want_u);
            for (int a = 0; a < n; a++) {
                if (a) fputs(", ", ce);
                if (a == in_pos) {
                    int ma = sort_max_arity[ctors[callee].asort[in_pos]];
                    fprintf(ce, "u%d.tag", j - 1);
                    for (int qi = 0; qi < ma; qi++) fprintf(ce, ", u%d.k%d", j - 1, qi);
                } else if (p->src->k[a]->var >= 0) fputs(vname(p->src->k[a]->var), ce);
                else if (static_arg(p->src->k[a])) emit_build(ce, p->src->k[a]);
                else fprintf(ce, "y%d_%d_", j, a);
            }
            fputs(")", ce);
            if (!want_u && *closed(callee)) fputc(')', ce);
            fputs(")", ce);
            if (want_u) {
                fputs(";\n", o);
                if (call_always_gives(callee)) n_det_checks_dropped++;
                else fprintf(o, "        if (u%d.tag == 0xFFFFu) %s\n", j, fail_call_act);
            } else {
                fclose(ce);
                emit_let(o, j, cbuf, !call_always_gives(callee));
                free(cbuf);
            }
            if (want_u || in_pos >= 0) cr_marked_unboxed++;
        matched:;
        } else if (block_site && block_site[callee] == r->id * 512 + j && in_pos < 0 && !want_u) {
            emit_block(o, callee, p->src, last_tail, j, false, NULL);
            if (last_tail) break;
            if (call_always_gives(callee)) n_det_checks_dropped++;
            else fprintf(o, "        if (!t%d%s) %s\n", j, lsx, fail_call_act);
        } else {
            bool wrap_unbox = last_tail && cur_ret_unbox && !want_u, let = !last_tail && !want_u;
            char *cbuf = NULL; size_t clen = 0;
            FILE *ce = o;   /* a premise's value: its call written aside, then named with its check */
            if (last_tail) {
                if (wrap_unbox) { fputs("        return ", o); emit_unbox_call(o, k->sort); }
                else if (!must) { fputs("        ", o); ret_open(o); }
                else fprintf(o, "        %sreturn ", must ? "RC_TAIL " : "");
            } else if (want_u) {
                fprintf(o, "        RcBox%d u%d = ", sort_max_arity[ctors[callee].sort], j);
            } else {
                ce = open_memstream(&cbuf, &clen);
                if (!ce) die("out of memory");
                if (*closed(callee)) fprintf(ce, "%s(", closed(callee));
            }
            if (in_pos >= 0 && call_pa >= 0 && want_u) fprintf(ce, "upap%d_%d_%d_u(", callee, in_pos, call_pa);
            else if (in_pos >= 0 && call_pa >= 0) fprintf(ce, "upap%d_%d_%d(", callee, in_pos, call_pa);
            else if (in_pos >= 0 && want_u) fprintf(ce, "uap%d_%d_u(", callee, in_pos);
            else if (in_pos >= 0) fprintf(ce, "uap%d_%d(", callee, in_pos);
            else if (call_pa >= 0 && want_u) fprintf(ce, "pap%d_%d_u(", callee, call_pa);
            else if (call_pa >= 0) fprintf(ce, "pap%d_%d(", callee, call_pa);
            else if (want_u) fprintf(ce, "up%d(", callee);
            else if (!cur_no_peel && !trial && !cur_no_unbox && ctors[callee].scc != k->scc && peel_elig && peel_elig[callee])
                fprintf(ce, "peel%d(", callee);
            else fprintf(ce, "p%d(", callee);
            for (int a = 0; a < p->src->n; a++) {
                if (a) fputs(", ", ce);
                if (a == in_pos) {
                    int ma = sort_max_arity[ctors[callee].asort[in_pos]];
                    fprintf(ce, "u%d.tag", j - 1);
                    for (int qi = 0; qi < ma; qi++) fprintf(ce, ", u%d.k%d", j - 1, qi);
                } else if (a == call_pa) {
                    int P = sort_prod_ctor[ctors[callee].asort[call_pa]];
                    emit_prod_arg_fields(ce, p->src->k[a], P);
                } else {
                    emit_build(ce, p->src->k[a]);
                }
            }
            fputs(")", ce);
            if (let) {
                if (*closed(callee)) fputc(')', ce);
                fclose(ce);
                emit_let(o, j, cbuf, !call_always_gives(callee));
                free(cbuf);
            } else {
                if (wrap_unbox) fputs(")", o);
                if (last_tail && !wrap_unbox && !must) ret_close(o); else fputc(';', o);
                fputc('\n', o);
                if (last_tail) break;
                if (call_always_gives(callee)) n_det_checks_dropped++;
                else fprintf(o, "        if (u%d.tag == 0xFFFFu) %s\n", j, fail_call_act);
            }
        }
        if (j < 512 && handoff_pos[j] >= 0) continue;
        cur_eqv = p->eqv;
        if (j < 512 && cur_prem_unbox[j]) {
            emit_tgt_match_unbox(o, p->tgt, j, c);
        } else {
            char tv[32];
            snprintf(tv, sizeof tv, "t%d%s", j, lsx);
            emit_tgt_match(o, p->tgt, tv, c);
        }
        cur_eqv = NULL;
    }
    if (!tail || (shared && r->np == 1)) {
        if (trial) fprintf(o, "        if (RC_TRACE_ON()) rc_trial_end(tm_, %d);\n        RC_COUNT_RULE(%d);\n", r->id, r->id);
        occ_upto = r->np;
        if (cur_ret_unbox) {
            if (tail) { fputs("        return ", o); emit_unbox_call(o, k->sort); fputs("t0);\n", o); }
            else if (r->rhs->var == -1 && ctor_flat_n && ctor_flat_n[r->rhs->ctor] <= ret_ma) {
                int d = r->rhs->ctor;
                int fn = ctor_flat_n[d];
                for (int i = 0; i < r->rhs->n; i++) {
                    int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
                    if (P >= 0 && !pat_can_unbox_prod_ctor(r->rhs->k[i], P, vp_ctor)) {
                        fprintf(o, "        T *pf%d_ = ", i);
                        emit_build(o, r->rhs->k[i]);
                        fputs(";\n", o);
                    }
                }
                fprintf(o, "        return (RcBox%d){%du", ret_ma, d);
                for (int i = 0; i < r->rhs->n; i++) {
                    int P = ctor_field_prod ? ctor_field_prod[d][i] : -1;
                    if (P >= 0) {
                        int K = ctors[P].arity;
                        if (pat_can_unbox_prod_ctor(r->rhs->k[i], P, vp_ctor)) {
                            fputs(", ", o);
                            emit_prod_arg_fields(o, r->rhs->k[i], P);
                        } else {
                            for (int m = 0; m < K; m++) fprintf(o, ", RC_KID_symbolic(pf%d_, %d)", i, m);
                        }
                    } else {
                        fputs(", ", o);
                        emit_build(o, r->rhs->k[i]);
                    }
                }
                for (int i = fn; i < ret_ma; i++) fputs(", (T *)0", o);
                fputs("};\n", o);
            } else {
                fputs("        return ", o);
                emit_unbox_call(o, k->sort);
                emit_build(o, r->rhs);
                fputs(");\n", o);
            }
        } else {
            fputs("        ", o);
            ret_open(o);
            if (tail) fputs("t0", o); else emit_build(o, r->rhs);
            ret_close(o);
            fputc('\n', o);
        }
    }
    cur_var_prod = NULL;
    free(vp_full); free(vp_ctor);
    occ_rule = NULL;
    for (int j = 0; j < r->np && j < 512; j++) cur_prem_unbox[j] = false;
    free(decided);
    free(var_used);
    var_used = NULL;
    free(var_expr);
    var_expr = NULL;
    free(var_nread);
    var_nread = NULL;
}

/* a leaf with several candidates: the rules not excluded on its path, pairwise exclusive (check.c),
 * so at most one applies to any input and the order of the trials does not matter.  A first premise
 * that is the same call in every candidate is made once.  With a trace, the rule event is reserved
 * at the start and filled with the rule that applied; a failed candidate's events are dropped (the
 * trace stays a derivation) */
static void emit_trial_leaf(FILE *o, int c, int leaf) {
    Node *x = &nodes[leaf];
    const Rule *r0 = &rules[x->cand[0]];
    bool shared = r0->np > 0 && !r0->p[0].relation;
    for (int i = 1; i < x->ncand && shared; i++) {
        const Rule *ri = &rules[x->cand[i]];
        shared = ri->np > 0 && !ri->p[0].relation && ri->p[0].src->ctor == r0->p[0].src->ctor && src_same(r0->p[0].src, r0, ri->p[0].src, ri);
    }
    fprintf(o, "l%d: {\n        size_t tm_ = 0, ts_ = 0; (void)ts_;\n        if (RC_TRACE_ON()) tm_ = rc_trial_begin();\n", leaf);
    if (shared) {
        const Prem *p = &r0->p[0];
        var_used = xcalloc((size_t)(r0->nv ? r0->nv : 1), 1);
        mark_used(p->src);
        lhs_tmpno = 0;
        for (int a = 0; a < ctors[c].arity; a++) { char arg[16]; snprintf(arg, sizeof arg, "a%d", a); emit_lhs_bind(o, r0->lhs->k[a], arg); }
        bool mark = tc_marks(c, p->src->ctor);
        if (mark) {
            /* the arguments built first (they are the caller's), then the call under its own mark */
            fputs("        T *s_;\n        {\n", o);
            for (int a = 0; a < p->src->n; a++) { fprintf(o, "        T *y%d_ = ", a); emit_build(o, p->src->k[a]); fputs(";\n", o); }
            fputs("        s_ = RC_TC_CALL(", o);
            emit_call_open(o, p->src->ctor);
            fprintf(o, "p%d(", p->src->ctor);
            for (int a = 0; a < p->src->n; a++) fprintf(o, "%sy%d_", a ? ", " : "", a);
            fputs(")", o);
            emit_call_close(o);
            fputs(");\n        }\n", o);
        } else {
            fputs("        T *s_ = ", o);
            emit_call_open(o, p->src->ctor);
            fprintf(o, "p%d(", p->src->ctor);
            for (int a = 0; a < p->src->n; a++) { if (a) fputs(", ", o); emit_build(o, p->src->k[a]); }
            fputs(")", o);
            emit_call_close(o);
        }
        fprintf(o, ";\n        if (!s_) { if (RC_TRACE_ON()) rc_trial_end(tm_, %d); return (T *)0; }\n", r0->id);
        free(var_used); var_used = NULL;
    }
    fputs("        if (RC_TRACE_ON()) ts_ = rc_trace_len;\n", o);
    for (int i = 0; i < x->ncand; i++) {
        const Rule *r = &rules[x->cand[i]];
        bool last = i == x->ncand - 1;
        char next[32], end[96];
        snprintf(next, sizeof next, "c%d_%d", leaf, i + 1);
        snprintf(end, sizeof end, "if (RC_TRACE_ON()) rc_trial_end(tm_, %d);", r->id);
        set_fail_actions(c, last ? NULL : next, end);
        if (i == 0) fprintf(o, "    { /* %s */\n", r->label);
        else fprintf(o, "    c%d_%d: { /* %s */\n", leaf, i, r->label);
        if (i > 0) fputs("        if (RC_TRACE_ON()) rc_trace_len = ts_;\n", o);
        emit_rule_code(o, c, r, shared, true, last, leaf, x->cand, i);
        fputs("    }\n", o);
    }
    fputs("    }\n", o);
}

static void void_unread_args(FILE *o, const char *body, int arity);
static void emit_rules_body_to(FILE *o, int c);
/* the body of judgment c's procedure (its DAG and rules), after a (void) for each argument it never
 * names */
void emit_rules_body(FILE *o, int c) {
    char *body = NULL; size_t blen = 0;
    FILE *b = open_memstream(&body, &blen);
    if (!b) die("out of memory");
    emit_rules_body_to(b, c);
    fclose(b);
    void_unread_args(o, body, ctors[c].arity);
    fputs(body, o);
    free(body);
}
/* ---- a judgment from constant keys to constant values as a table ----
 * A judgment whose DAG switches on its arguments only, every leaf one rule, each rule's premises tests the
 * dispatch decides at its leaf and its value a constant (a nullary constructor's static term, a literal, an
 * immediate, a static term) is its DAG as data: rc_td<J>[], per switch node (at its offset) the argument,
 * the cases' number, the default, then (tag, target) per case, the tags ascending, a target a node's offset,
 * ~leaf, or INT32_MIN for no rule; rc_tl<J>[], per leaf its rule and its value's index; rc_tv<J>[], the
 * values.  rc_tab_<rep> (one per representation the tables switch on) walks it: a binary search per node,
 * the leaf's rule event, its value; no rule's event at INT32_MIN.  rulec_validate reads the table as it
 * reads switch lines and rule blocks (one node per line, "/" "* n<id> *" "/" first). */
#define TABLE_MIN_RULES 8
static bool *table_j;          /* per judgment: written as a table */
static int *table_sort;        /* its arguments' sort (the representation its tags are read through) */
static int n_tables, n_table_rules;
static bool table_rep_used[256];   /* per sort: some table switches on it */
static void plan_tables(void) {
    table_j = xcalloc((size_t)(nctors ? nctors : 1), 1);
    table_sort = xmalloc((size_t)(nctors ? nctors : 1) * sizeof(int));
    bool *seen = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    int *order = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
    for (int c = 0; c < nctors; c++) {
        const Ctor *k = &ctors[c];
        table_sort[c] = -1;
        if (!k->defined || k->nondet || native_op_of(c) >= 0 || c == safepoint_ctor || k->nrules < TABLE_MIN_RULES ||
            (need_u && need_u[c]) || (need_ua && need_ua[c]) || (need_uau && need_uau[c]) || nodes[k->dag_root].kind != N_SWITCH)
            continue;
        int no = 0;
        memset(seen, 0, (size_t)nnodes);
        dag_reach(k->dag_root, seen, order, &no);
        int nf; Facts *facts = dag_facts(c, &nf);
        bool ok = true; int srt = -1;
        for (int i = 0; i < no && ok; i++) {
            const Node *x = &nodes[order[i]];
            if (x->kind == N_SWITCH) {
                const Occ *oc = &occs[x->occ];
                if (oc->len != 1 || oc->s[0] >= 256 || (srt >= 0 && srt != oc->s[0]) || !occ_pure_view(x->occ)) ok = false;
                else srt = oc->s[0];
            } else if (x->kind == N_LEAF) {
                if (x->ncand != 1) { ok = false; break; }
                const Rule *r = &rules[x->rule];
                if (!static_arg(r->rhs)) { ok = false; break; }
                cur_facts = &facts[fact_at[order[i]]];
                for (int j = 0; j < r->np && ok; j++) if (!test_decided(r, &r->p[j])) ok = false;
                cur_facts = NULL;
            }
        }
        for (int i = 0; i < nf; i++) facts_free(&facts[i]);
        free(facts);
        if (!ok || srt < 0) continue;
        table_j[c] = true; table_sort[c] = srt; table_rep_used[srt] = true;
        n_tables++; n_table_rules += k->nrules;
    }
    free(seen); free(order);
}
/* the walker of the tables that switch on values read through one representation's views (sorts that
 * share their views share it) */
static void emit_table_walkers(FILE *o) {
    for (int s = 0; s < nsorts && s < 256; s++) {
        if (!table_rep_used[s]) continue;
        char name[220], other[220];
        const char *rep=view_rep(s,name,sizeof name);
        bool done = false;
        for (int q=0; q<s && !done; ++q)
            done=table_rep_used[q] && !strcmp(view_rep(q,other,sizeof other),rep);
        if (done) continue;
        fprintf(o, "\n/* the tables of judgments from constant keys (%s's views) to constant values */\n"
                   "static __attribute__((noinline)) T *rc_tab_%s(const int32_t *d, const uint16_t *l, T *const *v, int j, T *const *a) {\n"
                   "    int32_t at = 0;\n"
                   "    for (;;) {\n"
                   "        const int32_t *x = d + at;\n"
                   "        int32_t c = RC_TAG_%s(a[x[0]]), lo = 0, hi = x[1] - 1, to = x[2];\n"
                   "        while (lo <= hi) {\n"
                   "            int32_t m = (lo + hi) >> 1, t = x[3 + 2 * m];\n"
                   "            if (t == c) { to = x[4 + 2 * m]; break; }\n"
                   "            if (t < c) lo = m + 1; else hi = m - 1;\n"
                   "        }\n"
                   "        if (to >= 0) { at = to; continue; }\n"
                   "        if (to == INT32_MIN) return rc_no_rule(j);\n"
                   "        RC_RULE(l[2 * ~to]);\n"
                   "        return v[l[2 * ~to + 1]];\n"
                   "    }\n}\n", sorts[s].name, rep, rep);
    }
}
static int cmp_case(const void *a, const void *b) { const int *x = a, *y = b; return (x[0] > y[0]) - (x[0] < y[0]); }
static void emit_table_body(FILE *o, int c) {
    const Ctor *k = &ctors[c];
    bool *seen = xcalloc((size_t)nnodes, 1);
    int *order = xmalloc((size_t)nnodes * sizeof(int)), no = 0;
    dag_reach(k->dag_root, seen, order, &no);
    int *off = xmalloc((size_t)nnodes * sizeof(int)), *leaf = xmalloc((size_t)nnodes * sizeof(int)), at = 0, nleaf = 0;
    for (int i = 0; i < no; i++) {
        const Node *x = &nodes[order[i]];
        if (x->kind == N_SWITCH) { off[order[i]] = at; at += 3 + 2 * x->ncase; }
        else if (x->kind == N_LEAF) leaf[order[i]] = nleaf++;
    }
    #define TGT(n) (nodes[n].kind == N_SWITCH ? off[n] : nodes[n].kind == N_LEAF ? ~leaf[n] : INT32_MIN)
    fprintf(o, "    static const int32_t rc_td%d[] = {\n", c);
    for (int i = 0; i < no; i++) {
        const Node *x = &nodes[order[i]];
        if (x->kind != N_SWITCH) continue;
        int (*cs)[2] = xmalloc((size_t)(x->ncase ? x->ncase : 1) * sizeof *cs);
        for (int j = 0; j < x->ncase; j++) { cs[j][0] = x->cctor[j]; cs[j][1] = TGT(x->cchild[j]); }
        qsort(cs, (size_t)x->ncase, sizeof *cs, cmp_case);
        int d = x->dflt >= 0 ? TGT(x->dflt) : INT32_MIN;
        fprintf(o, "    /* n%d */ %d, %d, %s", order[i], occs[x->occ].p[0], x->ncase, d == INT32_MIN ? "INT32_MIN" : "");
        if (d != INT32_MIN) fprintf(o, "%d", d);
        for (int j = 0; j < x->ncase; j++) {
            fprintf(o, ", %d, ", cs[j][0]);
            if (cs[j][1] == INT32_MIN) fputs("INT32_MIN", o); else fprintf(o, "%d", cs[j][1]);
        }
        fputs(",\n", o);
        free(cs);
    }
    #undef TGT
    fputs("    };\n", o);
    /* the leaves: rule and value index; the values, each once */
    char **val = xcalloc((size_t)(nleaf ? nleaf : 1), sizeof(char *));
    int nval = 0, *vi = xmalloc((size_t)(nleaf ? nleaf : 1) * sizeof(int)), *lrule = xmalloc((size_t)(nleaf ? nleaf : 1) * sizeof(int));
    for (int i = 0; i < no; i++) {
        const Node *x = &nodes[order[i]];
        if (x->kind != N_LEAF) continue;
        char *b = NULL; size_t bl = 0;
        FILE *m = open_memstream(&b, &bl);
        if (!m) die("out of memory");
        emit_build(m, rules[x->rule].rhs);
        fclose(m);
        int v = -1;
        for (int q = 0; q < nval && v < 0; q++) if (!strcmp(val[q], b)) v = q;
        if (v < 0) { val[nval] = b; v = nval++; } else free(b);
        vi[leaf[order[i]]] = v; lrule[leaf[order[i]]] = x->rule;
    }
    fprintf(o, "    static const uint16_t rc_tl%d[] = {", c);
    for (int l = 0; l < nleaf; l++) fprintf(o, "%s%d, %d,", l % 8 ? " " : "\n    ", lrule[l], vi[l]);
    fprintf(o, "\n    };\n    static T *const rc_tv%d[] = {", c);
    for (int v = 0; v < nval; v++) { fprintf(o, "%s%s", v ? ", " : "", val[v]); free(val[v]); }
    fprintf(o, "};\n    { T *k%d_[] = {", c);
    for (int a = 0; a < k->arity; a++) fprintf(o, "%s%s", a ? ", " : "", argn(a));
    char e[160];
    char rep[220];
    snprintf(e, sizeof e, "rc_tab_%s(rc_td%d, rc_tl%d, rc_tv%d, %d, k%d_)", view_rep(table_sort[c],rep,sizeof rep), c, c, c, c, c);
    fputs("};\n        ", o);
    ret_open(o); fputs(e, o); ret_close(o);
    fputs("\n    }\n", o);
    free(val); free(vi); free(lrule); free(off); free(leaf); free(seen); free(order);
}
static void emit_rules_body_to(FILE *o, int c) {
    if (table_j && table_j[c] && !cur_ret_unbox && cur_ua_pos < 0) { emit_table_body(o, c); return; }
    Ctor *k = &ctors[c];
    char lab[64], e[8192];
    bool *seen = xcalloc((size_t)nnodes, 1);
    int *order = xmalloc((size_t)nnodes * sizeof(int)), no = 0;
    dag_reach(k->dag_root, seen, order, &no);
    int *node_ua_ctor = NULL;
    if (cur_ua_pos >= 0 && sort_has_flat && sort_has_flat[k->asort[cur_ua_pos]]) {
        node_ua_ctor = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
        compute_ua_node_ctors(c, cur_ua_pos, node_ua_ctor);
    }
    const Facts *s_cur_facts = cur_facts;   /* a block's caller's */
    int nfacts;
    Facts *facts = dag_facts(c, &nfacts);
    int *fidx = xmalloc((size_t)(no ? no : 1) * sizeof(int));   /* each reached node's facts (fact_at is reused by blocks) */
    for (int i = 0; i < no; i++) fidx[i] = fact_at[order[i]];
    bool fail_used = nodes[k->dag_root].kind == N_FAIL;
    fprintf(o, "    goto %s;\n", target_label(k->dag_root, lab, sizeof lab));
    for (int i = 0; i < no; i++) {
        Node *x = &nodes[order[i]];
        if (x->kind != N_SWITCH) continue;
        Occ *oc = &occs[x->occ];
        if (cur_pa_pos >= 0 && oc->p[0] == cur_pa_pos && oc->len == 1) {
            int P = sort_prod_ctor[k->asort[cur_pa_pos]];
            int ch = x->dflt;
            for (int j = 0; j < x->ncase; j++) if (x->cctor[j] == P) { ch = x->cchild[j]; break; }
            fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : fail_lab);
            if (ch < 0 || nodes[ch].kind == N_FAIL) fail_used = true;
            continue;
        }
        if (cur_ua_pos >= 0 && oc->p[0] == cur_ua_pos && oc->len == 2 && node_ua_ctor &&
            node_ua_ctor[order[i]] >= 0 && ctor_field_prod[node_ua_ctor[order[i]]][oc->p[1]] >= 0) {
            int P = ctor_field_prod[node_ua_ctor[order[i]]][oc->p[1]];
            int ch = x->dflt;
            for (int j = 0; j < x->ncase; j++) if (x->cctor[j] == P) { ch = x->cchild[j]; break; }
            fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : fail_lab);
            if (ch < 0 || nodes[ch].kind == N_FAIL) fail_used = true;
            continue;
        }
        if ((cur_ret_unbox || cur_ua_pos >= 0 || cur_pa_pos >= 0) && sort_only_ctor) {
            int sw_sort = oc->s[oc->len - 1];
            int P = sort_only_ctor[sw_sort];
            if (P >= 0) {
                int ch = x->dflt;
                for (int j = 0; j < x->ncase; j++) if (x->cctor[j] == P) { ch = x->cchild[j]; break; }
                fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : fail_lab);
                if (ch < 0 || nodes[ch].kind == N_FAIL) fail_used = true;
                continue;
            }
        }
        if (cur_ua_pos >= 0 && oc->p[0] == cur_ua_pos && oc->len == 1) {
            fprintf(o, "n%d: switch (a%d_tag) {", order[i], cur_ua_pos);
        } else {
            char vr[220];
            int uac = (cur_ua_pos >= 0 && node_ua_ctor) ? node_ua_ctor[order[i]] : -1;
            occ_expr_at(e, sizeof e, x->occ, uac);
            fprintf(o, "n%d: switch (RC_TAG_%s(%s)) {", order[i], view_rep(oc->s[oc->len - 1], vr, sizeof vr), e);
        }
        for (int j = 0; j < x->ncase; j++) {
            fprintf(o, " case %d: goto %s;", x->cctor[j], target_label(x->cchild[j], lab, sizeof lab));
            if (nodes[x->cchild[j]].kind == N_FAIL) fail_used = true;
        }
        fprintf(o, " default: goto %s; }\n", x->dflt >= 0 ? target_label(x->dflt, lab, sizeof lab) : fail_lab);
        if (x->dflt < 0 || nodes[x->dflt].kind == N_FAIL) fail_used = true;
    }
    /* rules alone at a leaf */
    bool *alone = xcalloc((size_t)(nrules ? nrules : 1), 1);
    for (int i = 0; i < no; i++) if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand == 1) alone[nodes[order[i]].rule] = true;
    for (int i = 0; i < k->nrules; i++) {
        Rule *r = &rules[k->rules[i]];
        if (!alone[r->id]) continue;
        /* the code of a rule alone at its leaves: what holds at each of them */
        Facts at = {0};
        for (int q = 0; q < no; q++)
            if (nodes[order[q]].kind == N_LEAF && nodes[order[q]].ncand == 1 && nodes[order[q]].rule == r->id) facts_meet(&at, &facts[fidx[q]]);
        cur_facts = &at;
        set_fail_actions(c, NULL, NULL);
        fprintf(o, "r%d: { /* %s */\n", r->id, r->label);
        emit_rule_code(o, c, r, false, false, true, -1, NULL, 0);
        fputs("    }\n", o);
        facts_free(&at);
    }
    for (int i = 0; i < no; i++) if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand > 1) { cur_facts = &facts[fidx[i]]; emit_trial_leaf(o, c, order[i]); }
    cur_facts = s_cur_facts;
    for (int i = 0; i < nfacts; i++) facts_free(&facts[i]);
    free(facts); free(fidx);
    if (fail_used) {
        if (cur_ret_unbox) fprintf(o, "f:  return (rc_no_rule(%d), rc_unbox%d_fail());\n", c, sort_max_arity[k->sort]);
        else { char e[64], f[160]; snprintf(e, sizeof e, "rc_no_rule(%d)", c); ret_str(f, sizeof f, e); fprintf(o, "%s:  %s\n", fail_lab, f); }
    }
    free(node_ua_ctor); free(alone); free(seen); free(order);
}

/* The module's names (its sorts', constructors', rules', layers', native operations', laws', memo tables' and
 * relations'): each string once in one blob, rc_names, and a name table an offset into it per entry
 * (rc_rt.h: rc_ctor_name(c) ...), so that a name costs no load-time relocation, as a pointer in a
 * position-independent binary does */
static char *name_blob; static size_t name_len, name_cap; static Map name_seen;
static int name_off(const char *s) {
    int at = map_get(&name_seen, s);
    if (at >= 0) return at;
    size_t n = strlen(s) + 1;
    if (name_len + n > (size_t)INT32_MAX) die("the module's names exceed 2 GB");
    if (name_len + n > name_cap) { name_cap = 2 * (name_len + n) + 4096; name_blob = xrealloc(name_blob, name_cap); }
    memcpy(name_blob + name_len, s, n);
    at = (int)name_len; name_len += n;
    map_put(&name_seen, s, at);
    return at;
}
/* a name table: the offset of each entry's name, ten a line */
static void emit_name_table(FILE *o, const char *table, int n, const char *(*name)(int i)) {
    fprintf(o, "const uint32_t rc_%s_off[] = {", table);
    for (int i = 0; i < n; i++) fprintf(o, "%s%d,", i % 10 ? " " : "\n    ", name_off(name(i)));
    fputs(n ? "\n};\n" : "0};\n", o);
}
/* the blob: its names in the order they were first given, in pieces of whole names of at most 4,000 bytes (a
 * string literal of at most 4,095 characters is what ISO C asks every compiler to take), each piece a member
 * of one struct, char arrays one after another (their total checked), so the names are one array of bytes; a
 * piece's last name ends with its literal's own NUL, a line of about a hundred characters at a time */
static void emit_name_piece(FILE *o, size_t from, size_t to) {
    size_t col = 100;
    for (size_t at = from; at < to; at += strlen(name_blob + at) + 1) {
        const char *s = name_blob + at;
        if (col >= 100) { fputs("\n   ", o); col = 3; }
        fputs(" \"", o); col += 2;
        for (; *s; s++, col++) {
            unsigned char ch = (unsigned char)*s;
            if (ch == '"' || ch == '\\') { fputc('\\', o); fputc(ch, o); col++; }
            else if (ch < 32 || ch == 127) { fprintf(o, "\\%03o", ch); col += 3; }
            else fputc(ch, o);
        }
        fputs(at + strlen(name_blob + at) + 1 < to ? "\\0\"" : "\"", o); col += 3;
    }
}
static void emit_name_blob(FILE *o) {
    if (!name_len) name_off("");
    size_t *cut = xmalloc((name_len / 2 + 2) * sizeof(size_t)), ncut = 0;   /* piece k is cut[k] .. cut[k + 1] */
    cut[ncut++] = 0;
    for (size_t at = 0; at < name_len;) {
        size_t n = strlen(name_blob + at) + 1;
        if (n > 4000) die("a name of %zu bytes (a piece of the names holds 4,000)", n);
        if (at + n - cut[ncut - 1] > 4000) cut[ncut++] = at;
        at += n;
    }
    cut[ncut] = name_len;
    fputs("struct RcNames {", o);
    for (size_t k = 0; k < ncut; k++) fprintf(o, "%s char s%zu[%zu];", k % 8 ? "" : "\n   ", k, cut[k + 1] - cut[k]);
    fputs("\n};\nconst struct RcNames rc_names_s = {", o);
    for (size_t k = 0; k < ncut; k++) { emit_name_piece(o, cut[k], cut[k + 1]); fputs(",", o); }
    fprintf(o, "\n};\n_Static_assert(sizeof(struct RcNames) == %zu, \"the names are one array of bytes\");\n", name_len);
    free(cut);
}

/* relations the module's rules query, in order of first use */
static char *relation_names[64]; static int nrelation_names;
static int relation_id(const char *name) {
    for (int i = 0; i < nrelation_names; i++) if (!strcmp(relation_names[i], name)) return i;
    if (nrelation_names == 64) die("more than 64 relations");
    relation_names[nrelation_names] = xstrdup(name);
    return nrelation_names++;
}
static const char *relation_name_at(int i) { return relation_names[i]; }
/* the entries of the module's other name tables */
static const char *sort_name_at(int i) { return sorts[i].name; }
static const char *ctor_name_at(int i) { return ctors[i].name; }
static const char *rule_label_at(int i) { return rules[i].label; }
static const char *layer_name_at(int i) { return layer_name[i]; }
static const char *native_op_block_at(int i) { return native_ops[i].name ? native_ops[i].name : ""; }
static const char *native_op_label_at(int i) { return native_ops[i].label ? native_ops[i].label : ""; }
static const char *native_op_name_at(int i) { return ctors[native_ops[i].ctor].name; }
static const char *native_op_why_at(int i) { return native_ops[i].why ? native_ops[i].why : ""; }
static const char *law_label_at(int i) { return laws[i].label ? laws[i].label : ""; }
static const char *law_name_at(int i) { return ctors[laws[i].ctor].name; }
static const char *law_why_at(int i) { return laws[i].why ? laws[i].why : ""; }
static const char *memo_name_at(int i) { return ctors[memo_rows[i].ctor].name; }
void emit_relation_table(FILE *o) {
    fprintf(o, "\n/* relations the rules query (rows supplied by the host through rc_relation_hook) */\n"
               "const int rc_nrelations = %d;\n", nrelation_names);
    emit_name_table(o, "relation_name", nrelation_names, relation_name_at);
}

/* a law of judgment c: equal arguments (and diagonal env for LAW_DIAG_REFL) give the law's
 * constant; cached interned forms verify on first visit so failure on partial domains is preserved;
 * check mode runs the rules on fast-path hits too and compares */
/* a judgment's procedure, as its definition (and its declaration, where it has one) says: one the host does not
 * enter may become part of its callers (the C compiler inlines what is called once), and is named nowhere when
 * every caller took it in; one in a cycle of calls keeps its own frame, so that a recursion takes the stack
 * per level its rules ask and no more; a native operation's is its component's glue, inlined */
static bool entered_by_host(int c);
static const char *proc_attrs(int c) {
    if (native_op_of(c) >= 0) return "RC_BLOCK_INLINE ";
    if (compact_code || frame_noinline[c] || shared_noinline[c]) return "__attribute__((unused, noinline)) ";
    if (entered_by_host(c)) return "";
    return ctors[c].recursive && !(scc_cont_inline && scc_cont_inline[c])
         ? "__attribute__((unused, noinline)) " : "__attribute__((unused)) ";
}
static void emit_law_wrapper(FILE *o, int c, int law, const char *next) {
    int res = laws[law].result;
    char rr_buf[220], a0_buf[220], a1_buf[220];
    const char *rr = view_rep(ctors[res].sort, rr_buf, sizeof rr_buf);
    const char *cl = closed(c);
    const char *tail = no_musttail ? "" : "RC_TAIL ";
    if (laws[law].kind == LAW_REFL) {
        fprintf(o, "static %sT *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1) {\n"
                   "        if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, RC_NUL_%s(%d), s_); }\n"
                   "#endif\n"
                   "        return RC_NUL_%s(%d);\n"
                   "    }\n"
                   "    %sreturn p%d%s(a0, a1);\n}\n", proc_attrs(c), c, law, cl, c, law, rr, res, rr, res, tail, c, next);
        return;
    }
    if (laws[law].kind == LAW_REFL_INTERN) {
        const char *a0r = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
        fprintf(o, "static %sT *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1) {\n"
                   "        if (RC_LAW_HAS_%s(a0, %du)) {\n"
                   "            if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "            if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, RC_NUL_%s(%d), s_); }\n"
                   "#endif\n"
                   "            return RC_NUL_%s(%d);\n"
                   "        }\n"
                   "        T *r_ = %s(p%d_rules(a0, a1));\n"
                   "        if (r_ == RC_NUL_%s(%d)) RC_LAW_SET_%s(a0, %du);\n"
                   "        return r_;\n"
                   "    }\n"
                   "    %sreturn p%d%s(a0, a1);\n}\n",
                proc_attrs(c), c, a0r, (unsigned)laws[law].bit, law, cl, c, law, rr, res, rr, res, cl, c, rr, res, a0r, (unsigned)laws[law].bit, tail, c, next);
        return;
    }
    if (laws[law].kind == LAW_JOIN_UNIT) {
        const char *sr = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
        fprintf(o, "static %sT *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1 || RC_TAG_%s(a1) == %d) {\n"
                   "        if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, a0, s_); }\n"
                   "#endif\n"
                   "        return a0;\n"
                   "    }\n"
                   "    if (RC_TAG_%s(a0) == %d) {\n"
                   "        if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, a1, s_); }\n"
                   "#endif\n"
                   "        return a1;\n"
                   "    }\n"
                   "    if (__builtin_expect(!rc_trace_on, 1) && (uintptr_t)a0 > (uintptr_t)a1) {\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; T *n_ = p%d%s(a1, a0); rc_law_checked(%d, n_, s_); return n_; }\n"
                   "#endif\n"
                   "        %sreturn p%d%s(a1, a0);\n"
                   "    }\n"
                   "    %sreturn p%d%s(a0, a1);\n}\n",
                proc_attrs(c), c, sr, res, law, cl, c, law, sr, res, law, cl, c, law, cl, c, c, next, law, tail, c, next, tail, c, next);
        return;
    }
    /* LAW_DIAG_REFL: 3 arguments (env, a, b), fast path when a == b && env is diagonal */
    const char *a0r = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
    const char *a1r = view_rep(ctors[c].asort[1], a1_buf, sizeof a1_buf);
    fprintf(o, "static %sT *p%d(T *a0, T *a1, T *a2) {\n"
               "    if (a1 == a2 && RC_DIAG_%s(a0)) {\n"
               "        if (RC_LAW_HAS_%s(a1, %du)) {\n"
               "            if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
               "#ifdef RC_CHECK_NATIVE\n"
               "            if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1, a2)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, RC_NUL_%s(%d), s_); }\n"
               "#endif\n"
               "            return RC_NUL_%s(%d);\n"
               "        }\n"
               "        T *r_ = %s(p%d_rules(a0, a1, a2));\n"
               "        if (r_ == RC_NUL_%s(%d)) RC_LAW_SET_%s(a1, %du);\n"
               "        return r_;\n"
               "    }\n"
               "    %sreturn p%d%s(a0, a1, a2);\n}\n",
            proc_attrs(c), c, a0r, a1r, (unsigned)laws[law].bit, law, cl, c, law, rr, res, rr, res, cl, c, rr, res, a1r, (unsigned)laws[law].bit, tail, c, next);
}

/* ---- procedures that may give several results (nondet) ----
 * p<J>(args, k_) passes each result to its success continuation k_ (k_->fn(k_, value)) and returns 0.
 * Its decision DAG is compiled as a det procedure's; a leaf of several rules tries every one of them in
 * turn, each rule's results being results.  A rule's premises run in written order.  A call of a nondet
 * judgment gets a continuation that runs the rest of the rule on each of the callee's results: a
 * function k<J>_<rule>_<premise> whose object carries, after its RcK, the outer continuation and the
 * variables the rest reads.  A last premise whose target is the right side passes k_ on (a guaranteed
 * tail call where it may recur).  These procedures record no trace events: a trace is one derivation. */
static FILE *nd_side;      /* the continuation functions of the procedure being written */
/* the variables bound before premise m (by the left side and the targets of earlier premises) */
static void nd_bound_before(const Rule *r, int m, bool *bound) {
    int *cnt = xcalloc((size_t)(r->nv ? r->nv : 1), sizeof(int));
    pat_vars(r->lhs, cnt);
    for (int j = 0; j < m && j < r->np; j++) {
        if (r->p[j].relation) { for (int a = 0; a < r->p[j].nrel; a++) pat_vars(r->p[j].rel[a], cnt); }
        else pat_vars(r->p[j].tgt, cnt);
    }
    for (int v = 0; v < r->nv; v++) bound[v] = cnt[v] > 0;
    free(cnt);
}
/* the variables read from premise m on: arguments of calls and queries, variables a target compares
 * (bound before it), the right side */
static void nd_used_from(const Rule *r, int m, bool *used) {
    int *cnt = xcalloc((size_t)(r->nv ? r->nv : 1), sizeof(int));
    for (int j = m; j < r->np; j++) {
        if (r->p[j].relation) { for (int a = 0; a < r->p[j].nrel; a++) pat_vars(r->p[j].rel[a], cnt); continue; }
        pat_vars(r->p[j].src, cnt);
        for (int v = 0; r->p[j].eqv && v < r->nv; v++) if (r->p[j].eqv[v]) cnt[v]++;
    }
    pat_vars(r->rhs, cnt);
    for (int v = 0; v < r->nv; v++) used[v] = cnt[v] > 0;
    free(cnt);
}
/* the variables a continuation of premise j carries: bound before the premise, compared by its target
 * or read after it (its arguments are built before the call, in the caller) */
static void nd_carried(const Rule *r, int j, bool *carried) {
    bool *used = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    nd_bound_before(r, j, carried);
    nd_used_from(r, j + 1, used);
    for (int v = 0; v < r->nv; v++) carried[v] = carried[v] && (used[v] || (r->p[j].eqv && r->p[j].eqv[v]));
    free(used);
}
static void nd_args(FILE *o, const Pat *src) {
    for (int a = 0; a < src->n; a++) { if (a) fputs(", ", o); emit_build(o, src->k[a]); }
}
static void nd_set_fail(const char *fail) {
    snprintf(fail_target_act, sizeof fail_target_act, "%s", fail);
    snprintf(fail_call_act, sizeof fail_call_act, "%s", fail);
    snprintf(fail_row_act, sizeof fail_row_act, "%s", fail);
}
/* the code of rule r of nondet judgment c from premise j on: the premises, then the result given to
 * k_.  fail is what a failure does; in_proc: the code is in the procedure (int, may return a call),
 * else in a continuation (void); may_tail: nothing follows it there.  Returns whether the code ended
 * in a return. */
static bool nd_rest(FILE *o, int c, const Rule *r, int j, const char *fail, bool in_proc, bool may_tail);
static void nd_continuation(int c, const Rule *r, int j, char *name, size_t cap) {
    snprintf(name, cap, "k%d_%d_%d", c, r->id, j);
    bool *carried = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    nd_carried(r, j, carried);
    char *body = NULL; size_t blen = 0;
    FILE *b = open_memstream(&body, &blen);
    if (!b) die("out of memory");
    fprintf(b, "static void %s_fn(const RcK *s_, T *t%d) {\n    const struct %s *e_ = (const struct %s *)(const void *)s_;\n"
               "    const RcK *k_ = e_->k_;\n", name, j, name, name);
    for (int v = 0; v < r->nv; v++) if (carried[v]) fprintf(b, "    T *v%d = e_->v%d;\n", v, v);
    fprintf(b, "    (void)t%d;\n", j);
    nd_set_fail("return;");
    cur_eqv = r->p[j].eqv;
    char tv[16];
    snprintf(tv, sizeof tv, "t%d", j);
    emit_tgt_match(b, r->p[j].tgt, tv, c);
    cur_eqv = NULL;
    nd_rest(b, c, r, j + 1, "return;", false, true);
    fputs("}\n", b);
    fclose(b);
    fprintf(nd_side, "struct %s { RcK k; const RcK *k_;", name);
    for (int v = 0; v < r->nv; v++) if (carried[v]) fprintf(nd_side, " T *v%d;", v);
    fprintf(nd_side, " };\n%s", body);
    free(body); free(carried);
}
static bool nd_rest(FILE *o, int c, const Rule *r, int j, const char *fail, bool in_proc, bool may_tail) {
    for (; j < r->np; j++) {
        const Prem *p = &r->p[j];
        nd_set_fail(fail);
        if (tag_test_value(p)) { emit_tag_test(o, p, fail); continue; }
        if (p->relation && p->test >= 0) {
            int collapsed_end = try_emit_diff_guard_run(o, r, j, NULL, fail);
            if (collapsed_end >= j) { j = collapsed_end; continue; }
            fprintf(o, "        if (!rc_test_%d(", p->test);
            for (int a = 0; a < p->nrel; a++) { if (a) fputs(", ", o); emit_build(o, p->rel[a]); }
            fprintf(o, ")) %s\n", fail);
            continue;
        }
        if (p->relation) {
            if (p->binds) die("rule %s: a relation query that binds a variable is not compiled", r->label);
            fprintf(o, "        { T *q_[] = {");
            for (int a = 0; a < p->nrel; a++) { if (a) fputs(", ", o); emit_build(o, p->rel[a]); }
            fprintf(o, "%s}; if (!rc_relation_holds(%d, %d, q_)) %s }\n", p->nrel ? "" : "0", relation_id(p->relation), p->nrel, fail);
            continue;
        }
        int callee = p->src->ctor;
        if (ctors[callee].nondet) {
            if (j == r->np - 1 && r->tail) {
                /* the callee's results are the rule's: k_ is passed on */
                const Ctor *k = &ctors[c];
                int caller_slots = k->arity + 1 > 6 ? k->arity + 1 - 6 : 0, callee_slots = ctors[callee].arity + 1 > 6 ? ctors[callee].arity + 1 - 6 : 0;
                bool must = !no_musttail && callee_slots <= caller_slots && ctors[callee].scc == k->scc;
                if (in_proc && may_tail) {
                    fprintf(o, "        %sreturn p%d(", must ? "RC_TAIL " : "", callee);
                    nd_args(o, p->src);
                    fprintf(o, "%sk_);\n", p->src->n ? ", " : "");
                    return true;
                }
                fprintf(o, "        p%d(", callee);
                nd_args(o, p->src);
                fprintf(o, "%sk_);\n", p->src->n ? ", " : "");
                return false;
            }
            char name[64];
            nd_continuation(c, r, j, name, sizeof name);
            bool *carried = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
            nd_carried(r, j, carried);
            fprintf(o, "        struct %s e%d_ = {{%s_fn}, k_", name, j, name);
            for (int v = 0; v < r->nv; v++) if (carried[v]) fprintf(o, ", v%d", v);
            fprintf(o, "};\n        p%d(", callee);
            nd_args(o, p->src);
            fprintf(o, "%s&e%d_.k);\n", p->src->n ? ", " : "", j);
            free(carried);
            return false;
        }
        fprintf(o, "        T *t%d = ", j);
        emit_call_open(o, callee);
        fprintf(o, "p%d(", callee);
        nd_args(o, p->src);
        fputc(')', o);
        emit_call_close(o);
        fprintf(o, ";\n        if (!t%d) %s\n", j, fail);
        char tv[16];
        snprintf(tv, sizeof tv, "t%d", j);
        cur_eqv = p->eqv;
        emit_tgt_match(o, p->tgt, tv, c);
        cur_eqv = NULL;
    }
    fputs("        k_->fn(k_, ", o);
    emit_build(o, r->rhs);
    fputs(");\n", o);
    return false;
}
/* rule r in the procedure: its left side's variables bound, then nd_rest */
static bool nd_rule(FILE *o, int c, const Rule *r, const char *fail, bool may_tail) {
    var_used = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    bool *used = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    nd_used_from(r, 0, used);
    memcpy(var_used, used, (size_t)r->nv);
    free(used);
    occ_rule = NULL;
    for (int a = 0; a < ctors[c].arity; a++) {
        char arg[16];
        snprintf(arg, sizeof arg, "a%d", a);
        emit_lhs_bind(o, r->lhs->k[a], arg);
    }
    fprintf(o, "        RC_COUNT_RULE(%d);\n", r->id);
    tmpno = 0;
    bool ended = nd_rest(o, c, r, 0, fail, true, may_tail);
    free(var_used);
    var_used = NULL;
    return ended;
}
static void emit_nondet_proc(FILE *o, int c) {
    Ctor *k = &ctors[c];
    char lab[64], e[8192];
    char *code = NULL; size_t clen = 0;
    FILE *b = open_memstream(&code, &clen);
    char *side = NULL; size_t slen = 0;
    nd_side = open_memstream(&side, &slen);
    if (!b || !nd_side) die("out of memory");
    bool *seen = xcalloc((size_t)nnodes, 1);
    int *order = xmalloc((size_t)nnodes * sizeof(int)), no = 0;
    dag_reach(k->dag_root, seen, order, &no);
    bool fail_used = nodes[k->dag_root].kind == N_FAIL;
    fprintf(b, "    goto %s;\n", target_label(k->dag_root, lab, sizeof lab));
    for (int i = 0; i < no; i++) {
        Node *x = &nodes[order[i]];
        if (x->kind != N_SWITCH) continue;
        occ_expr(e, sizeof e, x->occ);
        Occ *oc = &occs[x->occ];
        char vr[220];
        fprintf(b, "n%d: switch (RC_TAG_%s(%s)) {", order[i], view_rep(oc->s[oc->len - 1], vr, sizeof vr), e);
        for (int j = 0; j < x->ncase; j++) {
            fprintf(b, " case %d: goto %s;", x->cctor[j], target_label(x->cchild[j], lab, sizeof lab));
            if (nodes[x->cchild[j]].kind == N_FAIL) fail_used = true;
        }
        fprintf(b, " default: goto %s; }\n", x->dflt >= 0 ? target_label(x->dflt, lab, sizeof lab) : fail_lab);
        if (x->dflt < 0 || nodes[x->dflt].kind == N_FAIL) fail_used = true;
    }
    bool *alone = xcalloc((size_t)(nrules ? nrules : 1), 1);
    for (int i = 0; i < no; i++) if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand == 1) alone[nodes[order[i]].rule] = true;
    for (int i = 0; i < k->nrules; i++) {
        Rule *r = &rules[k->rules[i]];
        if (!alone[r->id]) continue;
        fprintf(b, "r%d: { /* %s */\n", r->id, r->label);
        if (!nd_rule(b, c, r, "return 0;", true)) fputs("        return 0;\n", b);
        fputs("    }\n", b);
    }
    /* a leaf of several rules: every one is tried; each one's end (a failure, or its results given)
     * goes on to the next */
    for (int i = 0; i < no; i++) {
        Node *x = &nodes[order[i]];
        if (x->kind != N_LEAF || x->ncand < 2) continue;
        fprintf(b, "l%d: {\n", order[i]);
        for (int q = 0; q < x->ncand; q++) {
            const Rule *r = &rules[x->cand[q]];
            bool last = q == x->ncand - 1;
            char next[48];
            if (last) snprintf(next, sizeof next, "return 0;");
            else snprintf(next, sizeof next, "goto c%d_%d;", order[i], q + 1);
            if (q == 0) fprintf(b, "    { /* %s */\n", r->label);
            else fprintf(b, "    c%d_%d: { /* %s */\n", order[i], q, r->label);
            if (!nd_rule(b, c, r, next, last)) fprintf(b, "        %s\n", next);
            fputs("    }\n", b);
        }
        fputs("    }\n", b);
    }
    if (fail_used) fputs("f:  return 0;\n", b);
    fclose(b);
    fclose(nd_side);
    nd_side = NULL;
    fprintf(o, "\n/* %s: %d rule%s, nondet */\n%s", k->name, k->nrules, k->nrules == 1 ? "" : "s", side);
    fprintf(o, "static int p%d", c); emit_params_k(o, k->arity); fputs(" {\n", o);
    void_unread_args(o, code, k->arity);
    fputs(code, o);
    fputs("}\n", o);
    free(code); free(side); free(alone); free(seen); free(order);
}

/* For a branching-recursive multi-arg memoised judgment (at least one rule has a non-tail call
 * into the same SCC), return the bitmask of interned arguments that every such rule deconstructs
 * structurally (P_APP on the left side) when at least two arguments qualify.  On binary/multi-term
 * structural traversals, skipping memo lookup/insertion when either deconstructed argument is an
 * unshared or shallow node avoids polluting the cache with millions of trivial sub-comparisons while
 * keeping O(DAG) memoisation on shared deep DAGs.  Sound because memo is a cache. */
static unsigned memo_branch_gate_mask(int c) {
    const Ctor *k = &ctors[c];
    if (!k->recursive || k->arity < 2 || k->arity > 16) return 0u;
    unsigned mask = ~0u;
    int nbranch = 0;
    for (int i = 0; i < k->nrules; i++) {
        const Rule *r = &rules[k->rules[i]];
        bool branch = false;
        for (int j = 0; j < r->np; j++) {
            if (r->p[j].relation) continue;
            if (ctors[r->p[j].src->ctor].scc == k->scc && !(j == r->np - 1 && r->tail)) {
                branch = true;
                break;
            }
        }
        if (!branch) continue;
        nbranch++;
        unsigned rm = 0u;
        for (int a = 0; a < k->arity; a++)
            if (sorts[k->asort[a]].native == RC_REP_INTERN && r->lhs->k[a]->var == -1) rm |= 1u << a;
        mask &= rm;
    }
    if (!nbranch) return 0u;
    int bits = 0;
    for (int a = 0; a < k->arity; a++) if (mask & (1u << a)) bits++;
    return bits >= (k->memo_dag ? 1 : 2) ? mask : 0u;
}

void emit_proc(FILE *o, int c) {
    Ctor *k = &ctors[c];
    if (k->nondet) { emit_nondet_proc(o, c); return; }
    int nop = native_op_of(c);
    fprintf(o, "\n/* %s: %d rule%s, %s%s */\n", k->name, k->nrules, k->nrules == 1 ? "" : "s", k->det ? "det" : "semidet",
            nop >= 0 ? "; native operation" : "");
    if (nop >= 0) {
        if (k->nrules > 0) {
            /* the rules stay compiled: check mode runs them and compares */
            fprintf(o, "#ifdef RC_CHECK_NATIVE\nstatic T *p%d_rules", c); emit_params(o, k->arity); fputs(" {\n", o);
            cur_no_unbox = true;
            cur_self_loop=self_loop_elig && self_loop_elig[c];
            cur_self_loop_used=false;
            char *body=NULL; size_t len=0; FILE *b=open_memstream(&body,&len);
            if (!b) die("out of memory");
            emit_rules_body(b,c); fclose(b); cur_self_loop=false;
            if (cur_self_loop_used) fputs("head_:\n",o);
            fputs(body,o); free(body);
            cur_no_unbox = false;
            fputs("}\n#endif\n", o);
        }
        fprintf(o, "static RC_BLOCK_INLINE T *p%d", c); emit_params(o, k->arity); fputs(" {\n", o);
        fprintf(o, "    if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", nop);
        if (k->nrules > 0) {
            /* check mode: the rules first, since an implementation may update a native representation
             * in place and the rules must see the inputs as they were; then the implementation; the two
             * results are compared as module data (a representation that has a read-back gives it) */
            fprintf(o, "#ifdef RC_CHECK_NATIVE\n    if (rc_check_native) {\n        int tr_ = rc_trace_on; rc_trace_on = 0;\n        rc_check_depth++;\n        T *s_ = ");
            emit_call_open(o, c);
            fprintf(o, "p%d_rules(", c);
            for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
            fputs(")", o);
            emit_call_close(o);
            fprintf(o, ";\n        rc_check_depth--;\n        rc_trace_on = tr_;\n        T *n_ = %s(", native_ops[nop].fn);
            for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
            fputs(");\n", o);
            if (sorts[k->sort].native == RC_REP_TABLE || sorts[k->sort].native == RC_REP_SYMMAP) {
                const char *rr = sort_rep(k->sort);
                fprintf(o, "#ifdef RC_READBACK_%s\n        rc_native_checked(%d, n_ ? RC_READBACK_%s(n_) : n_, s_ ? RC_READBACK_%s(s_) : s_);\n#else\n"
                           "        rc_native_checked(%d, n_, s_);\n#endif\n", rr, nop, rr, rr, nop);
            } else {
                fprintf(o, "        rc_native_checked(%d, n_, s_);\n", nop);
            }
            fputs("        return n_;\n    }\n#endif\n", o);
        }
        fprintf(o, "    return %s(", native_ops[nop].fn);
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fputs(");\n}\n", o);
        return;
    }
    int law = law_of(c);
    if (law >= 0 && !k->memo) {
        fprintf(o, "static T *p%d_rules", c); emit_params(o, k->arity); fputs(" {\n", o);
        emit_rules_body(o, c);
        fputs("}\n", o);
        emit_law_wrapper(o, c, law, "_rules");
        return;
    }
    if (k->memo && k->memo_slot >= 0) {
        /* the result kept in a slot of the argument's node (rc_intern.h or host view) */
        int mi = 0;
        while (memo_rows[mi].ctor != c) mi++;
        char vr[220];
        const char *a0r = view_rep(k->asort[0], vr, sizeof vr);
        fprintf(o, "static T *p%d_rules(T *a0) {\n", c);
        emit_rules_body(o, c);
        fputs("}\n", o);
        fprintf(o, "static %sT *p%d(T *a0) {\n    T *r_ = RC_SLOT_GET_%s(a0, %d);\n    if (r_) {\n"
                   "        if (r_ == RC_SLOT_NONE) r_ = NULL;\n"
                   "        if (RC_TRACE_ON()) { rc_trace_push((uint16_t)(RC_EV_MEMO + %d)); if (!r_) rc_trace_push(RC_EV_NO_RULE); }\n"
                   "#ifdef RC_CHECK_NATIVE\n        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *t_ = %s(p%d_rules(a0)); rc_check_depth--; rc_trace_on = tr_; rc_memo_checked(%d, r_, t_); }\n#endif\n"
                   "        return r_;\n    }\n    r_ = %s(p%d_rules(a0));\n    RC_SLOT_SET_%s(a0, %d, r_ ? r_ : RC_SLOT_NONE);\n    return r_;\n}\n",
                proc_attrs(c), c, a0r, k->memo_slot, c, closed(c), c, mi, closed(c), c, a0r, k->memo_slot);
        return;
    }
    if (k->memo) {
        /* results kept per arguments (rc_memo.h); a hit is one trace event; check mode compares a hit
         * with the rules' result on the same arguments */
        int mi = 0;
        while (memo_rows[mi].ctor != c) mi++;
        fprintf(o, "static T *p%d_rules", c); emit_params(o, k->arity); fputs(" {\n", o);
        emit_rules_body(o, c);
        fputs("}\n", o);
        /* a direct-mapped front cache of the tables (rc_memo.h): entries of the current generation */
        unsigned gate_mask = memo_branch_gate_mask(c);
        fprintf(o, "static struct { T *k[%d]; T *r; uint64_t gen; } p%d_front[RC_MEMO_FRONT];\n", k->arity, c);
        fprintf(o, "static %sT *p%d%s", law >= 0 ? "" : proc_attrs(c), c, law >= 0 ? "_memo" : ""); emit_params(o, k->arity); fputs(" {\n", o);
        /* Fast-skip memo when the root DAG switch matches a 0-premise constant/projection rule:
         * running that single leaf rule directly is O(1) and avoids polluting the memo tables. */
        {
            const Node *rn = &nodes[k->dag_root];
            if (!gate_mask && rn->kind == N_SWITCH && occs[rn->occ].len == 1) {
                int arg = occs[rn->occ].p[0];
                int nzero = 0;
                for (int j = 0; j < rn->ncase; j++) {
                    const Node *ch = &nodes[rn->cchild[j]];
                    if (ch->kind == N_LEAF && ch->ncand == 1 && rules[ch->rule].np == 0) nzero++;
                }
                if (nzero > 0) {
                    char vr[220];
                    fprintf(o, "    { uint16_t zt_ = RC_TAG_%s(a%d); if (", view_rep(k->asort[arg], vr, sizeof vr), arg);
                    bool first = true;
                    for (int j = 0; j < rn->ncase; j++) {
                        const Node *ch = &nodes[rn->cchild[j]];
                        if (ch->kind == N_LEAF && ch->ncand == 1 && rules[ch->rule].np == 0) {
                            fprintf(o, "%szt_ == %d", first ? "" : " || ", rn->cctor[j]);
                            first = false;
                        }
                    }
                    fprintf(o, ") return %s(p%d_rules(", closed(c), c);
                    for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
                    fputs(")); }\n", o);
                }
            }
        }
        if (gate_mask) {
            fputs("    uint32_t rd_ = rc_memo_rec_depth;\n"
                  "    if (rd_ == 0u) rc_memo_rec_work = 0u;\n"
                  "    uint32_t rw_ = ++rc_memo_rec_work;\n"
                  "    if (rw_ < 256u || !(", o);
            bool first = true;
            for (int a = 0; a < k->arity; a++) {
                if (!(gate_mask & (1u << a))) continue;
                char vr[220];
                fprintf(o, "%sRC_WORTHY_%s(a%d, 4u)", first ? "" : " && ", view_rep(k->asort[a], vr, sizeof vr), a);
                first = false;
            }
            fprintf(o, ")) {\n        rc_memo_rec_depth = rd_ + 1u;\n        T *r_ = %s(p%d_rules(", closed(c), c);
            for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
            fputs("));\n        rc_memo_rec_depth = rd_;\n        return r_;\n    }\n", o);
        }
        fputs("    T *k_[] = {", o);
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fprintf(o, "}, *r_;\n    uint32_t h_ = rc_memo_hash(%d, %d, k_);\n    size_t f_ = (size_t)(h_ >> (32 - RC_MEMO_FRONT_BITS));\n    if (p%d_front[f_].gen == rc_memo_gen", c, k->arity, c);
        for (int a = 0; a < k->arity; a++) fprintf(o, " && p%d_front[f_].k[%d] == a%d", c, a, a);
        fprintf(o, ") r_ = p%d_front[f_].r;\n    else if (rc_memo_get_h(h_, %d, %d, k_, &r_)) {\n        p%d_front[f_].gen = rc_memo_gen;", c, c, k->arity, c);
        for (int a = 0; a < k->arity; a++) fprintf(o, " p%d_front[f_].k[%d] = a%d;", c, a, a);
        fprintf(o, " p%d_front[f_].r = r_;\n    } else {\n", c);
        if (gate_mask) fputs("        rc_memo_rec_depth = rd_ + 1u;\n", o);
        fprintf(o, "        r_ = %s(p%d_rules(", closed(c), c);
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fputs("));\n", o);
        if (gate_mask) fputs("        rc_memo_rec_depth = rd_;\n", o);
        fprintf(o, "        rc_memo_put_h(h_, %d, %d, k_, r_);\n        p%d_front[f_].gen = rc_memo_gen;", c, k->arity, c);
        for (int a = 0; a < k->arity; a++) fprintf(o, " p%d_front[f_].k[%d] = a%d;", c, a, a);
        fprintf(o, " p%d_front[f_].r = r_;\n        return r_;\n    }\n", c);
        fprintf(o, "    if (RC_TRACE_ON()) { rc_trace_push((uint16_t)(RC_EV_MEMO + %d)); if (!r_) rc_trace_push(RC_EV_NO_RULE); }\n", c);
        fprintf(o, "#ifdef RC_CHECK_NATIVE\n    if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(", closed(c), c);
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fprintf(o, ")); rc_check_depth--; rc_trace_on = tr_; rc_memo_checked(%d, r_, s_); }\n#endif\n    return r_;\n}\n", mi);
        /* a law answers equal arguments before the tables are consulted */
        if (law >= 0) emit_law_wrapper(o, c, law, "_memo");
        return;
    }
    if (cache_constants && k->arity == 0 && c != safepoint_ctor) {
        /* a judgment without arguments is a constant: its rules are pure and give at most one
         * result, so it is evaluated once; the value (or the failure) is kept outside the collected
         * spaces; each use is one trace event */
        fprintf(o, "static T *p%d_rules(void) {\n", c);
        emit_rules_body(o, c);
        fputs("}\n", o);
        fprintf(o, "static T *p%d_value; static int p%d_done;\n", c, c);
        fprintf(o, "static %sT *p%d(void) {\n"
                   "    if (!p%d_done) { int tr_ = rc_trace_on; rc_trace_on = 0; p%d_value = rc_make_static(%s(p%d_rules())); rc_trace_on = tr_; p%d_done = 1; }\n"
                   "    if (RC_TRACE_ON()) { rc_trace_push((uint16_t)(RC_EV_CONST + %d)); if (!p%d_value) rc_trace_push(RC_EV_NO_RULE); }\n"
                   "    return p%d_value;\n}\n", proc_attrs(c), c, c, c, closed(c), c, c, c, c, c);
        return;
    }
    if (k->region) {
        /* a region (rc_rt.h): the rules run inside it; what they allocate and the value does not reach
         * is freed when they return */
        fprintf(o, "static T *p%d_rules", c); emit_params(o, k->arity); fputs(" {\n", o);
        emit_rules_body(o, c);
        fputs("}\n", o);
        fprintf(o, "static %sT *p%d", proc_attrs(c), c); emit_params(o, k->arity);
        fputs(" {\n    RcRegion rg_ = rc_region_begin();\n    T *v_ = ", o);
        if (n_tc > 0) fputs("RC_TC_CALL(", o);
        emit_call_open(o, c);
        fprintf(o, "p%d_rules(", c);
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fputs(")", o);
        emit_call_close(o);
        if (n_tc > 0) fputc(')', o);
        /* a region with no value: the host's hook sees the call (a diagnosis of a failed capability) */
        fprintf(o, ";\n    if (!v_ && rc_no_value_hook) { T *na_[] = {");
        for (int a = 0; a < k->arity; a++) fprintf(o, "%sa%d", a ? ", " : "", a);
        fprintf(o, "%s}; rc_no_value_hook(%d, %d, na_); }\n", k->arity ? "" : "0", c, k->arity);
        fputs("    return rc_region_end(&rg_, v_);\n}\n", o);
        return;
    }
    fprintf(o, "static %sT *p%d", proc_attrs(c), c); emit_params(o, k->arity); fputs(" {\n", o);
    cur_self_loop = self_loop_elig && self_loop_elig[c];
    cur_self_loop_used = false;
    char *body = NULL; size_t blen = 0;
    FILE *b = open_memstream(&body, &blen);
    if (!b) die("out of memory");
    emit_rules_body_to(b, c);
    fclose(b);
    cur_self_loop = false;
    if (cur_self_loop_used) {
        fputs("head_:\n", o);
        for (int a = 0; a < k->arity; a++) fprintf(o, "    (void)a%d;\n", a);
    } else {
        void_unread_args(o, body, k->arity);
    }
    if (c == safepoint_ctor) {
        for (int a = 0; a < k->arity; a++) fprintf(o, "    rc_roots[%d] = a%d;\n", a, a);
        fprintf(o, "    bool stop_ = rc_safepoint(%d);\n", k->arity);
        for (int a = 0; a < k->arity; a++) fprintf(o, "    a%d = rc_roots[%d];\n", a, a);
        fputs("    if (stop_) return RC_STOPPED;   /* the host resumes from rc_roots (rc_resume) */\n", o);
    }
    fputs(body, o);
    free(body);
    fputs("}\n", o);
}

/* `(void)aN;` for each argument the body never names (a procedure whose rules ignore an argument) */
static bool ident_in(const char *body, const char *id) {   /* outside comments */
    size_t n = strlen(id);
    for (const char *p = strstr(body, id); p; p = strstr(p + 1, id)) {
        if (!((p == body || !(isalnum((unsigned char)p[-1]) || p[-1] == '_')) && !(isalnum((unsigned char)p[n]) || p[n] == '_')))
            continue;
        const char *open = NULL;   /* the last comment opened before p, unless closed before p */
        for (const char *q = strstr(body, "/*"); q && q < p; q = strstr(q + 2, "/*")) open = q;
        if (open) { const char *close = strstr(open + 2, "*/"); if (close && close < p) open = NULL; }
        if (!open) return true;
    }
    return false;
}
static void void_unread_args(FILE *o, const char *body, int arity) {
    for (int a = 0; a < arity; a++) {
        char id[16];
        snprintf(id, sizeof id, "a%d", a);
        if (!ident_in(body, id)) fprintf(o, "    (void)%s;\n", id);
    }
}
static void emit_params_uapa(FILE *o, int c, int ua_pos, int pa_pos) {
    const Ctor *k = &ctors[c];
    fputc('(', o);
    if (!k->arity) fputs("void", o);
    for (int a = 0; a < k->arity; a++) {
        if (a) fputs(", ", o);
        if (a == ua_pos) {
            int ma = sort_max_arity[k->asort[a]];
            fprintf(o, "uintptr_t a%d_tag", a);
            for (int i = 0; i < ma; i++) fprintf(o, ", T *a%d_k%d", a, i);
        } else if (a == pa_pos) {
            int K = ctors[sort_prod_ctor[k->asort[a]]].arity;
            for (int i = 0; i < K; i++) fprintf(o, "%sT *a%d_k%d", i ? ", " : "", a, i);
        } else {
            fprintf(o, "T *a%d", a);
        }
    }
    fputc(')', o);
}
static bool small_inline_proc(int c) {
    return leaf_small_proc && leaf_small_proc[c];
}
static bool hot_inline_proc(int c) {
    if (scc_cont_inline && scc_cont_inline[c]) return true;
    if (!(leaf_small_proc && leaf_small_proc[c] && ctor_call_sites && ctor_call_sites[c] >= 1)) return false;
    int lim = (ctors[c].nrules <= 5 && sort_max_arity[ctors[c].sort] <= 1) ? 8 : 4;
    return ctor_call_sites[c] <= lim;
}
static bool tiny_inline_worker(int c) {
    return small_inline_proc(c) || (scc_cont_inline && scc_cont_inline[c]) ||
           (!compact_code && ctors[c].nrules <= 2 && !(self_loop_elig && self_loop_elig[c]));
}
static const char *worker_inline_attr(int c, bool is_arg_worker) {
    if (hot_inline_proc(c)) return "RC_SMALL_INLINE ";
    if (is_arg_worker ? tiny_inline_worker(c) : small_inline_proc(c)) return "inline ";
    return "";
}
static void emit_box_zeros(FILE *o, int count) {
    for (int i = 0; i < count; i++) fputs(", (T *)0", o);
}
static void worker_name(char *name, size_t cap, int c, int ua, int pa, bool ret) {
    const char *suffix = ret ? "_u" : "";
    if (ua >= 0 && pa >= 0) snprintf(name,cap,"upap%d_%d_%d%s",c,ua,pa,suffix);
    else if (ua >= 0) snprintf(name,cap,"uap%d_%d%s",c,ua,suffix);
    else if (pa >= 0) snprintf(name,cap,"pap%d_%d%s",c,pa,suffix);
    else snprintf(name,cap,"up%d",c);
}
static void emit_unbox_proc(FILE *o, int c, bool ret_u, int ua_pos, int pa_pos) {
    int nop = native_op_of(c);
    int rma = ret_u ? sort_max_arity[ctors[c].sort] : 0;
    if (nop >= 0 && ret_u && ua_pos < 0 && pa_pos < 0 && comp_unbox_ret(nop)) {
        const Sx *x = native_ops[nop].comp;
        const char *kind = x->v[0]->s;
        if (!strcmp(kind, "tagged-le2")) {
            int dc = map_get(&ctor_map, x->v[1]->s), nd = map_get(&ctor_map, x->v[2]->s), ma = atoi(x->v[3]->s);
            fprintf(o, "\nstatic RC_BLOCK_INLINE RcBox%d up%d(T *a0) {\n"
                       "#ifdef RC_CHECK_NATIVE\n    return rc_unbox%d(p%d(a0));\n#else\n"
                       "    if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n"
                       "    const uint8_t *d_ = rc_sl_data(a0);\n    size_t n_ = rc_sl_length(a0);\n"
                       "    if (n_ < (size_t)%d) return (RcBox%d){%du", rma, c, rma, c, nop, ma, rma, nd);
            emit_box_zeros(o, rma);
            fprintf(o, "};\n    unsigned h_ = d_[0], tag_ = h_ >> 6, op_ = h_ & 0x3fu;\n"
                       "    static const uint8_t pl_[4] = {0, 1, 2, 4};\n    size_t p_ = pl_[tag_];\n"
                       "    if (n_ < 1u + p_) return (RcBox%d){%du", rma, nd);
            emit_box_zeros(o, rma);
            fprintf(o, "};\n    uint64_t v_ = 0;\n"
                       "    if (tag_ == 1u) v_ = (uint64_t)d_[1];\n"
                       "    else if (tag_ == 2u) v_ = (uint64_t)d_[1] | ((uint64_t)d_[2] << 8);\n"
                       "    else if (tag_ == 3u) v_ = (uint64_t)d_[1] | ((uint64_t)d_[2] << 8) | ((uint64_t)d_[3] << 16) | ((uint64_t)d_[4] << 24);\n"
                       "    return (RcBox%d){%du, rc_bn_from_u64(op_), rc_bn_from_u64(v_), rc_sl_drop(a0, 1u + p_)", rma, dc);
            emit_box_zeros(o, rma - 3);
            fputs("};\n#endif\n}\n", o);
            return;
        }
        if (!strcmp(kind, "bytes-span")) {
            int pc = map_get(&ctor_map, x->v[5]->s);
            fprintf(o, "\nstatic RC_BLOCK_INLINE RcBox%d up%d(T *a0) {\n"
                       "#ifdef RC_CHECK_NATIVE\n    return rc_unbox%d(p%d(a0));\n#else\n"
                       "    if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", rma, c, rma, c, nop);
            emit_mask_scan(o, x);
            fprintf(o, "    return (RcBox%d){%du, rc_sl_take(a0, i_), rc_sl_drop(a0, i_)", rma, pc);
            emit_box_zeros(o, rma - 2);
            fputs("};\n#endif\n}\n", o);
            return;
        }
        if (!strcmp(kind, "bytes-take")) {
            int tk = map_get(&ctor_map, x->v[1]->s), nd = map_get(&ctor_map, x->v[2]->s);
            bool bin = sorts[ctors[c].asort[0]].native == RC_REP_BINARY;
            fprintf(o, "\nstatic RC_BLOCK_INLINE RcBox%d up%d(T *a0, T *a1) {\n"
                       "#ifdef RC_CHECK_NATIVE\n    return rc_unbox%d(p%d(a0, a1));\n#else\n"
                       "    if (RC_TRACE_ON()) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", rma, c, rma, c, nop);
            if (bin)
                fprintf(o, "    uint64_t n_;\n    if (!rc_bn_to_u64(a0, &n_) || n_ > (uint64_t)rc_sl_length(a1)) return (RcBox%d){%du", rma, nd);
            else
                fprintf(o, "    uint64_t n_ = RC_IMM_VAL(a0);\n    if (n_ > (uint64_t)rc_sl_length(a1)) return (RcBox%d){%du", rma, nd);
            emit_box_zeros(o, rma);
            fprintf(o, "};\n    return (RcBox%d){%du, rc_sl_take(a1, (size_t)n_), rc_sl_drop(a1, (size_t)n_)", rma, tk);
            emit_box_zeros(o, rma - 2);
            fputs("};\n#endif\n}\n", o);
            return;
        }
    }
    cur_ret_unbox = ret_u;
    cur_ua_pos = ua_pos;
    cur_pa_pos = pa_pos;
    cur_self_loop = (ua_pos < 0 && self_loop_elig && self_loop_elig[c]);
    cur_self_loop_used = false;
    char *body = NULL; size_t blen = 0;
    FILE *b = open_memstream(&body, &blen);
    if (!b) die("out of memory");
    emit_rules_body_to(b, c);
    fclose(b);
    cur_self_loop = false;
    const char *inl = worker_inline_attr(c, ua_pos >= 0 || pa_pos >= 0);
    char name[48], type[24]="T *";
    if (ret_u) snprintf(type,sizeof type,"RcBox%d ",rma);
    worker_name(name,sizeof name,c,ua_pos,pa_pos,ret_u);
    cr_unboxed_procs++;
    fprintf(o,"\nstatic %s%s%s%s",inl,type,name,ctors[c].region ? "_rules" : "");
    emit_params_uapa(o, c, ua_pos, pa_pos);
    fputs(" {\n", o);
    const Ctor *k = &ctors[c];
    if (cur_self_loop_used) {
        fputs("head_:\n", o);
        for (int a = 0; a < k->arity; a++) {
            if (a == pa_pos) {
                int K = ctors[sort_prod_ctor[k->asort[a]]].arity;
                for (int i = 0; i < K; i++) fprintf(o, "    (void)a%d_k%d;\n", a, i);
            } else {
                fprintf(o, "    (void)a%d;\n", a);
            }
        }
    } else {
        for (int a = 0; a < k->arity; a++) {
            char id[24];
            if (a == ua_pos) {
                snprintf(id, sizeof id, "a%d_tag", a);
                if (!ident_in(body, id)) fprintf(o, "    (void)%s;\n", id);
                int ma = sort_max_arity[k->asort[a]];
                for (int i = 0; i < ma; i++) {
                    snprintf(id, sizeof id, "a%d_k%d", a, i);
                    if (!ident_in(body, id)) fprintf(o, "    (void)%s;\n", id);
                }
            } else if (a == pa_pos) {
                int K = ctors[sort_prod_ctor[k->asort[a]]].arity;
                for (int i = 0; i < K; i++) {
                    snprintf(id, sizeof id, "a%d_k%d", a, i);
                    if (!ident_in(body, id)) fprintf(o, "    (void)%s;\n", id);
                }
            } else {
                snprintf(id, sizeof id, "a%d", a);
                if (!ident_in(body, id)) fprintf(o, "    (void)%s;\n", id);
            }
        }
    }
    fputs(body, o);
    fputs("}\n", o);
    free(body);
    if (k->region) {
        /* a region, as the boxed procedure is (emit_proc): its rules run inside it under their own
         * mark; an unboxed value's fields are the roots of its end (an unboxed argument's fields are
         * older than the region) */
        if (ret_u) cr_region_unboxed_value++, cr_rooted++;
        if (ua_pos >= 0) cr_region_unboxed_arg++;
        fprintf(o, "static %s%s%s", inl,type,name);
        emit_params_uapa(o, c, ua_pos,pa_pos);
        fprintf(o, " {\n    RcRegion rg_ = rc_region_begin();\n    %sv_ = %s%s_rules(", type, n_tc > 0 ? "RC_TC_CALL(" : "", name);
        for (int a = 0; a < k->arity; a++) {
            if (a) fputs(", ", o);
            if (a == ua_pos) {
                fprintf(o, "a%d_tag", a);
                for (int i = 0; i < sort_max_arity[k->asort[a]]; i++) fprintf(o, ", a%d_k%d", a, i);
            } else fprintf(o, "a%d", a);
        }
        fputs(n_tc > 0 ? "));\n" : ");\n", o);
        /* a region with no value: the host's hook sees the call, an unboxed argument boxed for it */
        fprintf(o, "    if (%s && rc_no_value_hook) {\n", ret_u ? "v_.tag == 0xFFFFu" : "!v_");
        if (ua_pos >= 0) {
            int ma = sort_max_arity[k->asort[ua_pos]];
            fprintf(o, "        extern const uint8_t rc_ctor_arity[];\n        T *ak_[] = {");
            for (int i = 0; i < ma; i++) fprintf(o, "%sa%d_k%d", i ? ", " : "", ua_pos, i);
            fprintf(o, "};\n        T *ab_ = rc_ctor_arity[a%d_tag] ? RC_MKV_symbolic(a%d_tag, rc_ctor_arity[a%d_tag], ak_) : RC_NUL_symbolic(a%d_tag);\n",
                    ua_pos, ua_pos, ua_pos, ua_pos);
        }
        fputs("        T *na_[] = {", o);
        for (int a = 0; a < k->arity; a++) {
            if (a) fputs(", ", o);
            if (a == ua_pos) fputs("ab_", o); else fprintf(o, "a%d", a);
        }
        fprintf(o, "%s};\n        rc_no_value_hook(%d, %d, na_);\n    }\n", k->arity ? "" : "0", c, k->arity);
        if (ret_u) {
            fprintf(o,"    T *children[%d] = {",rma);
            for (int i=0;i<rma;i++) fprintf(o,"%sv_.k%d",i ? ", " : "",i);
            fprintf(o,"}; rc_region_end_roots(&rg_, children, %d);\n",rma);
            for (int i=0;i<rma;i++) fprintf(o,"    v_.k%d = children[%d];\n",i,i);
            fputs("    return v_;\n}\n",o);
        }
        else fputs("    return rc_region_end(&rg_, v_);\n}\n", o);
    }
    cur_ret_unbox = false;
    cur_ua_pos = -1;
    cur_pa_pos = -1;
}

void c_ident(char *out, size_t cap, const char *name) {
    size_t i = 0;
    for (const char *p = name; *p && i + 2 < cap; p++) out[i++] = isalnum((unsigned char)*p) ? *p : '_';
    out[i] = 0;
}


/* a C string literal of n bytes (octal escapes for everything but plain printable characters) */
static void c_bytes_literal(FILE *o, const char *b, int n) {
    fputc('"', o);
    for (int i = 0; i < n; i++) {
        unsigned char ch = (unsigned char)b[i];
        if (ch >= 32 && ch < 127 && ch != '"' && ch != '\\' && ch != '?') fputc(ch, o);
        else fprintf(o, "\\%03o", ch);
    }
    fputc('"', o);
}
static void c_int64(FILE *o, int64_t v) {
    if (v == INT64_MIN) fputs("(-INT64_C(9223372036854775807) - 1)", o);
    else fprintf(o, "INT64_C(%lld)", (long long)v);
}
/* the string literals of atoms sort s (plan_literals): the first and last of their constructors */
static int lit_lo_of(int s) { for (int c = 0; c < nctors; c++) if (ctors[c].sort == s && ctors[c].lit == LIT_STRING) return c; return -1; }
static int lit_hi_of(int s) { for (int c = nctors - 1; c >= 0; c--) if (ctors[c].sort == s && ctors[c].lit == LIT_STRING) return c; return -1; }
/* the hash a string's literal is found by (FNV-1a over its bytes), as the generated code computes it */
static uint64_t lit_hash(const char *b, int n) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (int i = 0; i < n; i++) h = (h ^ (unsigned char)b[i]) * UINT64_C(1099511628211);
    return h;
}
static uint32_t lit_slot(uint64_t h, unsigned d, uint32_t mask) { return (uint32_t)(h + (uint64_t)d * ((h >> 32) | 1u)) & mask; }
static int cmp_bucket_size(const void *a, const void *b) {
    const int *x = a, *y = b;
    return x[1] != y[1] ? y[1] - x[1] : x[0] - y[0];
}
/* Atoms sort s's string literals as data, and a string's literal found through a perfect hash:
 *   rc_lits<s>_<pad>[]  the literals of one padded size, each a static term (header, bytes);
 *   rc_lit_desc_<s>[]   per constructor (from the first literal's number): its size class plus one and its
 *                       index there, 0 for a constructor that is no string literal;
 *   rc_str_disp_<s>[], rc_str_slot_<s>[]  hash and displace: a string's hash h picks a bucket, the
 *                       bucket's displacement d its slot (h + d * (h / 2^32 | 1)) mod the table's size,
 *                       built so that every literal has a slot of its own; the slot names the one literal
 *                       the string can be, compared in full.
 * Lengths no literal has are refused first (a bit per length), so a long string is not hashed. */
static void emit_atoms_literals(FILE *o, int s) {
    plan_literals();
    int sc = sorts[s].rp[1], lo = lit_lo_of(s), hi = lit_hi_of(s);
    if (lo < 0) { fprintf(o, "static inline uint16_t rc_string_tag_%d(T *x) { (void)x; return %d; }\n", s, sc); return; }
    /* the arrays, one per padded size */
    int npads = 0, pads[1024], maxlen = 0;
    for (int pad = 8; pad < 8 * 1024; pad += 8) {
        bool any = false;
        for (int c = lo; c <= hi && !any; c++) if (ctors[c].sort == s && ctors[c].lit == LIT_STRING && lit_pad[c] == pad) any = true;
        if (!any) continue;
        pads[npads++] = pad;
        fprintf(o, "static _Alignas(8) struct { TH h; uint8_t b[%d]; } rc_lits%d_%d[] = {\n", pad, s, pad);
        for (int c = lo; c <= hi; c++) {
            if (ctors[c].sort != s || ctors[c].lit != LIT_STRING || lit_pad[c] != pad) continue;
            fprintf(o, "    {{%d, RC_SPACE_STATIC, RC_FLAG_BYTES, %d}, ", sc, ctors[c].slen);
            c_bytes_literal(o, ctors[c].sval, ctors[c].slen);
            fputs("},\n", o);
            if (ctors[c].slen > maxlen) maxlen = ctors[c].slen;
        }
        fputs("};\n", o);
    }
    if (npads > 4095) die("too many sizes of string literals");
    fprintf(o, "static T *const rc_lit_base_%d[] = {", s);
    for (int i = 0; i < npads; i++) fprintf(o, "%s(T *)(void *)rc_lits%d_%d", i ? ", " : "", s, pads[i]);
    fprintf(o, "};\nstatic const uint16_t rc_lit_size_%d[] = {", s);
    for (int i = 0; i < npads; i++) fprintf(o, "%s%d", i ? ", " : "", 8 + pads[i]);
    fprintf(o, "};\nstatic const uint32_t rc_lit_desc_%d[] = {", s);
    for (int c = lo; c <= hi; c++) {
        uint32_t d = 0;
        if (ctors[c].sort == s && ctors[c].lit == LIT_STRING) {
            int ci = 0;
            while (pads[ci] != lit_pad[c]) ci++;
            if (lit_idx[c] >= (1 << 20)) die("too many string literals of one size");
            d = (uint32_t)(ci + 1) << 20 | (uint32_t)lit_idx[c];
        }
        fprintf(o, "%s%u", c == lo ? "\n    " : (c - lo) % 16 ? "," : ",\n    ", d);
    }
    fprintf(o, "\n};\nstatic inline T *rc_lit_term_%d(int c) {\n    uint32_t d_ = rc_lit_desc_%d[c - %d];\n"
               "    return (T *)(void *)((char *)rc_lit_base_%d[(d_ >> 20) - 1] + (size_t)(d_ & 0xFFFFFu) * rc_lit_size_%d[(d_ >> 20) - 1]);\n}\n",
            s, s, lo, s, s);
    /* the perfect hash: literals with the bytes of an earlier one are that one (the first is found) */
    int n = 0, *key = xmalloc((size_t)(hi - lo + 1) * sizeof(int));
    for (int c = lo; c <= hi; c++) {
        if (ctors[c].sort != s || ctors[c].lit != LIT_STRING) continue;
        bool dup = false;
        for (int i = 0; i < n && !dup; i++)
            dup = ctors[key[i]].slen == ctors[c].slen && !memcmp(ctors[key[i]].sval, ctors[c].sval, (size_t)ctors[c].slen);
        if (!dup) key[n++] = c;
    }
    uint64_t *h = xmalloc((size_t)n * sizeof(uint64_t));
    for (int i = 0; i < n; i++) h[i] = lit_hash(ctors[key[i]].sval, ctors[key[i]].slen);
    uint32_t nb = 1, m = 1;
    while (nb < (uint32_t)(n + 3) / 4) nb *= 2;
    while (m < (uint32_t)n + (uint32_t)n / 4 + 1) m *= 2;
    uint16_t *disp = NULL; int *slot = NULL;
    for (bool built = false; !built;) {
        if (m > (1u << 24)) die("no perfect hash for the string literals of %s", sorts[s].name);
        free(disp); free(slot);
        disp = xcalloc(nb, sizeof(uint16_t));
        slot = xmalloc((size_t)m * sizeof(int));
        for (uint32_t i = 0; i < m; i++) slot[i] = -1;
        int (*bk)[2] = xcalloc(nb, sizeof *bk);
        for (uint32_t b = 0; b < nb; b++) bk[b][0] = (int)b;
        for (int i = 0; i < n; i++) bk[(h[i] >> 48) & (nb - 1)][1]++;
        qsort(bk, nb, sizeof *bk, cmp_bucket_size);
        built = true;
        uint32_t tried[64];
        for (uint32_t bi = 0; bi < nb && built && bk[bi][1] > 0; bi++) {
            uint32_t b = (uint32_t)bk[bi][0];
            if (bk[bi][1] > 64) { built = false; break; }
            int mem[64], nm = 0;
            for (int i = 0; i < n && nm < 64; i++) if (((h[i] >> 48) & (nb - 1)) == b) mem[nm++] = i;
            bool placed = false;
            for (unsigned d = 0; d < 65536 && !placed; d++) {
                placed = true;
                for (int q = 0; q < nm && placed; q++) {
                    tried[q] = lit_slot(h[mem[q]], d, m - 1);
                    if (slot[tried[q]] >= 0) placed = false;
                    for (int r = 0; r < q && placed; r++) if (tried[r] == tried[q]) placed = false;
                }
                if (placed) { disp[b] = (uint16_t)d; for (int q = 0; q < nm; q++) slot[tried[q]] = key[mem[q]]; }
            }
            if (!placed) built = false;
        }
        free(bk);
        if (!built) { m *= 2; nb *= 2; }
    }
    for (int i = 0; i < n; i++)   /* every literal at its own slot */
        if (slot[lit_slot(h[i], disp[(h[i] >> 48) & (nb - 1)], m - 1)] != key[i]) die("the perfect hash of the string literals of %s misplaces %s", sorts[s].name, ctors[key[i]].name);
    fprintf(o, "static const uint16_t rc_str_disp_%d[%u] = {", s, nb);
    for (uint32_t i = 0; i < nb; i++) fprintf(o, "%s%u", !i ? "\n    " : i % 24 ? "," : ",\n    ", disp[i]);
    fprintf(o, "\n};\nstatic const uint16_t rc_str_slot_%d[%u] = {", s, m);
    for (uint32_t i = 0; i < m; i++) fprintf(o, "%s%d", !i ? "\n    " : i % 24 ? "," : ",\n    ", slot[i] < 0 ? 0 : slot[i]);
    fputs("\n};\n", o);
    /* the lengths literals have */
    fprintf(o, "static const uint8_t rc_str_lens_%d[%d] = {", s, maxlen / 8 + 1);
    for (int w = 0; w <= maxlen / 8; w++) {
        unsigned bits = 0;
        for (int i = 0; i < n; i++) if (ctors[key[i]].slen / 8 == w) bits |= 1u << (ctors[key[i]].slen % 8);
        fprintf(o, "%s%u", w ? "," : "", bits);
    }
    fputs("};\n", o);
    fprintf(o, "static inline uint16_t rc_string_tag_%d(T *x) {\n"
               "    const uint8_t *b_ = rc_bytes(x);\n"
               "    uint32_t n_ = x->n;\n"
               "    if (n_ > %d || !(rc_str_lens_%d[n_ >> 3] >> (n_ & 7) & 1u)) return %d;\n"
               "    uint64_t h_ = UINT64_C(14695981039346656037);\n"
               "    for (uint32_t i_ = 0; i_ < n_; i_++) h_ = (h_ ^ b_[i_]) * UINT64_C(1099511628211);\n"
               "    uint16_t c_ = rc_str_slot_%d[(uint32_t)(h_ + (uint64_t)rc_str_disp_%d[(h_ >> 48) & %uu] * ((h_ >> 32) | 1u)) & %uu];\n"
               "    if (c_) { const T *l_ = rc_lit_term_%d(c_); if (l_->n == n_ && !memcmp(rc_bytes(l_), b_, n_)) return c_; }\n"
               "    return %d;\n}\n", s, maxlen, s, sc, s, s, nb - 1, m - 1, s, sc);
    free(key); free(h); free(disp); free(slot);
}
/* the views of an atoms sort (rc_atoms.h): an integer is read as its literal's constructor, or INT; a
 * string as its literal's, or STRING; a byte string tagged SYMBOL or a heap term by its tag */
static void emit_atoms_views(FILE *o, int s) {
    const char *nm = sorts[s].repname;
    int ic = sorts[s].rp[0], sc = sorts[s].rp[1];
    fprintf(o, "/* %s: MeTTa atoms (rc_atoms.h); %s, %s, %s and %s stand for the other integers, strings, symbols and expressions */\n",
            sorts[s].name, ctors[ic].name, ctors[sc].name, ctors[sorts[s].rp[2]].name, ctors[sorts[s].rp[3]].name);
    fprintf(o, "static inline uint16_t rc_int_tag_%d(int64_t v) {\n    switch (v) {\n", s);
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].sort != s || ctors[c].lit != LIT_INT) continue;
        fputs("    case ", o); c_int64(o, ctors[c].ival); fprintf(o, ": return %d;\n", c);
    }
    fprintf(o, "    default: return %d;\n    }\n}\n", ic);
    emit_atoms_literals(o, s);
    /* a term's constructor: in line for a heap term of children (an application, an expression; the
     * empty expression its literal's, when the sort has one), the rest (byte strings, immediates,
     * cursors) out of line */
    int empty = -1;
    for (int c = 0; c < nctors; c++) if (ctors[c].sort == s && ctors[c].lit == LIT_EMPTY) empty = c;
    fprintf(o, "static uint16_t rc_tag_rest_%d(T *x) {\n"
               "    if (((uintptr_t)x & 7u) == 0u) {\n"
               "        int64_t v_;\n"
               "        if (x->flags & RC_FLAG_ATOM_SUBTYPE) return x->tag;\n"
               "        if (x->tag == %d) return rc_string_tag_%d(x);\n"
               "        if (rc_atoms_int_of(x, %d, &v_)) return rc_int_tag_%d(v_);\n"
               "        return x->tag;\n"
               "    }\n", s, sc, s, ic, s);
    if (sorts[s].source) fprintf(o, "    if (rc_atoms_is_cursor(x)) return %d;\n", sorts[s].src[0]);
    fprintf(o, "    return rc_int_tag_%d(RC_ATOMS_INT(x));\n}\n", s);
    fprintf(o, "static inline __attribute__((always_inline)) uint16_t RC_TAG_%s(T *x) {\n"
               "    if (((uintptr_t)x & 7u) == 0u && !(x->flags & RC_FLAG_BYTES))\n", nm);
    if (empty >= 0) fprintf(o, "        return x->tag == %d && x->n == 0u ? %d : x->tag;\n", sorts[s].rp[3], empty);
    else fputs("        return x->tag;\n", o);
    fprintf(o, "    return rc_tag_rest_%d(x);\n}\n", s);
    if (sorts[s].source)
        fprintf(o, "static inline T *RC_KID_%s(T *x, int i) {\n"
                   "    if (rc_atoms_is_cursor(x)) return i ? rc_atoms_cursor_tail(x) : rc_atoms_cursor_head(x);\n"
                   "    return x->k[i];\n}\n", nm);
    else fprintf(o, "#define RC_KID_%s(x, i) ((x)->k[(i)])\n", nm);
    /* a nullary constructor by number: a string literal from its table, an integer's or the empty
     * expression's by its case, any other the constructor's static header */
    fprintf(o, "static inline T *RC_NUL_%s(int c) {\n", nm);
    if (lit_hi_of(s) >= 0) fprintf(o, "    if (c >= %d && c <= %d && rc_lit_desc_%d[c - %d]) return rc_lit_term_%d(c);\n", lit_lo_of(s), lit_hi_of(s), s, lit_lo_of(s), s);
    fputs("    switch (c) {\n", o);
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].sort != s) continue;
        if (ctors[c].lit == LIT_INT) { fprintf(o, "    case %d: return rc_atoms_int(%d, ", c, ic); c_int64(o, ctors[c].ival); fputs(");\n", o); }
        else if (ctors[c].lit == LIT_EMPTY) fprintf(o, "    case %d: return RC_NUL_symbolic(%d);\n", c, sorts[s].rp[3]);
    }
    fputs("    default: return RC_NUL_symbolic(c);\n    }\n}\n", o);
    for (int n = 1; n <= 16; n++) {
        fprintf(o, "#define RC_MK%d_%s(c", n, nm);
        for (int i = 0; i < n; i++) fprintf(o, ", x%d", i);
        fprintf(o, ") rc_mk%d((c)", n);
        for (int i = 0; i < n; i++) fprintf(o, ", (x%d)", i);
        fputs(")\n", o);
    }
    fprintf(o, "#define RC_MKV_%s(c, n, k) rc_mkv((c), (n), (k))\n", nm);
}
/* a test row's glue: the component on the query's arguments (rc_atoms.h) */
static void emit_test_glue(FILE *o) {
    for (int i = 0; i < ntest_rows; i++) {
        const TestRow *t = &test_rows[i];
        int ic = sorts[t->sort].rp[0];
        int symc = sorts[t->sort].rp[2];
        int exprc = sorts[t->sort].rp[3];
        fprintf(o, "\n/* test %s: %s answered by %s */\nstatic inline bool rc_test_%d(T *a0%s) {\n", t->name, t->relation, test_kind_name[t->kind],
                i, t->arity == 2 ? ", T *a1" : "");
        switch (t->kind) {
        case TEST_EQUAL: fputs("    return rc_atoms_eq_inline(a0, a1);\n", o); break;
        case TEST_DIFFERENT: fputs("    return !rc_atoms_eq_inline(a0, a1);\n", o); break;
        case TEST_HEAD_APART:
            fprintf(o, "    return rc_atoms_head_apart(a0, a1, rc_names, rc_ctor_name_off, %d, %d);\n", symc, exprc);
            break;
        case TEST_CTOR_DIFFERENT: {
            char view[220]; const char *rep=view_rep(t->sort,view,sizeof view);
            fprintf(o, "    return RC_TAG_%s(a0) != RC_TAG_%s(a1);\n}\n", rep, rep);
            /* against a constructor's skeleton (tag_test_value): the tag compared with the constructor */
            fprintf(o, "static inline bool rc_test_%d_tag(T *a0, int c) {\n    return RC_TAG_%s(a0) != c;\n", i, rep);
            break;
        }
        case TEST_SCALAR: case TEST_NON_SCALAR:
            fprintf(o, "    int64_t x_;\n    if (!rc_atoms_int_of(a0, %d, &x_)) return false;\n"
                       "    bool s_ = (x_ >= 0 && x_ < 0xD800) || (x_ > 0xDFFF && x_ <= 0x10FFFF);\n    return %ss_;\n", ic, t->kind == TEST_SCALAR ? "" : "!");
            break;
        default: {
            const char *cmp = t->kind == TEST_INT_LESS ? "x_ < y_" : t->kind == TEST_INT_NOT_LESS ? "y_ <= x_"
                            : t->kind == TEST_INT_GAP ? "x_ < INT64_MAX && x_ + 1 < y_" : "x_ == INT64_MAX || y_ <= x_ + 1";
            fprintf(o, "    int64_t x_, y_;\n    return rc_atoms_int_of(a0, %d, &x_) && rc_atoms_int_of(a1, %d, &y_) && (%s);\n", ic, ic, cmp);
        }
        }
        fputs("}\n", o);
    }
}

void emit_views(FILE *o) {
    /* the generic components (their headers state the contracts) */
    fprintf(o, "#include \"%src_intern.h\"\n#include \"%src_bytes.h\"\n#include \"%src_nat.h\"\n#include \"%src_order.h\"\n"
               "#include \"%src_memo.h\"\n#include \"%src_set.h\"\n#include \"%src_table.h\"\n",
            component_prefix, component_prefix, component_prefix, component_prefix, component_prefix, component_prefix, component_prefix);
    bool any_bn = false, any_sl = false;
    for (int s = 0; s < nsorts; s++) {
        if (sorts[s].native == RC_REP_BINARY) any_bn = true;
        if (sorts[s].native == RC_REP_SLICES) any_sl = any_bn = true;
    }
    if (any_bn) fprintf(o, "#include \"%src_bignat.h\"\n", component_prefix);
    if (any_sl) fprintf(o, "#include \"%src_slices.h\"\n", component_prefix);
    for (int s = 0; s < nsorts; s++) if (sorts[s].native == RC_REP_ATOMS) fprintf(o, "#include \"%src_atoms.h\"\n", component_prefix);
    for (int s = 0; s < nsorts; s++) if (sorts[s].native == RC_REP_SYMMAP) fprintf(o, "#include \"%src_symmap.h\"\n", component_prefix);
    for (int s = 0; s < nsorts; s++) {
        int rep = sorts[s].native;
        if (rep == RC_REP_RECORDS) {
            /* the host's records: rc_record_count of them now; rc_record_more(i) asks the host for record
             * i (it may read on) and says whether it exists */
            fprintf(o, "/* %s: the record cursor; an immediate index into the host's records, viewed as %s / %s */\n",
                    sorts[s].name, ctors[rep_ctor[rep][0]].name, ctors[rep_ctor[rep][1]].name);
            fprintf(o, "extern uint64_t rc_record_count;\nbool rc_record_more(uint64_t i);\nT *rc_record_term(uint64_t i);\n");
            fprintf(o, "static inline uint16_t RC_TAG_records(T *x) {\n"
                       "    uint64_t i = RC_IMM_VAL(x);\n"
                       "    return i < rc_record_count || rc_record_more(i) ? %d : %d;\n}\n",
                    rep_ctor[rep][1], rep_ctor[rep][0]);
            fprintf(o, "static inline T *RC_KID_records(T *x, int i) { uint64_t v = RC_IMM_VAL(x); return i == 0 ? rc_record_term(v) : RC_IMM(v + 1); }\n");
        } else if (rep == RC_REP_PROMISE) {
            fprintf(o, "/* %s: symbolic terms or the host's promises of them (rc_rt.h: RC_TAG_promise, rc_promise_hook) */\n", sorts[s].name);
        } else if (rep == RC_REP_NAT) {
            int z = rep_ctor[rep][0], b0 = rep_ctor[rep][1], b1 = rep_ctor[rep][2];
            fprintf(o, "/* %s: native naturals (immediates), viewed as %s / %s n (2n, n > 0) / %s n (2n+1) */\n",
                    sorts[s].name, ctors[z].name, ctors[b0].name, ctors[b1].name);
            fprintf(o, "static inline uint16_t RC_TAG_nat(T *x) { uint64_t v = RC_IMM_VAL(x); return v == 0 ? %d : (v & 1u) ? %d : %d; }\n", z, b1, b0);
            fprintf(o, "static inline T *RC_KID_nat(T *x, int i) { (void)i; return RC_IMM(RC_IMM_VAL(x) >> 1); }\n");
            fprintf(o, "#define RC_NUL_nat(c) RC_IMM(0)\n");
            fprintf(o, "static inline T *RC_MK1_nat(uint16_t c, T *m) {\n"
                       "    uint64_t v = RC_IMM_VAL(m);\n"
                       "    if (v > (UINT64_MAX >> 3)) rc_refinement_fail(\"natural too large for an immediate\");\n"
                       "    if (c == %d) { if (v == 0) rc_refinement_fail(\"%s of zero is not a canonical numeral\"); return RC_IMM(2 * v); }\n"
                       "    return RC_IMM(2 * v + 1);\n}\n", b0, ctors[b0].name);
        } else if (rep == RC_REP_WORD) {
            const char *nm = sorts[s].repname;
            int wc = sorts[s].rp[0], b0 = sorts[s].rp[1], b1 = sorts[s].rp[2], w = sorts[s].width;
            fprintf(o, "/* %s: words of %d bits as immediates, viewed as %s with the most significant bit first (%s 0, %s 1) */\n",
                    sorts[s].name, w, ctors[wc].name, ctors[b0].name, ctors[b1].name);
            fprintf(o, "static inline uint16_t RC_TAG_%s(T *x) { (void)x; return %d; }\n", nm, wc);
            fprintf(o, "static inline T *RC_KID_%s(T *x, int i) { return (RC_IMM_VAL(x) >> (%d - i)) & 1u ? RC_NUL_symbolic(%d) : RC_NUL_symbolic(%d); }\n",
                    nm, w - 1, b1, b0);
            /* a bit is one of the two static nullary terms: compared as a pointer (no load) */
            fprintf(o, "static inline uint64_t RC_BIT_%s(T *b) { return b == RC_NUL_symbolic(%d); }\n", nm, b1);
            fprintf(o, "static inline T *RC_MKV_%s(uint16_t c, uint32_t n, T *const *k) {\n"
                       "    (void)c;\n    uint64_t v = 0;\n    for (uint32_t i = 0; i < n; i++) v = (v << 1) | RC_BIT_%s(k[i]);\n    return RC_IMM(v);\n}\n", nm, nm);
            if (w <= 8) {
                fprintf(o, "static inline T *RC_MK%d_%s(uint16_t c", w, nm);
                for (int i = 0; i < w; i++) fprintf(o, ", T *k%d", i);
                fputs(") {\n    T *k[] = {", o);
                for (int i = 0; i < w; i++) fprintf(o, "%sk%d", i ? ", " : "", i);
                fprintf(o, "};\n    return RC_MKV_%s(c, %d, k);\n}\n", nm, w);
            }
        } else if (rep == RC_REP_BINARY) {
            const char *nm = sorts[s].repname;
            int z = sorts[s].rp[0], nb = sorts[s].rp[1], b0 = sorts[s].rp[2], b1 = sorts[s].rp[3];
            fprintf(o, "/* %s: natural numbers of any size (rc_bignat.h), viewed as %s / %s (n mod 2) (n div 2) (%s 0, %s 1) */\n",
                    sorts[s].name, ctors[z].name, ctors[nb].name, ctors[b0].name, ctors[b1].name);
            fprintf(o, "static inline uint16_t RC_TAG_%s(T *x) { return rc_bn_is_zero(x) ? %d : %d; }\n", nm, z, nb);
            fprintf(o, "static inline T *RC_KID_%s(T *x, int i) { return i == 0 ? (rc_bn_low_bit(x) ? RC_NUL_symbolic(%d) : RC_NUL_symbolic(%d)) : rc_bn_shr1(x); }\n",
                    nm, b1, b0);
            fprintf(o, "#define RC_NUL_%s(c) RC_IMM(0)\n", nm);
            fprintf(o, "static inline T *RC_MK2_%s(uint16_t c, T *b, T *n) {\n"
                       "    (void)c;\n    unsigned bit = b == RC_NUL_symbolic(%d);\n"
                       "    if (!bit && rc_bn_is_zero(n)) rc_refinement_fail(\"%s %s %s is not a canonical numeral\");\n"
                       "    return rc_bn_shl1_or(n, bit);\n}\n", nm, b1, ctors[nb].name, ctors[b0].name, ctors[z].name);
        } else if (rep == RC_REP_ATOMS) {
            emit_atoms_views(o, s);
        } else if (rep == RC_REP_SLICES) {
            const char *nm = sorts[s].repname;
            int nl = sorts[s].rp[0], cs = sorts[s].rp[1];
            fprintf(o, "/* %s: byte strings as slices of the run's input or interned strings (rc_slices.h), viewed as %s / %s byte rest */\n",
                    sorts[s].name, ctors[nl].name, ctors[cs].name);
            fprintf(o, "static inline uint16_t RC_TAG_%s(T *x) { return rc_sl_empty(x) ? %d : %d; }\n", nm, nl, cs);
            fprintf(o, "static inline T *RC_KID_%s(T *x, int i) { return i == 0 ? RC_IMM(rc_sl_first(x)) : rc_sl_rest(x); }\n", nm);
            fprintf(o, "#define RC_NUL_%s(c) RC_IMM(0)\n", nm);
            fprintf(o, "static inline T *RC_MK2_%s(uint16_t c, T *b, T *s) { (void)c; return rc_sl_cons((unsigned)RC_IMM_VAL(b), s); }\n", nm);
        } else if (rep == RC_REP_INTERN) {
            char id[200];
            c_ident(id, sizeof id, sorts[s].name);
            fprintf(o,
                    "/* %s: interned sort; a kernel host may define RC_HOST_VIEW_%s to read/build native nodes directly */\n"
                    "#ifndef RC_HOST_VIEW_%s\n"
                    "#define RC_TAG_s_%s(x) RC_TAG_intern(x)\n"
                    "#define RC_KID_s_%s(x, i) RC_KID_intern((x), (i))\n"
                    "#define RC_NUL_s_%s(c) RC_NUL_intern(c)\n"
                    "#define RC_MK1_s_%s(c, a) RC_MK1_intern((c), (a))\n"
                    "#define RC_MK2_s_%s(c, a, b) RC_MK2_intern((c), (a), (b))\n"
                    "#define RC_MK3_s_%s(c, a, b, d) RC_MK3_intern((c), (a), (b), (d))\n"
                    "#define RC_MK4_s_%s(c, a, b, d, e) RC_MK4_intern((c), (a), (b), (d), (e))\n"
                    "#define RC_MK5_s_%s(c, a, b, d, e, f) RC_MK5_intern((c), (a), (b), (d), (e), (f))\n"
                    "#define RC_MK6_s_%s(c, a, b, d, e, f, g) RC_MK6_intern((c), (a), (b), (d), (e), (f), (g))\n"
                    "#define RC_SLOT_s_%s(x, i) rc_intern_slot((x), (i))\n"
                    "#define RC_LAW_HAS_s_%s(x, b) rc_intern_law_has((x), (b))\n"
                    "#define RC_LAW_SET_s_%s(x, b) rc_intern_law_set((x), (b))\n"
                    "#define RC_WORTHY_s_%s(x, h) rc_intern_memo_worthy((x), (h))\n"
                    "#define RC_DIAG_s_%s(x) rc_intern_is_diag(x)\n"
                    "#define RC_EQ_s_%s(a, b) ((a) == (b))\n"
                    "#endif\n"
                    "#ifndef RC_SLOT_GET_s_%s\n"
                    "#define RC_SLOT_GET_s_%s(x, i) (*RC_SLOT_s_%s((x), (i)))\n"
                    "#define RC_SLOT_SET_s_%s(x, i, v) (*RC_SLOT_s_%s((x), (i)) = (v))\n"
                    "#endif\n",
                    sorts[s].name, id, id,
                    id, id, id, id, id, id, id, id, id,
                    id, id, id, id, id, id,
                    id, id, id, id, id);
        } else if (rep == RC_REP_BYTES) {
            char id[200];
            c_ident(id, sizeof id, sorts[s].name);
            fprintf(o,
                    "/* %s: interned byte-string sort; a kernel host may define RC_HOST_VIEW_%s to bind native names directly */\n"
                    "#ifndef RC_HOST_VIEW_%s\n"
                    "#define RC_TAG_s_%s(x) RC_TAG_bytes(x)\n"
                    "#define RC_KID_s_%s(x, i) RC_KID_bytes((x), (i))\n"
                    "#define RC_NUL_s_%s(c) RC_NUL_bytes(c)\n"
                    "#define RC_MK2_s_%s(c, b, s) RC_MK2_bytes((c), (b), (s))\n"
                    "#define RC_BYTES_PTR_s_%s(x) rc_ibytes(x)\n"
                    "#define RC_BYTES_LEN_s_%s(x) rc_ibytes_len(x)\n"
                    "#define RC_BYTES_MK_s_%s(p, n) rc_intern_bytes((p), (n))\n"
                    "#define RC_BYTES_CMP_s_%s(a, b) rc_bytes_cmp((a), (b))\n"
                    "#define RC_BYTES_SNOC_s_%s(a, s, n) rc_bytes_snoc((a), (s), (n))\n"
                    "#define RC_EQ_s_%s(a, b) ((a) == (b))\n"
                    "#endif\n",
                    sorts[s].name, id, id,
                    id, id, id, id, id, id, id, id, id, id);
        } else if (rep == RC_REP_UNARY) {
            int z = rep_ctor[rep][0], su = rep_ctor[rep][1];
            fprintf(o, "/* %s: native naturals (immediates), viewed as %s / %s n (n + 1) */\n", sorts[s].name, ctors[z].name, ctors[su].name);
            fprintf(o, "static inline uint16_t RC_TAG_unary(T *x) { return RC_IMM_VAL(x) == 0 ? %d : %d; }\n", z, su);
            fprintf(o, "static inline T *RC_KID_unary(T *x, int i) { (void)i; return RC_IMM(RC_IMM_VAL(x) - 1); }\n");
            fprintf(o, "#define RC_NUL_unary(c) RC_IMM(0)\n");
            fprintf(o, "static inline T *RC_MK1_unary(uint16_t c, T *m) {\n"
                       "    (void)c;\n"
                       "    uint64_t v = RC_IMM_VAL(m);\n"
                       "    if (v >= (UINT64_MAX >> 3)) rc_refinement_fail(\"natural too large for an immediate\");\n"
                       "    return RC_IMM(v + 1);\n}\n");
        }
    }
}

/* whether the host enters judgment c by number (rc_call through the entry table): a module that
 * states its entries (Entry rows) is entered at those, and at what the runtime enters by number
 * besides: the safepoint, the pending wrappers, the native operations and laws.  Every other judgment
 * is called from its callers only, so the C compiler may make it part of them; one no caller reaches
 * is dropped */
static bool *entered;   /* per constructor, made once number_trmc has run */
static bool entered_by_host(int c) {
    if (!entered) {
        entered = xcalloc((size_t)(nctors ? nctors : 1), sizeof(bool));
        for (int k = 0; k < nctors; k++)
            entered[k] = !entry_judgment || entry_judgment[k] || k == safepoint_ctor || native_op_of(k) >= 0 || law_of(k) >= 0;
        for (int i = 0; trmc_w && i < nrules; i++) if (trmc_w[i] >= 0) entered[trmc_w[i]] = true;
    }
    return entered[c];
}

/* The judgments written as blocks of their callers: one called at one place only (one premise of one
 * rule), deterministic, not recursive, entered by no one else (not by the host, not a block's or a law's
 * or a native operation's, not a memo's, a region's or a constant's, not the safepoint and calling it
 * nowhere), whose code is plain (no unboxed variant, no rules tried in turn, no pending wrappers, no
 * collection at its tail calls), called by a plain call from a rule alone at its leaf of a caller written
 * once (no unboxed variant, not nondet, not a native operation's check).  A recursive caller keeps its
 * frame per level small: a judgment it calls is written into it only if it keeps nothing across a call
 * (every call of its rules is the rule's last), and is otherwise a procedure the C compiler does not
 * inline (frame_noinline) */
static int n_blocks, n_frame_noinline, n_shared_noinline;
static void plan_blocks(void) {
    int N = nctors ? nctors : 1;
    block_site = xmalloc((size_t)N * sizeof(int));
    frame_noinline = xcalloc((size_t)N, 1);
    int *calls = xcalloc((size_t)N, sizeof(int)), *site = xmalloc((size_t)N * sizeof(int));
    bool *plain = xcalloc((size_t)N, 1), *keeps = xcalloc((size_t)N, 1), *alone = xcalloc((size_t)(nrules ? nrules : 1), 1),
         *tried = xcalloc((size_t)(nrules ? nrules : 1), 1);   /* the rules a leaf tries with others: written there too */
    bool *trialj = xcalloc((size_t)N, 1), *glue = xcalloc((size_t)N, 1);
    bool *seen = xcalloc((size_t)(nnodes ? nnodes : 1), 1);
    int *order = xmalloc((size_t)(nnodes ? nnodes : 1) * sizeof(int));
    for (int c = 0; c < N; c++) block_site[c] = site[c] = -1;
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined || ctors[c].nondet || native_op_of(c) >= 0) continue;
        int no = 0;
        memset(seen, 0, (size_t)nnodes);
        dag_reach(ctors[c].dag_root, seen, order, &no);
        for (int i = 0; i < no; i++) {
            const Node *x = &nodes[order[i]];
            if (x->kind != N_LEAF) continue;
            if (x->ncand == 1) { alone[x->rule] = true; continue; }
            trialj[c] = true;
            for (int q = 0; q < x->ncand; q++) tried[x->cand[q]] = true;
        }
    }
    for (int i = 0; i < nnative_ops; i++)
        if (native_ops[i].comp && native_ops[i].comp->n > 1 && native_ops[i].comp->v[1]->s) {
            int cc = map_get(&ctor_map, native_ops[i].comp->v[1]->s);
            if (cc >= 0) glue[cc] = true;
        }
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        for (int j = 0; j < r->np; j++) {
            if (r->p[j].relation) continue;
            int J = r->p[j].src->ctor;
            if (J < 0 || J >= nctors) continue;
            calls[J]++;
            site[J] = r->id * 512 + j;
            if (!(j == r->np - 1 && r->tail)) keeps[r->head] = true;
            if (J == safepoint_ctor) keeps[r->head] = glue[r->head] = true;   /* calls the safepoint: never a block */
        }
        if (trmc_w && trmc_w[i] >= 0) glue[r->head] = true;
    }
    for (int J = 0; J < nctors; J++) {
        const Ctor *k = &ctors[J];
        if (!k->defined || calls[J] != 1 || entered_by_host(J) || k->nondet || k->memo || k->region || k->recursive ||
            J == safepoint_ctor || law_of(J) >= 0 || native_op_of(J) >= 0 || (cache_constants && k->arity == 0) || glue[J] ||
            (need_u && need_u[J]) || (need_ua && need_ua[J]) || (need_uau && need_uau[J]) || (need_pa && need_pa[J]) || (need_pau && need_pau[J]) || (peel_elig && peel_elig[J]) || (may_pend && may_pend[J]) ||
            trialj[J] || site[J] < 0)
            continue;
        const Rule *r = &rules[site[J] / 512];
        int j = site[J] % 512, C = r->head;
        if (j >= 511 || !alone[r->id] || tried[r->id] || ctors[C].nondet || native_op_of(C) >= 0 || (need_u && need_u[C]) || (need_ua && need_ua[C]) ||
            (need_uau && need_uau[C]) || (need_pa && need_pa[C]) || (need_pau && need_pau[C]) || (peel_elig && peel_elig[C]) || (trmc_w && trmc_w[r->id] >= 0 && j >= r->np - 2))
            continue;
        plain[J] = true;
    }
    /* a recursive caller: only a judgment that keeps nothing across a call, and the judgments written into it
     * (a block's own blocks are its caller's) */
    for (int J = 0; J < nctors; J++) {
        if (!plain[J]) continue;
        int C = rules[site[J] / 512].head;
        while (plain[C] && C != J) C = rules[site[C] / 512].head;   /* the procedure the block ends up in */
        const Rule *sr = &rules[site[J] / 512];
        bool marked = !(site[J] % 512 == sr->np - 1 && sr->tail) && tc_marks(sr->head, J);
        if (ctors[C].recursive && (keeps[J] || marked)) { plain[J] = false; frame_noinline[J] = true; n_frame_noinline++; continue; }
        block_site[J] = site[J];
        n_blocks++;
    }
    /* A judgment of one rule that does work of its own (a call, or a construction it allocates), called at
     * several places, is one procedure they call: a copy at each place costs its rule's instrumentation and
     * its work there, where a call costs the call (the C compiler, judging each place alone, copies a small
     * one into every caller).  A judgment of several rules, one called once or one doing no work (a field
     * read, a constant) is left to the C compiler. */
    shared_noinline = xcalloc((size_t)N, 1);
    for (int J = 0; J < nctors; J++) {
        const Ctor *k = &ctors[J];
        if (!k->defined || k->nrules != 1 || calls[J] < 2 || block_site[J] >= 0 || frame_noinline[J] || k->recursive ||
            k->nondet || k->memo || k->region || J == safepoint_ctor || law_of(J) >= 0 || native_op_of(J) >= 0 ||
            (need_u && need_u[J]) || (need_ua && need_ua[J]) || (need_uau && need_uau[J]) || (need_pa && need_pa[J]) || (need_pau && need_pau[J]) || (peel_elig && peel_elig[J]))
            continue;
        const Rule *r = &rules[k->rules[0]];
        bool work = r->rhs && r->rhs->var == -1 && r->rhs->n > 0 && !r->rhs->sterm;
        for (int j = 0; j < r->np && !work; j++) work = !r->p[j].relation;
        if (work) { shared_noinline[J] = true; n_shared_noinline++; }
    }
    /* a judgment kept a procedure that a recursive caller calls once and that keeps something across a call:
     * not inlined by the C compiler either */
    for (int J = 0; J < nctors; J++) {
        if (block_site[J] >= 0 || frame_noinline[J] || calls[J] != 1 || site[J] < 0 || !ctors[J].defined || entered_by_host(J) ||
            ctors[J].recursive || !keeps[J])
            continue;
        if (ctors[rules[site[J] / 512].head].recursive) { frame_noinline[J] = true; n_frame_noinline++; }
    }
    free(calls); free(site); free(plain); free(keeps); free(alone); free(tried); free(trialj); free(glue); free(seen); free(order);
    fprintf(stderr, "rulec: %d judgments written as blocks of their callers; %d kept procedures for their recursive callers' frames; "
            "%d called at several places kept one procedure\n", n_blocks, n_frame_noinline, n_shared_noinline);
}

/* The procedures: each judgment's (and each unboxed variant's) code is written to memory first, the procedures
 * it names read from it; they are written callee first (post-order over the names, from the judgments in
 * order), so that a procedure is declared only where it is named before its definition: a call within a cycle
 * of calls, a procedure named in its own code before its definition (a memo's or a law's rules), or one the
 * glue names.  A definition carries its procedure's attributes (proc_attrs). */
typedef struct { char name[48]; char *decl, *text; size_t len; int *ref, nref; bool self_first, inline_decl; } ProcUnit;
static char *mem_text(FILE *m, char **b, size_t *n) { fclose(m); (void)n; return *b; }
static void proc_refs(ProcUnit *u, int self, const Map *names, int nu, int *stamp, int mark) {
    const char *t = u->text; size_t n = u->len, cap = 0;
    bool header_seen = false;
    for (size_t i = 0; i < n; i++) {
        unsigned char ch = (unsigned char)t[i];
        if (!(isalpha(ch) || ch == '_') || (i && (isalnum((unsigned char)t[i - 1]) || t[i - 1] == '_'))) continue;
        size_t j = i;
        while (j < n && (isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
        if (t[i] == 'p' || t[i] == 'u') {
            char id[48];
            if (j - i < sizeof id) {
                memcpy(id, t + i, j - i); id[j - i] = 0;
                int v = map_get(names, id);
                if (v == self) {
                    /* its definition: the line starts with "static" and ends with "{" */
                    size_t ls = i; while (ls && t[ls - 1] != '\n') ls--;
                    size_t le = j; while (le < n && t[le] != '\n') le++;
                    bool def = !strncmp(t + ls, "static ", 7) && j < n && t[j] == '(' && le > ls && t[le - 1] == '{';
                    if (def) header_seen = true;
                    else if (!header_seen) u->self_first = true;
                } else if (v >= 0 && v < nu && stamp[v] != mark) {
                    stamp[v] = mark;
                    if ((size_t)u->nref == cap) { cap = cap ? 2 * cap : 8; u->ref = xrealloc(u->ref, cap * sizeof(int)); }
                    u->ref[u->nref++] = v;
                }
            }
        }
        i = j - 1;
    }
}
static void proc_visit(const ProcUnit *u, int at, char *state, int *order, int *no) {
    state[at] = 1;
    for (int r = 0; r < u[at].nref; r++) if (!state[u[at].ref[r]]) proc_visit(u, u[at].ref[r], state, order, no);
    state[at] = 2;
    order[(*no)++] = at;
}
static void emit_procedures(FILE *o) {
    int cap = 64, nu = 0;
    ProcUnit *u = xcalloc((size_t)cap, sizeof *u);
    Map names = {0};
    #define UNIT_OPEN(nm) do { if (nu == cap) { cap *= 2; u = xrealloc(u, (size_t)cap * sizeof *u); memset(u + nu, 0, (size_t)(cap - nu) * sizeof *u); } \
        snprintf(u[nu].name, sizeof u[nu].name, "%s", nm); map_put(&names, u[nu].name, nu); } while (0)
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined || block_site[c] >= 0) continue;
        char nm[48]; snprintf(nm, sizeof nm, "p%d", c);
        UNIT_OPEN(nm);
        char *b = NULL; size_t bl = 0; FILE *m = open_memstream(&b, &bl);
        if (!m) die("out of memory");
        if (ctors[c].nondet) { fprintf(m, "static int p%d", c); emit_params_k(m, ctors[c].arity); }
        else {
            const char *attr=proc_attrs(c);
            if (!compact_code && native_op_of(c)<0 && !frame_noinline[c] && !shared_noinline[c] &&
                (hot_inline_proc(c) || small_inline_proc(c))) {
                /* A declaration carries the inline hint. Keeping the definition's normal
                 * spelling lets rulec_validate identify the independent judgment boundary. */
                attr=hot_inline_proc(c) ? "RC_SMALL_INLINE " : "inline ";
                u[nu].inline_decl=true;
            }
            fprintf(m,"static %sT *p%d",attr,c); emit_params(m,ctors[c].arity);
        }
        fputs(";\n", m);
        u[nu].decl = mem_text(m, &b, &bl);
        b = NULL; bl = 0; m = open_memstream(&b, &bl);
        if (!m) die("out of memory");
        emit_proc(m, c);
        fclose(m); u[nu].text = b; u[nu].len = bl;
        nu++;
    }
    for (int c = 0; c < nctors; c++) {
        if (peel_elig && peel_elig[c]) {
            char nm[48]; snprintf(nm,sizeof nm,"peel%d",c);
            UNIT_OPEN(nm);
            char *b=NULL; size_t bl=0; FILE *m=open_memstream(&b,&bl);
            if (!m) die("out of memory");
            fprintf(m,"static RC_SMALL_INLINE T *%s",nm); emit_params(m,ctors[c].arity); fputs(";\n",m);
            u[nu].decl=mem_text(m,&b,&bl);
            b=NULL; bl=0; m=open_memstream(&b,&bl); if (!m) die("out of memory");
            cur_no_peel=true;
            fprintf(m,"static RC_SMALL_INLINE T *%s",nm); emit_params(m,ctors[c].arity); fputs(" {\n",m);
            emit_rules_body(m,c); fputs("}\n",m);
            cur_no_peel=false;
            fclose(m); u[nu].text=b; u[nu++].len=bl;
        }
        if (!any_unbox) continue;
        int npos=ctors[c].arity < 16 ? ctors[c].arity : 16;
        for (int ua=-1; ua<npos; ua++) for (int pa=-1; pa<npos; pa++) for (int ret=0; ret<2; ret++) {
            bool needed = false;
            if (ua < 0 && pa < 0) needed=ret && need_u[c];
            else if (pa < 0) needed=((ret ? need_uau[c] : need_ua[c]) & (1u << ua))!=0;
            else if (ua < 0) needed=((ret ? need_pau[c] : need_pa[c]) & (1u << pa))!=0;
            else for (int i=0;i<nupap;i++) if (upap_list[i].ctor==c && upap_list[i].ua==ua &&
                          upap_list[i].pa==pa && upap_list[i].ret_u==ret) { needed=true; break; }
            if (!needed) continue;
            char nm[48];
            worker_name(nm,sizeof nm,c,ua,pa,ret);
            UNIT_OPEN(nm);
            char *b=NULL; size_t bl=0; FILE *m=open_memstream(&b,&bl);
            if (!m) die("out of memory");
            const char *attr=comp_unbox_ret(native_op_of(c)) && ua<0 && pa<0 ? "RC_BLOCK_INLINE " :
                             worker_inline_attr(c,ua>=0 || pa>=0);
            fprintf(m,"static %s",attr);
            if (ret) fprintf(m,"RcBox%d ",sort_max_arity[ctors[c].sort]); else fputs("T *",m);
            fputs(nm,m); emit_params_uapa(m,c,ua,pa); fputs(";\n",m);
            u[nu].decl=mem_text(m,&b,&bl);
            b=NULL; bl=0; m=open_memstream(&b,&bl); if (!m) die("out of memory");
            emit_unbox_proc(m,c,ret,ua,pa);
            fclose(m); u[nu].text=b; u[nu++].len=bl;
        }
    }
    #undef UNIT_OPEN
    /* the glue the components and tests need, and the tables' walkers: written before the procedures */
    ProcUnit glue = {0};
    {
        char *b = NULL; size_t bl = 0; FILE *m = open_memstream(&b, &bl);
        if (!m) die("out of memory");
        emit_component_glue(m);
        emit_test_glue(m);
        emit_table_walkers(m);
        fclose(m); glue.text = b; glue.len = bl;
    }
    int *stamp = xcalloc((size_t)(nu ? nu : 1), sizeof(int));
    for (int i = 0; i < nu; i++) proc_refs(&u[i], i, &names, nu, stamp, i + 1);
    proc_refs(&glue, -2, &names, nu, stamp, nu + 1);
    char *state = xcalloc((size_t)(nu ? nu : 1), 1);
    int *order = xmalloc((size_t)(nu ? nu : 1) * sizeof(int)), *pos = xmalloc((size_t)(nu ? nu : 1) * sizeof(int)), no = 0;
    for (int i = 0; i < nu; i++) if (!state[i]) proc_visit(u, i, state, order, &no);
    for (int k = 0; k < no; k++) pos[order[k]] = k;
    bool *decl = xcalloc((size_t)(nu ? nu : 1), 1);
    for (int i = 0; i < nu; i++) {
        if (u[i].self_first || u[i].inline_decl) decl[i] = true;
        for (int r = 0; r < u[i].nref; r++) if (pos[u[i].ref[r]] > pos[i]) decl[u[i].ref[r]] = true;
    }
    for (int r = 0; r < glue.nref; r++) decl[glue.ref[r]] = true;
    int ndecl = 0;
    for (int i = 0; i < nu; i++) if (decl[i]) { fputs(u[i].decl, o); ndecl++; }
    fwrite(glue.text, 1, glue.len, o);
    for (int k = 0; k < no; k++) fwrite(u[order[k]].text, 1, u[order[k]].len, o);
    fprintf(stderr, "rulec: %d procedures written callee first; %d declared (named before their definition)\n", nu, ndecl);
    for (int i = 0; i < nu; i++) { free(u[i].decl); free(u[i].text); free(u[i].ref); }
    free(glue.text); free(glue.ref); free(u); free(stamp); free(state); free(order); free(pos); free(decl);
    for (size_t i = 0; i < names.cap; i++) free(names.keys[i]);
    free(names.keys); free(names.vals);
}

void emit_c(const char *path, const char *hpath, const char *wire_path) {
    FILE *o = fopen(path, "w");
    if (!o) die("cannot write %s", path);
    const char *wire_base = strrchr(wire_path, 0x2f) ? strrchr(wire_path, 0x2f) + 1 : wire_path;
    fprintf(o, "/* Generated by rulec from the core rows of module %s, theory %s (%s%s%s); do not edit.\n"
               " * %d sorts, %d constructors, %d rules.  One procedure per judgment: the decision DAG of its\n"
               " * dispatch group (validated by rulec_validate), then each rule's premises in written order. */\n",
            module_name, theory_name, wire_base, source_digest ? ", module SHA-256 " : "", source_digest ? source_digest : "", nsorts, nctors, nrules);
    fprintf(o, "#include \"%s\"\n#include <stdio.h>\n#include <stdlib.h>\n\n", include_rt);
    if (hpath) fprintf(o, "#include \"%s\"\n", strrchr(hpath, '/') ? strrchr(hpath, '/') + 1 : hpath);
    fprintf(o, "#define RC_NCTORS %d\n#define RC_NRULES %d\n", nctors, nrules);
    if (module_truths()) fprintf(o, "#define RC_TRUTH_FALSE %d\n#define RC_TRUTH_TRUE %d\n", truth_ctors[0], truth_ctors[1]);
    /* constructor c's static nullary term is rc_nul[c]: its header (c, the static space, no flags, no
     * children), a function of its index, written as runs of RC_NULS (rc_rt.h); read only, so the C compiler
     * knows the constructor of a term it knows to be rc_nul[c] */
    fprintf(o, "const TH rc_nul[%d] = {", nctors ? nctors : 1);
    for (int c = 0, first = 1; c < nctors; first = 0) {
        int run = 4096;
        while (run > 1 && c + run > nctors) run /= 4;
        fprintf(o, "%sRC_NULS_%d(%d)", first ? "" : ", ", run, c);
        c += run;
    }
    fputs(nctors ? "};\n" : "{0}};\n", o);
    if (nnative_ops || nlaws || nmemo_rows)
        fputs("#ifdef RC_CHECK_NATIVE\nextern int rc_check_native, rc_check_depth;\nvoid rc_native_checked(int op, T *native_result, T *rule_result);\n"
              "void rc_law_checked(int law, T *law_result, T *rule_result);\nvoid rc_memo_checked(int memo, T *kept_result, T *rule_result);\n#endif\n", o);
    /* a judgment answered by a block is a call of the component's glue: inlined where it is called
     * (in check mode it also runs the rules, and stays a call) */
    if (nnative_ops)
        fputs("#ifdef RC_CHECK_NATIVE\n#define RC_BLOCK_INLINE\n#else\n#define RC_BLOCK_INLINE inline __attribute__((always_inline))\n#endif\n", o);
    fputs("#if defined(__OPTIMIZE_SIZE__) || defined(RC_CHECK_NATIVE)\n#define RC_SMALL_INLINE inline\n#else\n#define RC_SMALL_INLINE inline __attribute__((always_inline))\n#endif\n", o);
    if (nnative_ops) {
        for (int i = 0; i < nnative_ops; i++) {
            Ctor *k = &ctors[native_ops[i].ctor];
            fprintf(o, "%s%sT *%s", native_ops[i].comp ? "static " : "",
                    comp_glue_inline(&native_ops[i]) ? "RC_BLOCK_INLINE " : "", native_ops[i].fn);
            emit_params(o, k->arity); fputs(";\n", o);
        }
    }
    emit_views(o);
    fputc('\n', o);
    fold_rules();
    if (n_folded) {
        fprintf(stderr, "rulec: %d premises of %d rules evaluated on ground arguments (fold rows)\n", n_folded, n_fold_rules);
        n_trmc = -1;   /* the rules' last premises may have changed */
    }
    emit_bools(o);
    plan_sterms();
    emit_sterms(o);
    number_ground();
    if (nground) fprintf(o, "/* ground terms of the rules, kept per native store */\nstatic T *rc_ground[%d];\n", nground);
    number_trmc();
    plan_tail_collection();
    analyze_unbox();
    plan_blocks();
    plan_tables();
    fprintf(stderr, "rulec: %d judgments of %d rules from constant keys to constant values written as tables\n", n_tables, n_table_rules);
    if (n_tc > 0) fprintf(o, "/* %d judgments collect at their tail calls (rc_rt.h: rc_tail_collect) */\n", n_tc);
    if (n_blocks) fprintf(o, "/* %d judgments are written as blocks of their callers */\n", n_blocks);
    if (n_trmc)
        fprintf(o, "/* %d rules push pending wrappers: a call that is not a tail call applies what its callee left */\n"
                   "#define RC_CLOSED(e) ({ size_t rc_m__ = rc_pend_depth; T *rc_v__ = (e); rc_pend_unwind(rc_m__, rc_v__); })\n", n_trmc);
    else fputs("#define RC_CLOSED(e) (e)\n", o);
    if (any_unbox) {
        bool used_box[RC_UNBOX_MAX + 1] = {0};
        bool *used_flat_sort = xcalloc((size_t)(nsorts ? nsorts : 1), sizeof(bool));
        for (int c = 0; c < nctors; c++) {
            if (need_u[c] || need_uau[c] || need_pau[c]) {
                int s = ctors[c].sort;
                int ma = sort_max_arity[s];
                if (ma >= 1 && ma <= RC_UNBOX_MAX) used_box[ma] = true;
                if (sort_has_flat[s]) used_flat_sort[s] = true;
            }
        }
        for (int ui = 0; ui < nupap; ui++) {
            if (!upap_list[ui].ret_u) continue;
            int s = ctors[upap_list[ui].ctor].sort;
            int ma = sort_max_arity[s];
            if (ma >= 1 && ma <= RC_UNBOX_MAX) used_box[ma] = true;
            if (sort_has_flat[s]) used_flat_sort[s] = true;
        }
        for (int ma = 1; ma <= RC_UNBOX_MAX; ma++) {
            if (!used_box[ma]) continue;
            fprintf(o, "typedef struct { uintptr_t tag;");
            for (int i = 0; i < ma; i++) fprintf(o, " T *k%d;", i);
            fprintf(o, " } RcBox%d;\n", ma);
            fprintf(o, "static inline RcBox%d rc_unbox%d_fail(void) { RcBox%d b = {0xFFFFu", ma, ma, ma);
            emit_box_zeros(o, ma);
            fputs("}; return b; }\n", o);
            fprintf(o, "static inline RcBox%d rc_unbox%d(T *t) {\n"
                       "    if (!t) return rc_unbox%d_fail();\n"
                       "    uint32_t n_ = t->n;\n"
                       "    RcBox%d b = {t->tag", ma, ma, ma, ma);
            emit_box_zeros(o, ma);
            fputs("};\n", o);
            for (int i = 0; i < ma; i++) fprintf(o, "    if (n_ > %du) b.k%d = t->k[%d];\n", i, i, i);
            fputs("    return b;\n}\n", o);
        }
        for (int s = 0; s < nsorts; s++) {
            if (!used_flat_sort[s]) continue;
            int ma = sort_max_arity[s];
            fprintf(o, "static inline RcBox%d rc_unbox_s%d(T *t) {\n"
                       "    if (!t) return rc_unbox%d_fail();\n"
                       "    switch (t->tag) {\n", ma, s, ma);
            for (int d = 0; d < nctors; d++) {
                if (ctors[d].defined || ctors[d].sort != s) continue;
                bool has_f = false;
                for (int i = 0; i < ctors[d].arity && i < 8; i++)
                    if (ctor_field_prod[d][i] >= 0) has_f = true;
                if (!has_f) continue;
                fprintf(o, "    case %d: { ", d);
                for (int i = 0; i < ctors[d].arity; i++)
                    if (ctor_field_prod[d][i] >= 0) fprintf(o, "T *p%d_ = t->k[%d]; ", i, i);
                fprintf(o, "return (RcBox%d){%du", ma, d);
                for (int i = 0; i < ctors[d].arity; i++) {
                    int P = ctor_field_prod[d][i];
                    if (P >= 0) {
                        for (int m = 0; m < ctors[P].arity; m++) fprintf(o, ", p%d_->k[%d]", i, m);
                    } else {
                        fprintf(o, ", t->k[%d]", i);
                    }
                }
                emit_box_zeros(o, ma - ctor_flat_n[d]);
                fputs("}; }\n", o);
            }
            fprintf(o, "    default: return rc_unbox%d(t);\n    }\n}\n", ma);
        }
        free(used_flat_sort);
    }
    emit_procedures(o);
    /* tables */
    emit_relation_table(o);
    fputs("const uint8_t rc_sort_order[] = {", o);
    for (int s = 0; s < nsorts; s++) {
        int r = sorts[s].native;
        bool nullary_only = r == RC_REP_SYMBOLIC;
        for (int c = 0; c < nctors && nullary_only; c++) if (!ctors[c].defined && ctors[c].sort == s && ctors[c].arity) nullary_only = false;
        fprintf(o, "%s%d", s ? "," : "", r == RC_REP_INTERN ? 1 : r == RC_REP_BYTES ? 2 : (REP_IMMNAT(r) || r == RC_REP_WORD) ? 3 : nullary_only ? 4 : 0);
    }
    fputs("};\nconst uint8_t rc_ctor_slots[] = {", o);
    for (int c = 0; c < nctors; c++)
        fprintf(o, "%s%d", c ? "," : "", (!ctors[c].defined && sorts_memo_slots && sorts[ctors[c].sort].native == RC_REP_INTERN) ? sorts_memo_slots[ctors[c].sort] : 0);
    fputs("};\nconst uint16_t rc_ctor_rank[] = {", o);
    {
        int *rank = xcalloc((size_t)nsorts, sizeof(int));
        for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].defined ? 0 : rank[ctors[c].sort]++);
        free(rank);
    }
    fputs("};\n", o);
    fprintf(o, "const int rc_nmemo = %d;\n", nmemo_rows);
    emit_name_table(o, "memo_name", nmemo_rows, memo_name_at);
    /* a host's access to module data in the representation each sort was given: build a value of a
     * data constructor, read a value's constructor and children */
    /* a data constructor's value from its children: a case per constructor (one switch over the constructors),
     * except for a sort of many constructors whose representation builds any constructor alike (symbolic terms
     * and atoms), which has one case by its sort: the nullary ones by number, the others from the children in an
     * array (a sort of few constructors has a case each: smaller than the shared builder) */
    #define SHARED_BUILD_MIN 16
    int *ndata_of = xcalloc((size_t)(nsorts ? nsorts : 1), sizeof(int));
    for (int c = 0; c < nctors; c++) if (!ctors[c].defined) ndata_of[ctors[c].sort]++;
    #define SHARED_BUILD(st) ((sorts[st].native == RC_REP_SYMBOLIC || sorts[st].native == RC_REP_ATOMS) && ndata_of[st] >= SHARED_BUILD_MIN)
    bool any_shared = false;
    for (int st = 0; st < nsorts; st++) if (ndata_of[st] && sorts[st].native != RC_REP_RECORDS && SHARED_BUILD(st)) any_shared = true;
    fputs("extern const uint8_t rc_ctor_arity[], rc_ctor_judgment[];\nextern const uint16_t rc_ctor_sort[];\n"
          "T *rc_construct(int ctor, T *const *k) {\n    switch (ctor) {\n", o);
    for (int c = 0; c < nctors; c++) {
        const Ctor *d = &ctors[c];
        int st = d->sort, rep = sorts[st].native;
        char vr[220]; const char *vrep=view_rep(st,vr,sizeof vr);
        if (d->defined || rep == RC_REP_RECORDS || SHARED_BUILD(st)) continue;
        if (d->arity == 0) { fprintf(o, "    case %d: return RC_NUL_%s(%d);\n", c, vrep, c); continue; }
        if (d->arity > 16 || (rep != 0 && rep != RC_REP_ATOMS && rep != RC_REP_PROMISE && d->arity > 8)) { fprintf(o, "    case %d: return RC_MKV_%s(%d, %d, k);\n", c, vrep, c, d->arity); continue; }
        fprintf(o, "    case %d: return RC_MK%d_%s(%d", c, d->arity, vrep, c);
        for (int a = 0; a < d->arity; a++) fprintf(o, ", k[%d]", a);
        fputs(");\n", o);
    }
    if (!any_shared) fputs("    default: (void)k; return (T *)0;\n    }\n}\n", o);
    else {
        fprintf(o, "    default: break;\n    }\n    if (ctor < 0 || ctor >= %d || rc_ctor_judgment[ctor]) return (T *)0;\n    switch (rc_ctor_sort[ctor]) {\n", nctors);
        for (int st = 0; st < nsorts; st++) {
            if (!ndata_of[st] || sorts[st].native == RC_REP_RECORDS || !SHARED_BUILD(st)) continue;
            fprintf(o, "    case %d: return rc_ctor_arity[ctor] ? RC_MKV_%s((uint16_t)ctor, rc_ctor_arity[ctor], k) : RC_NUL_%s(ctor);\n",
                    st, sort_rep(st), sort_rep(st));
        }
        fputs("    default: return (T *)0;\n    }\n}\n", o);
    }
    #undef SHARED_BUILD
    free(ndata_of);
    /* a value's constructor and children through its sort's views: the children of a data constructor
     * of the sort, as many as its arity */
    fputs("extern const uint8_t rc_ctor_arity[];\nint rc_view(int sort, T *x, T **kids) {\n    if (!x) return -1;\n    int c;\n    switch (sort) {\n", o);
    for (int s = 0; s < nsorts; s++) {
        char vr[220], id[200];
        const char *vrep = view_rep(s, vr, sizeof vr);
        int rep = sorts[s].native;
        fprintf(o, "    case %d:\n", s);
        if (rep == RC_REP_SYMBOLIC) fputs("        if (!RC_IS_HEAP(x)) return -1;\n", o);
        else if (rep == RC_REP_INTERN || rep == RC_REP_BYTES) {
            c_ident(id, sizeof id, sorts[s].name);
            fprintf(o, "#ifdef RC_VIEW_ACCEPTS_%s\n        if (!RC_VIEW_ACCEPTS_%s(x)) return -1;\n"
                       "#elif defined(RC_HOST_VIEW_%s)\n        if (!RC_IS_HOST(x)) return -1;\n#else\n", id, id, id);
            fprintf(o, "        if (!RC_IS_INODE(x) || RC_INODE(x)->ctor %s RC_INTERN_BYTES) return -1;\n#endif\n",
                    rep == RC_REP_INTERN ? "==" : "!=");
        } else if (REP_IMMNAT(rep) || rep == RC_REP_WORD || rep == RC_REP_RECORDS)
            fputs("        if (!RC_IS_IMM(x)) return -1;\n", o);
        else if (rep == RC_REP_BINARY || rep == RC_REP_SLICES)
            fputs("        if (!RC_IS_IMM(x) && !(RC_IS_INODE(x) && RC_INODE(x)->ctor == RC_INTERN_BYTES)) return -1;\n", o);
        else if (rep == RC_REP_PROMISE)
            fputs("        if (!RC_IS_HEAP(x) && !RC_IS_PROMISE(x)) return -1;\n", o);
        else if (rep == RC_REP_TABLE)
            fputs("        if (!RC_IS_IMM(x) && !(RC_IS_HEAP(x) && x->tag == rc_table_ctor() && x->n == 2)) return -1;\n", o);
        else if (rep == RC_REP_SYMMAP)
            fputs("        if (!RC_IS_IMM(x) && !(RC_IS_HEAP(x) && (x->tag == rc_symmap_nil_ctor() || (x->tag == rc_symmap_node_ctor() && x->n == 5)))) return -1;\n", o);
        else if (rep == RC_REP_ATOMS)
            fprintf(o, "        if (!RC_IS_HEAP(x) && !RC_IS_IMM(x)%s) return -1;\n",
                    sorts[s].source ? " && !rc_atoms_is_cursor(x)" : "");
        fprintf(o, "        c = RC_TAG_%s(x);\n", vrep);
        if (rep == RC_REP_INTERN)
            fprintf(o, "#ifndef RC_HOST_VIEW_%s\n        if (RC_IS_INODE(x) && ((unsigned)c >= RC_NCTORS || RC_INODE(x)->n != rc_ctor_arity[c])) return -1;\n#endif\n", id);
        if (rep == RC_REP_SYMBOLIC || rep == RC_REP_ATOMS) {
            fputs("        if ((unsigned)c >= RC_NCTORS || rc_ctor_judgment[c] || rc_ctor_sort[c] != sort) return -1;\n",o);
            if (rep == RC_REP_SYMBOLIC) fputs("        if (x->n != rc_ctor_arity[c]) return -1;\n",o);
            fprintf(o,"        if (kids) for (int i=0; i<rc_ctor_arity[c]; ++i) kids[i]=RC_KID_%s(x,i);\n"
                      "        return c;\n",vrep);
            continue;
        }
        fputs("        switch (c) {\n", o);
        for (int c = 0; c < nctors; c++) {
            const Ctor *d = &ctors[c];
            if (d->defined || d->sort != s) continue;
            fprintf(o, "        case %d:", c);
            if (d->arity) {
                fputs(" if (kids) {", o);
                for (int a = 0; a < d->arity; a++) fprintf(o, " kids[%d] = RC_KID_%s(x, %d);", a, vrep, a);
                fputs(" }", o);
            }
            fputs(" return c;\n", o);
        }
        fputs("        default: return -1;\n        }\n", o);
    }
    fputs("    default: (void)x; (void)kids; return -1;\n    }\n}\n", o);
    /* a host's direct access to values held natively: a number of a word, binary or immediate natural
     * sort; the content of a byte-string sort (false for any other sort, or a number above 2^64) */
    fputs("bool rc_value_u64(int sort, T *x, uint64_t *v) {\n    switch (sort) {\n", o);
    for (int s = 0; s < nsorts; s++) {
        int r = sorts[s].native;
        if (REP_IMMNAT(r) || r == RC_REP_WORD) fprintf(o, "    case %d: *v = RC_IMM_VAL(x); return true;\n", s);
        else if (r == RC_REP_BINARY) fprintf(o, "    case %d: return rc_bn_to_u64(x, v);\n", s);
    }
    fputs("    default: (void)x; (void)v; return false;\n    }\n}\n", o);
    fputs("bool rc_value_bytes(int sort, T *x, const uint8_t **p, size_t *n) {\n    switch (sort) {\n", o);
    for (int s = 0; s < nsorts; s++) {
        int r = sorts[s].native;
        if (r == RC_REP_SLICES) fprintf(o, "    case %d: *p = rc_sl_data(x); *n = rc_sl_length(x); return true;\n", s);
        else if (r == RC_REP_BYTES) {
            char vr[220];
            const char *vrep = view_rep(s, vr, sizeof vr);
            fprintf(o, "    case %d: *p = RC_BYTES_PTR_%s(x); *n = RC_BYTES_LEN_%s(x); return true;\n", s, vrep, vrep);
        }
    }
    fputs("    default: (void)x; (void)p; (void)n; return false;\n    }\n}\n", o);
    /* and the converse, a host's number or byte string as a value of such a sort (NULL when the sort
     * holds no numbers or byte strings, or not this one) */
    fputs("T *rc_value_of_u64(int sort, uint64_t v) {\n    switch (sort) {\n", o);
    for (int s = 0; s < nsorts; s++) {
        int r = sorts[s].native;
        if (REP_IMMNAT(r)) fprintf(o, "    case %d: return v <= (UINT64_MAX >> 3) ? RC_IMM(v) : (T *)0;\n", s);
        else if (r == RC_REP_WORD) fprintf(o, "    case %d: return v < ((uint64_t)1 << %d) ? RC_IMM(v) : (T *)0;\n", s, sorts[s].width);
        else if (r == RC_REP_BINARY) fprintf(o, "    case %d: return rc_bn_from_u64(v);\n", s);
    }
    fputs("    default: (void)v; return (T *)0;\n    }\n}\n", o);
    fputs("T *rc_value_of_bytes(int sort, const uint8_t *p, size_t n) {\n    switch (sort) {\n", o);
    for (int s = 0; s < nsorts; s++) {
        int r = sorts[s].native;
        if (r == RC_REP_SLICES) fprintf(o, "    case %d: return n <= UINT32_MAX ? rc_intern_bytes(p, n) : (T *)0;\n", s);
        else if (r == RC_REP_BYTES) {
            char vr[220];
            fprintf(o, "    case %d: return n <= UINT32_MAX ? RC_BYTES_MK_%s(p, n) : (T *)0;\n", s, view_rep(s, vr, sizeof vr));
        }
    }
    fputs("    default: (void)p; (void)n; return (T *)0;\n    }\n}\n", o);
    /* a value's items in pre-order, for a host that reads module data in bulk: a number (a sort with a
     * numeric representation), a byte string (a byte-string representation), or a constructor followed
     * by its children's items.  One walker per sort, through the sort's own views; the last child is
     * followed in a loop when it is of the same sort (lists of any length), else by a tail call.
     * rc_list_items gives the items of consecutive elements of a list (a sort whose only constructors
     * are a nullary NIL and CONS (element, rest)) into a buffer, whole elements only, and moves the
     * cursor past them; 0 when it is at the end (or an element does not fit in the empty buffer) */
    {
        #define RCW_FULL "(size_t)-1"
        for (int st = 0; st < nsorts; st++) fprintf(o, "static size_t rcw_%d(T *x, RcItem *b, size_t at, size_t cap);\n", st);
        for (int st = 0; st < nsorts; st++) {
            int r = sorts[st].native;
            char vr[220];
            const char *rr = view_rep(st, vr, sizeof vr);
            fprintf(o, "static size_t rcw_%d(T *x, RcItem *b, size_t at, size_t cap) {\n", st);
            if (REP_IMMNAT(r) || r == RC_REP_WORD) {
                fputs("    if (at == cap) return " RCW_FULL ";\n    b[at].ctor = -1; b[at].v = RC_IMM_VAL(x); b[at].p = 0; b[at].n = 0;\n    return at + 1;\n}\n", o);
                continue;
            }
            if (r == RC_REP_BINARY) {
                fputs("    uint64_t v;\n    if (at == cap || !rc_bn_to_u64(x, &v)) return " RCW_FULL ";\n"
                      "    b[at].ctor = -1; b[at].v = v; b[at].p = 0; b[at].n = 0;\n    return at + 1;\n}\n", o);
                continue;
            }
            if (r == RC_REP_SLICES || r == RC_REP_BYTES) {
                char dp[256], ln[256];
                if (r == RC_REP_SLICES) {
                    snprintf(dp, sizeof dp, "rc_sl_data(x)");
                    snprintf(ln, sizeof ln, "rc_sl_length(x)");
                } else {
                    snprintf(dp, sizeof dp, "RC_BYTES_PTR_%s(x)", rr);
                    snprintf(ln, sizeof ln, "RC_BYTES_LEN_%s(x)", rr);
                }
                fprintf(o, "    if (at == cap) return " RCW_FULL ";\n    b[at].ctor = -2; b[at].v = 0; b[at].p = %s; b[at].n = (uint32_t)%s;\n    return at + 1;\n}\n", dp, ln);
                continue;
            }
            if (r == RC_REP_RECORDS || r == RC_REP_TABLE || r == RC_REP_SYMMAP || r == RC_REP_ATOMS) {
                fputs("    (void)x; (void)b; (void)at; (void)cap;\n    return " RCW_FULL ";\n}\n", o);
                continue;
            }
            fputs("    for (;;) {\n        if (at == cap) return " RCW_FULL ";\n", o);
            fprintf(o, "        uint16_t c = RC_TAG_%s(x);\n        b[at].ctor = c; b[at].v = 0; b[at].p = 0; b[at].n = 0;\n        at++;\n        switch (c) {\n", rr);
            for (int c = 0; c < nctors; c++) {
                if (ctors[c].defined || ctors[c].sort != st) continue;
                int n = ctors[c].arity;
                fprintf(o, "        case %d:", c);
                if (!n) { fputs(" return at;\n", o); continue; }
                fprintf(o, " b[at - 1].n = %d;\n", n);
                for (int i = 0; i + 1 < n; i++)
                    fprintf(o, "            at = rcw_%d(RC_KID_%s(x, %d), b, at, cap);\n            if (at == " RCW_FULL ") return at;\n", ctors[c].asort[i], rr, i);
                if (ctors[c].asort[n - 1] == st) fprintf(o, "            x = RC_KID_%s(x, %d);\n            continue;\n", rr, n - 1);
                else fprintf(o, "            return rcw_%d(RC_KID_%s(x, %d), b, at, cap);\n", ctors[c].asort[n - 1], rr, n - 1);
            }
            fputs("        default: return " RCW_FULL ";\n        }\n    }\n}\n", o);
        }
        fputs("size_t rc_value_items(int sort, T *x, RcItem *buf, size_t cap) {\n    switch (sort) {\n", o);
        for (int st = 0; st < nsorts; st++) fprintf(o, "    case %d: return rcw_%d(x, buf, 0, cap);\n", st, st);
        fputs("    default: return " RCW_FULL ";\n    }\n}\n", o);
        fputs("size_t rc_list_items(int sort, T **cursor, RcItem *buf, size_t cap) {\n    switch (sort) {\n", o);
        for (int st = 0; st < nsorts; st++) {
            int nil = -1, cons = -1;
            for (int c = 0; c < nctors; c++) {
                if (ctors[c].defined || ctors[c].sort != st) continue;
                if (ctors[c].arity == 0) nil = c; else if (ctors[c].arity == 2 && ctors[c].asort[1] == st) cons = c;
            }
            if (sorts[st].ndata != 2 || nil < 0 || cons < 0 || sorts[st].native == RC_REP_RECORDS ||
                sorts[st].native == RC_REP_TABLE || sorts[st].native == RC_REP_SYMMAP || sorts[st].native == RC_REP_SLICES || sorts[st].native == RC_REP_BYTES ||
                sorts[st].native == RC_REP_ATOMS)
                continue;
            char vr[220];
            const char *rr = view_rep(st, vr, sizeof vr);
            fprintf(o, "    case %d: {\n        size_t at = 0;\n        for (T *x = *cursor; RC_TAG_%s(x) == %d; x = RC_KID_%s(x, 1)) {\n"
                       "            size_t m = rcw_%d(RC_KID_%s(x, 0), buf, at, cap);\n            if (m == " RCW_FULL ") break;\n"
                       "            at = m;\n            *cursor = RC_KID_%s(x, 1);\n        }\n        return at;\n    }\n",
                    st, rr, cons, rr, ctors[cons].asort[0], rr, rr);
        }
        fputs("    default: (void)cursor; (void)buf; (void)cap; return 0;\n    }\n}\n", o);
        #undef RCW_FULL
    }
    /* equality of two values of a sort as module data, through the views (whatever the representation:
     * two byte strings of equal content are equal whether slices or interned); the last child is
     * followed in a loop, so lists of any length need no stack */
    {
        int maxar = 1;
        for (int c = 0; c < nctors; c++) if (!ctors[c].defined && ctors[c].arity > maxar) maxar = ctors[c].arity;
        /* an atoms sort holds values of any sort of the module's atoms: equality as atoms */
        char atoms_eq[160] = "";
        for (int st = 0; st < nsorts; st++)
            if (sorts[st].native == RC_REP_ATOMS) snprintf(atoms_eq, sizeof atoms_eq, "    if (sort == %d) return rc_atoms_equal(a, b);\n", st);
        fprintf(o, "extern const uint8_t rc_ctor_arity[];\nextern const uint16_t rc_ctor_asort_off[], rc_ctor_asort[];\n"
                   "bool rc_value_equal(int sort, T *a, T *b) {\n"
                   "    T *ka[%d], *kb[%d];\n"
                   "%s"
                   "    for (;;) {\n"
                   "        if (a == b) return a && rc_view(sort, a, NULL) >= 0;\n"
                   "        if (!a || !b) return false;\n"
                   "        int ca = rc_view(sort, a, ka), cb = rc_view(sort, b, kb);\n"
                   "        if (ca != cb || ca < 0) return false;\n"
                   "        int n = rc_ctor_arity[ca];\n"
                   "        if (!n) return true;\n"
                   "        const uint16_t *as = &rc_ctor_asort[rc_ctor_asort_off[ca]];\n"
                   "        for (int i = 0; i + 1 < n; i++) if (!rc_value_equal(as[i], ka[i], kb[i])) return false;\n"
                   "        sort = as[n - 1]; a = ka[n - 1]; b = kb[n - 1];\n"
                   "    }\n}\n", maxar, maxar, atoms_eq);
    }
    /* the components' parameters */
    fputs("void rc_components_init(void) {\n", o);
    for (int st = 0; st < nsorts; st++)
        if (sorts[st].source) fprintf(o, "    rc_atoms_source_ctors(%d, %d, %d);\n", sorts[st].src[0], sorts[st].src[1], sorts[st].src[2]);
    for (int s = 0; s < nsorts; s++) {
        if (sorts[s].native == RC_REP_BYTES) {
            fputs("    static const uint16_t nib[16] = {", o);
            for (int i = 0; i < 16; i++) fprintf(o, "%s%d", i ? ", " : "", byte_nib[i]);
            fprintf(o, "};\n    rc_bytes_init(%d, %d, %d, nib);\n", rep_ctor[RC_REP_BYTES][0], rep_ctor[RC_REP_BYTES][1], rep_ctor[RC_REP_BYTES][2]);
        }
        if (sorts[s].native == RC_REP_TABLE)
            fprintf(o, "    rc_table_init(%d, %d, %d, %d);\n", table_ctor[0], table_ctor[1], table_ctor[2], table_ctor[3]);
        if (sorts[s].native == RC_REP_SYMMAP)
            fprintf(o, "    rc_symmap_init(%d, %d);\n", symmap_ctor[0], symmap_ctor[1]);
    }
    fputs("}\n", o);
    fprintf(o, "\nconst int rc_nctors = %d, rc_nrules = %d, rc_nsorts = %d, rc_nnative_ops = %d;\n", nctors, nrules, nsorts, nnative_ops);
    /* the module's safepoint judgment, -1 when it has none (a run of it collects nothing then), and
     * for each constructor whether a run of its judgment can reach it (a run that cannot collects
     * nothing either) */
    fprintf(o, "const int rc_safepoint_judgment = %d;\n", safepoint_ctor);
    fputs("const uint8_t rc_safepoint_reach[] = {", o);
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", safepoint_reach && safepoint_reach[c] ? 1 : 0);
    fputs("};\n", o);
    emit_name_table(o, "sort_name", nsorts, sort_name_at);
    emit_name_table(o, "ctor_name", nctors, ctor_name_at);
    fputs("const uint8_t rc_ctor_arity[] = {", o);
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].arity);
    fputs("};\nconst uint16_t rc_ctor_sort[] = {", o);
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].sort);
    fputs("};\nconst uint8_t rc_ctor_judgment[] = {", o);
    /* 0 data, 1 semidet, 2 det, 3 nondet */
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].defined ? (ctors[c].det ? 2 : ctors[c].nondet ? 3 : 1) : 0);
    /* the constructors by name: open addressing over the FNV-1a hash of each name, a slot holding
     * the constructor plus one (rc_rt.h: rc_ctor_by_name), so a host finds a judgment or a
     * constructor by its name without a table of its own made at start */
    {
        uint32_t cap = 16u;
        while (cap < 2u * (uint32_t)nctors + 2u) cap *= 2u;
        int32_t *slot = (int32_t *)calloc(cap, sizeof *slot);
        if (!slot) die("out of memory");
        for (int c = 0; c < nctors; c++) {
            uint64_t hsh = UINT64_C(1469598103934665603);
            for (const unsigned char *s = (const unsigned char *)ctors[c].name; *s; s++)
                hsh = (hsh ^ *s) * UINT64_C(1099511628211);
            uint32_t i = (uint32_t)hsh & (cap - 1u);
            while (slot[i]) i = (i + 1u) & (cap - 1u);
            slot[i] = c + 1;
        }
        fprintf(o, "};\nconst uint32_t rc_ctor_index_mask = %uu;\nconst int32_t rc_ctor_index[] = {", cap - 1u);
        for (uint32_t i = 0; i < cap; i++) fprintf(o, "%s%d", i ? "," : "", slot[i]);
        free(slot);
    }
    fputs("};\nconst uint16_t rc_ctor_asort_off[] = {", o);
    { int off = 1; /* rc_ctor_asort[0] is a placeholder */
      for (int c = 0; c < nctors; c++) { fprintf(o, "%s%d", c ? "," : "", off); off += ctors[c].arity; } }
    fputs("};\nconst uint16_t rc_ctor_asort[] = {0", o);
    for (int c = 0; c < nctors; c++) for (int a = 0; a < ctors[c].arity; a++) fprintf(o, ",%d", ctors[c].asort[a]);
    fputs("};\nconst uint8_t rc_sort_rep[] = {", o);
    for (int s = 0; s < nsorts; s++) fprintf(o, "%s%s", s ? "," : "", rep_id_name[sorts[s].native]);
    fputs("};\n", o);
    emit_name_table(o, "rule_label", nrules, rule_label_at);
    fputs("const uint16_t rc_rule_head[] = {", o);
    for (int i = 0; i < nrules; i++) fprintf(o, "%s%d", i ? "," : "", rules[i].head);
    fputs("};\nconst int8_t rc_rule_layer[] = {", o);
    for (int i = 0; i < nrules; i++) fprintf(o, "%s%d", i ? "," : "", rules[i].layer);
    fprintf(o, "};\nconst int rc_nlayers = %d;\n", nlayers);
    emit_name_table(o, "layer_name", nlayers, layer_name_at);
    emit_name_table(o, "native_op_block", nnative_ops, native_op_block_at);
    emit_name_table(o, "native_op_label", nnative_ops, native_op_label_at);
    emit_name_table(o, "law_label", nlaws, law_label_at);
    /* constants are kept per run: a run that changes the native store resets them */
    fputs("void rc_reset_constants(void) {\n", o);
    if (nground) fprintf(o, "    memset(rc_ground, 0, sizeof rc_ground);\n");
    if (cache_constants)
        for (int c = 0; c < nctors; c++)
            if (ctors[c].defined && ctors[c].arity == 0 && c != safepoint_ctor && native_op_of(c) < 0 && law_of(c) < 0)
                fprintf(o, "    p%d_done = 0;\n", c);
    fputs("}\n", o);
    emit_name_table(o, "native_op_name", nnative_ops, native_op_name_at);
    emit_name_table(o, "law_name", nlaws, law_name_at);
    emit_name_table(o, "law_justification", nlaws, law_why_at);
    fprintf(o, "const int rc_nlaws = %d;\n", nlaws);
    emit_name_table(o, "native_op_justification", nnative_ops, native_op_why_at);
    emit_name_blob(o);
    /* entry: call a judgment by id with an argument vector; a run that stops at the safepoint
     * (RC_STOPPED) keeps its frames, and rc_resume continues it: it leaves the frames above
     * rc_stop_mark to the host (who stops a run takes what it wants from them and applies the rest,
     * rc_pend_apply) */
    /* each judgment's procedure, its arity and how the host's call enters it, in a table: one call of
     * the procedure through it, rather than a case per judgment with the call written out (in a module
     * of thousands of judgments that switch was its largest function).  HOW: 0 no judgment, 1 a
     * judgment of several results (rc_solve gives them), 2 a call, 3 a call that sets a mark (a
     * judgment regions reach), 4 a call under no mark (whatever it reaches by tail calls then collects
     * nothing until a call sets one).  It is not inlined: its arguments are read by the arity the
     * table gives, which a caller's own vector (a pending frame's) need not reach.  It lists the
     * judgments the host enters (entered_by_host) */
    bool *arities = xcalloc(256, 1);
    int max_arity = -1;
    for (int c = 0; c < nctors; c++)
        if (ctors[c].defined && !ctors[c].nondet && entered_by_host(c)) {
            if (ctors[c].arity > 255) die("%s: a judgment of more than 255 arguments", ctors[c].name);
            arities[ctors[c].arity] = true;
            if (ctors[c].arity > max_arity) max_arity = ctors[c].arity;
        }
    fprintf(o, "\nstatic const struct { void (*fn)(void); uint8_t n, how; } rc_enter_tab[%d] = {", nctors ? nctors : 1);
    for (int c = 0; c < nctors; c++) {
        fputs(c % 4 ? " " : "\n    ", o);
        if (!ctors[c].defined || (!ctors[c].nondet && !entered_by_host(c))) fputs("{0, 0, 0},", o);
        else if (ctors[c].nondet) fputs("{0, 0, 1},", o);
        else {
            bool mark = tc_marks(-1, c), unmark = n_tc > 0 && !mark && native_op_of(c) < 0;
            fprintf(o, "{(void (*)(void))p%d, %d, %d},", c, ctors[c].arity, mark ? 3 : unmark ? 4 : 2);
        }
    }
    if (!nctors) fputs("{0, 0, 0}", o);
    fputs("\n};\nstatic __attribute__((noinline)) T *rc_enter(int judgment, T **a) {\n", o);
    fprintf(o, "    if (judgment < 0 || judgment >= %d || !rc_enter_tab[judgment].how) return (T *)0;\n", nctors);
    fputs("    if (rc_enter_tab[judgment].how == 1)\n"
          "        rc_refinement_fail(\"rc_call: a judgment that may give several results (rc_solve gives every one)\");\n"
          "    void (*f_)(void) = rc_enter_tab[judgment].fn;\n    uint8_t how_ = rc_enter_tab[judgment].how;\n"
          "    RcTailMark m_ = rc_tc;\n    if (how_ == 3) rc_tc_enter();\n    else if (how_ == 4) rc_tc = (RcTailMark){0};\n"
          "    T *v_ = (T *)0;\n", o);
    if (max_arity <= 0) fputs("    (void)a;\n", o);
    if (max_arity < 0) fputs("    (void)f_;\n", o);   /* every judgment gives several results */
    fputs("    switch (rc_enter_tab[judgment].n) {\n", o);
    for (int n = 0; n <= max_arity; n++) {
        if (!arities[n]) continue;
        fprintf(o, "    case %d: v_ = ((T *(*)(", n);
        if (!n) fputs("void", o);
        for (int a = 0; a < n; a++) fputs(a ? ", T *" : "T *", o);
        fputs("))f_)(", o);
        for (int a = 0; a < n; a++) fprintf(o, "%sa[%d]", a ? ", " : "", a);
        fputs("); break;\n", o);
    }
    fputs("    }\n    if (how_ >= 3) rc_tc = m_;\n    return v_;\n}\n", o);
    free(arities);
    fputs("T *rc_call(int judgment, T **a) {\n    size_t m_ = rc_pend_depth;\n    T *v_ = rc_enter(judgment, a);\n"
          "    if (v_ == RC_STOPPED) { rc_stop_mark = m_; return v_; }\n    return rc_pend_unwind(m_, v_);\n}\n", o);
    /* the same entry for a host that takes the frames itself: they are left above rc_stop_mark
     * whether the run stops or ends */
    fputs("T *rc_start(int judgment, T **a) {\n    size_t m_ = rc_pend_depth;\n    T *v_ = rc_enter(judgment, a);\n"
          "    rc_stop_mark = m_;\n    return v_;\n}\n", o);
    fputs("T *rc_resume(void) {\n", o);
    if (safepoint_ctor >= 0) {
        fprintf(o, "    T *v_ = p%d(", safepoint_ctor);
        for (int a = 0; a < ctors[safepoint_ctor].arity; a++) fprintf(o, "%src_roots[%d]", a ? ", " : "", a);
        fputs(");\n    return v_;\n}\n", o);
    } else fputs("    return (T *)0;\n}\n", o);
    /* every result of a judgment, each passed to k */
    fputs("void rc_solve(int judgment, T **a, const RcK *k) {\n    (void)a; (void)k;\n    switch (judgment) {\n", o);
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined) continue;
        if (ctors[c].nondet) {
            fprintf(o, "    case %d: p%d(", c, c);
            for (int a = 0; a < ctors[c].arity; a++) fprintf(o, "a[%d], ", a);
            fputs("k); return;\n", o);
            continue;
        }
    }
    /* any other judgment through the entry: the frames its run leaves are applied; a run stopped at the
     * safepoint has no result yet (a host that stops runs enters them by rc_call or rc_start) */
    fputs("    default: {\n        T *r_ = rc_call(judgment, a);\n"
          "        if (r_ == RC_STOPPED) rc_refinement_fail(\"rc_solve: the run stopped at the safepoint (rc_call and rc_resume run one)\");\n"
          "        if (r_) k->fn(k, r_);\n        return;\n    }\n    }\n}\n", o);
    fclose(o);
    fprintf(stderr, "rulec: %d ctor-different tests decided by the dispatch, %d failure checks after calls that always give a value: not written; "
                    "%d children read once written where they are read\n", n_tests_decided, n_det_checks_dropped, n_reads_inlined);
    if (n_diff_tests_decided || n_guard_runs_collapsed)
        fprintf(stderr, "rulec: %d term-different/complement tests decided by the dispatch; %d finite-set guard runs (%d tests) collapsed\n",
                n_diff_tests_decided, n_guard_runs_collapsed, n_guard_tests_collapsed);
    if (hpath) {
        FILE *h = fopen(hpath, "w");
        if (!h) die("cannot write %s", hpath);
        fprintf(h, "/* Generated by rulec: constructor ids of module %s, theory %s; do not edit. */\n", module_name, theory_name);
        fputs("#ifndef RC_MODULE_IDS_H\n#define RC_MODULE_IDS_H\n", h);
        bool has_dag_memo = false;
        for (int c = 0; c < nctors; c++) if (ctors[c].memo_dag) { has_dag_memo = true; break; }
        fprintf(h, "#ifndef RC_INTERN_TRACK_DAG\n#define RC_INTERN_TRACK_DAG %d\n#endif\n", has_dag_memo ? 1 : 0);
        Map seen = {0};
        for (int c = 0; c < nctors; c++) {
            char id[256];
            c_ident(id, sizeof id, ctors[c].name);
            if (map_get(&seen, id) >= 0) die("two constructors have the C name %s", id);
            map_put(&seen, id, c);
            fprintf(h, "#define C_%s %d\n", id, c);
        }
        for (int s = 0; s < nsorts; s++) { char id[256]; c_ident(id, sizeof id, sorts[s].name); fprintf(h, "#define S_%s %d\n", id, s); }
        fputs("extern const int rc_nctors, rc_nrules, rc_nsorts, rc_nnative_ops;\n"
              "extern const uint8_t rc_ctor_arity[];\nextern const uint16_t rc_ctor_sort[];\nextern const uint8_t rc_ctor_judgment[];\n"
              "extern const uint32_t rc_ctor_index_mask;\nextern const int32_t rc_ctor_index[];\nextern const int rc_safepoint_judgment;\n"
              "extern const uint8_t rc_safepoint_reach[];\n"
              "extern const uint16_t rc_ctor_asort_off[];\nextern const uint16_t rc_ctor_asort[];\n"
              "extern const uint8_t rc_sort_rep[];\nextern const uint16_t rc_rule_head[];\n"
              "extern const int8_t rc_rule_layer[];\nextern const int rc_nlayers;\nextern const int rc_nlaws;\n"
              "void rc_reset_constants(void);\nvoid rc_components_init(void);\nextern const int rc_nmemo;\n"
              "T *rc_construct(int ctor, T *const *kids);\nint rc_view(int sort, T *x, T **kids);\nbool rc_value_equal(int sort, T *a, T *b);\nT *rc_resume(void);\n"
              "bool rc_value_u64(int sort, T *x, uint64_t *v);\nbool rc_value_bytes(int sort, T *x, const uint8_t **p, size_t *n);\n"
              "T *rc_value_of_u64(int sort, uint64_t v);\nT *rc_value_of_bytes(int sort, const uint8_t *p, size_t n);\n"
              "size_t rc_value_items(int sort, T *x, RcItem *buf, size_t cap);\nsize_t rc_list_items(int sort, T **cursor, RcItem *buf, size_t cap);\n"
              "T *rc_call(int judgment, T **a);\nT *rc_start(int judgment, T **a);\n"
              "void rc_solve(int judgment, T **a, const RcK *k);\n#endif\n", h);
        fclose(h);
    }
    if (collection_report) {
        FILE *r = fopen(collection_report, "a");
        if (!r) die("cannot write %s", collection_report);
        int nregions = 0;
        for (int c = 0; c < nctors; c++) if (ctors[c].defined && ctors[c].region) nregions++;
        fprintf(r, "%s/%s (%s): unboxed values live across a collection %d (handoffs into collecting tail calls %d, "
                   "unboxed region values %d), their fields roots %d; unboxed at collection points that need no roots: "
                   "marked calls %d, unboxed returns through collecting tail calls %d, collecting tail calls with an unboxed "
                   "argument %d, regions with an unboxed argument %d; unboxed procedures %d, collecting judgments %d, regions %d\n",
                module_name, theory_name, wire_base, cr_handoff_collect + cr_region_unboxed_value, cr_handoff_collect,
                cr_region_unboxed_value, cr_rooted, cr_marked_unboxed, cr_unboxed_return_collect, cr_unboxed_arg_collect,
                cr_region_unboxed_arg, cr_unboxed_procs, n_tc > 0 ? n_tc : 0, nregions);
        fclose(r);
    }
}
const char *collection_report;


/* the glue of each component block: the component called with the parameters of its row, its
 * result given as the module's constructors */
void emit_component_glue(FILE *o) {
    for (int i = 0; i < nnative_ops; i++) {
        const NativeOp *b = &native_ops[i];
        if (!b->comp) continue;
        const Ctor *k = &ctors[b->ctor];
        const Sx *x = b->comp;
        const char *kind = x->v[0]->s;
        char rr_buf[220], ar_buf[220];
        const char *rr = view_rep(k->sort, rr_buf, sizeof rr_buf);
        #define CT(j) map_get(&ctor_map, x->v[j]->s)
        /* a comparator judgment called by the component: its frames closed before the component reads
         * the answer */
        if ((!strcmp(kind, "set-union") || !strcmp(kind, "set-remove")) && n_trmc)
            fprintf(o, "\nstatic T *rc_cmp_%d(T *a, T *b) { return %s(p%d(a, b)); }", i, closed(CT(1)), CT(1));
        fprintf(o, "\n/* block %s: %s answered by %s */\nstatic %sT *%s", b->name, k->name, kind,
                comp_glue_inline(b) ? "RC_BLOCK_INLINE " : "", b->fn); emit_params(o, k->arity); fputs(" {\n", o);
        if (!strcmp(kind, "equal")) {
            int as = k->asort[0];
            int ar = sorts[as].native;
            if (ar == RC_REP_INTERN || ar == RC_REP_BYTES)
                fprintf(o, "    return RC_EQ_%s(a0, a1) ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n",
                        view_rep(as, ar_buf, sizeof ar_buf), rr, CT(1), rr, CT(2));
            else
                fprintf(o, "    return a0 == a1 ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n", rr, CT(1), rr, CT(2));
        } else if (!strcmp(kind, "bytes-order") || !strcmp(kind, "nat-order") || !strcmp(kind, "structural-order")) {
            if (!strcmp(kind, "bytes-order"))
                fprintf(o, "    int c_ = RC_BYTES_CMP_%s(a0, a1);\n", view_rep(k->asort[0], ar_buf, sizeof ar_buf));
            else if (!strcmp(kind, "nat-order") && sorts[k->asort[0]].native == RC_REP_BINARY) fputs("    int c_ = rc_bn_cmp(a0, a1);\n", o);
            else if (!strcmp(kind, "nat-order")) fputs("    int c_ = rc_nat_cmp(a0, a1);\n", o);
            else fprintf(o, "    int c_ = rc_order_cmp(%d, a0, a1);\n", k->asort[0]);
            fprintf(o, "    return c_ < 0 ? RC_NUL_%s(%d) : c_ > 0 ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n", rr, CT(1), rr, CT(3), rr, CT(2));
        } else if (!strcmp(kind, "nat-lt") || !strcmp(kind, "nat-le")) {
            const char *op = !strcmp(kind, "nat-lt") ? "<" : "<=";
            if (sorts[k->asort[0]].native == RC_REP_BINARY)
                fprintf(o, "    return rc_bn_cmp(a0, a1) %s 0 ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n", op, rr, CT(1), rr, CT(2));
            else
                fprintf(o, "    return RC_IMM_VAL(a0) %s RC_IMM_VAL(a1) ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n", op, rr, CT(1), rr, CT(2));
        } else if (!strcmp(kind, "bytes-snoc")) {
            const char *hex = x->v[1]->s;
            size_t n = strlen(hex) / 2;
            fputs("    static const uint8_t s_[] = {", o);
            for (size_t j = 0; j < n; j++) fprintf(o, "%s0x%c%c", j ? ", " : "", hex[2 * j], hex[2 * j + 1]);
            fprintf(o, "};\n    return RC_BYTES_SNOC_%s(a0, s_, %zu);\n", view_rep(k->asort[0], ar_buf, sizeof ar_buf), n);
        } else if (!strcmp(kind, "nat-succ")) {
            fputs(sorts[k->sort].native == RC_REP_BINARY ? "    return rc_bn_succ(a0);\n" : "    return rc_nat_succ(a0);\n", o);
        } else if (!strcmp(kind, "nat-add")) {
            fputs(sorts[k->sort].native == RC_REP_BINARY ? "    return rc_bn_add(a0, a1);\n" : "    return rc_nat_add(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-max")) {
            fputs(sorts[k->sort].native == RC_REP_BINARY ? "    return rc_bn_cmp(a0, a1) < 0 ? a1 : a0;\n" : "    return rc_nat_max(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-pred")) {
            fputs(sorts[k->sort].native == RC_REP_BINARY ? "    return rc_bn_pred(a0);\n" : "    return rc_nat_pred(a0);\n", o);
        } else if (!strcmp(kind, "nat-xor")) {
            fputs("    return rc_bn_xor(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-or")) {
            fputs("    return rc_bn_or(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-and")) {
            fputs("    return rc_bn_and(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-andnot")) {
            fputs("    return rc_bn_andnot(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-multiply")) {
            fputs("    return rc_bn_mul(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-subtract")) {
            fputs("    return rc_bn_sub(a0, a1);\n", o);
        } else if (!strcmp(kind, "nat-trim")) {
            fputs("    return rc_bn_trim(a1, a0);\n", o);
        } else if (!strcmp(kind, "nat-push-bit")) {
            fprintf(o, "    return rc_bn_shl1_or(a1, a0 == RC_NUL_symbolic(%d));\n", sorts[k->sort].rp[3]);
        } else if (!strcmp(kind, "word-pack")) {
            fprintf(o, "    return rc_bn_pack(a1, RC_IMM_VAL(a0), %d);\n", sorts[k->asort[0]].width);
        } else if (!strcmp(kind, "word-to-nat")) {
            if (sorts[k->sort].native == RC_REP_BINARY)
                fputs("    return rc_bn_from_u64(RC_IMM_VAL(a0));\n", o);
            else
                fputs("    return a0;\n", o);
        } else if (!strcmp(kind, "bytes-length")) {
            if (sorts[k->sort].native == RC_REP_BINARY)
                fputs("    return rc_bn_from_u64((uint64_t)rc_sl_length(a0));\n", o);
            else
                fputs("    return RC_IMM((uint64_t)rc_sl_length(a0));\n", o);
        } else if (!strcmp(kind, "bytes-take")) {
            if (sorts[k->asort[0]].native == RC_REP_BINARY)
                fprintf(o, "    uint64_t n_;\n    if (!rc_bn_to_u64(a0, &n_) || n_ > (uint64_t)rc_sl_length(a1)) return RC_NUL_%s(%d);\n"
                           "    return RC_MK2_%s(%d, rc_sl_take(a1, (size_t)n_), rc_sl_drop(a1, (size_t)n_));\n", rr, CT(2), rr, CT(1));
            else
                fprintf(o, "    uint64_t n_ = RC_IMM_VAL(a0);\n    if (n_ > (uint64_t)rc_sl_length(a1)) return RC_NUL_%s(%d);\n"
                           "    return RC_MK2_%s(%d, rc_sl_take(a1, (size_t)n_), rc_sl_drop(a1, (size_t)n_));\n", rr, CT(2), rr, CT(1));
        } else if (!strcmp(kind, "bytes-equal")) {
            fprintf(o, "    return rc_sl_equal(a0, a1) ? RC_NUL_%s(%d) : RC_NUL_%s(%d);\n", rr, CT(1), rr, CT(2));
        } else if (!strcmp(kind, "bytes-reject-byte")) {
            unsigned long bv = strtoul(x->v[1]->s, NULL, 0);
            int okc = CT(2), errc = CT(3);
            fprintf(o, "    size_t i_ = rc_sl_find_byte(a0, (uint8_t)%luu);\n"
                       "    if (i_ == rc_sl_length(a0)) return RC_NUL_%s(%d);\n", bv, rr, okc);
            if (x->n == 4)
                fprintf(o, "    return RC_MK1_%s(%d, rc_sl_drop(a0, i_));\n", rr, errc);
            else {
                char tr_buf[220];
                fprintf(o, "    return RC_MK2_%s(%d, RC_NUL_%s(%d), rc_sl_drop(a0, i_));\n",
                        rr, errc, view_rep(ctors[errc].asort[0], tr_buf, sizeof tr_buf), CT(4));
            }
        } else if (!strcmp(kind, "bytes-check-utf8")) {
            unsigned long long lo = strtoull(x->v[1]->s, NULL, 0), hi = strtoull(x->v[2]->s, NULL, 0);
            int okc = CT(3);
            fprintf(o, "    size_t pos_ = 0;\n    int rc_ = rc_sl_check_utf8(a0, 0x%llxull, 0x%llxull, &pos_);\n"
                       "    if (rc_ == 0) return RC_NUL_%s(%d);\n", lo, hi, rr, okc);
            if (x->n == 6)
                fprintf(o, "    return RC_MK1_%s(rc_ == 1 ? %d : %d, rc_sl_drop(a0, pos_));\n", rr, CT(4), CT(5));
            else {
                int errc = CT(4);
                char tr_buf[220];
                const char *tr = view_rep(ctors[errc].asort[0], tr_buf, sizeof tr_buf);
                fprintf(o, "    return RC_MK2_%s(%d, rc_ == 1 ? RC_NUL_%s(%d) : RC_NUL_%s(%d), rc_sl_drop(a0, pos_));\n",
                        rr, errc, tr, CT(5), tr, CT(6));
            }
        } else if (!strcmp(kind, "bytes-drop-while")) {
            emit_mask_scan(o, x);
            fputs("    return rc_sl_drop(a0, i_);\n", o);
        } else if (!strcmp(kind, "bytes-span")) {
            emit_mask_scan(o, x);
            fprintf(o, "    return RC_MK2_%s(%d, rc_sl_take(a0, i_), rc_sl_drop(a0, i_));\n", rr, CT(5));
        } else if (!strcmp(kind, "slice-to-bytes")) {
            fputs("    return rc_intern_bytes(rc_sl_data(a0), rc_sl_length(a0));\n", o);
        } else if (!strcmp(kind, "bytes-take-bytes")) {
            if (sorts[k->asort[0]].native == RC_REP_BINARY)
                fputs("    uint64_t n_;\n    if (!rc_bn_to_u64(a0, &n_) || n_ > (uint64_t)rc_sl_length(a1)) return rc_intern_bytes(NULL, 0);\n"
                      "    return rc_intern_bytes(rc_sl_data(a1), (size_t)n_);\n", o);
            else
                fputs("    uint64_t n_ = RC_IMM_VAL(a0);\n    if (n_ > (uint64_t)rc_sl_length(a1)) return rc_intern_bytes(NULL, 0);\n"
                      "    return rc_intern_bytes(rc_sl_data(a1), (size_t)n_);\n", o);
        } else if (!strcmp(kind, "uleb")) {
            int dc = CT(1), mb = atoi(x->v[4]->s), lb = atoi(x->v[5]->s);
            const char *dr = sort_rep(ctors[dc].sort);
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a0);\n    size_t n_ = rc_sl_length(a0);\n    uint64_t v_ = 0;\n"
                       "    for (size_t i_ = 0; ; i_++) {\n"
                       "        if (i_ == n_) return RC_NUL_%s(%d);\n"
                       "        unsigned b_ = d_[i_];\n"
                       "        if (i_ == %d) { if (b_ >> %d) return RC_NUL_%s(%d); }\n"
                       "        v_ |= (uint64_t)(b_ & 0x7fu) << (7 * i_);\n"
                       "        if (!(b_ & 0x80u)) {\n"
                       "            if (i_ > 0 && b_ == 0) return RC_NUL_%s(%d);\n"
                       "            return RC_MK2_%s(%d, rc_bn_from_u64(v_), rc_sl_drop(a0, i_ + 1));\n"
                       "        }\n    }\n",
                    dr, CT(2), mb - 1, lb, dr, CT(3), dr, CT(3), dr, dc);
        } else if (!strcmp(kind, "tagged-le2")) {
            int dc = CT(1), ma = atoi(x->v[3]->s);
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a0);\n    size_t n_ = rc_sl_length(a0);\n"
                       "    if (n_ < (size_t)%d) return RC_NUL_%s(%d);\n"
                       "    unsigned h_ = d_[0], tag_ = h_ >> 6, op_ = h_ & 0x3fu;\n"
                       "    static const uint8_t pl_[4] = {0, 1, 2, 4};\n"
                       "    size_t p_ = pl_[tag_];\n"
                       "    if (n_ < 1u + p_) return RC_NUL_%s(%d);\n"
                       "    uint64_t v_ = 0;\n"
                       "    if (tag_ == 1u) v_ = (uint64_t)d_[1];\n"
                       "    else if (tag_ == 2u) v_ = (uint64_t)d_[1] | ((uint64_t)d_[2] << 8);\n"
                       "    else if (tag_ == 3u) v_ = (uint64_t)d_[1] | ((uint64_t)d_[2] << 8) | ((uint64_t)d_[3] << 16) | ((uint64_t)d_[4] << 24);\n",
                    ma, rr, CT(2), rr, CT(2));
            if (ctors[dc].arity == 3) {
                bool imm0 = REP_IMMNAT(sorts[ctors[dc].asort[0]].native);
                bool imm1 = REP_IMMNAT(sorts[ctors[dc].asort[1]].native);
                fprintf(o, "    return RC_MK3_%s(%d, %s(op_), %s(v_), rc_sl_drop(a0, 1u + p_));\n",
                        rr, dc, imm0 ? "RC_IMM" : "rc_bn_from_u64", imm1 ? "RC_IMM" : "rc_bn_from_u64");
            } else {
                int r0 = sorts[ctors[dc].asort[0]].native;
                bool imm0 = (r0 == RC_REP_WORD || REP_IMMNAT(r0));
                bool imm1 = REP_IMMNAT(sorts[ctors[dc].asort[1]].native);
                bool imm2 = REP_IMMNAT(sorts[ctors[dc].asort[2]].native);
                fprintf(o, "    return RC_MK4_%s(%d, %s(op_), %s(1u + p_), %s(v_), rc_sl_drop(a0, 1u + p_));\n",
                        rr, dc, imm0 ? "RC_IMM" : "rc_bn_from_u64",
                        imm1 ? "RC_IMM" : "rc_bn_from_u64", imm2 ? "RC_IMM" : "rc_bn_from_u64");
            }
        } else if (!strcmp(kind, "bytes-read-le-word")) {
            int dc = CT(1), nd = CT(2);
            bool imm_w = REP_IMMNAT(sorts[k->asort[0]].native);
            if (imm_w)
                fputs("    uint64_t w_ = RC_IMM_VAL(a0); bool w_ok_ = true;\n", o);
            else
                fputs("    uint64_t w_ = 0; bool w_ok_ = rc_bn_to_u64(a0, &w_);\n", o);
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a1);\n    size_t n_ = rc_sl_length(a1);\n"
                       "    if (__builtin_expect(!w_ok_ || w_ > (uint64_t)n_, 0)) return RC_NUL_%s(%d);\n"
                       "    size_t sw_ = (size_t)w_;\n    T *val_;\n"
                       "    if (__builtin_expect(sw_ <= 8u, 1)) {\n"
                       "        uint64_t v_ = 0;\n"
                       "        for (size_t i_ = sw_; i_-- > 0; ) v_ = (v_ << 8) | (uint64_t)d_[i_];\n"
                       "        val_ = rc_bn_from_u64(v_);\n"
                       "    } else {\n"
                       "        val_ = RC_IMM(0u);\n"
                       "        for (size_t i_ = sw_; i_-- > 0; ) val_ = rc_bn_pack(val_, (uint64_t)d_[i_], 8u);\n"
                       "    }\n"
                       "    return RC_MK2_%s(%d, val_, rc_sl_drop(a1, sw_));\n",
                    rr, nd, rr, dc);
        } else if (!strcmp(kind, "bytes-read-le-record")) {
            int w = atoi(x->v[1]->s), okc = CT(2);
            const Sx *bits = x->v[4];
            int b0 = bits->n == 2 ? map_get(&ctor_map, bits->v[0]->s) : -1;
            int b1 = bits->n == 2 ? map_get(&ctor_map, bits->v[1]->s) : -1;
            int bit_sort = b0 >= 0 ? ctors[b0].sort : -1;
            char br_buf[220];
            const char *br = bit_sort >= 0 ? view_rep(bit_sort, br_buf, sizeof br_buf) : "";
            int nf = x->n - 5;
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a0);\n    size_t n_ = rc_sl_length(a0);\n"
                       "    if (__builtin_expect(n_ < (size_t)%d, 0)) return ", w);
            emit_err_expr(o, x->v[3], rr);
            fputs(";\n    uint64_t w_ = 0;\n", o);
            if (w == 8) {
                fputs("#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__\n"
                      "    memcpy(&w_, d_, 8u);\n#else\n"
                      "    for (size_t i_ = 8u; i_-- > 0; ) w_ = (w_ << 8) | (uint64_t)d_[i_];\n#endif\n", o);
            } else {
                fprintf(o, "    for (size_t i_ = (size_t)%d; i_-- > 0; ) w_ = (w_ << 8) | (uint64_t)d_[i_];\n", w);
            }
            fprintf(o, "    return RC_MK%d_%s(%d", ctors[okc].arity, rr, okc);
            for (int f = 0; f < nf; f++) {
                int lo = atoi(x->v[5 + f]->v[0]->s);
                int fw = atoi(x->v[5 + f]->v[1]->s);
                uint64_t mask = fw == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << fw) - 1u);
                int as = ctors[okc].asort[f], rep = sorts[as].native;
                fputs(", ", o);
                if (as == bit_sort) {
                    fprintf(o, "(((w_ >> %d) & 1u) ? RC_NUL_%s(%d) : RC_NUL_%s(%d))", lo, br, b1, br, b0);
                } else if (rep == RC_REP_BINARY) {
                    fprintf(o, "rc_bn_from_u64((w_ >> %d) & 0x%llxull)", lo, (unsigned long long)mask);
                } else {
                    fprintf(o, "RC_IMM((w_ >> %d) & 0x%llxull)", lo, (unsigned long long)mask);
                }
            }
            if (ctors[okc].arity == nf + 1)
                fprintf(o, ", rc_sl_drop(a0, (size_t)%d)", w);
            fputs(");\n", o);
        } else if (!strcmp(kind, "bytes-read-le-words")) {
            int w = atoi(x->v[1]->s), okc = CT(2), cc = CT(4), nl = CT(5);
            unsigned long long rmask = strtoull(x->v[6]->s, NULL, 0);
            char lr_buf[220];
            const char *lr = view_rep(ctors[cc].sort, lr_buf, sizeof lr_buf);
            bool imm_cnt = REP_IMMNAT(sorts[k->asort[0]].native);
            bool imm_el = REP_IMMNAT(sorts[ctors[cc].asort[0]].native);
            if (imm_cnt)
                fputs("    uint64_t cnt_ = RC_IMM_VAL(a0); bool cnt_ok_ = true;\n", o);
            else
                fputs("    uint64_t cnt_ = 0; bool cnt_ok_ = rc_bn_to_u64(a0, &cnt_);\n", o);
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a1);\n    size_t n_ = rc_sl_length(a1), pos_ = 0;\n"
                       "    uint64_t ws_s_[64]; uint64_t *ws_ = ws_s_; size_t cap_ = 64u, got_ = 0;\n"
                       "    int err_ = 0;\n"
                       "    for (uint64_t idx_ = 0; !cnt_ok_ || idx_ < cnt_; idx_++) {\n"
                       "        if (__builtin_expect(n_ - pos_ < (size_t)%d, 0)) { err_ = 1; break; }\n"
                       "        uint64_t v_ = 0;\n", w);
            if (w == 8) {
                fputs("#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__\n"
                      "        memcpy(&v_, d_ + pos_, 8u);\n#else\n"
                      "        for (size_t j_ = 8u; j_-- > 0; ) v_ = (v_ << 8) | (uint64_t)d_[pos_ + j_];\n#endif\n", o);
            } else {
                fprintf(o, "        for (size_t j_ = (size_t)%d; j_-- > 0; ) v_ = (v_ << 8) | (uint64_t)d_[pos_ + j_];\n", w);
            }
            if (rmask != 0ull) {
                fprintf(o, "        if (__builtin_expect((v_ & 0x%llxull) != 0ull, 0)) { err_ = 2; break; }\n", rmask);
            }
            fputs("        if (__builtin_expect(got_ == cap_, 0)) {\n"
                  "            size_t nc_ = cap_ * 2u;\n"
                  "            uint64_t *nw_ = (uint64_t *)(ws_ == ws_s_ ? malloc(nc_ * sizeof(uint64_t)) : realloc(ws_, nc_ * sizeof(uint64_t)));\n"
                  "            if (!nw_) {\n"
                  "                if (ws_ != ws_s_) free(ws_);\n"
                  "                rc_refinement_fail(\"out of memory (bytes-read-le-words)\");\n"
                  "            }\n"
                  "            if (ws_ == ws_s_) memcpy(nw_, ws_s_, got_ * sizeof(uint64_t));\n"
                  "            ws_ = nw_; cap_ = nc_;\n"
                  "        }\n"
                  "        ws_[got_++] = v_;\n", o);
            fprintf(o, "        pos_ += (size_t)%d;\n    }\n"
                       "    if (__builtin_expect(err_ != 0, 0)) {\n"
                       "        if (ws_ != ws_s_) free(ws_);\n"
                       "        if (err_ == 1) return ", w);
            emit_err_expr(o, x->v[3], rr);
            fputs(";\n        return ", o);
            emit_err_expr(o, x->v[7], rr);
            fprintf(o, ";\n    }\n    T *list_ = RC_NUL_%s(%d);\n"
                       "    for (size_t i_ = got_; i_-- > 0; )\n"
                       "        list_ = RC_MK2_%s(%d, %s(ws_[i_]), list_);\n"
                       "    if (__builtin_expect(ws_ != ws_s_, 0)) free(ws_);\n"
                       "    return RC_MK2_%s(%d, list_, rc_sl_drop(a1, pos_));\n",
                    lr, nl, lr, cc, imm_el ? "RC_IMM" : "rc_bn_from_u64", rr, okc);
        } else if (!strcmp(kind, "tagged-le2-chunk")) {
            int dn = CT(1), mr = CT(2), sh = CT(3), cc = CT(4), nl = CT(5), ma = atoi(x->v[6]->s);
            char lr_buf[220];
            const char *lr = view_rep(ctors[cc].sort, lr_buf, sizeof lr_buf);
            bool imm_lim = REP_IMMNAT(sorts[k->asort[0]].native);
            bool imm_op = REP_IMMNAT(sorts[ctors[cc].asort[0]].native);
            bool imm_da = REP_IMMNAT(sorts[ctors[cc].asort[1]].native);
            if (imm_lim)
                fputs("    uint64_t lim_ = RC_IMM_VAL(a0); bool lim_ok_ = true;\n", o);
            else
                fputs("    uint64_t lim_ = 0; bool lim_ok_ = rc_bn_to_u64(a0, &lim_);\n", o);
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a1);\n"
                       "    size_t n_ = rc_sl_length(a1), pos_ = 0, cnt_ = 0, cap_ = 512u;\n"
                       "    uint8_t ops_s_[512]; uint32_t datas_s_[512];\n"
                       "    uint8_t *ops_ = ops_s_; uint32_t *datas_ = datas_s_;\n"
                       "    int res_c_ = %d;\n"
                       "    static const uint8_t pl_[4] = {0, 1, 2, 4};\n"
                       "    static const uint32_t pm_[4] = {0u, 0xffu, 0xffffu, 0xffffffffu};\n"
                       "    (void)pm_;\n"
                       "    while (!lim_ok_ || cnt_ < lim_) {\n"
                       "        size_t rem_ = n_ - pos_;\n"
                       "        if (__builtin_expect(rem_ < (size_t)%d, 0)) { res_c_ = %d; break; }\n"
                       "        unsigned h_ = d_[pos_], tag_ = h_ >> 6, op_ = h_ & 0x3fu;\n"
                       "        size_t step_ = (size_t)1u + pl_[tag_];\n"
                       "        if (%d < 5 && __builtin_expect(rem_ < step_, 0)) { res_c_ = %d; break; }\n"
                       "        uint32_t v_ = 0;\n"
                       "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__\n"
                       "        if (%d >= 5 || rem_ >= 5u) {\n"
                       "            uint32_t raw_; memcpy(&raw_, d_ + pos_ + 1u, 4u); v_ = raw_ & pm_[tag_];\n"
                       "        } else\n"
                       "#endif\n"
                       "        {\n"
                       "            if (tag_ == 1u) v_ = (uint32_t)d_[pos_ + 1];\n"
                       "            else if (tag_ == 2u) v_ = (uint32_t)d_[pos_ + 1] | ((uint32_t)d_[pos_ + 2] << 8);\n"
                       "            else if (tag_ == 3u) v_ = (uint32_t)d_[pos_ + 1] | ((uint32_t)d_[pos_ + 2] << 8) | ((uint32_t)d_[pos_ + 3] << 16) | ((uint32_t)d_[pos_ + 4] << 24);\n"
                       "        }\n"
                       "        pos_ += step_;\n"
                       "        if (__builtin_expect(op_ == 0u, 0)) { res_c_ = %d; break; }\n"
                       "        if (__builtin_expect(cnt_ == cap_, 0)) {\n"
                       "            size_t nc_ = cap_ * 2u;\n"
                       "            uint8_t *no_ = (uint8_t *)(ops_ == ops_s_ ? malloc(nc_) : realloc(ops_, nc_));\n"
                       "            uint32_t *nd_ = (uint32_t *)(datas_ == datas_s_ ? malloc(nc_ * sizeof(uint32_t)) : realloc(datas_, nc_ * sizeof(uint32_t)));\n"
                       "            if (!no_ || !nd_) {\n"
                       "                if (no_ && no_ != ops_s_) free(no_); else if (ops_ != ops_s_) free(ops_);\n"
                       "                if (nd_ && nd_ != datas_s_) free(nd_); else if (datas_ != datas_s_) free(datas_);\n"
                       "                rc_refinement_fail(\"out of memory (tagged-le2-chunk)\");\n"
                       "            }\n"
                       "            if (ops_ == ops_s_) memcpy(no_, ops_s_, cnt_);\n"
                       "            if (datas_ == datas_s_) memcpy(nd_, datas_s_, cnt_ * sizeof(uint32_t));\n"
                       "            ops_ = no_; datas_ = nd_; cap_ = nc_;\n"
                       "        }\n"
                       "        ops_[cnt_] = (uint8_t)op_; datas_[cnt_] = v_; cnt_++;\n"
                       "    }\n"
                       "    T *cmds_ = RC_NUL_%s(%d);\n",
                    mr, ma, sh, ma, sh, ma, dn, lr, nl);
            if (sorts[ctors[cc].sort].native == RC_REP_SYMBOLIC) {
                const char *op_fn = (imm_op || sorts[ctors[cc].asort[0]].native == RC_REP_BINARY) ? "RC_IMM" : "rc_bn_from_u64";
                const char *da_fn = (imm_da || sorts[ctors[cc].asort[1]].native == RC_REP_BINARY) ? "RC_IMM" : "rc_bn_from_u64";
                fprintf(o, "    const size_t csz_ = sizeof(TH) + 3u * sizeof(T *);\n"
                           "    if (__builtin_expect(cnt_ > 0 && cnt_ <= (size_t)(rc_hlim - rc_hp) / csz_, 1)) {\n"
                           "        char *slab_ = rc_hp;\n"
                           "        rc_hp = slab_ + cnt_ * csz_;\n"
                           "        for (size_t i_ = cnt_; i_-- > 0; ) {\n"
                           "            T *nd_ = (T *)(slab_ + i_ * csz_);\n"
                           "            *(TH *)nd_ = (TH){ %du, RC_SPACE_YOUNG, 0, 3u };\n"
                           "            nd_->k[0] = %s(ops_[i_]);\n"
                           "            nd_->k[1] = %s(datas_[i_]);\n"
                           "            nd_->k[2] = cmds_;\n"
                           "            cmds_ = nd_;\n"
                           "            RC_PROF_OBJ();\n"
                           "        }\n"
                           "    } else {\n"
                           "        for (size_t i_ = cnt_; i_-- > 0; )\n"
                           "            cmds_ = RC_MK3_%s(%d, %s(ops_[i_]), %s(datas_[i_]), cmds_);\n"
                           "    }\n",
                        cc, op_fn, da_fn, lr, cc, op_fn, da_fn);
            } else {
                fprintf(o, "    for (size_t i_ = cnt_; i_-- > 0; )\n"
                           "        cmds_ = RC_MK3_%s(%d, %s(ops_[i_]), %s(datas_[i_]), cmds_);\n",
                        lr, cc, imm_op ? "RC_IMM" : "rc_bn_from_u64", imm_da ? "RC_IMM" : "rc_bn_from_u64");
            }
            fprintf(o, "    if (__builtin_expect(ops_ != ops_s_, 0)) free(ops_);\n"
                       "    if (__builtin_expect(datas_ != datas_s_, 0)) free(datas_);\n"
                       "    return RC_MK2_%s(res_c_, cmds_, rc_sl_drop(a1, pos_));\n", rr);
        } else if (!strcmp(kind, "fnv-hash")) {
            unsigned long long basis = strtoull(x->v[1]->s, NULL, 0), prime = strtoull(x->v[2]->s, NULL, 0), bits = strtoull(x->v[3]->s, NULL, 0);
            /* ((h xor b) * PRIME) mod 2^BITS: the product mod 2^64 (unsigned wrap), then the low BITS bits */
            unsigned long long mask = bits == 64 ? ~0ull : (1ull << bits) - 1;
            fprintf(o, "    const uint8_t *d_ = rc_sl_data(a0);\n    size_t n_ = rc_sl_length(a0);\n    uint64_t h_ = %lluull;\n"
                       "    for (size_t i_ = 0; i_ < n_; i_++) h_ = ((h_ ^ d_[i_]) * %lluull) & %lluull;\n    return rc_bn_from_u64(h_);\n",
                    basis, prime, mask);
        } else if (!strcmp(kind, "set-union") || !strcmp(kind, "set-remove")) {
            int ls = !strcmp(kind, "set-union") ? k->asort[0] : k->asort[1], nil = -1, cons = -1;
            for (int c = 0; c < nctors; c++)
                if (!ctors[c].defined && ctors[c].sort == ls) { if (ctors[c].arity == 0) nil = c; else cons = c; }
            fprintf(o, "    static const RcSetDesc d_ = {%d, %d, %d, %d, %d};\n", nil, cons, CT(2), CT(3), CT(4));
            /* the comparator's own derivations are inside the block: a block is one trace event */
            char cmp[32];
            if (n_trmc) snprintf(cmp, sizeof cmp, "rc_cmp_%d", i); else snprintf(cmp, sizeof cmp, "p%d", CT(1));
            fprintf(o, "    int tr_ = rc_trace_on; rc_trace_on = 0;\n    T *r_ = rc_%s(&d_, %s, a0, a1);\n    rc_trace_on = tr_;\n    return r_;\n",
                    !strcmp(kind, "set-union") ? "set_union" : "set_remove", cmp);
        } else if (!strcmp(kind, "table-get")) fputs("    return rc_table_get(a0, a1);\n", o);
        else if (!strcmp(kind, "table-put")) fputs("    return rc_table_put(a0, a1);\n", o);
        else if (!strcmp(kind, "table-set")) fputs("    return rc_table_set(a0, a1, a2);\n", o);
        else if (!strcmp(kind, "table-next")) fputs("    return rc_table_next(a0);\n", o);
        else if (!strcmp(kind, "table-empty")) fputs("    return rc_table_empty();\n", o);
        else if (!strcmp(kind, "symmap-get"))
            fprintf(o, "    T *v_;\n    return rc_symmap_lookup(a0, a1, &v_) ? RC_MK1_%s(%d, v_) : RC_NUL_%s(%d);\n", rr, CT(2), rr, CT(1));
        else if (!strcmp(kind, "symmap-put")) fputs("    return rc_symmap_put(a0, a1, a2);\n", o);
        else die("block %s: no glue for %s", b->name, kind);
        #undef CT
        fputs("}\n", o);
    }
}
