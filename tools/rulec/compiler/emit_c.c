/* emit_c.c - see rulec.h */
#include "rulec.h"

bool pat_has_var(const Pat *p) {
    if (p->var >= 0) return true;
    for (int i = 0; i < p->n; i++) if (pat_has_var(p->k[i])) return true;
    return false;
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
        snprintf(out, cap, "a%d", x->p[0]);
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
    if (p->var != -1 || p->ctor < 0) return;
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
    if (x->var != -1 || y->var != -1 || x->ctor != y->ctor || x->n != y->n) return false;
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
        char e[16];
        snprintf(e, sizeof e, "a%d", a);
        if (occ_in(r->lhs->k[a], p, e, out, cap)) return true;
    }
    for (int j = 0; j < upto && j < r->np; j++) {
        if (r->p[j].relation || (j < 512 && cur_prem_unbox[j])) continue;
        char e[16];
        snprintf(e, sizeof e, "t%d", j);
        if (occ_in(r->p[j].tgt, p, e, out, cap)) return true;
    }
    return false;
}
/* the variables a build reads, skipping subterms that are reused */
static void mark_used_build(const Rule *r, int upto, const Pat *p) {
    char e[8192];
    if (occ_find(r, upto, p, e, sizeof e)) return;
    if (p->var >= 0) { var_used[p->var] = true; return; }
    for (int i = 0; i < p->n; i++) mark_used_build(r, upto, p->k[i]);
}
static void emit_build_now(FILE *o, const Pat *p);
void emit_build(FILE *o, const Pat *p) {
    char e[8192];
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
    if (p->var >= 0) { fprintf(o, "v%d", p->var); return; }
    const Ctor *c = &ctors[p->ctor];
    int rep = sorts[c->sort].native;
    if (rep == RC_REP_RECORDS) die("rule builds %s, but its sort is read through the record cursor", c->name);
    char vr[220];
    const char *vrep = view_rep(c->sort, vr, sizeof vr);
    if (p->n == 0) { fprintf(o, "RC_NUL_%s(%d)", vrep, p->ctor); return; }
    if (p->n > 8) {
        /* more than eight children: the representation's array form */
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
    if (p->var >= 0) { if (var_used[p->var]) fprintf(o, "        T *v%d = %s;\n", p->var, e); return; }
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
        snprintf(fail_target_act, sizeof fail_target_act, "return rc_fail_target(%d);", judgment);
        snprintf(fail_call_act, sizeof fail_call_act, "return (T *)0;");
        snprintf(fail_row_act, sizeof fail_row_act, "return rc_no_row(%d);", judgment);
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
            fprintf(o, "        if (!rc_value_equal(%d, %s, v%d)) %s\n", p->sort, e, p->var, fail_target_act);
        else if (cur_eqv && cur_eqv[p->var] && pr == RC_REP_ATOMS)
            fprintf(o, "        if (!rc_atoms_equal(%s, v%d)) %s\n", e, p->var, fail_target_act);
        else if (cur_eqv && cur_eqv[p->var] && (pr == RC_REP_INTERN || pr == RC_REP_BYTES)) {
            char vr[220];
            fprintf(o, "        if (!RC_EQ_%s(%s, v%d)) %s\n", view_rep(p->sort, vr, sizeof vr), e, p->var, fail_target_act);
        }
        else if (cur_eqv && cur_eqv[p->var]) fprintf(o, "        if (!rc_term_equal(%s, v%d)) %s\n", e, p->var, fail_target_act);
        else if (var_used[p->var]) fprintf(o, "        T *v%d = %s;\n", p->var, e);
        return;
    }
    char vr[220];
    const char *vrep = view_rep(p->sort, vr, sizeof vr);
    if (!irrefutable(p))
        fprintf(o, "        if (RC_TAG_%s(%s) != %d) %s\n", vrep, e, p->ctor, fail_target_act);
    for (int i = 0; i < p->n; i++) {
        if (!pat_has_used_var(p->k[i]) && irrefutable(p->k[i]) && !pat_tests_bound(p->k[i], cur_eqv)) continue;
        int t = tmpno++;
        fprintf(o, "        T *m%d = RC_KID_%s(%s, %d);\n", t, vrep, e, i);
        char sub[64];
        snprintf(sub, sizeof sub, "m%d", t);
        emit_tgt_match(o, p->k[i], sub, judgment);
    }
}

const char *target_label(int child, char *buf, size_t cap) {
    Node *x = &nodes[child];
    if (x->kind == N_LEAF && x->ncand > 1) snprintf(buf, cap, "l%d", child);
    else if (x->kind == N_LEAF) snprintf(buf, cap, "r%d", x->rule);
    else if (x->kind == N_FAIL) snprintf(buf, cap, "f");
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
            if (has_self_tail[c] && !(may_pend && may_pend[c]) && !has_trial[c] &&
                !(reaches_sp[c] && c != safepoint_ctor))
                self_loop_elig[c] = true;
            continue;
        }
        if (has_self_tail[c] && !(may_pend && may_pend[c]) && !has_trial[c] &&
            !(reaches_sp[c] && c != safepoint_ctor) &&
            !(cache_constants && k->arity == 0 && c != safepoint_ctor))
            self_loop_elig[c] = true;
        if (compact_code) continue;
        if (c == safepoint_ctor || reaches_sp[c] || (may_pend && may_pend[c]) || has_trial[c]) continue;
        if (k->arity > 0 && sort_unboxable[k->sort]) unbox_ret_elig[c] = true;
        for (int pos = 0; pos < k->arity && pos < 16; pos++) {
            if (sort_prod_ctor[k->asort[pos]] >= 0)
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
    int vp_ctor[256];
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
            VarScan vars[256];
            int nvars = 0;
            vars[nvars++] = (VarScan){false, -1, -1};
            if (need_u[c]) vars[nvars++] = (VarScan){true, -1, -1};
            for (int pos = 0; pos < k->arity && pos < 16; pos++) {
                if (need_ua[c] & (1u << pos)) vars[nvars++] = (VarScan){false, pos, -1};
                if (need_uau[c] & (1u << pos)) vars[nvars++] = (VarScan){true, pos, -1};
                if (need_pa[c] & (1u << pos)) vars[nvars++] = (VarScan){false, -1, pos};
                if (need_pau[c] & (1u << pos)) vars[nvars++] = (VarScan){true, -1, pos};
            }
            for (int ui = 0; ui < nupap && nvars < 256; ui++)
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
                    if (r->nv > 256) die("rule %s: more than 256 variables", r->label);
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

static void emit_rule_code(FILE *o, int c, const Rule *r, bool shared, bool trial, bool may_tail) {
    Ctor *k = &ctors[c];
    var_used = xcalloc((size_t)(r->nv ? r->nv : 1), 1);
    bool tail = r->tail && may_tail;
    int handoff_pos[512];
    rule_prem_plan(r, tail, trial, shared, handoff_pos, cur_prem_unbox);
    int vp_ctor[256];
    VarProd vp_full[256];
    if (r->nv > 256) die("rule %s: more than 256 variables", r->label);
    rule_compute_vp(r, c, cur_ua_pos, cur_pa_pos, cur_prem_unbox, handoff_pos, vp_ctor, vp_full);
    cur_var_prod = vp_full;
    int call_pa_arr[512];
    for (int j = 0; j < r->np && j < 512; j++) {
        call_pa_arr[j] = -1;
        if (r->p[j].relation || (shared && j == 0)) continue;
        if (tail && !trial && trmc_w && trmc_w[r->id] >= 0 && j >= r->np - 2) continue;
        int in_pos = j > 0 ? handoff_pos[j - 1] : -1;
        if (!trial && !cur_no_unbox)
            call_pa_arr[j] = rule_find_call_pa(r->p[j].src->ctor, r->p[j].src, in_pos, vp_ctor);
    }
    for (int j = 0; j < r->np; j++) {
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
        for (int v = 0; r->p[j].eqv && v < r->nv; v++) if (r->p[j].eqv[v]) var_used[v] = true;   /* compared */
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
        char arg[16];
        snprintf(arg, sizeof arg, "a%d", a);
        emit_lhs_bind(o, r->lhs->k[a], arg);
    }
    if (!trial) fprintf(o, "        RC_RULE(%d);\n", r->id);
    tmpno = 0;
    for (int j = 0; j < r->np; j++) {
        Prem *p = &r->p[j];
        occ_upto = j;
        if (p->relation && p->test >= 0) {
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
        if (last_tail && trial) fprintf(o, "        if (rc_trace_on) rc_trial_end(tm_, %d);\n        RC_COUNT_RULE(%d);\n", r->id, r->id);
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
        } else {
            bool wrap_unbox = last_tail && cur_ret_unbox && !want_u;
            if (last_tail) {
                if (wrap_unbox) { fputs("        return ", o); emit_unbox_call(o, k->sort); }
                else fprintf(o, "        %sreturn ", must ? "RC_TAIL " : "");
            } else if (want_u) {
                fprintf(o, "        RcBox%d u%d = ", sort_max_arity[ctors[callee].sort], j);
            } else {
                fprintf(o, "        T *t%d = ", j);
                emit_call_open(o, callee);
            }
            if (in_pos >= 0 && call_pa >= 0 && want_u) fprintf(o, "upap%d_%d_%d_u(", callee, in_pos, call_pa);
            else if (in_pos >= 0 && call_pa >= 0) fprintf(o, "upap%d_%d_%d(", callee, in_pos, call_pa);
            else if (in_pos >= 0 && want_u) fprintf(o, "uap%d_%d_u(", callee, in_pos);
            else if (in_pos >= 0) fprintf(o, "uap%d_%d(", callee, in_pos);
            else if (call_pa >= 0 && want_u) fprintf(o, "pap%d_%d_u(", callee, call_pa);
            else if (call_pa >= 0) fprintf(o, "pap%d_%d(", callee, call_pa);
            else if (want_u) fprintf(o, "up%d(", callee);
            else if (!cur_no_peel && !trial && !cur_no_unbox && ctors[callee].scc != k->scc && peel_elig && peel_elig[callee])
                fprintf(o, "peel%d(", callee);
            else fprintf(o, "p%d(", callee);
            for (int a = 0; a < p->src->n; a++) {
                if (a) fputs(", ", o);
                if (a == in_pos) {
                    int ma = sort_max_arity[ctors[callee].asort[in_pos]];
                    fprintf(o, "u%d.tag", j - 1);
                    for (int qi = 0; qi < ma; qi++) fprintf(o, ", u%d.k%d", j - 1, qi);
                } else if (a == call_pa) {
                    int P = sort_prod_ctor[ctors[callee].asort[call_pa]];
                    emit_prod_arg_fields(o, p->src->k[a], P);
                } else {
                    emit_build(o, p->src->k[a]);
                }
            }
            fputs(")", o);
            if (wrap_unbox) fputs(")", o);
            else if (!last_tail && !want_u) emit_call_close(o);
            fputs(";\n", o);
            if (last_tail) break;
            if (want_u) fprintf(o, "        if (u%d.tag == 0xFFFFu) %s\n", j, fail_call_act);
            else fprintf(o, "        if (!t%d) %s\n", j, fail_call_act);
        }
        if (j < 512 && handoff_pos[j] >= 0) continue;
        cur_eqv = p->eqv;
        if (j < 512 && cur_prem_unbox[j]) {
            emit_tgt_match_unbox(o, p->tgt, j, c);
        } else {
            char tv[16];
            snprintf(tv, sizeof tv, "t%d", j);
            emit_tgt_match(o, p->tgt, tv, c);
        }
        cur_eqv = NULL;
    }
    if (!tail || (shared && r->np == 1)) {
        if (trial) fprintf(o, "        if (rc_trace_on) rc_trial_end(tm_, %d);\n        RC_COUNT_RULE(%d);\n", r->id, r->id);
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
            fputs("        return ", o);
            if (tail) fputs("t0", o); else emit_build(o, r->rhs);
            fputs(";\n", o);
        }
    }
    cur_var_prod = NULL;
    occ_rule = NULL;
    for (int j = 0; j < r->np && j < 512; j++) cur_prem_unbox[j] = false;
    free(var_used);
    var_used = NULL;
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
    fprintf(o, "l%d: {\n        size_t tm_ = 0, ts_ = 0; (void)ts_;\n        if (rc_trace_on) tm_ = rc_trial_begin();\n", leaf);
    if (shared) {
        const Prem *p = &r0->p[0];
        var_used = xcalloc((size_t)(r0->nv ? r0->nv : 1), 1);
        mark_used(p->src);
        lhs_tmpno = 0;
        for (int a = 0; a < ctors[c].arity; a++) { char arg[16]; snprintf(arg, sizeof arg, "a%d", a); emit_lhs_bind(o, r0->lhs->k[a], arg); }
        fputs("        T *s_ = ", o);
        emit_call_open(o, p->src->ctor);
        fprintf(o, "p%d(", p->src->ctor);
        for (int a = 0; a < p->src->n; a++) { if (a) fputs(", ", o); emit_build(o, p->src->k[a]); }
        fputs(")", o);
        emit_call_close(o);
        fprintf(o, ";\n        if (!s_) { if (rc_trace_on) rc_trial_end(tm_, %d); return (T *)0; }\n", r0->id);
        free(var_used); var_used = NULL;
    }
    fputs("        if (rc_trace_on) ts_ = rc_trace_len;\n", o);
    for (int i = 0; i < x->ncand; i++) {
        const Rule *r = &rules[x->cand[i]];
        bool last = i == x->ncand - 1;
        char next[32], end[96];
        snprintf(next, sizeof next, "c%d_%d", leaf, i + 1);
        snprintf(end, sizeof end, "if (rc_trace_on) rc_trial_end(tm_, %d);", r->id);
        set_fail_actions(c, last ? NULL : next, end);
        if (i == 0) fprintf(o, "    { /* %s */\n", r->label);
        else fprintf(o, "    c%d_%d: { /* %s */\n", leaf, i, r->label);
        if (i > 0) fputs("        if (rc_trace_on) rc_trace_len = ts_;\n", o);
        emit_rule_code(o, c, r, shared, true, last);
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
static void emit_rules_body_to(FILE *o, int c) {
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
            fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : "f");
            if (ch < 0 || nodes[ch].kind == N_FAIL) fail_used = true;
            continue;
        }
        if (cur_ua_pos >= 0 && oc->p[0] == cur_ua_pos && oc->len == 2 && node_ua_ctor &&
            node_ua_ctor[order[i]] >= 0 && ctor_field_prod[node_ua_ctor[order[i]]][oc->p[1]] >= 0) {
            int P = ctor_field_prod[node_ua_ctor[order[i]]][oc->p[1]];
            int ch = x->dflt;
            for (int j = 0; j < x->ncase; j++) if (x->cctor[j] == P) { ch = x->cchild[j]; break; }
            fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : "f");
            if (ch < 0 || nodes[ch].kind == N_FAIL) fail_used = true;
            continue;
        }
        if ((cur_ret_unbox || cur_ua_pos >= 0 || cur_pa_pos >= 0) && sort_only_ctor) {
            int sw_sort = oc->s[oc->len - 1];
            int P = sort_only_ctor[sw_sort];
            if (P >= 0) {
                int ch = x->dflt;
                for (int j = 0; j < x->ncase; j++) if (x->cctor[j] == P) { ch = x->cchild[j]; break; }
                fprintf(o, "n%d: goto %s;\n", order[i], ch >= 0 ? target_label(ch, lab, sizeof lab) : "f");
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
        fprintf(o, " default: goto %s; }\n", x->dflt >= 0 ? target_label(x->dflt, lab, sizeof lab) : "f");
        if (x->dflt < 0 || nodes[x->dflt].kind == N_FAIL) fail_used = true;
    }
    /* rules alone at a leaf */
    bool *alone = xcalloc((size_t)(nrules ? nrules : 1), 1);
    for (int i = 0; i < no; i++) if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand == 1) alone[nodes[order[i]].rule] = true;
    for (int i = 0; i < k->nrules; i++) {
        Rule *r = &rules[k->rules[i]];
        if (!alone[r->id]) continue;
        set_fail_actions(c, NULL, NULL);
        fprintf(o, "r%d: { /* %s */\n", r->id, r->label);
        emit_rule_code(o, c, r, false, false, true);
        fputs("    }\n", o);
    }
    for (int i = 0; i < no; i++) if (nodes[order[i]].kind == N_LEAF && nodes[order[i]].ncand > 1) emit_trial_leaf(o, c, order[i]);
    if (fail_used) {
        if (cur_ret_unbox) fprintf(o, "f:  return (rc_no_rule(%d), rc_unbox%d_fail());\n", c, sort_max_arity[k->sort]);
        else fprintf(o, "f:  return rc_no_rule(%d);\n", c);
    }
    free(node_ua_ctor); free(alone); free(seen); free(order);
}

/* relations the module's rules query, in order of first use */
static char *relation_names[64]; static int nrelation_names;
static int relation_id(const char *name) {
    for (int i = 0; i < nrelation_names; i++) if (!strcmp(relation_names[i], name)) return i;
    if (nrelation_names == 64) die("more than 64 relations");
    relation_names[nrelation_names] = xstrdup(name);
    return nrelation_names++;
}
void emit_relation_table(FILE *o) {
    fprintf(o, "\n/* relations the rules query (rows supplied by the host through rc_relation_hook) */\n"
               "const int rc_nrelations = %d;\nconst char *const rc_relation_names[] = {", nrelation_names);
    for (int i = 0; i < nrelation_names; i++) { fputs(i ? ", " : "", o); fput_cstring(o, relation_names[i]); }
    fprintf(o, "%s};\n", nrelation_names ? "" : "0");
}

/* a law of judgment c: equal arguments (and diagonal env for LAW_DIAG_REFL) give the law's
 * constant; cached interned forms verify on first visit so failure on partial domains is preserved;
 * check mode runs the rules on fast-path hits too and compares */
static void emit_law_wrapper(FILE *o, int c, int law, const char *next) {
    int res = laws[law].result;
    char rr_buf[220], a0_buf[220], a1_buf[220];
    const char *rr = view_rep(ctors[res].sort, rr_buf, sizeof rr_buf);
    const char *cl = closed(c);
    const char *tail = no_musttail ? "" : "RC_TAIL ";
    if (laws[law].kind == LAW_REFL) {
        fprintf(o, "static T *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1) {\n"
                   "        if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, RC_NUL_%s(%d), s_); }\n"
                   "#endif\n"
                   "        return RC_NUL_%s(%d);\n"
                   "    }\n"
                   "    %sreturn p%d%s(a0, a1);\n}\n", c, law, cl, c, law, rr, res, rr, res, tail, c, next);
        return;
    }
    if (laws[law].kind == LAW_REFL_INTERN) {
        const char *a0r = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
        fprintf(o, "static T *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1) {\n"
                   "        if (RC_LAW_HAS_%s(a0, %du)) {\n"
                   "            if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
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
                c, a0r, (unsigned)laws[law].bit, law, cl, c, law, rr, res, rr, res, cl, c, rr, res, a0r, (unsigned)laws[law].bit, tail, c, next);
        return;
    }
    if (laws[law].kind == LAW_JOIN_UNIT) {
        const char *sr = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
        fprintf(o, "static T *p%d(T *a0, T *a1) {\n"
                   "    if (a0 == a1 || RC_TAG_%s(a1) == %d) {\n"
                   "        if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
                   "#ifdef RC_CHECK_NATIVE\n"
                   "        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *s_ = %s(p%d_rules(a0, a1)); rc_check_depth--; rc_trace_on = tr_; rc_law_checked(%d, a0, s_); }\n"
                   "#endif\n"
                   "        return a0;\n"
                   "    }\n"
                   "    if (RC_TAG_%s(a0) == %d) {\n"
                   "        if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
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
                c, sr, res, law, cl, c, law, sr, res, law, cl, c, law, cl, c, c, next, law, tail, c, next, tail, c, next);
        return;
    }
    /* LAW_DIAG_REFL: 3 arguments (env, a, b), fast path when a == b && env is diagonal */
    const char *a0r = view_rep(ctors[c].asort[0], a0_buf, sizeof a0_buf);
    const char *a1r = view_rep(ctors[c].asort[1], a1_buf, sizeof a1_buf);
    fprintf(o, "static T *p%d(T *a0, T *a1, T *a2) {\n"
               "    if (a1 == a2 && RC_DIAG_%s(a0)) {\n"
               "        if (RC_LAW_HAS_%s(a1, %du)) {\n"
               "            if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_LAW + %d));\n"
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
            c, a0r, a1r, (unsigned)laws[law].bit, law, cl, c, law, rr, res, rr, res, cl, c, rr, res, a1r, (unsigned)laws[law].bit, tail, c, next);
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
        if (p->relation && p->test >= 0) {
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
        fprintf(b, " default: goto %s; }\n", x->dflt >= 0 ? target_label(x->dflt, lab, sizeof lab) : "f");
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
        /* the rules stay compiled: check mode runs them and compares */
        fprintf(o, "#ifdef RC_CHECK_NATIVE\nstatic T *p%d_rules", c); emit_params(o, k->arity); fputs(" {\n", o);
        cur_no_unbox = true;
        cur_self_loop = self_loop_elig && self_loop_elig[c];
        cur_self_loop_used = false;
        char *rbody = NULL; size_t rblen = 0;
        FILE *rb = open_memstream(&rbody, &rblen);
        if (!rb) die("out of memory");
        emit_rules_body_to(rb, c);
        fclose(rb);
        cur_self_loop = false;
        cur_no_unbox = false;
        if (cur_self_loop_used) {
            fputs("head_:\n", o);
            for (int a = 0; a < k->arity; a++) fprintf(o, "    (void)a%d;\n", a);
        } else {
            void_unread_args(o, rbody, k->arity);
        }
        fputs(rbody, o);
        free(rbody);
        fputs("}\n#endif\n", o);
        fprintf(o, "static RC_BLOCK_INLINE T *p%d", c); emit_params(o, k->arity); fputs(" {\n", o);
        fprintf(o, "    if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", nop);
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
        fprintf(o, "static T *p%d(T *a0) {\n    T *r_ = RC_SLOT_GET_%s(a0, %d);\n    if (r_) {\n"
                   "        if (r_ == RC_SLOT_NONE) r_ = NULL;\n"
                   "        if (rc_trace_on) { rc_trace_push((uint16_t)(RC_EV_MEMO + %d)); if (!r_) rc_trace_push(RC_EV_NO_RULE); }\n"
                   "#ifdef RC_CHECK_NATIVE\n        if (rc_check_native) { int tr_ = rc_trace_on; rc_trace_on = 0; rc_check_depth++; T *t_ = %s(p%d_rules(a0)); rc_check_depth--; rc_trace_on = tr_; rc_memo_checked(%d, r_, t_); }\n#endif\n"
                   "        return r_;\n    }\n    r_ = %s(p%d_rules(a0));\n    RC_SLOT_SET_%s(a0, %d, r_ ? r_ : RC_SLOT_NONE);\n    return r_;\n}\n",
                c, a0r, k->memo_slot, c, closed(c), c, mi, closed(c), c, a0r, k->memo_slot);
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
        fprintf(o, "static T *p%d%s", c, law >= 0 ? "_memo" : ""); emit_params(o, k->arity); fputs(" {\n", o);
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
        fprintf(o, "    if (rc_trace_on) { rc_trace_push((uint16_t)(RC_EV_MEMO + %d)); if (!r_) rc_trace_push(RC_EV_NO_RULE); }\n", c);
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
        fprintf(o, "static T *p%d(void) {\n"
                   "    if (!p%d_done) { int tr_ = rc_trace_on; rc_trace_on = 0; p%d_value = rc_make_static(%s(p%d_rules())); rc_trace_on = tr_; p%d_done = 1; }\n"
                   "    if (rc_trace_on) { rc_trace_push((uint16_t)(RC_EV_CONST + %d)); if (!p%d_value) rc_trace_push(RC_EV_NO_RULE); }\n"
                   "    return p%d_value;\n}\n", c, c, c, closed(c), c, c, c, c, c);
        return;
    }
    fprintf(o, "static T *p%d", c); emit_params(o, k->arity); fputs(" {\n", o);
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
static bool ident_in(const char *body, const char *id) {
    size_t n = strlen(id);
    for (const char *p = strstr(body, id); p; p = strstr(p + 1, id))
        if ((p == body || !(isalnum((unsigned char)p[-1]) || p[-1] == '_')) && !(isalnum((unsigned char)p[n]) || p[n] == '_'))
            return true;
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
                       "    if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n"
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
                       "    if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", rma, c, rma, c, nop);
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
                       "    if (__builtin_expect(rc_trace_on, 0)) rc_trace_push((uint16_t)(RC_EV_NATIVE + %d));\n", rma, c, rma, c, nop);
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
    if (ua_pos >= 0 && pa_pos >= 0 && ret_u) fprintf(o, "\nstatic %sRcBox%d upap%d_%d_%d_u", inl, rma, c, ua_pos, pa_pos);
    else if (ua_pos >= 0 && pa_pos >= 0) fprintf(o, "\nstatic %sT *upap%d_%d_%d", inl, c, ua_pos, pa_pos);
    else if (ua_pos >= 0 && ret_u) fprintf(o, "\nstatic %sRcBox%d uap%d_%d_u", inl, rma, c, ua_pos);
    else if (ua_pos >= 0) fprintf(o, "\nstatic %sT *uap%d_%d", inl, c, ua_pos);
    else if (pa_pos >= 0 && ret_u) fprintf(o, "\nstatic %sRcBox%d pap%d_%d_u", inl, rma, c, pa_pos);
    else if (pa_pos >= 0) fprintf(o, "\nstatic %sT *pap%d_%d", inl, c, pa_pos);
    else fprintf(o, "\nstatic %sRcBox%d up%d", inl, rma, c);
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
    fprintf(o, "static inline uint16_t rc_string_tag_%d(T *x) {\n    (void)x;\n", s);
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].sort != s || ctors[c].lit != LIT_STRING) continue;
        fprintf(o, "    if (x->n == %d && !memcmp(rc_bytes(x), ", ctors[c].slen);
        c_bytes_literal(o, ctors[c].sval, ctors[c].slen);
        fprintf(o, ", %d)) return %d;\n", ctors[c].slen, c);
    }
    fprintf(o, "    return %d;\n}\n", sc);
    fprintf(o, "static inline uint16_t RC_TAG_%s(T *x) {\n"
               "    if (((uintptr_t)x & 7u) == 0u) {\n"
               "        int64_t v_;\n"
               "        if (!(x->flags & RC_FLAG_BYTES)) return x->tag;\n"
               "        if (x->tag == %d) return rc_string_tag_%d(x);\n"
               "        if (rc_atoms_int_of(x, %d, &v_)) return rc_int_tag_%d(v_);\n"
               "        return x->tag;\n"
               "    }\n", nm, sc, s, ic, s);
    if (sorts[s].source) fprintf(o, "    if (rc_atoms_is_cursor(x)) return %d;\n", sorts[s].src[0]);
    fprintf(o, "    return rc_int_tag_%d(RC_ATOMS_INT(x));\n}\n", s);
    if (sorts[s].source)
        fprintf(o, "static inline T *RC_KID_%s(T *x, int i) {\n"
                   "    if (rc_atoms_is_cursor(x)) return i ? rc_atoms_cursor_tail(x) : rc_atoms_cursor_head(x);\n"
                   "    return x->k[i];\n}\n", nm);
    else fprintf(o, "#define RC_KID_%s(x, i) ((x)->k[(i)])\n", nm);
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].sort != s || ctors[c].lit != LIT_STRING) continue;
        int pad = (ctors[c].slen + 8) & ~7;
        fprintf(o, "static _Alignas(8) struct { TH h; uint8_t b[%d]; } rc_lit_%d = {{%d, RC_SPACE_STATIC, RC_FLAG_BYTES, %d}, ", pad, c, sc, ctors[c].slen);
        c_bytes_literal(o, ctors[c].sval, ctors[c].slen);
        fputs("};\n", o);
    }
    fprintf(o, "static inline T *RC_NUL_%s(int c) {\n    switch (c) {\n", nm);
    for (int c = 0; c < nctors; c++) {
        if (ctors[c].sort != s) continue;
        if (ctors[c].lit == LIT_INT) { fprintf(o, "    case %d: return rc_atoms_int(%d, ", c, ic); c_int64(o, ctors[c].ival); fputs(");\n", o); }
        else if (ctors[c].lit == LIT_STRING) fprintf(o, "    case %d: return (T *)(void *)&rc_lit_%d;\n", c, c);
    }
    fputs("    default: return RC_NUL_symbolic(c);\n    }\n}\n", o);
    for (int n = 1; n <= 8; n++) {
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
        fprintf(o, "\n/* test %s: %s answered by %s */\nstatic inline bool rc_test_%d(T *a0%s) {\n", t->name, t->relation, test_kind_name[t->kind],
                i, t->arity == 2 ? ", T *a1" : "");
        switch (t->kind) {
        case TEST_EQUAL: fputs("    return rc_atoms_equal(a0, a1);\n", o); break;
        case TEST_DIFFERENT: fputs("    return !rc_atoms_equal(a0, a1);\n", o); break;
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
    fprintf(o, "const TH rc_nul[%d] = {\n", nctors);
    for (int c = 0; c < nctors; c++) fprintf(o, "    {%d, RC_SPACE_STATIC, 0, 0},%s", c, (c % 4 == 3 || c == nctors - 1) ? "\n" : "");
    fputs("};\n", o);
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
    number_ground();
    if (nground) fprintf(o, "/* ground terms of the rules, kept per native store */\nstatic T *rc_ground[%d];\n", nground);
    number_trmc();
    analyze_unbox();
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
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined) continue;
        if (ctors[c].nondet) { fprintf(o, "static int p%d", c); emit_params_k(o, ctors[c].arity); fputs(";\n", o); continue; }
        const char *attr = native_op_of(c) >= 0 ? "RC_BLOCK_INLINE "
                         : compact_code ? "__attribute__((noinline)) "
                         : hot_inline_proc(c) ? "RC_SMALL_INLINE "
                         : small_inline_proc(c) ? "inline " : "";
        fprintf(o, "static %sT *p%d", attr, c); emit_params(o, ctors[c].arity); fputs(";\n", o);
        if (peel_elig && peel_elig[c]) {
            fprintf(o, "static RC_SMALL_INLINE T *peel%d", c); emit_params(o, ctors[c].arity); fputs(";\n", o);
        }
    }
    if (any_unbox) {
        for (int c = 0; c < nctors; c++) {
            int rma = sort_max_arity[ctors[c].sort];
            const char *inl = worker_inline_attr(c, true);
            const char *up_inl = comp_unbox_ret(native_op_of(c)) ? "RC_BLOCK_INLINE "
                               : worker_inline_attr(c, false);
            if (need_u[c]) {
                fprintf(o, "static %sRcBox%d up%d", up_inl, rma, c);
                emit_params(o, ctors[c].arity);
                fputs(";\n", o);
            }
            for (int pos = 0; pos < ctors[c].arity && pos < 16; pos++) {
                if (need_ua[c] & (1u << pos)) { fprintf(o, "static %sT *uap%d_%d", inl, c, pos); emit_params_uapa(o, c, pos, -1); fputs(";\n", o); }
                if (need_uau[c] & (1u << pos)) { fprintf(o, "static %sRcBox%d uap%d_%d_u", inl, rma, c, pos); emit_params_uapa(o, c, pos, -1); fputs(";\n", o); }
                if (need_pa[c] & (1u << pos)) { fprintf(o, "static %sT *pap%d_%d", inl, c, pos); emit_params_uapa(o, c, -1, pos); fputs(";\n", o); }
                if (need_pau[c] & (1u << pos)) { fprintf(o, "static %sRcBox%d pap%d_%d_u", inl, rma, c, pos); emit_params_uapa(o, c, -1, pos); fputs(";\n", o); }
            }
        }
        for (int ui = 0; ui < nupap; ui++) {
            int c = upap_list[ui].ctor, ua = upap_list[ui].ua, pa = upap_list[ui].pa;
            const char *inl = worker_inline_attr(c, true);
            if (upap_list[ui].ret_u)
                fprintf(o, "static %sRcBox%d upap%d_%d_%d_u", inl, sort_max_arity[ctors[c].sort], c, ua, pa);
            else
                fprintf(o, "static %sT *upap%d_%d_%d", inl, c, ua, pa);
            emit_params_uapa(o, c, ua, pa);
            fputs(";\n", o);
        }
    }
    emit_component_glue(o);
    emit_test_glue(o);
    for (int c = 0; c < nctors; c++) if (ctors[c].defined) emit_proc(o, c);
    if (peel_elig) {
        for (int c = 0; c < nctors; c++) {
            if (!peel_elig[c]) continue;
            cur_no_peel = true;
            cur_ret_unbox = false; cur_ua_pos = -1; cur_pa_pos = -1;
            fprintf(o, "\nstatic RC_SMALL_INLINE T *peel%d", c); emit_params(o, ctors[c].arity); fputs(" {\n", o);
            emit_rules_body(o, c);
            fputs("}\n", o);
            cur_no_peel = false;
        }
    }
    if (any_unbox) {
        for (int c = 0; c < nctors; c++) {
            if (need_u[c]) emit_unbox_proc(o, c, true, -1, -1);
            for (int pos = 0; pos < ctors[c].arity && pos < 16; pos++) {
                if (need_ua[c] & (1u << pos)) emit_unbox_proc(o, c, false, pos, -1);
                if (need_uau[c] & (1u << pos)) emit_unbox_proc(o, c, true, pos, -1);
                if (need_pa[c] & (1u << pos)) emit_unbox_proc(o, c, false, -1, pos);
                if (need_pau[c] & (1u << pos)) emit_unbox_proc(o, c, true, -1, pos);
            }
        }
        for (int ui = 0; ui < nupap; ui++)
            emit_unbox_proc(o, upap_list[ui].ctor, upap_list[ui].ret_u, upap_list[ui].ua, upap_list[ui].pa);
    }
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
    fprintf(o, "const int rc_nmemo = %d;\nconst char *const rc_memo_name[] = {", nmemo_rows);
    for (int i = 0; i < nmemo_rows; i++) { fputs(i ? ", " : "", o); fput_cstring(o, ctors[memo_rows[i].ctor].name); }
    fputs(nmemo_rows ? "};\n" : "\"\"};\n", o);
    /* a host's access to module data in the representation each sort was given: build a value of a
     * data constructor, read a value's constructor and children */
    fputs("T *rc_construct(int ctor, T *const *k) {\n    (void)k;\n    switch (ctor) {\n", o);
    for (int c = 0; c < nctors; c++) {
        const Ctor *d = &ctors[c];
        int rep = sorts[d->sort].native;
        if (d->defined || rep == RC_REP_RECORDS) continue;
        char vr[220];
        const char *vrep = view_rep(d->sort, vr, sizeof vr);
        if (d->arity == 0) { fprintf(o, "    case %d: return RC_NUL_%s(%d);\n", c, vrep, c); continue; }
        if (d->arity > 8) { fprintf(o, "    case %d: return RC_MKV_%s(%d, %d, k);\n", c, vrep, c, d->arity); continue; }
        fprintf(o, "    case %d: return RC_MK%d_%s(%d", c, d->arity, vrep, c);
        for (int a = 0; a < d->arity; a++) fprintf(o, ", k[%d]", a);
        fputs(");\n", o);
    }
    fputs("    default: return (T *)0;\n    }\n}\n", o);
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
        fputs("        switch (c) {\n", o);
        for (int c = 0; c < nctors; c++) {
            const Ctor *d = &ctors[c];
            if (d->defined || d->sort != s) continue;
            fprintf(o, "        case %d:", c);
            if (rep == RC_REP_SYMBOLIC) fprintf(o, " if (x->n != %d) return -1;", d->arity);
            if (d->arity) {
                fputs(" if (kids) {", o);
                for (int a = 0; a < d->arity; a++) fprintf(o, " kids[%d] = RC_KID_%s(x, %d);", a, vrep, a);
                fputs(" }", o);
            }
            fputs(" return c;\n", o);
        }
        fputs("        default: return -1;\n        }\n", o);
    }
    fputs("    default: return -1;\n    }\n}\n", o);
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
    fputs("const char *const rc_sort_name[] = {", o);
    for (int s = 0; s < nsorts; s++) { fputs(s ? ", " : "", o); fput_cstring(o, sorts[s].name); }
    fputs("};\nconst char *const rc_ctor_name[] = {\n", o);
    for (int c = 0; c < nctors; c++) { fputs("    ", o); fput_cstring(o, ctors[c].name); fputs(",\n", o); }
    fputs("};\nconst uint8_t rc_ctor_arity[] = {", o);
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].arity);
    fputs("};\nconst uint16_t rc_ctor_sort[] = {", o);
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].sort);
    fputs("};\nconst uint8_t rc_ctor_judgment[] = {", o);
    /* 0 data, 1 semidet, 2 det, 3 nondet */
    for (int c = 0; c < nctors; c++) fprintf(o, "%s%d", c ? "," : "", ctors[c].defined ? (ctors[c].det ? 2 : ctors[c].nondet ? 3 : 1) : 0);
    fputs("};\nconst uint16_t rc_ctor_asort_off[] = {", o);
    { int off = 1; /* rc_ctor_asort[0] is a placeholder */
      for (int c = 0; c < nctors; c++) { fprintf(o, "%s%d", c ? "," : "", off); off += ctors[c].arity; } }
    fputs("};\nconst uint16_t rc_ctor_asort[] = {0", o);
    for (int c = 0; c < nctors; c++) for (int a = 0; a < ctors[c].arity; a++) fprintf(o, ",%d", ctors[c].asort[a]);
    fputs("};\nconst uint8_t rc_sort_rep[] = {", o);
    for (int s = 0; s < nsorts; s++) fprintf(o, "%s%s", s ? "," : "", rep_id_name[sorts[s].native]);
    fputs("};\nconst char *const rc_rule_label[] = {\n", o);
    for (int i = 0; i < nrules; i++) { fputs("    ", o); fput_cstring(o, rules[i].label); fputs(",\n", o); }
    fputs("};\nconst uint16_t rc_rule_head[] = {", o);
    for (int i = 0; i < nrules; i++) fprintf(o, "%s%d", i ? "," : "", rules[i].head);
    fputs("};\nconst int8_t rc_rule_layer[] = {", o);
    for (int i = 0; i < nrules; i++) fprintf(o, "%s%d", i ? "," : "", rules[i].layer);
    fprintf(o, "};\nconst int rc_nlayers = %d;\nconst char *const rc_layer_name[] = {", nlayers);
    for (int l = 0; l < nlayers; l++) { fputs(l ? ", " : "", o); fput_cstring(o, layer_name[l]); }
    fputs(nlayers ? "};\n" : "\"\"};\n", o);
    fputs("const char *const rc_native_op_block[] = {", o);
    for (int i = 0; i < nnative_ops; i++) { fputs(i ? ", " : "", o); fput_cstring(o, native_ops[i].name ? native_ops[i].name : ""); }
    fputs(nnative_ops ? "};\n" : "\"\"};\n", o);
    fputs("const char *const rc_native_op_label[] = {", o);
    for (int i = 0; i < nnative_ops; i++) { fputs(i ? ", " : "", o); fput_cstring(o, native_ops[i].label ? native_ops[i].label : ""); }
    fputs(nnative_ops ? "};\n" : "\"\"};\n", o);
    fputs("const char *const rc_law_label[] = {", o);
    for (int i = 0; i < nlaws; i++) { fputs(i ? ", " : "", o); fput_cstring(o, laws[i].label ? laws[i].label : ""); }
    fputs(nlaws ? "};\n" : "\"\"};\n", o);
    /* constants are kept per run: a run that changes the native store resets them */
    fputs("void rc_reset_constants(void) {\n", o);
    if (nground) fprintf(o, "    memset(rc_ground, 0, sizeof rc_ground);\n");
    if (cache_constants)
        for (int c = 0; c < nctors; c++)
            if (ctors[c].defined && ctors[c].arity == 0 && c != safepoint_ctor && native_op_of(c) < 0 && law_of(c) < 0)
                fprintf(o, "    p%d_done = 0;\n", c);
    fputs("}\n", o);
    fputs("const char *const rc_native_op_name[] = {", o);
    for (int i = 0; i < nnative_ops; i++) { fputs(i ? ", " : "", o); fput_cstring(o, ctors[native_ops[i].ctor].name); }
    fputs(nnative_ops ? "};\n" : "\"\"};\n", o);
    fputs("const char *const rc_law_name[] = {", o);
    for (int i = 0; i < nlaws; i++) { fputs(i ? ", " : "", o); fput_cstring(o, ctors[laws[i].ctor].name); }
    fputs(nlaws ? "};\n" : "\"\"};\n", o);
    fputs("const char *const rc_law_justification[] = {", o);
    for (int i = 0; i < nlaws; i++) { fputs(i ? ", " : "", o); fput_cstring(o, laws[i].why ? laws[i].why : ""); }
    fputs(nlaws ? "};\n" : "\"\"};\n", o);
    fprintf(o, "const int rc_nlaws = %d;\n", nlaws);
    fputs("const char *const rc_native_op_justification[] = {", o);
    for (int i = 0; i < nnative_ops; i++) { fputs(i ? ", " : "", o); fput_cstring(o, native_ops[i].why ? native_ops[i].why : ""); }
    fputs(nnative_ops ? "};\n" : "\"\"};\n", o);
    /* entry: call a judgment by id with an argument vector; a run that stops at the safepoint
     * (RC_STOPPED) keeps its frames, and rc_resume continues it: it leaves the frames above
     * rc_stop_mark to the host (who stops a run takes what it wants from them and applies the rest,
     * rc_pend_apply) */
    bool call_reads = false;
    for (int c = 0; c < nctors; c++) if (ctors[c].defined && !ctors[c].nondet && ctors[c].arity) call_reads = true;
    fputs("\nstatic T *rc_enter(int judgment, T **a) {\n", o);
    if (!call_reads) fputs("    (void)a;\n", o);
    fputs("    switch (judgment) {\n", o);
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].defined) continue;
        if (ctors[c].nondet) {
            fprintf(o, "    case %d: rc_refinement_fail(\"rc_call: a judgment that may give several results (rc_solve gives every one)\");\n", c);
            continue;
        }
        fprintf(o, "    case %d: return p%d(", c, c);
        for (int a = 0; a < ctors[c].arity; a++) fprintf(o, "%sa[%d]", a ? ", " : "", a);
        fputs(");\n", o);
    }
    fputs("    default: return (T *)0;\n    }\n}\n", o);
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
              "extern const char *const rc_sort_name[];\nextern const char *const rc_ctor_name[];\n"
              "extern const uint8_t rc_ctor_arity[];\nextern const uint16_t rc_ctor_sort[];\nextern const uint8_t rc_ctor_judgment[];\n"
              "extern const uint16_t rc_ctor_asort_off[];\nextern const uint16_t rc_ctor_asort[];\n"
              "extern const uint8_t rc_sort_rep[];\nextern const char *const rc_rule_label[];\nextern const uint16_t rc_rule_head[];\n"
              "extern const int8_t rc_rule_layer[];\nextern const int rc_nlayers;\nextern const char *const rc_layer_name[];\n"
              "extern const char *const rc_native_op_name[];\nextern const char *const rc_native_op_justification[];\n"
              "extern const char *const rc_law_name[];\nextern const char *const rc_law_justification[];\nextern const int rc_nlaws;\n"
              "extern const char *const rc_native_op_block[];\nextern const char *const rc_native_op_label[];\nextern const char *const rc_law_label[];\n"
              "void rc_reset_constants(void);\nvoid rc_components_init(void);\nextern const int rc_nmemo;\nextern const char *const rc_memo_name[];\n"
              "T *rc_construct(int ctor, T *const *kids);\nint rc_view(int sort, T *x, T **kids);\nbool rc_value_equal(int sort, T *a, T *b);\nT *rc_resume(void);\n"
              "bool rc_value_u64(int sort, T *x, uint64_t *v);\nbool rc_value_bytes(int sort, T *x, const uint8_t **p, size_t *n);\n"
              "T *rc_value_of_u64(int sort, uint64_t v);\nT *rc_value_of_bytes(int sort, const uint8_t *p, size_t n);\n"
              "size_t rc_value_items(int sort, T *x, RcItem *buf, size_t cap);\nsize_t rc_list_items(int sort, T **cursor, RcItem *buf, size_t cap);\n"
              "T *rc_call(int judgment, T **a);\nT *rc_start(int judgment, T **a);\n"
              "void rc_solve(int judgment, T **a, const RcK *k);\n#endif\n", h);
        fclose(h);
    }
}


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
