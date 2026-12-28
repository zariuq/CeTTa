/* tcalc_binder.c - generic compiler from binder-native .tcalc rule sets to
 * readable, direct-style C11 via rulec (--tcalc-binder).
 *
 * Compiles fixed Transform rules with native nameless binders (lam, ^k,
 * @apply Miller patterns, scoped @text) into:
 *   1. Compile-time constructor switch dispatch (no failed linear rule tries).
 *   2. Direct C-stack calls for ask/answer judgments and continuation state
 *      predicates, with self-tail-call goto loops (zero store facts for calls).
 *   3. Memo tables keyed by interned TbTerms and the checked read sources.
 *   4. Indexed store maps/sets with source-local revisions on mutation.
 *   5. Flat 24-byte hash-consed nodes, flattened (ap "TAG" args...) constructors
 *      (no cell lists), immediate machine integers for unary numerals & ranks,
 *      and zero-allocation epoch-cached substitution.
 *
 * Soundness gate (checked binder discipline):
 *   - Rejects non-Miller @apply patterns, @text heads of @apply, @apply of lam
 *     redexes, duplicate/out-of-scope Miller indices, malformed ^k indices,
 *     unbound check guards, and @text outside (lam (@text $v)).
 *   - Generated C supports -DRC_CHECK_BINDERS to independently verify every
 *     opening, lifting, and lambda match against naive structural lift/inst/closed
 *     functions (ignoring cached bvar_bound and open_cache).
 *   - Checks that every input rule is accounted for (zero silently dropped rules).
 *
 * Nothing in this file mentions any specific object logic or module name.
 */
#include "rulec.h"
#include <limits.h>

/* ---- comment-aware S-expression reader (local to tcalc_binder.c) ---- */

static void tb_skip_ws(const char **pp) {
    const char *p = *pp;
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ';') {
            while (*p && *p != '\n') p++;
            continue;
        }
        break;
    }
    *pp = p;
}

static Sx *tb_sx_read(const char **pp) {
    tb_skip_ws(pp);
    const char *p = *pp;
    if (!*p) return NULL;
    Sx *x = xcalloc(1, sizeof *x);
    if (*p == '(') {
        p++;
        int cap = 0;
        x->k = SX_LIST;
        for (;;) {
            *pp = p;
            tb_skip_ws(pp);
            p = *pp;
            if (!*p) die("tcalc-binder: unterminated list");
            if (*p == ')') { p++; break; }
            Sx *e = tb_sx_read(pp);
            p = *pp;
            VEC_PUSH(x->v, x->n, cap, e);
        }
    } else if (*p == '"') {
        p++;
        size_t cap = 16, n = 0;
        char *b = xmalloc(cap);
        while (*p != '"') {
            if (!*p) die("tcalc-binder: unterminated string");
            char c = *p++;
            if (c == '\\') {
                c = *p++;
                if (c == 'n') c = '\n';
                else if (c == 't') c = '\t';
                else if (c == 'r') c = '\r';
                else if (c != '"' && c != '\\') die("tcalc-binder: unsupported escape \\%c", c);
            }
            if (n + 2 > cap) { cap *= 2; b = xrealloc(b, cap); }
            b[n++] = c;
        }
        p++;
        b[n] = 0;
        x->k = SX_STR;
        x->s = b;
        x->n = (int)n;
    } else if (*p == ')') {
        die("tcalc-binder: unexpected ')'");
    } else {
        const char *q = p;
        while (*q && !isspace((unsigned char)*q) && *q != '(' && *q != ')' && *q != '"' && *q != ';') q++;
        x->k = SX_SYM;
        x->s = strndup(p, (size_t)(q - p));
        if (!x->s) die("out of memory");
        x->n = (int)(q - p);
        p = q;
    }
    *pp = p;
    return x;
}

static char *tb_read_file(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) die("tcalc-binder: cannot open %s", path);
    size_t cap = 1 << 18, n = 0;
    char *buf = xmalloc(cap);
    for (;;) {
        if (n + 65536 > cap) { cap *= 2; buf = xrealloc(buf, cap); }
        size_t r = fread(buf + n, 1, cap - n - 1, f);
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    fclose(f);
    return buf;
}

static bool tb_is_var(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] != '\0'; }
static bool tb_is_wild_var(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] == '_'; }
static bool tb_is_bvar_tok(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '^'; }

static uint32_t tb_parse_bvar(const Sx *x, const char *where) {
    const char *s = x->s + 1;
    if (!*s || !isdigit((unsigned char)*s))
        die("tcalc-binder (%s): malformed bound variable index %s", where, x->s);
    if (s[0] == '0' && s[1] != '\0')
        die("tcalc-binder (%s): non-canonical bound variable index %s", where, x->s);
    uint64_t v = 0;
    for (; *s; s++) {
        if (!isdigit((unsigned char)*s))
            die("tcalc-binder (%s): malformed bound variable index %s", where, x->s);
        v = v * 10u + (uint64_t)(*s - '0');
        if (v > 0x1FFFFFFFu) die("tcalc-binder (%s): bound variable index overflow %s", where, x->s);
    }
    return (uint32_t)v;
}

static bool tb_is_uint_tok(const Sx *x, uint32_t *out) {
    if (!x || x->k != SX_SYM || !isdigit((unsigned char)x->s[0])) return false;
    uint64_t v = 0;
    for (const char *s = x->s; *s; s++) {
        if (!isdigit((unsigned char)*s)) return false;
        v = v * 10u + (uint64_t)(*s - '0');
        if (v > 0x1FFFFFFFu) return false;
    }
    *out = (uint32_t)v;
    return true;
}

static bool tb_sx_eq(const Sx *a, const Sx *b) {
    if (a == b) return true;
    if (!a || !b || a->k != b->k) return false;
    if (a->k == SX_SCOPED_NAME) return a->n == b->n;
    if (a->k == SX_LIST) {
        if (a->n != b->n) return false;
        for (int i = 0; i < a->n; i++)
            if (!tb_sx_eq(a->v[i], b->v[i])) return false;
        return true;
    }
    return a->n == b->n && memcmp(a->s, b->s, (size_t)a->n) == 0;
}

static void tb_cident(char *out, size_t cap, const char *s) {
    size_t j = 0;
    for (; *s && j + 2 < cap; s++) {
        unsigned char c = (unsigned char)*s;
        if (isalnum(c) || c == '_') out[j++] = (char)c;
        else if (c == '-' || c == '.' || c == '/' || c == ':') out[j++] = '_';
        else {
            if (j + 4 >= cap) break;
            j += (size_t)snprintf(out + j, cap - j, "x%02x", c);
        }
    }
    if (j == 0) out[j++] = '_';
    out[j] = '\0';
}

/* ---- binding declarations & program state ---- */

typedef enum {
    RETAINED_UNSUPPORTED,
    RETAINED_LEAF,
    RETAINED_FRAME,
} RetainedCall;

typedef struct {
    char *ask;
    char *ans;
    int in_arity;
    int out_arity;     /* bool, a term, or a packed result in the term arena */
    bool is_state;     /* continuation state: no standalone ans demand; tail-called */
    bool is_halt;      /* halts when arg[halt_pos] matches flattened halt_ap_tag -> returns arg[out_pos] */
    bool is_dup_init;  /* ended(x, v) calls fn_at(x, x) */
    int halt_pos;
    char *halt_ap_tag;
    int out_pos;
    int memo_bit;      /* -1 if not memoized, else 0..31 */
    uint32_t memo_sz;
    bool memo_epoch;
    bool memo_declined;
    bool memo_reaches_nondet;
    bool *memo_reads;
    int memo_versions;
    int *rules;
    int nrules, rcap;
    int *ask_rules;
    int nask, acap;
    bool self_tail;
    bool exported;
    bool nondet;
    bool assumed;
    int assumption_offset;
    RetainedCall retained_call;
    bool retained_reachable;
} BFunc;

typedef struct {
    char *pred;
    int key_arity;     /* currently 1 */
    int val_arity;     /* 1 (TbMap) */
    bool epoch_on_take;
} BMapDecl;

typedef struct {
    char *pred;
    int arity, outputs;
    bool memo_read;
    int retained_read;
} BHostRel;

typedef struct {
    char *pred;
    char *edge_pred;
    char *dst_rel;
} BClosure;

typedef struct {
    char *pred;
    int arity;
    int *rules;
    int nrules, rcap;
    bool exported;
} BCollect;

typedef struct {
    char *pred;
    int arity;
    int *rules;
    int nrules, rcap;
} BForward;

typedef struct {
    char *pred;
    int arity;
    int ok_rule;
    int *ask_rules;
    int nask, acap;
} BAction;

typedef struct {
    char *label;
    const TcPremisedRule *premised;
    Sx **takes; int ntakes;
    Sx **reads; int nreads;
    Sx **checks; int nchecks;
    Sx **absents; int nabsents;
    Sx **makes; int nmakes;
    bool accounted;
    /* Optional inherited head guard (when ret rule head is strictly wider than ask rules). */
    int *guard_asks;
    int nguard_asks;
} BRule;

typedef struct {
    char *key;    /* "Q:..." for string literal, "S:..." for bare symbol */
    char *text;   /* printable C literal */
    bool is_str;
    char *cname;  /* TBSYM_... */
    uint32_t id;
} BSym;

typedef struct {
    char *key;    /* "C:name/arity" or "A:tag/arity" */
    char *name;
    int arity;
    bool is_ap;
    uint32_t ap_head_sym; /* valid when is_ap */
    char *cname;  /* TBTAG_... */
    uint16_t tag;
} BTag;

typedef struct {
    char *prefix;
    char *binder_name;
    FILE *call_schedule;
    bool trace_call_ports;
    bool checked_admissions;
    Sx *strategy_frames;
    const char *strategy_head_request;
    Sx **strategy_observations;
    int nstrategy_observations, strategy_observation_cap;
    Map strategy_observation_map;
    char *unary_zero;
    char *unary_succ;
    char *ap_name;
    char *cell_name;
    char *nil_name;
    char *bvar_pred;
    char *state_tok_pred;
    int state_tok_arity;
    bool state_slot_is_set[8];
    char *state_notin_pred;

    BFunc *funcs; int nfuncs, fcap;
    Map func_ask_map;
    Map func_ans_map;

    BMapDecl *maps; int nmaps, mcap;
    Map map_by_pred;

    char **relmaps; int nrelmaps, rmcap;
    Map relmap_by_pred;

    BHostRel *hrels; int nhrels, hcap;
    Map hrel_by_pred;

    BForward *fwds; int nfwds, fwcap;
    Map fwd_by_pred;

    BCollect *cols; int ncols, ccap;
    Map col_by_pred;

    BClosure *closures; int nclosures, clcap;

    BAction *acts; int nacts, actcap;
    Map act_by_pred;

    char **ignored_makes; int nign, igncap;
    char **ignored_rules; int nignr, ignrcap;

    Sx **init_facts; int ninit, icap;
    BRule *rules; int nrules, rcap;

    BSym *syms; int nsyms, scap;
    Map sym_map;
    BTag *tags; int ntags, tcap;
    Map tag_map;
    Map raw_preds;

    int next_memo_bit;
    bool emit_stats;
    int tmp_id;
    int lbl_id;
    bool cur_fail_used;
    bool has_nondet;
    bool has_contexts;
    bool has_scope_vectors;
    bool emit_retained;
    bool has_retained_frames;
    int resume_stage, retained_reads;
} BProg;

static uint32_t bp_sym(BProg *P, const char *s, bool is_str) {
    size_t len = strlen(s);
    char *key = xmalloc(len + 3);
    key[0] = is_str ? 'Q' : 'S';
    key[1] = ':';
    memcpy(key + 2, s, len + 1);
    int at = map_get(&P->sym_map, key);
    if (at >= 0) { free(key); return (uint32_t)at; }
    uint32_t id = (uint32_t)P->nsyms;
    BSym rec = {0};
    rec.key = key;
    if (is_str) {
        char *q = xmalloc(len + 3);
        q[0] = '"'; memcpy(q + 1, s, len); q[len + 1] = '"'; q[len + 2] = 0;
        rec.text = q;
    } else {
        rec.text = xstrdup(s);
    }
    rec.is_str = is_str;
    char idbuf[96], cnbuf[128];
    tb_cident(idbuf, sizeof idbuf, s);
    snprintf(cnbuf, sizeof cnbuf, "%sSYM_%s%s_%u", P->prefix, is_str ? "STR_" : "", idbuf, id);
    rec.cname = xstrdup(cnbuf);
    rec.id = id;
    map_put(&P->sym_map, rec.key, (int)id);
    VEC_PUSH(P->syms, P->nsyms, P->scap, rec);
    return id;
}

static uint16_t bp_tag_ctor(BProg *P, const char *name, int arity) {
    if (arity < 0 || arity > 255)
        die("tcalc-binder: constructor '%s' arity %d out of range 0..255", name, arity);
    char key[256];
    snprintf(key, sizeof key, "C:%s/%d", name, arity);
    int at = map_get(&P->tag_map, key);
    if (at >= 0) return P->tags[at].tag;
    if (P->ntags >= 65530)
        die("tcalc-binder: constructor tag table exceeded 65530 entries");
    uint16_t tag = (uint16_t)(2 + P->ntags); /* 0 = TB_TAG_LAM, 1 = TB_TAG_AP_DYN */
    BTag rec = {0};
    rec.key = xstrdup(key);
    rec.name = xstrdup(name);
    rec.arity = arity;
    rec.is_ap = false;
    char idbuf[96], cnbuf[128];
    tb_cident(idbuf, sizeof idbuf, name);
    snprintf(cnbuf, sizeof cnbuf, "%sTAG_%s_%d", P->prefix, idbuf, arity);
    rec.cname = xstrdup(cnbuf);
    rec.tag = tag;
    map_put(&P->tag_map, rec.key, P->ntags);
    VEC_PUSH(P->tags, P->ntags, P->tcap, rec);
    return tag;
}

static uint16_t bp_tag_ap(BProg *P, const char *str_tag, int arity) {
    if (arity < 0 || arity > 255)
        die("tcalc-binder: ap constructor '%s' arity %d out of range 0..255", str_tag, arity);
    char key[256];
    snprintf(key, sizeof key, "A:%s/%d", str_tag, arity);
    int at = map_get(&P->tag_map, key);
    if (at >= 0) return P->tags[at].tag;
    if (P->ntags >= 65530)
        die("tcalc-binder: constructor tag table exceeded 65530 entries");
    uint32_t sid = bp_sym(P, str_tag, true);
    if (sid > 0xFFFFu)
        die("tcalc-binder: ap head symbol '%s' id %u exceeds uint16_t", str_tag, sid);
    uint16_t tag = (uint16_t)(2 + P->ntags);
    BTag rec = {0};
    rec.key = xstrdup(key);
    rec.name = xstrdup(str_tag);
    rec.arity = arity;
    rec.is_ap = true;
    rec.ap_head_sym = sid;
    char idbuf[96], cnbuf[128];
    tb_cident(idbuf, sizeof idbuf, str_tag);
    snprintf(cnbuf, sizeof cnbuf, "%sTAG_AP_%s_%d", P->prefix, idbuf, arity);
    rec.cname = xstrdup(cnbuf);
    rec.tag = tag;
    map_put(&P->tag_map, rec.key, P->ntags);
    VEC_PUSH(P->tags, P->ntags, P->tcap, rec);
    return tag;
}

static const BTag *bp_find_tag(const BProg *P, uint16_t tag) {
    if (tag < 2u || (int)(tag - 2u) >= P->ntags) return NULL;
    return &P->tags[tag - 2u];
}

/* Decompose a (cell a0 (cell a1 ... tail)) list. Returns fixed prefix count; sets *tail_out. */
static int bp_unpack_cells(const BProg *P, Sx *x, Sx **out, int max_out, Sx **tail_out) {
    int n = 0;
    while (P->cell_name && sx_head(x, P->cell_name) && x->n == 3 && n < max_out) {
        out[n++] = x->v[1];
        x = x->v[2];
    }
    *tail_out = x;
    return n;
}

static bool bp_is_nil(const BProg *P, const Sx *x) {
    return P->nil_name && ((x->k == SX_SYM && !strcmp(x->s, P->nil_name)) ||
                           (x->k == SX_LIST && x->n == 1 && sx_is_sym(x->v[0], P->nil_name)));
}

static bool bp_is_unary_zero(const BProg *P, const Sx *x) {
    return P->unary_zero && ((x->k == SX_SYM && !strcmp(x->s, P->unary_zero)) ||
                             (x->k == SX_LIST && x->n == 1 && sx_is_sym(x->v[0], P->unary_zero)));
}

static bool bp_is_unary_succ(const BProg *P, const Sx *x) {
    return P->unary_succ && sx_head(x, P->unary_succ) && x->n == 2;
}

static bool bp_is_ap_form(const BProg *P, const Sx *x) {
    return P->ap_name && sx_head(x, P->ap_name) && x->n == 3;
}

static bool bp_is_ignored_make(const BProg *P, const char *pred) {
    for (int i = 0; i < P->nign; i++) if (!strcmp(P->ignored_makes[i], pred)) return true;
    return false;
}

static bool bp_is_ignored_rule(const BProg *P, const char *lbl) {
    for (int i = 0; i < P->nignr; i++) if (!strcmp(P->ignored_rules[i], lbl)) return true;
    return false;
}

static bool bp_is_static_fact_pred(const BProg *P, const char *pred, int arity) {
    for (int i = 0; i < P->ninit; i++) {
        Sx *f = P->init_facts[i];
        if (f->k == SX_LIST && f->n == arity + 1 && sx_is_sym(f->v[0], pred)) {
            if (P->bvar_pred && !strcmp(pred, P->bvar_pred)) return false;
            return true;
        }
    }
    return false;
}

/* ---- per-rule variable table & static binder soundness gate ---- */

enum {
    VK_UNSET = 0,
    VK_TERM  = 1,
    VK_ABS   = 2,
    VK_RAW   = 3,
    VK_AP_TAIL = 4,
    VK_STATE_SET = 5
};

typedef struct {
    char *name;
    int kind;
    int abstraction_arity;
    int state_slot;     /* for VK_STATE_SET */
    bool bound;
    bool used_outside_ap;
    bool has_ap_node;
    char *ap_head_var;  /* if matched as (ap $c $xs) */
    char *ap_head_str;  /* if matched as (ap "C" $xs) */
    int ap_prefix_len;  /* if matched as (ap "C" (cell a0 ... $xs)) */
} RVar;

typedef struct {
    RVar *v;
    int len, cap;
    bool retained;
    int rule, fresh_names;
    int *stages, nstages, stage_cap;
} RVarTab;

static int rvt_get(RVarTab *vt, const char *name) {
    for (int i = 0; i < vt->len; i++) if (!strcmp(vt->v[i].name, name)) return i;
    RVar r = {0};
    r.name = xstrdup(name);
    r.state_slot = -1;
    int id = vt->len;
    VEC_PUSH(vt->v, vt->len, vt->cap, r);
    return id;
}

static int rvt_find(const RVarTab *vt, const char *name) {
    for (int i = 0; i < vt->len; i++) if (!strcmp(vt->v[i].name, name)) return i;
    return -1;
}

static void rvt_set_kind(RVarTab *vt, int id, int kind, const char *where) {
    int cur = vt->v[id].kind;
    if (cur == VK_UNSET) { vt->v[id].kind = kind; return; }
    if (cur == kind) return;
    if ((cur == VK_TERM && kind == VK_RAW) || (cur == VK_RAW && kind == VK_TERM)) {
        vt->v[id].kind = VK_RAW;
        return;
    }
    if (((cur == VK_TERM || cur == VK_RAW) && kind == VK_AP_TAIL) ||
        (cur == VK_AP_TAIL && (kind == VK_TERM || kind == VK_RAW))) {
        vt->v[id].kind = VK_AP_TAIL;
        return;
    }
    die("tcalc-binder (%s): variable %s used with conflicting binder kinds (%d vs %d)",
        where, vt->v[id].name, cur, kind);
}

static void rvt_set_abstraction(RVarTab *vt, int id, int arity, const char *where) {
    rvt_set_kind(vt, id, VK_ABS, where);
    if (vt->v[id].abstraction_arity && vt->v[id].abstraction_arity != arity)
        die("tcalc-binder (%s): inconsistent abstraction arity for %s", where, vt->v[id].name);
    vt->v[id].abstraction_arity = arity;
}

/* Strict static binder validation for patterns (is_pat=true) and expressions (is_pat=false). */
static void check_term_binders(BProg *P, const Sx *x, int depth, bool is_pat, bool raw_ctx,
                               RVarTab *vt, const char *where) {
    if (!x) die("tcalc-binder (%s): null term", where);
    if (x->k == SX_SCOPED_NAME) return;
    if (tb_is_var(x)) {
        int id = rvt_get(vt, x->s);
        if (vt->v[id].kind == VK_ABS) {
            if (is_pat)
                die("tcalc-binder (%s): higher-order variable %s must appear applied via @apply in pattern", where, x->s);
            return; /* first-class closed lambda value in expression (e.g. (new $f $g)) */
        }
        rvt_set_kind(vt, id, raw_ctx ? VK_RAW : VK_TERM, where);
        return;
    }
    if (tb_is_bvar_tok(x)) {
        uint32_t k = tb_parse_bvar(x, where);
        if (!raw_ctx && (int)k >= depth)
            die("tcalc-binder (%s): loose bound variable ^%u at binder depth %d", where, k, depth);
        return;
    }
    if (x->k == SX_STR) {
        bp_sym(P, x->s, true);
        return;
    }
    if (x->k == SX_SYM) {
        if (!strcmp(x->s, "@apply") || !strcmp(x->s, "@text"))
            die("tcalc-binder (%s): bare reserved symbol %s is not permitted", where, x->s);
        uint32_t u = 0;
        if (!bp_is_unary_zero(P, x) && !tb_is_uint_tok(x, &u))
            bp_sym(P, x->s, false);
        return;
    }
    if (x->n == 0) die("tcalc-binder (%s): empty list ()", where);
    if (x->v[0]->k != SX_SYM || tb_is_var(x->v[0]) || tb_is_bvar_tok(x->v[0]))
        die("tcalc-binder (%s): invalid application head", where);
    const char *h = x->v[0]->s;

    if (!strcmp(h, "@text"))
        die("tcalc-binder (%s): @text is only permitted directly inside (%s (@text $v))",
            where, P->binder_name);

    if (!strcmp(h, "@apply")) {
        if (x->n < 3) die("tcalc-binder (%s): @apply requires an argument", where);
        if (!tb_is_var(x->v[1])) {
            if (sx_head(x->v[1], "@text"))
                die("tcalc-binder (%s): refused non-MGU (@text ...) head inside @apply", where);
            if (sx_head(x->v[1], P->binder_name))
                die("tcalc-binder (%s): refused non-pattern beta-redex (@apply (%s ...) ...)",
                    where, P->binder_name);
            die("tcalc-binder (%s): refused non-variable head in @apply", where);
        }
        int fid = rvt_get(vt, x->v[1]->s);
        if (vt->v[fid].kind == VK_RAW)
            die("tcalc-binder (%s): refused @apply on @text raw variable %s", where, x->v[1]->s);
        rvt_set_abstraction(vt, fid, x->n - 2, where);
        if (x->n != 3 || (is_pat ? depth != 1 : depth != 0)) P->has_scope_vectors = true;
        for (int i = 2; i < x->n; ++i) {
            if (!is_pat) {
                check_term_binders(P, x->v[i], depth, false, false, vt, where);
                continue;
            }
            if (!tb_is_bvar_tok(x->v[i]))
                die("tcalc-binder (%s): refused non-Miller pattern (@apply %s ...) with non-bvar argument",
                    where, x->v[1]->s);
            uint32_t index = tb_parse_bvar(x->v[i], where);
            if (index >= (uint32_t)depth)
                die("tcalc-binder (%s): Miller pattern %s uses ^%u outside scope %d",
                    where, x->v[1]->s, index, depth);
            for (int j = 2; j < i; ++j)
                if (tb_parse_bvar(x->v[j], where) == index)
                    die("tcalc-binder (%s): duplicate Miller dependency ^%u for %s",
                        where, index, x->v[1]->s);
        }
        return;
    }

    if (!strcmp(h, P->binder_name)) {
        if (x->n != 2) die("tcalc-binder (%s): %s expects 1 argument", where, P->binder_name);
        Sx *body = x->v[1];
        if (sx_head(body, "@text")) {
            if (body->n != 2 || !tb_is_var(body->v[1]))
                die("tcalc-binder (%s): (%s (@text ...)) requires a single variable", where, P->binder_name);
            int bid = rvt_get(vt, body->v[1]->s);
            rvt_set_kind(vt, bid, VK_RAW, where);
            return;
        }
        if (sx_head(body, "@apply") && body->n == 3 && tb_is_var(body->v[1]) &&
                tb_is_bvar_tok(body->v[2]) && tb_parse_bvar(body->v[2], where) == 0u) {
            int fid = rvt_get(vt, body->v[1]->s);
            rvt_set_abstraction(vt, fid, 1, where);
            return;
        }
        if (is_pat && tb_is_var(body)) {
            int vid = rvt_get(vt, body->s);
            rvt_set_kind(vt, vid, VK_TERM, where);
            return;
        }
        if (!is_pat && tb_is_var(body)) {
            /* (lam $r): lifts free bvars in $r by +1 (exact instance.h lifting semantics). */
            int vid = rvt_get(vt, body->s);
            rvt_set_kind(vt, vid, raw_ctx ? VK_RAW : VK_TERM, where);
            return;
        }
        P->has_scope_vectors = true;
        check_term_binders(P, body, depth + 1, is_pat, false, vt, where);
        return;
    }

    if (bp_is_unary_zero(P, x)) return;
    if (bp_is_unary_succ(P, x)) {
        check_term_binders(P, x->v[1], depth, is_pat, raw_ctx, vt, where);
        return;
    }

    if (bp_is_ap_form(P, x)) {
        Sx *items[16];
        Sx *tail = NULL;
        int n = bp_unpack_cells(P, x->v[2], items, 16, &tail);
        if (x->v[1]->k == SX_STR && bp_is_nil(P, tail)) {
            bp_tag_ap(P, x->v[1]->s, n);
            for (int i = 0; i < n; i++)
                check_term_binders(P, items[i], depth, is_pat, raw_ctx, vt, where);
            return;
        }
        if (x->v[1]->k == SX_STR) bp_sym(P, x->v[1]->s, true);
        else check_term_binders(P, x->v[1], depth, is_pat, raw_ctx, vt, where);
        for (int i = 0; i < n; i++)
            check_term_binders(P, items[i], depth, is_pat, raw_ctx, vt, where);
        if (!bp_is_nil(P, tail)) {
            if (is_pat && tb_is_var(tail)) {
                if (depth)
                    die("tcalc-binder (%s): an open argument tail under a binder needs explicit dependencies", where);
                int tid = rvt_get(vt, tail->s);
                rvt_set_kind(vt, tid, VK_AP_TAIL, where);
                if (x->v[1]->k == SX_STR) vt->v[tid].ap_head_str = x->v[1]->s;
                else if (tb_is_var(x->v[1])) vt->v[tid].ap_head_var = x->v[1]->s;
                vt->v[tid].ap_prefix_len = n;
            } else {
                check_term_binders(P, tail, depth, is_pat, raw_ctx, vt, where);
            }
        }
        return;
    }

    if (x->n == 1) {
        bp_sym(P, h, false);
        return;
    }
    bp_tag_ctor(P, h, x->n - 1);
    for (int i = 1; i < x->n; i++)
        check_term_binders(P, x->v[i], depth, is_pat, raw_ctx, vt, where);
}

/* Return true if a term uses explicit @text or the declared bvar-pred (never bare ^k). */
static bool sx_uses_text_or_bvar_pred(const BProg *P, const Sx *x) {
    if (!x || x->k != SX_LIST) return false;
    if (sx_head(x, "@text")) return true;
    if (P->bvar_pred && sx_head(x, P->bvar_pred)) return true;
    if (sx_head(x, P->binder_name) && x->n == 2 && sx_head(x->v[1], "@apply"))
        return false; /* normal Miller pattern */
    for (int i = 1; i < x->n; i++)
        if (sx_uses_text_or_bvar_pred(P, x->v[i])) return true;
    return false;
}

static bool rule_allows_raw_bvar(const BProg *P, const BRule *r) {
    for (int i = 0; i < r->nreads; i++)
        if (sx_uses_text_or_bvar_pred(P, r->reads[i])) return true;
    return false;
}

static void bp_mark_raw_pred(BProg *P, const char *pred) {
    if (!pred) return;
    if (map_get(&P->raw_preds, pred) < 0) map_put(&P->raw_preds, pred, 1);
    int fi = map_get(&P->func_ask_map, pred);
    if (fi >= 0 && P->funcs[fi].ans && map_get(&P->raw_preds, P->funcs[fi].ans) < 0)
        map_put(&P->raw_preds, P->funcs[fi].ans, 1);
    fi = map_get(&P->func_ans_map, pred);
    if (fi >= 0 && map_get(&P->raw_preds, P->funcs[fi].ask) < 0)
        map_put(&P->raw_preds, P->funcs[fi].ask, 1);
}

static bool atom_allows_raw_bvar(const BProg *P, const Sx *atom, bool rule_raw) {
    if (rule_raw) return true;
    if (!atom || atom->k != SX_LIST || atom->n < 1 || atom->v[0]->k != SX_SYM) return false;
    return map_get(&P->raw_preds, atom->v[0]->s) >= 0;
}

static const BFunc *premise_function(const BProg *P, const TcPremiseCall *call, const char *label) {
    char name[128];
    if (snprintf(name, sizeof name, "ask-%s", call->predicate) >= (int)sizeof name)
        die("tcalc-paper rule %s: long judgment name %s", label, call->predicate);
    int fi = map_get(&P->func_ask_map, name);
    if (fi < 0) die("tcalc-paper rule %s: unknown judgment %s", label, call->predicate);
    const BFunc *f = &P->funcs[fi];
    if (f->is_state || f->is_halt || f->is_dup_init ||
        f->in_arity != call->ninputs || f->out_arity != call->noutputs)
        die("tcalc-paper rule %s: input or return arity mismatch for %s", label, call->predicate);
    return f;
}

static int each_provider(const BProg *P, const TcPremiseCall *call) {
    if (call->kind != TC_PREMISE_EACH || call->carrier.kind != TC_EACH_SET) return -1;
    int index = map_get(&P->hrel_by_pred, "set-of");
    if (index < 0 || P->hrels[index].arity != 2 || P->hrels[index].outputs != 1)
        die("tcalc-binder: a set carrier needs set-of with one input and one return");
    return index;
}

static void check_guard_binders(BProg *P, const Sx *chk, bool raw_ok, RVarTab *vt, const char *where);

static void check_premise_calls(BProg *P, const BRule *r, bool raw_ok, RVarTab *vt) {
    if (!r->premised) return;
    for (int i = 0; i < r->premised->ncalls; i++) {
        const TcPremiseCall *call = &r->premised->calls[i];
        const BFunc *f = call->kind == TC_PREMISE_INVOKE || call->kind == TC_PREMISE_EACH
            ? premise_function(P, call, r->label) : NULL;
        bool raw = f && map_get(&P->raw_preds, f->ans) >= 0;
        if (call->kind == TC_PREMISE_CHECK)
            check_guard_binders(P, call->guard, raw_ok, vt, r->label);
        if (call->kind == TC_PREMISE_EACH) {
            check_term_binders(P, call->collection, 0, false, false, vt, r->label);
            rvt_set_kind(vt, rvt_get(vt, call->member->s), VK_TERM, r->label);
            if (call->carrier.kind == TC_EACH_SPINE) {
                bp_tag_ctor(P, call->carrier.head, 2);
                bp_sym(P, call->carrier.nil, false);
            }
        }
        if (call->kind == TC_PREMISE_CLOSE && call->ninputs > 2) P->has_scope_vectors = true;
        for (int j = 0; j < call->ninputs; j++)
            check_term_binders(P, call->inputs[j], 0, false, raw, vt, r->label);
        for (int j = 0; j < call->noutputs; j++)
            check_term_binders(P, call->outputs[j], 0, true, raw || call->kind == TC_PREMISE_CLOSE, vt, r->label);
        for (int j = 0; j < call->nscopes; ++j) {
            const TcContextChange *scope = &call->scopes[j];
            for (int k = 0; k < scope->ninputs; ++k)
                check_term_binders(P, scope->inputs[k], 0, false, false, vt, r->label);
            for (int k = 0; k < scope->noutputs; ++k)
                check_term_binders(P, scope->outputs[k], 0, false, false, vt, r->label);
        }
    }
}

static bool all_vars_bound(const Sx *x, const RVarTab *vt) {
    if (!x) return true;
    if (tb_is_var(x)) {
        int id = rvt_find(vt, x->s);
        return id >= 0 && vt->v[id].bound;
    }
    if (x->k == SX_LIST) {
        for (int i = 1; i < x->n; i++)
            if (!all_vars_bound(x->v[i], vt)) return false;
    }
    return true;
}

/* ---- read binder bindings file ---- */

static void read_binder_bindings(BProg *P, const char *p, const char *source_name) {
    for (;;) {
        Sx *x = tb_sx_read(&p);
        if (!x) break;
        if (sx_head(x, "prefix") && x->n == 2) {
            P->prefix = xstrdup(sx_atom(x->v[1], "prefix"));
        } else if (sx_head(x, "data-head") && x->n == 3) {
            const char *name = sx_atom(x->v[1], "data head");
            uint32_t arity;
            if (!tb_is_uint_tok(x->v[2], &arity) || arity > UINT8_MAX)
                die("tcalc-binder: invalid arity for data head %s", name);
            if (arity) bp_tag_ctor(P, name, (int)arity);
            else bp_sym(P, name, false);
        } else if (sx_head(x, "unary") && x->n == 3) {
            P->unary_zero = xstrdup(sx_atom(x->v[1], "zero"));
            P->unary_succ = xstrdup(sx_atom(x->v[2], "succ"));
        } else if (sx_head(x, "flatten-ap") && x->n == 4) {
            P->ap_name = xstrdup(sx_atom(x->v[1], "ap"));
            P->cell_name = xstrdup(sx_atom(x->v[2], "cell"));
            P->nil_name = xstrdup(sx_atom(x->v[3], "nil"));
            bp_tag_ctor(P, P->cell_name, 2);
            bp_sym(P, P->nil_name, false);
        } else if (sx_head(x, "bvar-pred") && x->n == 2) {
            P->bvar_pred = xstrdup(sx_atom(x->v[1], "bvar-pred"));
        } else if (sx_head(x, "func") && (x->n == 5 || x->n == 6)) {
            BFunc fn = {0};
            fn.ask = xstrdup(sx_atom(x->v[1], "ask"));
            fn.ans = xstrdup(sx_atom(x->v[2], "ans"));
            fn.in_arity = atoi(sx_atom(x->v[3], "in_arity"));
            const char *outs = sx_atom(x->v[4], "out_arity");
            char *end;
            long count = strtol(outs, &end, 10);
            if (end == outs || *end || count < 0 || count > UINT8_MAX)
                die("tcalc-binder: invalid output arity for %s", fn.ask);
            fn.out_arity = (int)count;
            fn.memo_bit = -1;
            if (x->n == 6) {
                const char *opt = sx_atom(x->v[5], "flag");
                if (!strcmp(opt, "dup-init")) fn.is_dup_init = true;
                else if (!strcmp(opt, "export")) fn.exported = true;
                else die("tcalc-binder: unknown func flag %s", opt);
            }
            if (fn.is_dup_init && fn.out_arity > 1)
                die("tcalc-binder: dup-init adapter requires zero or one output");
            int idx = P->nfuncs;
            map_put(&P->func_ask_map, fn.ask, idx);
            map_put(&P->func_ans_map, fn.ans, idx);
            VEC_PUSH(P->funcs, P->nfuncs, P->fcap, fn);
        } else if (sx_head(x, "func-halt") && x->n == 6) {
            BFunc fn = {0};
            fn.ask = xstrdup(sx_atom(x->v[1], "pred"));
            fn.ans = xstrdup(fn.ask);
            fn.in_arity = atoi(sx_atom(x->v[2], "arity"));
            fn.out_arity = 1;
            fn.is_halt = true;
            fn.halt_pos = atoi(sx_atom(x->v[3], "halt_pos"));
            fn.halt_ap_tag = xstrdup(sx_atom(x->v[4], "halt_ap_tag"));
            fn.out_pos = atoi(sx_atom(x->v[5], "out_pos"));
            fn.memo_bit = -1;
            int idx = P->nfuncs;
            map_put(&P->func_ask_map, fn.ask, idx);
            map_put(&P->func_ans_map, fn.ans, idx);
            VEC_PUSH(P->funcs, P->nfuncs, P->fcap, fn);
        } else if (sx_head(x, "state") && x->n == 4) {
            BFunc fn = {0};
            fn.ask = xstrdup(sx_atom(x->v[1], "state"));
            fn.in_arity = atoi(sx_atom(x->v[2], "arity"));
            fn.ans = xstrdup(sx_atom(x->v[3], "return_ans"));
            fn.out_arity = 1;
            fn.is_state = true;
            fn.memo_bit = -1;
            int idx = P->nfuncs;
            map_put(&P->func_ask_map, fn.ask, idx);
            VEC_PUSH(P->funcs, P->nfuncs, P->fcap, fn);
        } else if (sx_head(x, "export") && x->n == 2) {
            const char *nm = sx_atom(x->v[1], "func");
            int fi = map_get(&P->func_ask_map, nm);
            if (fi < 0) die("tcalc-binder: export unknown func %s", nm);
            P->funcs[fi].exported = true;
        } else if (sx_head(x, "nondet") && x->n == 2) {
            const char *nm = sx_atom(x->v[1], "func");
            int fi = map_get(&P->func_ask_map, nm);
            if (fi < 0) die("tcalc-binder: nondet unknown func %s", nm);
            P->funcs[fi].nondet = true;
            P->has_nondet = true;
        } else if (sx_head(x, "assumed") && x->n == 3) {
            const char *nm = sx_atom(x->v[1], "judgment");
            int fi = map_get(&P->func_ask_map, nm);
            if (fi < 0 || !P->funcs[fi].nondet)
                die("tcalc-binder: assumed judgment %s needs a private answer table", nm);
            const char *offset = sx_atom(x->v[2], "scope input offset");
            if (strcmp(offset, "0") && (strcmp(offset, "1") || P->funcs[fi].in_arity < 1))
                die("tcalc-binder: invalid scope input offset for %s", nm);
            P->funcs[fi].assumed = true;
            P->funcs[fi].assumption_offset = offset[0] - '0';
            P->has_contexts = true;
        } else if (sx_head(x, "memo") && x->n == 4) {
            const char *nm = sx_atom(x->v[1], "func");
            int fi = map_get(&P->func_ask_map, nm);
            if (fi < 0) die("tcalc-binder: memo unknown func %s", nm);
            uint32_t sz = (uint32_t)strtoul(sx_atom(x->v[2], "size"), NULL, 10);
            if (sz < 16u || (sz & (sz - 1u)) != 0u)
                die("tcalc-binder: memo size for %s must be power of 2 >= 16", nm);
            const char *mode = sx_atom(x->v[3], "mode");
            if (strcmp(mode, "pure") && strcmp(mode, "epoch"))
                die("tcalc-binder: memo mode must be pure or epoch");
            if (P->funcs[fi].memo_bit >= 0)
                die("tcalc-binder: duplicate memo declaration for %s", nm);
            if (P->next_memo_bit >= 32) die("tcalc-binder: max 32 memo tables");
            P->funcs[fi].memo_bit = P->next_memo_bit++;
            P->funcs[fi].memo_sz = sz;
            P->funcs[fi].memo_epoch = !strcmp(mode, "epoch");
        } else if (sx_head(x, "strategy-receipts") && x->n >= 2) {
            if (P->strategy_frames) die("tcalc-binder: duplicate strategy receipt declaration");
            P->strategy_frames = x;
        } else if (sx_head(x, "strategy-head-request") && x->n == 2) {
            P->strategy_head_request = sx_atom(x->v[1], "head request");
        } else if (sx_head(x, "strategy-observe") && x->n >= 3) {
            const char *label = sx_atom(x->v[1], "strategy rule");
            if (map_get(&P->strategy_observation_map, label) >= 0)
                die("tcalc-binder: duplicate observations for strategy rule %s", label);
            map_put(&P->strategy_observation_map, label, P->nstrategy_observations);
            VEC_PUSH(P->strategy_observations, P->nstrategy_observations, P->strategy_observation_cap, x);
        } else if (sx_head(x, "store-map") && (x->n == 2 || x->n == 3)) {
            BMapDecl md = {0};
            md.pred = xstrdup(sx_atom(x->v[1], "pred"));
            md.key_arity = 1;
            md.val_arity = 1;
            if (x->n == 3 && !strcmp(sx_atom(x->v[2], "flag"), "epoch-on-take"))
                md.epoch_on_take = true;
            map_put(&P->map_by_pred, md.pred, P->nmaps);
            VEC_PUSH(P->maps, P->nmaps, P->mcap, md);
        } else if (sx_head(x, "rel-set") && x->n == 2) {
            char *nm = xstrdup(sx_atom(x->v[1], "pred"));
            map_put(&P->relmap_by_pred, nm, P->nrelmaps);
            VEC_PUSH(P->relmaps, P->nrelmaps, P->rmcap, nm);
        } else if (sx_head(x, "host-rel") && (x->n == 3 || x->n == 4)) {
            BHostRel hr = {.pred = xstrdup(sx_atom(x->v[1], "pred")),
                .arity = atoi(sx_atom(x->v[2], "input arity"))};
            if (x->n == 4) hr.outputs = atoi(sx_atom(x->v[3], "output arity"));
            if (hr.arity < 0 || hr.outputs < 0 || hr.outputs > UINT8_MAX || hr.arity > INT_MAX - hr.outputs)
                die("tcalc-binder: invalid host arity for %s", hr.pred);
            hr.arity += hr.outputs;
            map_put(&P->hrel_by_pred, hr.pred, P->nhrels);
            VEC_PUSH(P->hrels, P->nhrels, P->hcap, hr);
        } else if (sx_head(x, "forward") && x->n == 3) {
            BForward fw = {0};
            fw.pred = xstrdup(sx_atom(x->v[1], "pred"));
            fw.arity = atoi(sx_atom(x->v[2], "arity"));
            map_put(&P->fwd_by_pred, fw.pred, P->nfwds);
            VEC_PUSH(P->fwds, P->nfwds, P->fwcap, fw);
        } else if (sx_head(x, "collect") && (x->n == 3 || x->n == 4)) {
            BCollect cl = {0};
            cl.pred = xstrdup(sx_atom(x->v[1], "pred"));
            cl.arity = atoi(sx_atom(x->v[2], "arity"));
            if (x->n == 4) {
                if (strcmp(sx_atom(x->v[3], "flag"), "export"))
                    die("tcalc-binder: unknown collect flag");
                cl.exported = true;
            }
            map_put(&P->col_by_pred, cl.pred, P->ncols);
            VEC_PUSH(P->cols, P->ncols, P->ccap, cl);
        } else if (sx_head(x, "closure") && x->n == 4) {
            BClosure cl = {
                xstrdup(sx_atom(x->v[1], "transform")),
                xstrdup(sx_atom(x->v[2], "edge_pred")),
                xstrdup(sx_atom(x->v[3], "dst_rel"))
            };
            VEC_PUSH(P->closures, P->nclosures, P->clcap, cl);
        } else if (sx_head(x, "state-token") && x->n >= 3) {
            P->state_tok_pred = xstrdup(sx_atom(x->v[1], "pred"));
            P->state_tok_arity = atoi(sx_atom(x->v[2], "arity"));
            P->state_notin_pred = (x->n >= 4) ? xstrdup(sx_atom(x->v[3], "notin_pred")) : NULL;
            for (int i = 4; i < x->n; i++) {
                int sl = atoi(sx_atom(x->v[i], "slot"));
                if (sl < 0 || sl >= 8) die("tcalc-binder: state-token slot out of range");
                P->state_slot_is_set[sl] = true;
            }
        } else if (sx_head(x, "action") && x->n == 3) {
            BAction ac = {0};
            ac.pred = xstrdup(sx_atom(x->v[1], "pred"));
            ac.arity = atoi(sx_atom(x->v[2], "arity"));
            ac.ok_rule = -1;
            map_put(&P->act_by_pred, ac.pred, P->nacts);
            VEC_PUSH(P->acts, P->nacts, P->actcap, ac);
        } else if (sx_head(x, "ignore-make") && x->n == 2) {
            char *nm = xstrdup(sx_atom(x->v[1], "pred"));
            VEC_PUSH(P->ignored_makes, P->nign, P->igncap, nm);
        } else if (sx_head(x, "ignore-rule") && x->n == 2) {
            char *nm = xstrdup(sx_atom(x->v[1], "transform"));
            VEC_PUSH(P->ignored_rules, P->nignr, P->ignrcap, nm);
        } else {
            die("tcalc-binder: unknown binding entry in %s", source_name);
        }
    }
}

/* ---- C code emission for expressions & patterns ---- */

static void emit_expr_at(FILE *o, BProg *P, const Sx *x, const RVarTab *vt, const char *ctx_var, int depth) {
    if (x->k == SX_SCOPED_NAME) {
        fprintf(o, "fresh_name%d", x->n);
        return;
    }
    if (tb_is_var(x)) {
        int id = rvt_find(vt, x->s);
        if (id < 0 || !vt->v[id].bound) die("tcalc-binder: unbound variable %s in expr", x->s);
        if (vt->v[id].kind == VK_ABS) {
            int arity = vt->v[id].abstraction_arity;
            if (arity == 1) fprintf(o, "tb_mk_lam(&%s->S, v%d)", ctx_var, id);
            else fprintf(o, "tb_miller_lambdas(&%s->S, v%d, %du)", ctx_var, id, arity);
            return;
        }
        if (depth) fprintf(o, "tb_lift(&%s->S, ", ctx_var);
        if (vt->v[id].kind == VK_AP_TAIL && vt->v[id].has_ap_node) {
            if (vt->v[id].ap_prefix_len != 0)
                die("tcalc-binder: materializing open ap tail %s after non-empty prefix is unsupported", x->s);
            uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
            uint32_t snil = bp_sym(P, P->nil_name, false);
            fprintf(o, "tb_ap_tail_list(&%s->S, v%d, %u, TB_SYM(%u))", ctx_var, id, tcell, snil);
        } else fprintf(o, "v%d", id);
        if (depth) fprintf(o, ", 0u, %du)", depth);
        return;
    }
    if (tb_is_bvar_tok(x)) {
        uint32_t k = tb_parse_bvar(x, "emit_expr");
        fprintf(o, "TB_BVAR(%uu)", k);
        return;
    }
    if (x->k == SX_STR) {
        uint32_t sid = bp_sym(P, x->s, true);
        fprintf(o, "%s", P->syms[sid].cname);
        return;
    }
    if (x->k == SX_SYM) {
        uint32_t u = 0;
        if (bp_is_unary_zero(P, x)) { fputs("TB_INT(0u)", o); return; }
        if (tb_is_uint_tok(x, &u)) { fprintf(o, "TB_INT(%uu)", u); return; }
        uint32_t sid = bp_sym(P, x->s, false);
        fprintf(o, "%s", P->syms[sid].cname);
        return;
    }
    const char *h = x->v[0]->s;
    if (bp_is_unary_zero(P, x)) { fputs("TB_INT(0u)", o); return; }
    if (bp_is_unary_succ(P, x)) {
        fputs("tb_int_checked((uint64_t)TB_INT_VAL(", o);
        emit_expr_at(o, P, x->v[1], vt, ctx_var, depth);
        fputs(") + 1u)", o);
        return;
    }
    if (!strcmp(h, "@apply")) {
        int fid = rvt_find(vt, x->v[1]->s);
        if (fid < 0 || !vt->v[fid].bound) die("tcalc-binder: unbound HO var %s", x->v[1]->s);
        if (x->n == 3 && !depth) {
            fprintf(o, "tb_open1(&%s->S, v%d, ", ctx_var, fid);
            emit_expr_at(o, P, x->v[2], vt, ctx_var, depth);
            fputc(')', o);
        } else {
            fprintf(o, "tb_miller_substitute(&%s->S, v%d, %du, (const TbTerm[]){",
                    ctx_var, fid, x->n - 2);
            for (int i = x->n - 1; i >= 2; --i) {
                if (i != x->n - 1) fputs(", ", o);
                emit_expr_at(o, P, x->v[i], vt, ctx_var, depth);
            }
            fputs("})", o);
        }
        return;
    }
    if (!strcmp(h, P->binder_name)) {
        Sx *body = x->v[1];
        if (sx_head(body, "@text")) {
            fprintf(o, "tb_mk_lam(&%s->S, ", ctx_var);
            emit_expr_at(o, P, body->v[1], vt, ctx_var, 0);
            fputc(')', o);
            return;
        }
        if (sx_head(body, "@apply") && body->n == 3 && tb_is_var(body->v[1]) &&
            tb_is_bvar_tok(body->v[2]) && tb_parse_bvar(body->v[2], "emit_expr") == 0u) {
            int fid = rvt_find(vt, body->v[1]->s);
            if (fid < 0 || !vt->v[fid].bound) die("tcalc-binder: unbound HO var %s", body->v[1]->s);
            fprintf(o, "tb_mk_lam(&%s->S, v%d)", ctx_var, fid);
            return;
        }
        if (tb_is_var(body)) {
            fprintf(o, "tb_mk_lam_lift(&%s->S, ", ctx_var);
            emit_expr_at(o, P, body, vt, ctx_var, depth);
        } else {
            fprintf(o, "tb_mk_lam(&%s->S, ", ctx_var);
            emit_expr_at(o, P, body, vt, ctx_var, depth + 1);
        }
        fputc(')', o);
        return;
    }
    if (bp_is_ap_form(P, x)) {
        /* Fast reuse when rebuilding the exact matched (ap "C" $xs) or (ap $c $xs)! */
        if (tb_is_var(x->v[2])) {
            int tid = rvt_find(vt, x->v[2]->s);
            if (tid >= 0 && vt->v[tid].has_ap_node && vt->v[tid].ap_prefix_len == 0) {
                bool same_head = (x->v[1]->k == SX_STR && vt->v[tid].ap_head_str &&
                                  !strcmp(x->v[1]->s, vt->v[tid].ap_head_str)) ||
                                 (tb_is_var(x->v[1]) && vt->v[tid].ap_head_var &&
                                  !strcmp(x->v[1]->s, vt->v[tid].ap_head_var));
                if (same_head) {
                    if (depth) fprintf(o, "tb_lift(&%s->S, v%d, 0u, %du)", ctx_var, tid, depth);
                    else fprintf(o, "v%d", tid);
                    return;
                }
            }
        }
        Sx *items[16];
        Sx *tail = NULL;
        int n = bp_unpack_cells(P, x->v[2], items, 16, &tail);
        if (x->v[1]->k == SX_STR && bp_is_nil(P, tail)) {
            uint16_t tag = bp_tag_ap(P, x->v[1]->s, n);
            const BTag *bt = bp_find_tag(P, tag);
            if (n == 0) fprintf(o, "tb_mk_ap0(&%s->S, %s, %uu)", ctx_var, bt->cname, bt->ap_head_sym);
            else if (n <= 3) {
                fprintf(o, "tb_mk_ap%d(&%s->S, %s, %uu", n, ctx_var, bt->cname, bt->ap_head_sym);
                for (int i = 0; i < n; i++) { fputs(", ", o); emit_expr_at(o, P, items[i], vt, ctx_var, depth); }
                fputc(')', o);
            } else {
                fprintf(o, "tb_intern(&%s->S, %s, %uu, TB_NF_AP, %uu, (const TbTerm[]){",
                        ctx_var, bt->cname, (unsigned)n, bt->ap_head_sym);
                for (int i = 0; i < n; i++) { if (i) fputs(", ", o); emit_expr_at(o, P, items[i], vt, ctx_var, depth); }
                fputs("})", o);
            }
            return;
        }
        if (bp_is_nil(P, tail)) {
            fprintf(o, "tb_mk_ap_dyn(&%s->S, ", ctx_var);
            emit_expr_at(o, P, x->v[1], vt, ctx_var, depth);
            if (n == 0) fputs(", NULL, 0u)", o);
            else {
                fputs(", (const TbTerm[]){", o);
                for (int i = 0; i < n; i++) { if (i) fputs(", ", o); emit_expr_at(o, P, items[i], vt, ctx_var, depth); }
                fprintf(o, "}, %uu)", (unsigned)n);
            }
            return;
        }
        uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
        uint32_t snil = bp_sym(P, P->nil_name, false);
        fprintf(o, "tb_mk_ap_from_list(&%s->S, ", ctx_var);
        emit_expr_at(o, P, x->v[1], vt, ctx_var, depth);
        fputs(", ", o);
        emit_expr_at(o, P, x->v[2], vt, ctx_var, depth);
        fprintf(o, ", %u, TB_SYM(%u))", tcell, snil);
        return;
    }
    if (x->n == 1) {
        uint32_t sid = bp_sym(P, h, false);
        fprintf(o, "%s", P->syms[sid].cname);
        return;
    }
    int ar = x->n - 1;
    uint16_t tag = bp_tag_ctor(P, h, ar);
    const BTag *bt = bp_find_tag(P, tag);
    if (ar <= 3) {
        fprintf(o, "tb_mk%d(&%s->S, %s", ar, ctx_var, bt->cname);
        for (int i = 0; i < ar; i++) {
            fputs(", ", o);
            emit_expr_at(o, P, x->v[i + 1], vt, ctx_var, depth);
        }
        fputc(')', o);
    } else {
        fprintf(o, "tb_intern(&%s->S, %s, %uu, 0u, 0u, (const TbTerm[]){", ctx_var, bt->cname, (unsigned)ar);
        for (int i = 0; i < ar; i++) {
            if (i) fputs(", ", o);
            emit_expr_at(o, P, x->v[i + 1], vt, ctx_var, depth);
        }
        fputs("})", o);
    }
}

static void emit_expr(FILE *o, BProg *P, const Sx *x, const RVarTab *vt, const char *ctx_var) {
    emit_expr_at(o, P, x, vt, ctx_var, 0);
}

static void emit_match_at(FILE *o, BProg *P, const Sx *pat, const char *val_expr,
                          RVarTab *vt, const char *fail_lbl, const char *ind, int depth) {
    const char *declare = vt->retained ? "" : "TbTerm ";
    if (pat->k == SX_SCOPED_NAME) {
        fprintf(o, "%sif ((%s) != fresh_name%d) goto %s;\n", ind, val_expr, pat->n, fail_lbl);
        return;
    }
    if (tb_is_var(pat)) {
        int id = rvt_find(vt, pat->s);
        if (id < 0) die("tcalc-binder: internal missing var %s", pat->s);
        if (depth)
            fprintf(o, "%sif (!tb_is_closed(&ctx->S, (%s))) goto %s;\n", ind, val_expr, fail_lbl);
        if (vt->v[id].bound) {
            fprintf(o, "%sif ((%s) != v%d) goto %s;\n", ind, val_expr, id, fail_lbl);
        } else {
            fprintf(o, "%s%sv%d = (%s); (void)v%d;\n", ind, declare, id, val_expr, id);
            vt->v[id].bound = true;
        }
        return;
    }
    if (tb_is_bvar_tok(pat)) {
        uint32_t k = tb_parse_bvar(pat, "emit_match");
        fprintf(o, "%sif ((%s) != TB_BVAR(%uu)) goto %s;\n", ind, val_expr, k, fail_lbl);
        return;
    }
    if (pat->k == SX_STR) {
        uint32_t sid = bp_sym(P, pat->s, true);
        fprintf(o, "%sif ((%s) != %s) goto %s;\n", ind, val_expr, P->syms[sid].cname, fail_lbl);
        return;
    }
    if (pat->k == SX_SYM) {
        uint32_t u = 0;
        if (bp_is_unary_zero(P, pat)) {
            fprintf(o, "%sif ((%s) != TB_INT(0u)) goto %s;\n", ind, val_expr, fail_lbl);
            return;
        }
        if (tb_is_uint_tok(pat, &u)) {
            fprintf(o, "%sif ((%s) != TB_INT(%uu)) goto %s;\n", ind, val_expr, u, fail_lbl);
            return;
        }
        uint32_t sid = bp_sym(P, pat->s, false);
        fprintf(o, "%sif ((%s) != %s) goto %s;\n", ind, val_expr, P->syms[sid].cname, fail_lbl);
        return;
    }
    const char *h = pat->v[0]->s;
    if (bp_is_unary_zero(P, pat)) {
        fprintf(o, "%sif ((%s) != TB_INT(0u)) goto %s;\n", ind, val_expr, fail_lbl);
        return;
    }
    if (bp_is_unary_succ(P, pat)) {
        int tid = P->tmp_id++;
        fprintf(o, "%sTbTerm t%d = (%s); if (!TB_IS_INT(t%d) || TB_INT_VAL(t%d) == 0u) goto %s;\n",
                ind, tid, val_expr, tid, tid, fail_lbl);
        char sub[64];
        snprintf(sub, sizeof sub, "TB_INT(TB_INT_VAL(t%d) - 1u)", tid);
        emit_match_at(o, P, pat->v[1], sub, vt, fail_lbl, ind, depth);
        return;
    }
    if (!strcmp(h, "@apply")) {
        int fid = rvt_find(vt, pat->v[1]->s);
        int tid = P->tmp_id++;
        uint32_t *inverse = xmalloc((size_t)depth * sizeof(*inverse));
        for (int i = 0; i < depth; ++i) inverse[i] = UINT32_MAX;
        for (int i = 2; i < pat->n; ++i) {
            uint32_t index = tb_parse_bvar(pat->v[i], "emit_match");
            inverse[index] = (uint32_t)(pat->n - 1 - i);
        }
        fprintf(o, "%sTbTerm t%d = tb_miller_substitute(&ctx->S, %s, %du, (const TbTerm[]){",
                ind, tid, val_expr, depth);
        for (int i = 0; i < depth; ++i) {
            if (i) fputs(", ", o);
            if (inverse[i] == UINT32_MAX) fputs("TB_NONE", o);
            else fprintf(o, "TB_BVAR(%uu)", inverse[i]);
        }
        free(inverse);
        fprintf(o, "}); if (t%d == TB_NONE) goto %s;\n", tid, fail_lbl);
        if (vt->v[fid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, fid, fail_lbl);
        else {
            fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, fid, tid, fid);
            vt->v[fid].bound = true;
        }
        return;
    }
    if (!strcmp(h, P->binder_name)) {
        Sx *body = pat->v[1];
        int tid = P->tmp_id++;
        if (sx_head(body, "@text")) {
            int vid = rvt_find(vt, body->v[1]->s);
            fprintf(o, "%sTbTerm t%d = tb_match_lam_text(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                    ind, tid, val_expr, tid, fail_lbl);
            if (vt->v[vid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, vid, fail_lbl);
            else { fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, vid, tid, vid); vt->v[vid].bound = true; }
            return;
        }
        if (sx_head(body, "@apply") && body->n == 3 && tb_is_bvar_tok(body->v[2]) &&
                tb_parse_bvar(body->v[2], "emit_match") == 0u) {
            int fid = rvt_find(vt, body->v[1]->s);
            fprintf(o, "%sTbTerm t%d = tb_match_miller1(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                    ind, tid, val_expr, tid, fail_lbl);
            if (vt->v[fid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, fid, fail_lbl);
            else { fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, fid, tid, fid); vt->v[fid].bound = true; }
            return;
        }
        if (!tb_is_var(body)) {
            fprintf(o, "%sTbTerm t%d = tb_match_lam_text(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                    ind, tid, val_expr, tid, fail_lbl);
            char child[32];
            snprintf(child, sizeof(child), "t%d", tid);
            emit_match_at(o, P, body, child, vt, fail_lbl, ind, depth + 1);
            return;
        }
        /* Bare (lam $v): $v cannot depend on ^0. */
        int vid = rvt_find(vt, body->s);
        fprintf(o, "%sTbTerm t%d = tb_match_lam_const(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                ind, tid, val_expr, tid, fail_lbl);
        if (depth)
            fprintf(o, "%sif (!tb_is_closed(&ctx->S, t%d)) goto %s;\n", ind, tid, fail_lbl);
        if (vt->v[vid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, vid, fail_lbl);
        else { fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, vid, tid, vid); vt->v[vid].bound = true; }
        return;
    }
    if (bp_is_ap_form(P, pat)) {
        int tid = P->tmp_id++;
        fprintf(o, "%sTbTerm t%d = (%s);\n", ind, tid, val_expr);
        Sx *items[16];
        Sx *tail = NULL;
        int n = bp_unpack_cells(P, pat->v[2], items, 16, &tail);
        if (pat->v[1]->k == SX_STR && bp_is_nil(P, tail)) {
            uint16_t tag = bp_tag_ap(P, pat->v[1]->s, n);
            const BTag *bt = bp_find_tag(P, tag);
            fprintf(o, "%sif (!TB_IS_NODE(t%d) || ctx->S.nodes[t%d].tag != %s) goto %s;\n",
                    ind, tid, tid, bt->cname, fail_lbl);
            for (int i = 0; i < n; i++) {
                char ke[64];
                snprintf(ke, sizeof ke, "tb_kid(&ctx->S, t%d, %uu)", tid, (unsigned)i);
                emit_match_at(o, P, items[i], ke, vt, fail_lbl, ind, depth);
            }
            return;
        }
        /* Polymorphic (ap $c ...) or open-tail (ap "C" $xs) or (ap "C" (cell a0 $rest)). */
        fprintf(o, "%sif (!tb_is_ap(&ctx->S, t%d)) goto %s;\n", ind, tid, fail_lbl);
        if (bp_is_nil(P, tail))
            fprintf(o, "%sif (ctx->S.nodes[t%d].arity != %uu) goto %s;\n", ind, tid, (unsigned)n, fail_lbl);
        else if (n > 0)
            fprintf(o, "%sif (ctx->S.nodes[t%d].arity < %uu) goto %s;\n", ind, tid, (unsigned)n, fail_lbl);
        if (pat->v[1]->k == SX_STR) {
            uint32_t sid = bp_sym(P, pat->v[1]->s, true);
            fprintf(o, "%sif (ctx->S.nodes[t%d].ap_head != %uu) goto %s;\n", ind, tid, sid, fail_lbl);
        } else {
            char he[64];
            snprintf(he, sizeof he, "tb_ap_head_sym(&ctx->S, t%d)", tid);
            emit_match_at(o, P, pat->v[1], he, vt, fail_lbl, ind, depth);
        }
        for (int i = 0; i < n; i++) {
            char ke[64];
            snprintf(ke, sizeof ke, "tb_kid(&ctx->S, t%d, %uu)", tid, (unsigned)i);
            emit_match_at(o, P, items[i], ke, vt, fail_lbl, ind, depth);
        }
        if (!bp_is_nil(P, tail)) {
            if (tb_is_var(tail)) {
                int vid = rvt_find(vt, tail->s);
                if (vt->v[vid].bound) {
                    /* Compare tail lists conservatively when nonlinear. */
                    uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
                    uint32_t snil = bp_sym(P, P->nil_name, false);
                    fprintf(o, "%sif (tb_ap_tail_list(&ctx->S, t%d, %u, TB_SYM(%u)) != v%d) goto %s;\n",
                            ind, tid, tcell, snil, vid, fail_lbl);
                } else if (n == 0) {
                    fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, vid, tid, vid);
                    vt->v[vid].bound = true;
                    vt->v[vid].has_ap_node = true;
                } else {
                    /* Open tail after n prefix items (only materialized if used later). */
                    fprintf(o, "%s%sv%d = t%d; (void)v%d;\n", ind, declare, vid, tid, vid);
                    vt->v[vid].bound = true;
                    vt->v[vid].has_ap_node = true;
                }
            } else {
                uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
                uint32_t snil = bp_sym(P, P->nil_name, false);
                char le[96];
                snprintf(le, sizeof le, "tb_ap_tail_list(&ctx->S, t%d, %u, TB_SYM(%u))", tid, tcell, snil);
                emit_match_at(o, P, tail, le, vt, fail_lbl, ind, depth);
            }
        }
        return;
    }
    if (pat->n == 1) {
        uint32_t sid = bp_sym(P, h, false);
        fprintf(o, "%sif ((%s) != %s) goto %s;\n", ind, val_expr, P->syms[sid].cname, fail_lbl);
        return;
    }
    int ar = pat->n - 1;
    uint16_t tag = bp_tag_ctor(P, h, ar);
    const BTag *bt = bp_find_tag(P, tag);
    int tid = P->tmp_id++;
    fprintf(o, "%sTbTerm t%d = (%s); if (!TB_IS_NODE(t%d) || ctx->S.nodes[t%d].tag != %s) goto %s;\n",
            ind, tid, val_expr, tid, tid, bt->cname, fail_lbl);
    for (int i = 0; i < ar; i++) {
        char ke[64];
        snprintf(ke, sizeof ke, "tb_kid(&ctx->S, t%d, %uu)", tid, (unsigned)i);
        emit_match_at(o, P, pat->v[i + 1], ke, vt, fail_lbl, ind, depth);
    }
}

static void emit_match(FILE *o, BProg *P, const Sx *pat, const char *val_expr,
                       RVarTab *vt, const char *fail_lbl, const char *ind) {
    emit_match_at(o, P, pat, val_expr, vt, fail_lbl, ind, 0);
}

/* ---- rule classification & body emission ---- */

/* Recognize existential Miller non-eta guard:
 *   (/= (lam (@apply $b ^0)) (lam (Ctor $_f ^0)))
 * where $_f is an existential wildcard local scoped outside lam (so ^0 # $_f). */
static bool is_eta_neq_guard(const BProg *P, const Sx *chk, const RVarTab *vt,
                             const char **out_bvar, const char **out_ctor) {
    if (!chk || chk->k != SX_LIST || chk->n != 3 || !sx_is_sym(chk->v[0], "/=")) return false;
    const Sx *lhs = chk->v[1], *rhs = chk->v[2];
    if (!sx_head(lhs, P->binder_name) || lhs->n != 2) return false;
    const Sx *lb = lhs->v[1];
    if (!sx_head(lb, "@apply") || lb->n != 3 || !tb_is_var(lb->v[1]) || tb_is_wild_var(lb->v[1]) ||
        !tb_is_bvar_tok(lb->v[2]) || strcmp(lb->v[2]->s, "^0") != 0) return false;
    if (!sx_head(rhs, P->binder_name) || rhs->n != 2) return false;
    const Sx *rb = rhs->v[1];
    if (rb->k != SX_LIST || rb->n != 3 || rb->v[0]->k != SX_SYM ||
        tb_is_var(rb->v[0]) || tb_is_bvar_tok(rb->v[0]) ||
        !strcmp(rb->v[0]->s, "@apply") || !strcmp(rb->v[0]->s, "@text") || !strcmp(rb->v[0]->s, P->binder_name))
        return false;
    if (!tb_is_wild_var(rb->v[1]) || !tb_is_bvar_tok(rb->v[2]) || strcmp(rb->v[2]->s, "^0") != 0) return false;
    if (vt && rvt_find(vt, rb->v[1]->s) >= 0) return false;
    if (out_bvar) *out_bvar = lb->v[1]->s;
    if (out_ctor) *out_ctor = rb->v[0]->s;
    return true;
}

static bool sx_mentions_var(const Sx *x, const char *name) {
    if (!x) return false;
    if (tb_is_var(x)) return strcmp(x->s, name) == 0;
    if (x->k == SX_LIST) {
        for (int i = 1; i < x->n; i++)
            if (sx_mentions_var(x->v[i], name)) return true;
    }
    return false;
}

/* Recognize existential constructor-head disequation:
 *   (/= expr (Ctor $_1 ... $_k))   (k >= 1, distinct existential $_ wildcards disjoint from expr and rule vars). */
static bool is_ctor_neq_guard(const BProg *P, const Sx *chk, const RVarTab *vt,
                              const char **out_ctor, int *out_arity) {
    if (!chk || chk->k != SX_LIST || chk->n != 3 || !sx_is_sym(chk->v[0], "/=")) return false;
    const Sx *rhs = chk->v[2];
    if (rhs->k != SX_LIST || rhs->n < 2 || rhs->v[0]->k != SX_SYM ||
        tb_is_var(rhs->v[0]) || tb_is_bvar_tok(rhs->v[0]) ||
        !strcmp(rhs->v[0]->s, "@apply") || !strcmp(rhs->v[0]->s, "@text") || !strcmp(rhs->v[0]->s, P->binder_name))
        return false;
    for (int i = 1; i < rhs->n; i++) {
        if (!tb_is_wild_var(rhs->v[i])) return false;
        if (sx_mentions_var(chk->v[1], rhs->v[i]->s)) return false;
        if (vt && rvt_find(vt, rhs->v[i]->s) >= 0) return false;
        for (int j = 1; j < i; j++)
            if (!strcmp(rhs->v[i]->s, rhs->v[j]->s)) return false;
    }
    if (out_ctor) *out_ctor = rhs->v[0]->s;
    if (out_arity) *out_arity = rhs->n - 1;
    return true;
}

static void check_guard_binders(BProg *P, const Sx *chk, bool raw_ok, RVarTab *vt, const char *where) {
    if (chk->k != SX_LIST || chk->n != 3 || chk->v[0]->k != SX_SYM)
        die("tcalc-binder rule %s: malformed check guard", where);
    const char *bv = NULL, *ct = NULL;
    int ar = 0;
    if (is_eta_neq_guard(P, chk, vt, &bv, &ct)) {
        int fid = rvt_get(vt, bv);
        rvt_set_abstraction(vt, fid, 1, where);
        bp_tag_ctor(P, ct, 2);
        return;
    }
    if (is_ctor_neq_guard(P, chk, vt, &ct, &ar)) {
        check_term_binders(P, chk->v[1], 0, false, raw_ok, vt, where);
        bp_tag_ctor(P, ct, ar);
        return;
    }
    check_term_binders(P, chk->v[1], 0, false, raw_ok, vt, where);
    check_term_binders(P, chk->v[2], 0, false, raw_ok, vt, where);
}

static void check_absent_binders(BProg *P, const Sx *ab, bool raw_ok, RVarTab *vt, const char *where) {
    if (ab->k != SX_LIST || ab->n != 3 || ab->v[0]->k != SX_SYM)
        die("tcalc-binder rule %s: absent expects (store-map-pred key $_any)", where);
    if (map_get(&P->map_by_pred, ab->v[0]->s) < 0)
        die("tcalc-binder rule %s: absent predicate '%s' is not a declared store-map", where, ab->v[0]->s);
    if (!tb_is_wild_var(ab->v[2]) || rvt_find(vt, ab->v[2]->s) >= 0)
        die("tcalc-binder rule %s: absent value slot must be a fresh existential $_ wildcard", where);
    check_term_binders(P, ab->v[1], 0, false, raw_ok, vt, where);
}

static bool check_guard_ready(const BProg *P, const Sx *chk, const RVarTab *vt) {
    const char *bv = NULL, *ct = NULL;
    int ar = 0;
    if (is_eta_neq_guard(P, chk, vt, &bv, &ct)) {
        int id = rvt_find(vt, bv);
        return id >= 0 && vt->v[id].bound;
    }
    if (is_ctor_neq_guard(P, chk, vt, &ct, &ar))
        return all_vars_bound(chk->v[1], vt);
    return all_vars_bound(chk, vt);
}

static void emit_check_guard(FILE *o, BProg *P, const Sx *chk, const RVarTab *vt,
                             const char *fail_lbl, const char *ind) {
    if (chk->k != SX_LIST || chk->n != 3 || chk->v[0]->k != SX_SYM)
        die("tcalc-binder: unsupported check guard");
    const char *bv = NULL, *ct = NULL;
    int ar = 0;
    if (is_eta_neq_guard(P, chk, vt, &bv, &ct)) {
        int id = rvt_find(vt, bv);
        if (id < 0 || !vt->v[id].bound) die("tcalc-binder: unbound variable %s in eta guard", bv);
        uint16_t tag = bp_tag_ctor(P, ct, 2);
        const BTag *bt = bp_find_tag(P, tag);
        fprintf(o, "%sif (tb_is_eta_redex(&ctx->S, v%d, %s)) goto %s;\n", ind, id, bt->cname, fail_lbl);
        return;
    }
    if (is_ctor_neq_guard(P, chk, vt, &ct, &ar)) {
        uint16_t tag = bp_tag_ctor(P, ct, ar);
        const BTag *bt = bp_find_tag(P, tag);
        fprintf(o, "%sif (tb_has_tag_arity(&ctx->S, (", ind);
        emit_expr(o, P, chk->v[1], vt, "ctx");
        fprintf(o, "), %s, %uu)) goto %s;\n", bt->cname, (unsigned)ar, fail_lbl);
        return;
    }
    const char *op = chk->v[0]->s;
    if (!strcmp(op, "/=")) {
        fprintf(o, "%sif ((", ind);
        emit_expr(o, P, chk->v[1], vt, "ctx");
        fputs(") == (", o);
        emit_expr(o, P, chk->v[2], vt, "ctx");
        fprintf(o, ")) goto %s;\n", fail_lbl);
    } else if (!strcmp(op, "=")) {
        fprintf(o, "%sif ((", ind);
        emit_expr(o, P, chk->v[1], vt, "ctx");
        fputs(") != (", o);
        emit_expr(o, P, chk->v[2], vt, "ctx");
        fprintf(o, ")) goto %s;\n", fail_lbl);
    } else if (!strcmp(op, "<")) {
        int ta = P->tmp_id++, tb = P->tmp_id++;
        fprintf(o, "%sTbTerm t%d = ", ind, ta);
        emit_expr(o, P, chk->v[1], vt, "ctx");
        fprintf(o, ", t%d = ", tb);
        emit_expr(o, P, chk->v[2], vt, "ctx");
        fprintf(o, "; if (!TB_IS_INT(t%d) || !TB_IS_INT(t%d) || TB_INT_VAL(t%d) >= TB_INT_VAL(t%d)) goto %s;\n",
                ta, tb, ta, tb, fail_lbl);
    } else if (!strcmp(op, "<=")) {
        int ta = P->tmp_id++, tb = P->tmp_id++;
        fprintf(o, "%sTbTerm t%d = ", ind, ta);
        emit_expr(o, P, chk->v[1], vt, "ctx");
        fprintf(o, ", t%d = ", tb);
        emit_expr(o, P, chk->v[2], vt, "ctx");
        fprintf(o, "; if (!TB_IS_INT(t%d) || !TB_IS_INT(t%d) || TB_INT_VAL(t%d) > TB_INT_VAL(t%d)) goto %s;\n",
                ta, tb, ta, tb, fail_lbl);
    } else {
        die("tcalc-binder: unsupported check operator %s", op);
    }
}

static bool atom_inputs_ready(const BProg *P, const Sx *atom, const RVarTab *vt) {
    const char *pred = atom->v[0]->s;
    int ar = atom->n - 1;
    if (P->bvar_pred && !strcmp(pred, P->bvar_pred) && ar == 1)
        return all_vars_bound(atom->v[1], vt);
    if (bp_is_static_fact_pred(P, pred, ar)) {
        for (int i = 1; i <= ar; i++) if (!all_vars_bound(atom->v[i], vt)) return false;
        return true;
    }
    int hi = map_get(&P->hrel_by_pred, pred);
    if (hi >= 0) {
        const BHostRel *host = &P->hrels[hi];
        if (ar != host->arity) die("tcalc-binder: %s expects %d arguments", pred, host->arity);
        for (int i = 1; i <= ar - host->outputs; i++) if (!all_vars_bound(atom->v[i], vt)) return false;
        return true;
    }
    if (map_get(&P->map_by_pred, pred) >= 0)
        return all_vars_bound(atom->v[1], vt);
    int fi = map_get(&P->func_ans_map, pred);
    if (fi >= 0) {
        const BFunc *f = &P->funcs[fi];
        if (f->is_halt) {
            /* whole(h0, k0, out_v, CekHalt_Tm): h0, k0 are first in_arity/2 args */
            int ka = f->in_arity / 2;
            for (int i = 0; i < ka; i++)
                if (!all_vars_bound(atom->v[1 + i], vt)) return false;
            return true;
        }
        if (f->is_dup_init)
            return all_vars_bound(atom->v[1], vt);
        for (int i = 0; i < f->in_arity; i++)
            if (!all_vars_bound(atom->v[1 + i], vt)) return false;
        return true;
    }
    return false;
}

static bool is_output_slot(const BFunc *func, int slot) {
    if (func->out_arity == 0) return false;
    if (func->is_halt) return slot == 1 + func->out_pos;
    if (func->is_dup_init) return slot == 2;
    return slot > func->in_arity && slot <= func->in_arity + func->out_arity;
}

static bool host_output_slot(const BProg *P, const char *pred, int slot) {
    int hi = map_get(&P->hrel_by_pred, pred);
    return hi >= 0 && slot > P->hrels[hi].arity - P->hrels[hi].outputs;
}

static void check_result_arity(const BProg *P, const BRule *rule, const Sx *atom) {
    int fi = map_get(&P->func_ans_map, atom->v[0]->s);
    if (fi < 0) return;
    const BFunc *func = &P->funcs[fi];
    if (func->out_arity > 1 && atom->n - 1 != func->in_arity + func->out_arity)
        die("tcalc-binder rule %s: %s requires %d inputs and %d outputs", rule->label,
            func->ans, func->in_arity, func->out_arity);
}

static void emit_fn_name(FILE *o, const BProg *P, const char *pred) {
    char id[96];
    tb_cident(id, sizeof id, pred);
    fprintf(o, "%sfn_%s", P->prefix, id);
}

static void emit_map_field(FILE *o, const char *pred) {
    char id[96];
    tb_cident(id, sizeof id, pred);
    fprintf(o, "map_%s", id);
}

static void emit_rel_field(FILE *o, const char *pred) {
    char id[96];
    tb_cident(id, sizeof id, pred);
    fprintf(o, "rel_%s", id);
}

static void emit_cut_use(FILE *o, const BProg *P, int source, const char *fail_lbl, const char *ind) {
    if (P->checked_admissions)
        fprintf(o, "%sif (!tb_read_cut_use(ctx->read_cut, %du)) goto %s;\n", ind, (unsigned)source, fail_lbl);
}

static int admission_rel_source(const BProg *P, int relation) {
    return P->nmaps + P->nhrels + relation;
}

static int admission_state_source(const BProg *P, int slot) {
    return admission_rel_source(P, P->nrelmaps) + slot;
}

static void emit_map_lookup(FILE *o, const BProg *P, const char *pred, const char *kind) {
    if (P->checked_admissions)
        fprintf(o, "tb_read_cut_map_observe(ctx->read_cut, ctx->active_map_reads, %du, %s, &ctx->",
                (unsigned)map_get(&P->map_by_pred, pred), kind);
    else fputs("tb_map_get(&ctx->", o);
    emit_map_field(o, pred);
    fputs(", ", o);
}

static Sx *strategy_observation(const BProg *P, const BRule *r) {
    if (!P->strategy_frames) return NULL;
    int index = map_get(&P->strategy_observation_map, r->label);
    return index < 0 ? NULL : P->strategy_observations[index];
}

static const char *strategy_answer_kind(const BProg *P, const BFunc *f) {
    if (!P->strategy_frames) return NULL;
    if (!strcmp(f->ask, "compare")) return "TB_STRATEGY_COMPARISON";
    if (P->strategy_head_request && !strcmp(f->ask, P->strategy_head_request))
        return "TB_STRATEGY_HEAD_REDUCTION";
    return NULL;
}

static const char *strategy_binder_constant(const Sx *sort) {
    if (sx_is_sym(sort, "plain")) return "TB_STRATEGY_PLAIN";
    if (sx_is_sym(sort, "term")) return "TB_STRATEGY_TERM";
    if (sx_is_sym(sort, "type")) return "TB_STRATEGY_TYPE";
    die("tcalc-binder: unknown strategy binder %s", sx_atom(sort, "binder"));
    return NULL;
}

static const char *strategy_side(const Sx *side) {
    if (sx_is_sym(side, "left")) return "false";
    if (sx_is_sym(side, "right")) return "true";
    die("tcalc-binder: unknown strategy side %s", sx_atom(side, "side"));
    return NULL;
}

static void emit_strategy_use_head(FILE *o, const BProg *P, const BRule *r, int read, const char *ind) {
    const Sx *observation = strategy_observation(P, r);
    for (int i = 2; observation && i < observation->n; ++i) {
        const Sx *op = observation->v[i];
        if (sx_head(op, "head") && op->n == 3 && atoi(sx_atom(op->v[1], "head read")) == read)
            fprintf(o, "%sif (ctx->comparing) tb_strategy_head(&ctx->strategy_proofs, ctx->comparing, %s, ctx->last_head);\n",
                    ind, strategy_side(op->v[2]));
    }
}

static void emit_strategy_observations(FILE *o, BProg *P, const BRule *r, const RVarTab *vt,
                                       const char *ind) {
    const Sx *observation = strategy_observation(P, r);
    for (int i = 2; observation && i < observation->n; ++i) {
        const Sx *op = observation->v[i];
        if (sx_head(op, "head") && op->n == 3) continue;
        if ((sx_head(op, "beta") || sx_head(op, "type-beta")) && op->n == 2) {
            fprintf(o, "%sif (ctx->head_proof) {\n%s  TbTerm depth = %sstrategy_depth(ctx, ", ind, ind, P->prefix);
            emit_expr(o, P, op->v[1], vt, "ctx");
            fprintf(o, ");\n%s  tb_strategy_append(&ctx->strategy_proofs, ctx->head_proof, "
                       "tb_strategy_node(&ctx->strategy_proofs, %s, 1, (TbTerm[]){depth}));\n%s}\n", ind,
                    sx_head(op, "beta") ? "TB_STRATEGY_BETA" : "TB_STRATEGY_TYPE_BETA", ind);
        } else if (sx_head(op, "head-ready") && op->n == 1) {
            fprintf(o, "%sif (ctx->reducing) {\n"
                       "%s  tb_strategy_append(&ctx->strategy_proofs, &ctx->reducing->proof, ctx->last_head);\n"
                       "%s  ctx->reducing->exposed = true;\n%s}\n", ind, ind, ind, ind);
        } else if ((sx_head(op, "unfold") && op->n == 6) || (sx_head(op, "head-unfold") && op->n == 5)) {
            bool head = sx_head(op, "head-unfold");
            int spine = head ? 1 : 2;
            fprintf(o, "%sif (ctx->%s) {\n%s  TbTerm depth = %sstrategy_depth(ctx, ",
                    ind, head ? "reducing" : "comparing", ind, P->prefix);
            emit_expr(o, P, op->v[spine], vt, "ctx");
            fprintf(o, ");\n%s  TbTerm step = tb_strategy_node(&ctx->strategy_proofs, TB_STRATEGY_UNFOLD, 4, (TbTerm[]){depth, ", ind);
            emit_expr(o, P, op->v[spine + 1], vt, "ctx");
            fputs(", ", o);
            emit_expr(o, P, op->v[spine + 2], vt, "ctx");
            fputs(", ", o);
            emit_expr(o, P, op->v[spine + 3], vt, "ctx");
            if (head) fprintf(o, "});\n%s  tb_strategy_append(&ctx->strategy_proofs, &ctx->reducing->proof, ctx->last_head);\n"
                                 "%s  tb_strategy_append(&ctx->strategy_proofs, &ctx->reducing->proof, step);\n%s}\n",
                              ind, ind, ind);
            else fprintf(o, "});\n%s  tb_strategy_head(&ctx->strategy_proofs, ctx->comparing, %s, step);\n%s}\n", ind,
                         strategy_side(op->v[1]), ind);
        } else if (sx_head(op, "fields")) {
            fprintf(o, "%sif (ctx->comparing) {\n", ind);
            if (op->n > 1) {
                fprintf(o, "%s  static const TbStrategyField fields[] = {", ind);
                for (int f = 1; f < op->n; ++f) {
                    const Sx *item = op->v[f];
                    if (item->k != SX_LIST || item->n != 2) die("tcalc-binder: invalid strategy field");
                    fprintf(o, "%s{%d, %s}", f == 1 ? "" : ", ", atoi(sx_atom(item->v[0], "field slot")),
                            strategy_binder_constant(item->v[1]));
                }
                fputs("};\n", o);
            }
            fprintf(o, "%s  ctx->comparing->fields = %s;\n%s  ctx->comparing->field_count = %du;\n"
                       "%s  ctx->comparing->next_field = 0;\n%s  ctx->comparing->eta_binder = TB_STRATEGY_PLAIN;\n%s}\n",
                    ind, op->n > 1 ? "fields" : "NULL", ind, op->n - 1, ind, ind, ind);
        } else if (sx_head(op, "eta") && op->n == 3) {
            fprintf(o, "%sif (ctx->comparing) {\n%s  ctx->comparing->eta_right = %s;\n"
                       "%s  ctx->comparing->eta_binder = %s;\n%s}\n", ind, ind, strategy_side(op->v[1]),
                    ind, strategy_binder_constant(op->v[2]), ind);
        } else if (sx_head(op, "field") && op->n == 1) {
            fprintf(o, "%sif (ctx->comparing) tb_strategy_field(&ctx->strategy_proofs, ctx->comparing, ctx->strategy_answer.proof);\n", ind);
        } else if (sx_head(op, "argument") && op->n == 2) {
            fprintf(o, "%sif (ctx->comparing && ctx->strategy_answer.proof) {\n%s  TbTerm depth = %sstrategy_depth(ctx, ",
                    ind, ind, P->prefix);
            emit_expr(o, P, op->v[1], vt, "ctx");
            fprintf(o, ");\n%s  tb_strategy_append(&ctx->strategy_proofs, &ctx->comparing->proof, tb_strategy_node(&ctx->strategy_proofs, "
                       "TB_STRATEGY_ARGUMENT, 2, (TbTerm[]){depth, ctx->strategy_answer.proof}));\n%s}\n", ind, ind);
        } else if (sx_head(op, "save-spine") && op->n == 1) {
            fprintf(o, "%sif (ctx->comparing) ctx->comparing->spine_prefix = ctx->comparing->proof;\n", ind);
        } else if (sx_head(op, "restore-spine") && op->n == 1) {
            fprintf(o, "%sif (ctx->comparing) ctx->comparing->proof = ctx->comparing->spine_prefix;\n", ind);
        } else die("tcalc-binder rule %s: invalid strategy observation", r->label);
    }
}

typedef struct { int key, value; } BPreparedPut;

/* Emit side-effect makes (store-map put, rel-set add, forward trigger, collect call). */
static void emit_side_makes(FILE *o, BProg *P, const BRule *r, const RVarTab *vt,
                            int skip_make_idx, const bool *replace, const BPreparedPut *prepared, bool derived,
                            const char *ind) {
    const char *outside = ind;
    char *conditional_indent = NULL;
    for (int i = 0; i < r->nmakes; i++) {
        if (i == skip_make_idx) continue;
        Sx *m = r->makes[i];
        const char *pred = m->v[0]->s;
        if (bp_is_ignored_make(P, pred)) {
            if (P->checked_admissions && derived) {
                if (m->n - 1 > UINT8_MAX)
                    die("tcalc-binder rule %s: projected output exceeds native tuple arity", r->label);
                fprintf(o, "%sif (ctx->read_cut && ctx->read_cut->retain_firing)\n"
                           "%s  tb_read_cut_project(ctx->read_cut, &ctx->S, ", ind, ind);
                fput_cstring(o, pred);
                fprintf(o, ", %du, %s", m->n - 1, m->n > 1 ? "(const TbTerm[]){" : "NULL");
                for (int a = 1; a < m->n; ++a) {
                    if (a > 1) fputs(", ", o);
                    emit_expr(o, P, m->v[a], vt, "ctx");
                }
                fputs(m->n > 1 ? "});\n" : ");\n", o);
            }
            continue;
        }
        if (P->bvar_pred && !strcmp(pred, P->bvar_pred)) continue;
        if (P->state_tok_pred && !strcmp(pred, P->state_tok_pred)) continue;
        /* Pure demand spawns for declared functions are realized by C-stack calls. */
        int fi = map_get(&P->func_ask_map, pred);
        if (fi >= 0 && !P->funcs[fi].is_state) {
            if (P->funcs[fi].is_dup_init && m->n == 3 && !tb_sx_eq(m->v[1], m->v[2]))
                die("tcalc-binder rule %s: dup-init spawn (%s x y) requires x == y", r->label, pred);
            continue;
        }
        if (P->checked_admissions && !replace && !conditional_indent) {
            fprintf(o, "%sif (tb_read_cut_allows_effect(ctx->read_cut, %s)) {\n", ind, derived ? "true" : "false");
            size_t width = strlen(ind);
            conditional_indent = xmalloc(width + 3);
            memcpy(conditional_indent, ind, width);
            memcpy(conditional_indent + width, "  ", 3);
            ind = conditional_indent;
        }
        int mi = map_get(&P->map_by_pred, pred);
        if (mi >= 0) {
            bool fused = replace && replace[i];
            if (P->checked_admissions)
                fprintf(o, "%stb_read_cut_stage(ctx->read_cut, &ctx->S, %du, (TbWrite){.kind = %s, .dst.map = &ctx->",
                        ind, (unsigned)mi, fused ? "TB_WRITE_REPLACE" : "TB_WRITE_PUT");
            else fprintf(o, "%s%s(&ctx->", ind, fused ? "tb_map_replace" : "tb_map_put");
            emit_map_field(o, pred);
            if (prepared) fprintf(o, ", .key = t%d, .value = t%d", prepared[i].key, prepared[i].value);
            else {
                fputs(P->checked_admissions ? ", .key = " : ", ", o);
                emit_expr(o, P, m->v[1], vt, "ctx");
                fputs(P->checked_admissions ? ", .value = " : ", ", o);
                emit_expr(o, P, m->v[2], vt, "ctx");
            }
            fputs(P->checked_admissions ? "});\n" : ");\n", o);
            continue;
        }
        int rmi = map_get(&P->relmap_by_pred, pred);
        if (rmi >= 0) {
            if (P->checked_admissions)
                fprintf(o, "%stb_read_cut_stage(ctx->read_cut, &ctx->S, %du, (TbWrite){.kind = TB_WRITE_REL_ADD, .dst.rel = &ctx->",
                        ind, (unsigned)admission_rel_source(P, rmi));
            else fprintf(o, "%stb_relmap_add(&ctx->", ind);
            emit_rel_field(o, pred);
            fputs(P->checked_admissions ? ", .key = " : ", ", o);
            emit_expr(o, P, m->v[1], vt, "ctx");
            fputs(P->checked_admissions ? ", .value = " : ", ", o);
            emit_expr(o, P, m->v[2], vt, "ctx");
            fputs(P->checked_admissions ? "});\n" : ");\n", o);
            continue;
        }
        int fwi = map_get(&P->fwd_by_pred, pred);
        if (fwi >= 0) {
            char id[96];
            tb_cident(id, sizeof id, pred);
            fprintf(o, "%s%sfwd_%s(ctx", ind, P->prefix, id);
            for (int a = 1; a < m->n; a++) { fputs(", ", o); emit_expr(o, P, m->v[a], vt, "ctx"); }
            fputs(");\n", o);
            continue;
        }
        int cli = map_get(&P->col_by_pred, pred);
        if (cli >= 0) {
            char id[96];
            tb_cident(id, sizeof id, pred);
            fprintf(o, "%s%scol_%s(ctx", ind, P->prefix, id);
            for (int a = 1; a < m->n; a++) { fputs(", ", o); emit_expr(o, P, m->v[a], vt, "ctx"); }
            fputs(");\n", o);
            continue;
        }
        /* Closure edge publication (e.g. pf-uses t k). */
        bool handled_edge = false;
        for (int ci = 0; ci < P->nclosures; ci++) {
            if (!strcmp(P->closures[ci].edge_pred, pred)) {
                const char *relation = P->closures[ci].dst_rel;
                if (P->checked_admissions)
                    fprintf(o, "%stb_read_cut_rel_union(ctx->read_cut, &ctx->S, %du, &ctx->", ind,
                            (unsigned)admission_rel_source(P, map_get(&P->relmap_by_pred, relation)));
                else fprintf(o, "%stb_relmap_union(&ctx->", ind);
                emit_rel_field(o, relation);
                fputs(", ", o);
                emit_expr(o, P, m->v[1], vt, "ctx");
                fputs(", ", o);
                emit_expr(o, P, m->v[2], vt, "ctx");
                fputs(");\n", o);
                handled_edge = true;
            }
        }
        if (handled_edge) continue;
        die("tcalc-binder rule %s: unhandled make atom (%s ...)", r->label, pred);
    }
    if (conditional_indent) fprintf(o, "%s}\n", outside);
    free(conditional_indent);
}

typedef struct {
    int *ids;
    int count, capacity, iterator_base;
    char retry[40];
    bool retained;
} BCallLoops;

static void emit_call_cleanup(FILE *o, const BCallLoops *loops, const char *ind) {
    if (loops->retained) return;
    for (int i = loops->count; i > 0; --i)
        fprintf(o, "%stb_list_free(&answers%d);\n", ind, loops->ids[i - 1]);
}

static void emit_call_ends(FILE *o, BCallLoops *loops, const char *ind) {
    for (int i = loops->count; i > 0; --i) {
        int id = loops->ids[i - 1];
        fprintf(o, "%sLanswer_%d: ;\n%s}\n", ind, id, ind);
        if (!loops->retained) fprintf(o, "%stb_list_free(&answers%d);\n", ind, id);
    }
    free(loops->ids);
}

static void emit_resume_at(FILE *o, RVarTab *vt, int stage, const char *ind) {
    VEC_PUSH(vt->stages, vt->nstages, vt->stage_cap, stage);
    fprintf(o, "%sLresume_%d: ;\n%sframe->stage = 0u;\n", ind, stage, ind);
}

static int emit_resume_label(FILE *o, BProg *P, RVarTab *vt, const char *ind) {
    int stage = ++P->resume_stage;
    emit_resume_at(o, vt, stage, ind);
    return stage;
}

static void emit_save_frame(FILE *o, const RVarTab *vt, int stage, const char *ind) {
    /* A saved premise keeps the original lexical frame and its names.
     * A resumed return still needs that frame to check for escaping names. */
    int count = vt->len + (vt->fresh_names ? vt->fresh_names + 1 : 0);
    fprintf(o, "%sif (!tb_call_frame_try_save(frame, %du, %du, ", ind, vt->rule, stage);
    if (count) {
        fputs("(const TbTerm[]){", o);
        for (int i = 0; i < vt->len; ++i) {
            if (i) fputs(", ", o);
            if (vt->v[i].bound) fprintf(o, "v%d", i);
            else fputs("TB_NONE", o);
        }
        if (vt->fresh_names) {
            fprintf(o, "%sfresh_frame", vt->len ? ", " : "");
            for (int i = 0; i < vt->fresh_names; ++i)
                fprintf(o, ", fresh_name%d", i);
        }
        fputs("}", o);
    } else fputs("NULL", o);
    fprintf(o, ", %du)) { run->failure = TB_CALL_RUN_STORAGE; return; }\n", count);
}

static void emit_resume_cut(FILE *o, const RVarTab *vt, int stage,
                            const char *condition, const char *ind) {
    fprintf(o, "%sif (%s) {\n", ind, condition);
    emit_save_frame(o, vt, stage, ind);
    fprintf(o, "%sreturn;\n%s}\n", ind, ind);
}

static void emit_families(FILE *o, const int *families, int count) {
    fprintf(o, "(const uint32_t[]){");
    for (int i = 0; i < count; ++i) fprintf(o, "%s%du", i ? ", " : "", families[i]);
    fprintf(o, "}, %du", count);
}

static void emit_fields(FILE *o, BProg *P, Sx *const *fields, int count, RVarTab *vt) {
    for (int i = 0; i < count; ++i) {
        if (i) fputs(", ", o);
        emit_expr(o, P, fields[i], vt, "ctx");
    }
}

static void emit_prepared_context(FILE *o, BProg *P, const TcPremiseCall *call, RVarTab *vt,
                                  int id, const char *fail_lbl, const char *ind, bool capture_scope) {
    fprintf(o, "%sTbTerm context%d = ctx->context;\n", ind, id);
    if (capture_scope)
        fprintf(o, "%sTbTerm lexical%d = ctx->strategy_scope;\n", ind, id);
    for (int i = 0; i < call->nscopes; ++i) {
        const TcContextChange *scope = &call->scopes[i];
        if (!scope->predicate) {
            if (!scope->nfamilies) continue;
            fprintf(o, "%scontext%d = tb_context_reset(&ctx->S, context%d, ", ind, id, id);
            emit_families(o, scope->families, scope->nfamilies);
            fputs(");\n", o);
            continue;
        }
        char ask[160];
        snprintf(ask, sizeof ask, "ask-%s", scope->predicate);
        int mode = map_get(&P->func_ask_map, ask);
        if (mode < 0 || !P->funcs[mode].assumed) die("tcalc-binder: unknown assumed judgment %s", scope->predicate);
        if (capture_scope) fprintf(o, "%sTbTerm assumption%d_%d;\n", ind, id, i);
        fprintf(o, "%sif (!%s(&ctx->S, &context%d, %du, %du, %du, ", ind,
                capture_scope ? "tb_context_with_atom" : "tb_context_with", id, scope->family, mode, scope->ninputs);
        if (scope->ninputs) {
            fputs("(const TbTerm[]){", o);
            emit_fields(o, P, scope->inputs, scope->ninputs, vt);
            fputs("}, ", o);
        } else fputs("NULL, ", o);
        if (scope->noutputs == 0) fputs("TB_MEMO_OK", o);
        else if (scope->noutputs == 1) emit_expr(o, P, scope->outputs[0], vt, "ctx");
        else {
            fprintf(o, "tb_pack_results(&ctx->S, %du, (const TbTerm[]){", scope->noutputs);
            emit_fields(o, P, scope->outputs, scope->noutputs, vt);
            fputs("})", o);
        }
        if (capture_scope) fprintf(o, ", &assumption%d_%d", id, i);
        fprintf(o, ")) goto %s;\n", fail_lbl);
        if (capture_scope)
            fprintf(o, "%sif (tb_read_cut_retains_strategy(ctx->read_cut)) lexical%d = "
                       "tb_strategy_scope(&ctx->strategy_proofs, lexical%d, assumption%d_%d);\n",
                    ind, id, id, id, i);
    }
}

static void emit_context(FILE *o, BProg *P, const TcPremiseCall *call, RVarTab *vt,
                         int id, const char *fail_lbl, const char *ind, bool capture_scope) {
    emit_prepared_context(o, P, call, vt, id, fail_lbl, ind, capture_scope);
    fprintf(o, "%sTbTerm saved%d = ctx->context; ctx->context = context%d;\n", ind, id, id);
    if (capture_scope)
        fprintf(o, "%sTbTerm scope%d = ctx->strategy_scope; ctx->strategy_scope = lexical%d;\n", ind, id, id);
}

static void emit_call_inputs(FILE *o, BProg *P, Sx *const *inputs, int arity, RVarTab *vt) {
    if (!arity) {
        fputs("NULL", o);
        return;
    }
    fputs("(const TbTerm[]){", o);
    emit_fields(o, P, inputs, arity, vt);
    fputs("}", o);
}

static void emit_call(FILE *o, BProg *P, const BFunc *f, Sx *const *inputs, Sx *const *outputs,
                      RVarTab *vt, const char *fail_lbl, const char *ind, BCallLoops *loops,
                      const TcPremiseCall *call) {
    bool scoped = call && call->nscopes;
    bool capture_scope = false;
    if (scoped && P->strategy_frames && !loops->retained)
        for (int i = 0; i < call->nscopes; ++i)
            capture_scope |= call->scopes[i].predicate != NULL;
    bool child = loops->retained && !f->nondet && f->retained_call == RETAINED_FRAME;
    int result = (f->out_arity || f->nondet || scoped || child) ? P->tmp_id++ : 0;
    if (loops->retained && !f->nondet && !child) {
        int stage = emit_resume_label(o, P, vt, ind);
        emit_resume_cut(o, vt, stage, "!tb_work_can_enter(&ctx->S)", ind);
    }
    if (scoped) emit_context(o, P, call, vt, result, fail_lbl, ind, capture_scope);
    int level = loops->iterator_base + loops->count;
    bool retained = f->nondet && loops->retained;
    if (child) {
        int stage = ++P->resume_stage;
        emit_save_frame(o, vt, stage, ind);
        fprintf(o, "%stb_call_run_push(run, %du, %du, ", ind, (unsigned)(f - P->funcs), f->in_arity);
        emit_call_inputs(o, P, inputs, f->in_arity, vt);
        fprintf(o, ", %s);\n", P->has_contexts ? "ctx->context" : "TB_NONE");
        if (scoped) fprintf(o, "%sctx->context = saved%d;\n", ind, result);
        fprintf(o, "%sreturn;\n", ind);
        emit_resume_at(o, vt, stage, ind);
        fprintf(o, "%sTbTerm t%d = frame->result;\n", ind, result);
    } else if (retained) {
        fprintf(o, "%sif (!tb_call_frame_try_open_iterator(frame, %du, tb_call_request(ctx->calls, %du, %du, ",
                ind, level, (unsigned)(f - P->funcs), f->in_arity);
        emit_call_inputs(o, P, inputs, f->in_arity, vt);
        fprintf(o, ", %s))) { run->failure = TB_CALL_RUN_STORAGE; return; }\n",
                P->has_contexts ? "ctx->context" : "TB_NONE");
        if (scoped) fprintf(o, "%sctx->context = saved%d;\n", ind, result);
    } else {
        if (f->nondet) fprintf(o, "%sTbList answers%d = ", ind, result);
        else if (f->out_arity == 0 && scoped) fprintf(o, "%sbool ok%d = ", ind, result);
        else if (f->out_arity == 0) fprintf(o, "%sif (!", ind);
        else fprintf(o, "%sTbTerm t%d = ", ind, result);
        emit_fn_name(o, P, f->ask);
        fputs("(ctx", o);
        for (int k = 0; k < f->in_arity; k++) {
            fputs(", ", o);
            emit_expr(o, P, inputs[k], vt, "ctx");
        }
        if (scoped) fprintf(o, ");\n%sctx->context = saved%d;\n", ind, result);
        if (capture_scope) fprintf(o, "%sctx->strategy_scope = scope%d;\n", ind, result);
    }
    if (f->nondet) {
        VEC_PUSH(loops->ids, loops->count, loops->capacity, result);
        snprintf(loops->retry, sizeof loops->retry, "Lanswer_%d", result);
        fail_lbl = loops->retry;
        if (!scoped && !retained) fputs(");\n", o);
        if (retained) {
            fprintf(o, "%sfor (; frame->iterators[%d].next < frame->iterators[%d].ceiling; "
                       "++frame->iterators[%d].next) {\n", ind, level, level, level);
            int stage = emit_resume_label(o, P, vt, ind);
            emit_resume_cut(o, vt, stage, "!tb_work_tick(&ctx->S)", ind);
            fprintf(o, "%sTbTerm t%d = frame->iterators[%d].source->answers.items[frame->iterators[%d].next];\n",
                    ind, result, level, level);
        } else {
            fprintf(o, "%sfor (uint32_t i%d = 0; i%d < answers%d.len; ++i%d) {\n",
                    ind, result, result, result, result);
            fprintf(o, "%s  if (!tb_work_tick(&ctx->S)) break;\n", ind);
            fprintf(o, "%s  TbTerm t%d = answers%d.items[i%d];\n", ind, result, result, result);
        }
    } else if (!child && f->out_arity == 0) {
        if (scoped) fprintf(o, "%sif (!ok%d) goto %s;\n", ind, result, fail_lbl);
        else fprintf(o, ")) goto %s;\n", fail_lbl);
        return;
    } else if (!child && !scoped) {
        fputs(");\n", o);
    }
    if (f->out_arity <= 1) {
        fprintf(o, "%sif (t%d %s) goto %s;\n", ind, result,
                f->out_arity ? "== TB_NONE" : "!= TB_MEMO_OK", fail_lbl);
        if (!f->out_arity) return;
        char value[32];
        snprintf(value, sizeof value, "t%d", result);
        emit_match(o, P, outputs[0], value, vt, fail_lbl, ind);
    } else {
        fprintf(o, "%sif (!tb_has_results(&ctx->S, t%d, %du)) goto %s;\n",
                ind, result, f->out_arity, fail_lbl);
        for (int k = 0; k < f->out_arity; k++) {
            char value[64];
            snprintf(value, sizeof value, "tb_result_field(&ctx->S, t%d, %du, %du)",
                     result, f->out_arity, k);
            emit_match(o, P, outputs[k], value, vt, fail_lbl, ind);
        }
    }
}

static int emit_host_resume(FILE *o, BProg *P, const BHostRel *host, RVarTab *vt, const char *ind) {
    if (!vt->retained) return 0;
    int stage = emit_resume_label(o, P, vt, ind);
    fprintf(o, "%sif (!tb_call_run_use_read(run, %du)) return;\n",
            ind, host->retained_read - 1);
    return stage;
}

static void emit_host_call(FILE *o, BProg *P, const BHostRel *host, const Sx *atom, RVarTab *vt,
                           const char *fail_lbl, const char *ind) {
    char name[96];
    tb_cident(name, sizeof name, host->pred);
    int inputs = host->arity - host->outputs;
    int result = (host->outputs || vt->retained) ? P->tmp_id++ : 0;
    emit_cut_use(o, P, P->nmaps + (int)(host - P->hrels), fail_lbl, ind);
    int stage = emit_host_resume(o, P, host, vt, ind);
    if (host->outputs || vt->retained) {
        fprintf(o, "%sif (!ctx->rel_%s) goto %s;\n", ind, name, fail_lbl);
        fprintf(o, "%s%s t%d = ctx->rel_%s(ctx->host_ud", ind,
                host->outputs ? "TbTerm" : "bool", result, name);
    } else {
        fprintf(o, "%sif (!ctx->rel_%s || !ctx->rel_%s(ctx->host_ud", ind, name, name);
    }
    for (int k = 1; k <= inputs; ++k) {
        fputs(", ", o);
        emit_expr(o, P, atom->v[k], vt, "ctx");
    }
    if (vt->retained) {
        fputs(");\n", o);
        emit_resume_cut(o, vt, stage, "ctx->S.exhausted", ind);
        if (!host->outputs) {
            fprintf(o, "%sif (!t%d) goto %s;\n", ind, result, fail_lbl);
            return;
        }
        if (host->outputs == 1) fprintf(o, "%sif (t%d == TB_NONE) goto %s;\n", ind, result, fail_lbl);
        else fprintf(o, "%sif (!tb_has_results(&ctx->S, t%d, %du)) goto %s;\n",
                     ind, result, host->outputs, fail_lbl);
    } else if (!host->outputs) {
        fprintf(o, ")) goto %s;\n", fail_lbl);
        return;
    } else if (host->outputs == 1) {
        fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", result, fail_lbl);
    } else {
        fprintf(o, "); if (!tb_has_results(&ctx->S, t%d, %du)) goto %s;\n", result, host->outputs, fail_lbl);
    }
    for (int k = 0; k < host->outputs; ++k) {
        char value[64];
        if (host->outputs == 1) snprintf(value, sizeof value, "t%d", result);
        else snprintf(value, sizeof value, "tb_result_field(&ctx->S, t%d, %du, %du)", result, host->outputs, k);
        emit_match(o, P, atom->v[inputs + 1 + k], value, vt, fail_lbl, ind);
    }
}

static bool call_inputs_ready(const TcPremiseCall *call, const RVarTab *vt) {
    for (int i = 0; i < call->ninputs; i++)
        if (!all_vars_bound(call->inputs[i], vt)) return false;
    for (int i = 0; i < call->nscopes; ++i) {
        const TcContextChange *scope = &call->scopes[i];
        for (int j = 0; j < scope->ninputs; ++j)
            if (!all_vars_bound(scope->inputs[j], vt)) return false;
        for (int j = 0; j < scope->noutputs; ++j)
            if (!all_vars_bound(scope->outputs[j], vt)) return false;
    }
    return true;
}

static bool each_ready(const TcPremiseCall *call, RVarTab *vt) {
    if (!all_vars_bound(call->collection, vt)) return false;
    int member = rvt_find(vt, call->member->s);
    vt->v[member].bound = true;
    bool ready = call_inputs_ready(call, vt);
    for (int i = 0; i < call->noutputs && ready; i++)
        ready = all_vars_bound(call->outputs[i], vt);
    vt->v[member].bound = false;
    return ready;
}

static void emit_each(FILE *o, BProg *P, const BFunc *f, const TcPremiseCall *call,
                      RVarTab *vt, const char *fail_lbl, const char *ind, const BCallLoops *parent) {
    int id = P->tmp_id++, member = rvt_find(vt, call->member->s);
    const TcEachCarrier *carrier = &call->carrier;
    const bool wrapped = carrier->kind != TC_EACH_SPINE;
    int provider = each_provider(P, call);
    uint16_t cell = bp_tag_ctor(P, wrapped ? "@collection-cell" : carrier->head, 2);
    uint32_t nil = bp_sym(P, wrapped ? "@collection-end" : carrier->nil, false);
    char cursor[40];
    if (vt->retained) strcpy(cursor, "frame->remaining_members");
    else snprintf(cursor, sizeof cursor, "members%d", id);
    fprintf(o, "%s{\n%s%s%s = ", ind, ind, vt->retained ? "" : "TbTerm ", cursor);
    emit_expr(o, P, call->collection, vt, "ctx");
    fputs(";\n", o);
    if (wrapped) {
        uint16_t wrapper = bp_tag_ctor(P, carrier->head, 1);
        fprintf(o, "%sif (!tb_has_tag_arity(&ctx->S, %s, %uu, 1u)) goto %s;\n",
                ind, cursor, wrapper, fail_lbl);
        if (provider >= 0) {
            emit_cut_use(o, P, P->nmaps + provider, fail_lbl, ind);
            int stage = emit_host_resume(o, P, &P->hrels[provider], vt, ind);
            fprintf(o, "%sif (!ctx->rel_set_of) goto %s;\n"
                       "%sTbTerm canonical%d = ctx->rel_set_of(ctx->host_ud, %s);\n",
                    ind, fail_lbl, ind, id, cursor);
            if (vt->retained) {
                emit_resume_cut(o, vt, stage, "ctx->S.exhausted", ind);
                fprintf(o, "%sif (canonical%d == TB_NONE) goto %s;\n", ind, id, fail_lbl);
            }
            fprintf(o, "%sif (!tb_has_tag_arity(&ctx->S, canonical%d, %uu, 1u)) ",
                    ind, id, wrapper);
            if (vt->retained) fputs("{ run->failure = TB_CALL_RUN_UNAVAILABLE; return; }\n", o);
            else fprintf(o, "goto %s;\n", fail_lbl);
            fprintf(o, "%s%s = canonical%d;\n", ind, cursor, id);
        }
        fprintf(o, "%s%s = tb_kid(&ctx->S, %s, 0);\n", ind, cursor, cursor);
    }
    fprintf(o, "%swhile (%s != %s) {\n"
               "%sif (!tb_has_tag_arity(&ctx->S, %s, %uu, 2u)) ",
            ind, cursor, P->syms[nil].cname, ind, cursor, cell);
    if (vt->retained && provider >= 0)
        fputs("{ run->failure = TB_CALL_RUN_UNAVAILABLE; return; }\n", o);
    else fprintf(o, "goto %s;\n", fail_lbl);
    if (vt->retained) {
        int stage = emit_resume_label(o, P, vt, ind);
        emit_resume_cut(o, vt, stage, "!tb_work_tick(&ctx->S)", ind);
    } else {
        fprintf(o, "%sif (!tb_work_tick(&ctx->S)) goto %s;\n", ind, fail_lbl);
    }
    fprintf(o, "%s%sv%d = tb_kid(&ctx->S, %s, 0); (void)v%d;\n"
               "%s%s = tb_kid(&ctx->S, %s, 1);\n",
            ind, vt->retained ? "" : "TbTerm ", member, cursor, member, ind, cursor, cursor);
    BCallLoops child = {.retained = vt->retained, .iterator_base = parent->iterator_base + parent->count};
    vt->v[member].bound = true;
    if (f->nondet && !vt->retained) fprintf(o, "%sbool found%d = false;\n", ind, id);
    emit_call(o, P, f, call->inputs, call->outputs, vt, fail_lbl, ind, &child, call);
    if (f->nondet) {
        if (!vt->retained) fprintf(o, "%sfound%d = true;\n", ind, id);
        fprintf(o, "%sbreak;\n", ind);
        emit_call_ends(o, &child, ind);
        if (vt->retained)
            fprintf(o, "%sif (frame->iterators[%d].next == frame->iterators[%d].ceiling) goto %s;\n",
                    ind, child.iterator_base, child.iterator_base, fail_lbl);
        else fprintf(o, "%sif (!found%d) goto %s;\n", ind, id, fail_lbl);
    }
    vt->v[member].bound = false;
    fprintf(o, "%s}\n%s}\n", ind, ind);
}

static void emit_close(FILE *o, BProg *P, const TcPremiseCall *call, RVarTab *vt,
                       const char *fail_lbl, const char *ind) {
    int result = P->tmp_id++;
    int arity = call->ninputs - 1;
    if (arity == 1) {
        fprintf(o, "%sTbTerm t%d = tb_close1(&ctx->S, ", ind, result);
        emit_expr(o, P, call->inputs[0], vt, "ctx");
        fputs(", ", o);
        emit_expr(o, P, call->inputs[1], vt, "ctx");
    } else {
        fprintf(o, "%sTbTerm t%d = tb_miller_close(&ctx->S, ", ind, result);
        emit_expr(o, P, call->inputs[arity], vt, "ctx");
        fprintf(o, ", %du, (TbTerm[]){", arity);
        for (int i = 0; i < arity; i++) {
            if (i) fputs(", ", o);
            emit_expr(o, P, call->inputs[i], vt, "ctx");
        }
        fputc('}', o);
    }
    fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", result, fail_lbl);
    if (arity > 1)
        fprintf(o, "%sif (!tb_scope_returns(&ctx->S, t%d, fresh_frame)) goto %s;\n", ind, result, fail_lbl);
    char value[32];
    snprintf(value, sizeof value, "t%d", result);
    emit_match(o, P, call->outputs[0], value, vt, fail_lbl, ind);
}

static void schedule_string(FILE *out, const char *text) {
    if (!text) {
        fputs("null", out);
        return;
    }
    fputc('"', out);
    for (const unsigned char *p = (const unsigned char *)text; *p; ++p) {
        if (*p == '"' || *p == '\\') fprintf(out, "\\%c", *p);
        else if (*p < 32u) fprintf(out, "\\u%04x", (unsigned)*p);
        else fputc(*p, out);
    }
    fputc('"', out);
}

static void schedule_terms(FILE *out, Sx *const *terms, int count);

static void schedule_term(FILE *out, const Sx *term) {
    switch (term->k) {
    case SX_SYM: schedule_string(out, term->s); break;
    case SX_STR:
        fputs("{\"string\":", out);
        schedule_string(out, term->s);
        fputc('}', out);
        break;
    case SX_SCOPED_NAME: fprintf(out, "{\"name\":%d}", term->n); break;
    case SX_LIST: schedule_terms(out, term->v, term->n); break;
    default: die("tcalc-binder: unknown scheduled term kind");
    }
}

static void schedule_terms(FILE *out, Sx *const *terms, int count) {
    fputc('[', out);
    for (int i = 0; i < count; ++i) {
        if (i) fputc(',', out);
        schedule_term(out, terms[i]);
    }
    fputc(']', out);
}

static void schedule_scopes(FILE *out, const TcContextChange *scopes, int count) {
    fputc('[', out);
    for (int i = 0; i < count; ++i) {
        const TcContextChange *scope = &scopes[i];
        if (i) fputc(',', out);
        if (scope->predicate) {
            fprintf(out, "[\"with\",%d,", scope->family);
            schedule_string(out, scope->predicate);
            fputc(',', out);
            schedule_terms(out, scope->inputs, scope->ninputs);
            fputc(',', out);
            schedule_terms(out, scope->outputs, scope->noutputs);
        } else {
            fputs("[\"reset\",[", out);
            for (int j = 0; j < scope->nfamilies; ++j)
                fprintf(out, "%s%d", j ? "," : "", scope->families[j]);
            fputc(']', out);
        }
        fputc(']', out);
    }
    fputc(']', out);
}

static void schedule_invocation(FILE *out, const char *kind, int ordinal, const char *predicate,
                                Sx *const *inputs, int ninputs, Sx *const *outputs, int noutputs,
                                const TcContextChange *scopes, int nscopes) {
    fprintf(out, "[\"%s\",%d,", kind, ordinal);
    schedule_string(out, predicate);
    fputc(',', out);
    schedule_terms(out, inputs, ninputs);
    fputc(',', out);
    schedule_terms(out, outputs, noutputs);
    if (nscopes) {
        fputc(',', out);
        schedule_scopes(out, scopes, nscopes);
    }
    fputs("]\n", out);
}

static void emit_premise_port(FILE *out, const char *ind, const TcPremisePosition *positions,
                               int index, bool has_names) {
    if (!positions || positions[index].written < 0) return;
    const TcPremisePosition *position = &positions[index];
    fprintf(out, "%sTB_CALL_PREMISE(ctx, %du, %du);\n", ind, position->written, position->prepared);
    if (!has_names) return;
    unsigned depth = 0;
    for (const TcFreshPath *path = position->fresh; path; path = path->outer) ++depth;
    fprintf(out, "%sTB_CALL_FRESH_USE(ctx, fresh_frame, %du, %du, %du, %du, ",
            ind, position->written, position->prepared, position->leaf, depth);
    if (!depth) {
        fputs("NULL, NULL);\n", out);
        return;
    }
    fputs("((const uint32_t[]){", out);
    for (const TcFreshPath *path = position->fresh; path; path = path->outer)
        fprintf(out, "%du%s", path->slot, path->outer ? ", " : "");
    fputs("}), ((const TbTerm[]){", out);
    for (const TcFreshPath *path = position->fresh; path; path = path->outer)
        fprintf(out, "fresh_name%d%s", path->slot, path->outer ? ", " : "");
    fputs("}));\n", out);
}

/* Topologically schedule and emit side reads & check guards. */
static void emit_premises(FILE *o, BProg *P, const BRule *r, int head_read_idx,
                          int extra_skip_idx, RVarTab *vt, const char *fail_lbl, const char *ind,
                          BCallLoops *loops, FILE *schedule) {
    bool *rdone = xcalloc((size_t)r->nreads + 1, sizeof(bool));
    bool *cdone = xcalloc((size_t)r->nchecks + 1, sizeof(bool));
    bool *adone = xcalloc((size_t)r->nabsents + 1, sizeof(bool));
    int ncalls = r->premised ? r->premised->ncalls : 0;
    bool *returned = xcalloc((size_t)ncalls + 1, sizeof(bool));
    if (head_read_idx >= 0) rdone[head_read_idx] = true;
    if (extra_skip_idx >= 0) rdone[extra_skip_idx] = true;

    for (;;) {
        if (loops->count) fail_lbl = loops->retry;
        bool progress = false;
        /* 1. Fire any ready check and absent guards immediately (cheapest, prune before calls!). */
        for (int c = 0; c < r->nchecks; c++) {
            if (cdone[c]) continue;
            if (check_guard_ready(P, r->checks[c], vt)) {
                if (r->premised) emit_premise_port(o, ind, r->premised->check_positions, c, vt->fresh_names > 0);
                emit_check_guard(o, P, r->checks[c], vt, fail_lbl, ind);
                if (schedule) {
                    fprintf(schedule, "[\"check\",%d,", c);
                    schedule_term(schedule, r->checks[c]);
                    fputs("]\n", schedule);
                }
                cdone[c] = true;
                progress = true;
            }
        }
        for (int a = 0; a < r->nabsents; a++) {
            if (adone[a]) continue;
            if (all_vars_bound(r->absents[a]->v[1], vt)) {
                if (r->premised) emit_premise_port(o, ind, r->premised->absent_positions, a, vt->fresh_names > 0);
                const char *pred = r->absents[a]->v[0]->s;
                emit_cut_use(o, P, map_get(&P->map_by_pred, pred), fail_lbl, ind);
                fprintf(o, "%sif (", ind);
                emit_map_lookup(o, P, pred, "TB_READ_ABSENT");
                emit_expr(o, P, r->absents[a]->v[1], vt, "ctx");
                fprintf(o, ") != TB_NONE) goto %s;\n", fail_lbl);
                if (schedule) fprintf(schedule, "[\"absent\",%d]\n", a);
                adone[a] = true;
                progress = true;
            }
        }
        /* 2. Prefer cheap non-recursive lookups before function calls. */
        int pick = -1;
        int best_pri = 99;
        for (int i = 0; i < r->nreads; i++) {
            if (rdone[i]) continue;
            Sx *a = r->reads[i];
            const char *pred = a->v[0]->s;
            if (P->state_notin_pred && !strcmp(pred, P->state_notin_pred) && a->n == 3 &&
                tb_is_var(a->v[2])) {
                int sid = rvt_find(vt, a->v[2]->s);
                if (sid >= 0 && vt->v[sid].kind == VK_STATE_SET && all_vars_bound(a->v[1], vt)) {
                    pick = i; best_pri = 0; break;
                }
            }
            if (!atom_inputs_ready(P, a, vt)) continue;
            int pri = 5;
            if (P->bvar_pred && !strcmp(pred, P->bvar_pred)) pri = 1;
            else if (bp_is_static_fact_pred(P, pred, a->n - 1)) pri = 1;
            else if (map_get(&P->map_by_pred, pred) >= 0) pri = 2;
            else if (map_get(&P->hrel_by_pred, pred) >= 0) pri = 3;
            else {
                int fi = map_get(&P->func_ans_map, pred);
                if (fi >= 0 && P->funcs[fi].out_arity == 0) pri = 4;
            }
            if (pri < best_pri) { best_pri = pri; pick = i; }
        }
        int next_call = -1;
        const BFunc *callee = NULL;
        for (int i = 0; i < ncalls; i++) {
            const TcPremiseCall *call = &r->premised->calls[i];
            if (returned[i]) continue;
            bool each = call->kind == TC_PREMISE_EACH;
            if (!(each ? each_ready(call, vt) : call_inputs_ready(call, vt))) continue;
            if (call->kind == TC_PREMISE_CHECK && !check_guard_ready(P, call->guard, vt)) continue;
            int pri = call->noutputs == 0 ? 4 : 5;
            if (pri < best_pri) {
                best_pri = pri;
                next_call = i;
                callee = call->kind == TC_PREMISE_INVOKE || each ? premise_function(P, call, r->label) : NULL;
            }
        }
        if (next_call >= 0) {
            const TcPremiseCall *call = &r->premised->calls[next_call];
            emit_premise_port(o, ind, r->premised->call_positions, next_call, vt->fresh_names > 0);
            if (schedule && call->kind == TC_PREMISE_CHECK) {
                fprintf(schedule, "[\"scoped-check\",%d,", next_call);
                schedule_term(schedule, call->guard);
                fputc(',', schedule);
                schedule_scopes(schedule, call->scopes, call->nscopes);
                fputs("]\n", schedule);
            } else if (schedule) {
                const char *kind = call->kind == TC_PREMISE_CLOSE ? "close" :
                    call->kind == TC_PREMISE_EMPTY ? "empty" :
                    call->kind == TC_PREMISE_EACH ? "each" :
                    callee->nondet ? "search" : "call";
                schedule_invocation(schedule, kind, next_call, call->predicate, call->inputs,
                                    call->ninputs, call->outputs, call->noutputs, call->scopes, call->nscopes);
            }
            if (call->kind == TC_PREMISE_CLOSE) {
                emit_close(o, P, call, vt, fail_lbl, ind);
            } else if (call->kind == TC_PREMISE_CHECK || call->kind == TC_PREMISE_EMPTY) {
                int prepared = -1;
                if (call->nscopes) {
                    prepared = P->tmp_id++;
                    emit_prepared_context(o, P, call, vt, prepared, fail_lbl, ind, false);
                    fprintf(o, "%s(void)context%d;\n", ind, prepared);
                }
                if (call->kind == TC_PREMISE_CHECK)
                    emit_check_guard(o, P, call->guard, vt, fail_lbl, ind);
                if (call->nfamilies) {
                    fprintf(o, "%sif (!tb_context_empty(&ctx->S, ", ind);
                    if (prepared >= 0) fprintf(o, "context%d, ", prepared);
                    else fputs("ctx->context, ", o);
                    emit_families(o, call->families, call->nfamilies);
                    fprintf(o, ")) goto %s;\n", fail_lbl);
                }
            } else if (call->kind == TC_PREMISE_EACH) {
                emit_each(o, P, callee, call, vt, fail_lbl, ind, loops);
            } else {
                emit_call(o, P, callee, call->inputs, call->outputs, vt, fail_lbl, ind, loops, call);
            }
            returned[next_call] = true;
            continue;
        }
        if (pick >= 0) {
            if (r->premised) emit_premise_port(o, ind, r->premised->read_positions, pick, vt->fresh_names > 0);
            Sx *a = r->reads[pick];
            const char *pred = a->v[0]->s;
            int ar = a->n - 1;
            if (schedule) {
                int host = map_get(&P->hrel_by_pred, pred);
                if (host < 0) fprintf(schedule, "[\"read\",%d]\n", pick);
                else {
                    int outputs = P->hrels[host].outputs;
                    int inputs = ar - outputs;
                    schedule_invocation(schedule, "host", pick, pred, &a->v[1], inputs,
                                        &a->v[1 + inputs], outputs, NULL, 0);
                }
            }
            if (P->state_notin_pred && !strcmp(pred, P->state_notin_pred) && ar == 2 && tb_is_var(a->v[2])) {
                int sid = rvt_find(vt, a->v[2]->s);
                if (sid >= 0 && vt->v[sid].kind == VK_STATE_SET) {
                    emit_cut_use(o, P, admission_state_source(P, vt->v[sid].state_slot), fail_lbl, ind);
                    fprintf(o, "%sif (%s&ctx->state_set_%d, ", ind,
                            P->checked_admissions ? "tb_read_cut_set_has(ctx->read_cut, " : "tb_set_has(", vt->v[sid].state_slot);
                    emit_expr(o, P, a->v[1], vt, "ctx");
                    fprintf(o, ")) goto %s;\n", fail_lbl);
                    rdone[pick] = true;
                    progress = true;
                    continue;
                }
            }
            if (P->bvar_pred && !strcmp(pred, P->bvar_pred) && ar == 1) {
                fprintf(o, "%sif (!TB_IS_BVAR(", ind);
                emit_expr(o, P, a->v[1], vt, "ctx");
                fprintf(o, ")) goto %s;\n", fail_lbl);
            } else if (bp_is_static_fact_pred(P, pred, ar)) {
                int t0 = P->tmp_id++;
                if (ar != 1) die("tcalc-binder: static fact %s arity %d != 1", pred, ar);
                fprintf(o, "%sTbTerm t%d = ", ind, t0);
                emit_expr(o, P, a->v[1], vt, "ctx");
                fprintf(o, "; if (!(");
                bool first = true;
                for (int k = 0; k < P->ninit; k++) {
                    Sx *f = P->init_facts[k];
                    if (f->k == SX_LIST && f->n == 2 && sx_is_sym(f->v[0], pred)) {
                        if (!first) fputs(" || ", o);
                        first = false;
                        fprintf(o, "t%d == ", t0);
                        emit_expr(o, P, f->v[1], vt, "ctx");
                    }
                }
                fprintf(o, ")) goto %s;\n", fail_lbl);
            } else if (map_get(&P->map_by_pred, pred) >= 0) {
                emit_cut_use(o, P, map_get(&P->map_by_pred, pred), fail_lbl, ind);
                int tr = P->tmp_id++;
                fprintf(o, "%sTbTerm t%d = ", ind, tr);
                emit_map_lookup(o, P, pred, "TB_READ_GET");
                emit_expr(o, P, a->v[1], vt, "ctx");
                fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", tr, fail_lbl);
                char re[32];
                snprintf(re, sizeof re, "t%d", tr);
                emit_match(o, P, a->v[2], re, vt, fail_lbl, ind);
            } else if (map_get(&P->hrel_by_pred, pred) >= 0) {
                emit_host_call(o, P, &P->hrels[map_get(&P->hrel_by_pred, pred)], a, vt, fail_lbl, ind);
            } else {
                int fi = map_get(&P->func_ans_map, pred);
                if (fi < 0) die("tcalc-binder rule %s: unknown premise predicate %s", r->label, pred);
                const BFunc *f = &P->funcs[fi];
                if (f->is_halt) {
                    int tr = P->tmp_id++;
                    int ka = f->in_arity / 2;
                    fprintf(o, "%sTbTerm t%d = ", ind, tr);
                    emit_fn_name(o, P, f->ask);
                    fputs("(ctx", o);
                    for (int k = 0; k < ka; k++) { fputs(", ", o); emit_expr(o, P, a->v[1 + k], vt, "ctx"); }
                    for (int k = 0; k < ka; k++) { fputs(", ", o); emit_expr(o, P, a->v[1 + k], vt, "ctx"); }
                    fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", tr, fail_lbl);
                    char re[32];
                    snprintf(re, sizeof re, "t%d", tr);
                    emit_match(o, P, a->v[1 + f->out_pos], re, vt, fail_lbl, ind);
                } else if (f->is_dup_init) {
                    int tr = P->tmp_id++, tk = P->tmp_id++;
                    fprintf(o, "%sTbTerm t%d = ", ind, tk);
                    emit_expr(o, P, a->v[1], vt, "ctx");
                    fprintf(o, "; TbTerm t%d = ", tr);
                    emit_fn_name(o, P, f->ask);
                    fprintf(o, "(ctx, t%d, t%d); if (t%d == TB_NONE) goto %s;\n", tk, tk, tr, fail_lbl);
                    char re[32];
                    snprintf(re, sizeof re, "t%d", tr);
                    emit_match(o, P, a->v[2], re, vt, fail_lbl, ind);
                    emit_strategy_use_head(o, P, r, pick, ind);
                } else {
                    emit_call(o, P, f, &a->v[1], &a->v[1 + f->in_arity], vt, fail_lbl, ind, loops, NULL);
                }
            }
            rdone[pick] = true;
            progress = true;
        }
        if (!progress) break;
    }

    for (int i = 0; i < r->nreads; i++)
        if (!rdone[i]) die("tcalc-binder rule %s: unschedulable/unbound read premise (%s ...)", r->label, r->reads[i]->v[0]->s);
    for (int c = 0; c < r->nchecks; c++)
        if (!cdone[c]) die("tcalc-binder rule %s: refused check guard with unbound variable", r->label);
    for (int a = 0; a < r->nabsents; a++)
        if (!adone[a]) die("tcalc-binder rule %s: refused absent guard with unbound variable", r->label);
    for (int i = 0; i < ncalls; i++) {
        if (returned[i]) continue;
        const TcPremiseCall *call = &r->premised->calls[i];
        const char *name = call->kind == TC_PREMISE_CHECK ? "check" :
            call->kind == TC_PREMISE_EMPTY ? "empty" : call->predicate;
        die("tcalc-paper rule %s: unbound input for premise %s", r->label, name);
    }
    free(rdone);
    free(cdone);
    free(adone);
    free(returned);
}

/* Emit inherited ask-rule guard (e.g. pfc/elim-ret gated by pfc/elim-ask1 || pfc/elim-ask1-b). */
static void emit_ask_guards(FILE *o, BProg *P, const BRule *r, int in_arity,
                            const char *fail_lbl, const char *ind) {
    if (r->nguard_asks == 0) return;
    int ok_id = P->lbl_id++;
    for (int g = 0; g < r->nguard_asks; g++) {
        const BRule *ar = &P->rules[r->guard_asks[g]];
        int nxt = P->lbl_id++;
        char nlbl[40];
        snprintf(nlbl, sizeof nlbl, "Lg_%d", nxt);
        RVarTab gvt = {0};
        for (int a = 0; a < in_arity; a++)
            check_term_binders(P, ar->reads[0]->v[1 + a], 0, true, false, &gvt, ar->label);
        for (int c = 0; c < ar->nchecks; c++)
            check_guard_binders(P, ar->checks[c], false, &gvt, ar->label);
        fprintf(o, "%s{ /* guard from %s */\n", ind, ar->label);
        char ind2[64];
        snprintf(ind2, sizeof ind2, "%.56s  ", ind);
        for (int a = 0; a < in_arity; a++) {
            char ae[24];
            snprintf(ae, sizeof ae, "a%d", a);
            emit_match(o, P, ar->reads[0]->v[1 + a], ae, &gvt, nlbl, ind2);
        }
        for (int c = 0; c < ar->nchecks; c++)
            emit_check_guard(o, P, ar->checks[c], &gvt, nlbl, ind2);
        fprintf(o, "%sgoto Lg_ok_%d;\n%s%s: ;\n%s}\n", ind2, ok_id, ind, nlbl, ind);
        free(gvt.v);
    }
    fprintf(o, "%sgoto %s;\n%sLg_ok_%d: ;\n", ind, fail_lbl, ind, ok_id);
}

static int find_head_read(const BRule *r, const BFunc *f) {
    for (int i = 0; i < r->nreads; i++)
        if (sx_is_sym(r->reads[i]->v[0], f->ask) && r->reads[i]->n == f->in_arity + 1) return i;
    die("tcalc-binder rule %s: missing input patterns for %s", r->label, f->ask);
    return -1;
}

static Sx *const *function_inputs(const BRule *r, const BFunc *f) {
    if (r->premised) return r->premised->conclusion.inputs;
    return &r->reads[find_head_read(r, f)]->v[1];
}

static int rule_fresh_names(const BRule *r) {
    return r->premised ? r->premised->fresh_names : 0;
}

static void emit_fresh_names(FILE *o, const BProg *P, const BRule *r, int rule_id, int arity,
                             bool retained, bool trace, const char *ind) {
    int count = rule_fresh_names(r);
    if (!count) return;
    const char *declare = retained ? "" : "TbTerm ";
    fprintf(o, "%s%sfresh_frame = tb_scope_frame(&ctx->S, %s, %du, %du, ",
            ind, declare, P->has_contexts ? "ctx->context" : "TB_NONE", rule_id, arity);
    if (arity) {
        fputs("(const TbTerm[]){", o);
        for (int i = 0; i < arity; ++i) fprintf(o, "%sa%d", i ? ", " : "", i);
        fputs("}", o);
    } else fputs("NULL", o);
    fputs(");\n", o);
    for (int i = 0; i < count; ++i) {
        fprintf(o, "%s%sfresh_name%d = tb_scope_name(&ctx->S, fresh_frame, %du); (void)fresh_name%d;\n",
                ind, declare, i, i, i);
        if (trace) fprintf(o, "%sTB_CALL_FRESH(ctx, fresh_frame, %du, fresh_name%d);\n", ind, i, i);
    }
}

static int function_return(const BProg *P, const BFunc *f, const BRule *r, int *transfer) {
    bool self_step = f->is_state || f->is_halt || f->is_dup_init;
    *transfer = -1;
    for (int i = 0; i < r->nmakes; ++i) {
        const char *pred = r->makes[i]->v[0]->s;
        if (!strcmp(pred, f->ans) && !f->is_halt) return i;
        int next = map_get(&P->func_ask_map, pred);
        if (next >= 0 && ((P->funcs + next == f && self_step) ||
                          (P->funcs[next].is_state && !strcmp(P->funcs[next].ans, f->ans)))) {
            *transfer = next;
            return i;
        }
    }
    return -1;
}

static void emit_func_rule(FILE *o, BProg *P, const BFunc *F, int ridx, const char *ind) {
    const BRule *r = &P->rules[ridx];
    bool raw_ok = rule_allows_raw_bvar(P, r);
    int head_idx = r->premised ? -1 : find_head_read(r, F);

    RVarTab vt = {.retained = P->emit_retained, .rule = ridx, .fresh_names = rule_fresh_names(r)};
    Sx *const *inputs = function_inputs(r, F);
    bool hd_raw = raw_ok || map_get(&P->raw_preds, F->ask) >= 0;
    for (int a = 0; a < F->in_arity; a++)
        check_term_binders(P, inputs[a], 0, true, hd_raw, &vt, r->label);
    for (int i = 0; i < r->nreads; i++) {
        if (i == head_idx) continue;
        Sx *a = r->reads[i];
        const char *pred = a->v[0]->s;
        int fi = map_get(&P->func_ans_map, pred);
        int mi = map_get(&P->map_by_pred, pred);
        bool a_raw = atom_allows_raw_bvar(P, a, raw_ok);
        for (int k = 1; k < a->n; k++) {
            bool is_out = (mi >= 0 && k == 2) || (fi >= 0 && is_output_slot(&P->funcs[fi], k)) ||
                host_output_slot(P, pred, k);
            check_term_binders(P, a->v[k], 0, is_out, a_raw, &vt, r->label);
        }
    }
    for (int c = 0; c < r->nchecks; c++)
        check_guard_binders(P, r->checks[c], raw_ok, &vt, r->label);
    for (int a = 0; a < r->nabsents; a++)
        check_absent_binders(P, r->absents[a], raw_ok, &vt, r->label);
    check_premise_calls(P, r, raw_ok, &vt);
    if (r->premised)
        for (int i = 0; i < F->out_arity; i++)
            check_term_binders(P, r->premised->conclusion.outputs[i], 0, false, hd_raw, &vt, r->label);
    for (int m = 0; m < r->nmakes; m++) {
        bool m_raw = atom_allows_raw_bvar(P, r->makes[m], raw_ok);
        for (int k = 1; k < r->makes[m]->n; k++)
            check_term_binders(P, r->makes[m]->v[k], 0, false, m_raw, &vt, r->label);
    }

    int fl = P->lbl_id++;
    char flbl[40];
    snprintf(flbl, sizeof flbl, "Lf_%d", fl);
    char ind2[64];
    snprintf(ind2, sizeof ind2, "%.56s  ", ind);

    if (vt.retained)
        fprintf(o, "%sif (!frame->stage || frame->rule == %du) { /* rule %s */\n",
                ind, ridx, r->label);
    else fprintf(o, "%s{ /* rule %s */\n", ind, r->label);
    /* Buffer rule body so unused failure labels are omitted cleanly. */
    char *rbuf = NULL;
    size_t rlen = 0;
    FILE *ro = open_memstream(&rbuf, &rlen);
    if (!ro) die("tcalc-binder: open_memstream failed");
    emit_ask_guards(ro, P, r, F->in_arity, flbl, ind2);
    for (int a = 0; a < F->in_arity; a++) {
        char ae[24];
        snprintf(ae, sizeof ae, "a%d", a);
        emit_match(ro, P, inputs[a], ae, &vt, flbl, ind2);
    }
    if (P->trace_call_ports && r->premised) {
        fprintf(ro, "%sTB_CALL_CLAUSE(ctx, ", ind2);
        fput_cstring(ro, r->label);
        fputs(");\n", ro);
    }
    emit_fresh_names(ro, P, r, ridx, F->in_arity, vt.retained, P->trace_call_ports, ind2);
    FILE *schedule = r->premised && !vt.retained ? P->call_schedule : NULL;
    if (schedule) {
        fputs("[\"clause\",", schedule);
        schedule_string(schedule, r->label);
        fputc(',', schedule);
        schedule_string(schedule, r->premised->conclusion.predicate);
        fputc(',', schedule);
        schedule_terms(schedule, inputs, F->in_arity);
        fprintf(schedule, ",%d,%d,%d,%d,%d,%d,%d,%d]\n", r->nchecks, r->nreads,
                r->premised->ncalls, r->nabsents, r->ntakes, r->nmakes, r->nguard_asks,
                rule_fresh_names(r));
    }
    BCallLoops loops = {.retained = vt.retained};
    emit_premises(ro, P, r, head_idx, -1, &vt, flbl, ind2, &loops, schedule);
    const char *retry = loops.count ? loops.retry : flbl;

    /* Find return atom or continuation-state transition in r->makes. */
    int trans_fi;
    int ret_mk = function_return(P, F, r, &trans_fi);
    if (ret_mk < 0 && !r->premised) {
        fclose(ro);
        free(rbuf);
        die("tcalc-binder rule %s: no return or continuation state in make", r->label);
    }

    if (loops.count) fprintf(ro, "%sif (ctx->S.exhausted) goto %s;\n", ind2, retry);
    emit_strategy_observations(ro, P, r, &vt, ind2);
    if (trans_fi >= 0 || F->out_arity <= 1) emit_side_makes(ro, P, r, &vt, ret_mk, NULL, NULL, false, ind2);

    Sx *rm = ret_mk < 0 ? NULL : r->makes[ret_mk];
    Sx *const *results = NULL;
    if (trans_fi < 0 && F->out_arity)
        results = r->premised ? r->premised->conclusion.outputs :
            &rm->v[F->is_dup_init ? 2 : rm->n - F->out_arity];
    if (schedule) {
        if (trans_fi >= 0) fputs("[\"transfer\"]\n", schedule);
        else {
            fputs("[\"return\",", schedule);
            schedule_terms(schedule, results, F->out_arity);
            fputs("]\n", schedule);
        }
    }
    if (trans_fi >= 0) {
        emit_call_cleanup(ro, &loops, ind2);
        const BFunc *TF = &P->funcs[trans_fi];
        if (TF == F) {
            /* Self-tail call -> goto head_ loop (zero C stack growth!). */
            int base_t = P->tmp_id;
            P->tmp_id += TF->in_arity;
            for (int a = 0; a < TF->in_arity; a++) {
                fprintf(ro, "%sTbTerm t%d = ", ind2, base_t + a);
                emit_expr(ro, P, rm->v[1 + a], &vt, "ctx");
                fputs(";\n", ro);
            }
            for (int a = 0; a < TF->in_arity; a++)
                fprintf(ro, "%sa%d = t%d;\n", ind2, a, base_t + a);
            fprintf(ro, "%sgoto head_;\n", ind2);
        } else {
            fprintf(ro, "%sreturn ", ind2);
            emit_fn_name(ro, P, TF->ask);
            fputs("(ctx", ro);
            for (int a = 0; a < TF->in_arity; a++) {
                fputs(", ", ro);
                emit_expr(ro, P, rm->v[1 + a], &vt, "ctx");
            }
            fputs(");\n", ro);
        }
    } else if (F->out_arity == 0) {
        if (F->nondet)
            fprintf(ro, "%stb_call_yield(ctx->calls, entry, TB_MEMO_OK);\n", ind2);
        else if (vt.retained)
            fprintf(ro, "%stb_call_run_return(run, TB_MEMO_OK); return;\n", ind2);
        else {
            emit_call_cleanup(ro, &loops, ind2);
            fprintf(ro, "%sreturn true;\n", ind2);
        }
    } else if (F->out_arity > 1) {
        fprintf(ro, "%sTbTerm result = tb_pack_results(&ctx->S, %du, (TbTerm[]){",
                ind2, F->out_arity);
        for (int k = 0; k < F->out_arity; k++) {
            if (k > 0) fputs(", ", ro);
            emit_expr(ro, P, results[k], &vt, "ctx");
        }
        fprintf(ro, "}); if (result == TB_NONE) goto %s;\n", retry);
        if (rule_fresh_names(r))
            fprintf(ro, "%sif (!tb_scope_returns(&ctx->S, result, fresh_frame)) goto %s;\n", ind2, retry);
        emit_side_makes(ro, P, r, &vt, ret_mk, NULL, NULL, false, ind2);
        if (F->nondet)
            fprintf(ro, "%stb_call_yield(ctx->calls, entry, result);\n", ind2);
        else if (vt.retained)
            fprintf(ro, "%stb_call_run_return(run, result); return;\n", ind2);
        else {
            emit_call_cleanup(ro, &loops, ind2);
            fprintf(ro, "%sreturn result;\n", ind2);
        }
    } else if (rule_fresh_names(r)) {
        fprintf(ro, "%sTbTerm result = ", ind2);
        emit_expr(ro, P, results[0], &vt, "ctx");
        fprintf(ro, ";\n%sif (result == TB_NONE || !tb_scope_returns(&ctx->S, result, fresh_frame)) goto %s;\n",
                ind2, retry);
        if (F->nondet) fprintf(ro, "%stb_call_yield(ctx->calls, entry, result);\n", ind2);
        else if (vt.retained)
            fprintf(ro, "%stb_call_run_return(run, result); return;\n", ind2);
        else {
            emit_call_cleanup(ro, &loops, ind2);
            fprintf(ro, "%sreturn result;\n", ind2);
        }
    } else if (F->nondet) {
        fprintf(ro, "%stb_call_yield(ctx->calls, entry, ", ind2);
        emit_expr(ro, P, results[0], &vt, "ctx");
        fputs(");\n", ro);
    } else if (vt.retained) {
        fprintf(ro, "%stb_call_run_return(run, ", ind2);
        emit_expr(ro, P, results[0], &vt, "ctx");
        fputs("); return;\n", ro);
    } else {
        emit_call_cleanup(ro, &loops, ind2);
        fprintf(ro, "%sreturn ", ind2);
        emit_expr(ro, P, results[0], &vt, "ctx");
        fputs(";\n", ro);
    }
    emit_call_ends(ro, &loops, ind2);
    fclose(ro);
    if (vt.retained) {
        for (int i = 0; i < vt.len; ++i) {
            fprintf(o, "%sTbTerm v%d = ", ind2, i);
            if (vt.nstages) fprintf(o, "frame->stage ? frame->locals[%d] : ", i);
            fprintf(o, "TB_NONE; (void)v%d;\n", i);
        }
        if (vt.fresh_names) {
            fprintf(o, "%sTbTerm fresh_frame = ", ind2);
            if (vt.nstages) fprintf(o, "frame->stage ? frame->locals[%d] : ", vt.len);
            fputs("TB_NONE;\n", o);
            for (int i = 0; i < vt.fresh_names; ++i) {
                fprintf(o, "%sTbTerm fresh_name%d = ", ind2, i);
                if (vt.nstages) fprintf(o, "frame->stage ? frame->locals[%d] : ", vt.len + 1 + i);
                fputs("TB_NONE;\n", o);
            }
        }
        if (vt.nstages) {
            fprintf(o, "%sswitch (frame->stage) {\n", ind2);
            for (int i = 0; i < vt.nstages; ++i)
                fprintf(o, "%scase %du: goto Lresume_%d;\n", ind2, vt.stages[i], vt.stages[i]);
            fprintf(o, "%sdefault: break;\n%s}\n", ind2, ind2);
        }
        free(vt.stages);
    }
    bool can_fail = strstr(rbuf, flbl) != NULL;
    bool keep_receipt = can_fail && P->strategy_frames && r->premised && !F->nondet && !vt.retained;
    if (keep_receipt)
        fprintf(o, "%sTbTerm receipt_prefix = ctx->read_cut ? ctx->read_cut->strategy_receipts : TB_NONE;\n", ind2);
    fwrite(rbuf, 1, rlen, o);
    if (can_fail) {
        if (keep_receipt)
            fprintf(o, "%s%s: if (ctx->read_cut) ctx->read_cut->strategy_receipts = receipt_prefix;\n", ind, flbl);
        else fprintf(o, "%s%s: ;\n", ind, flbl);
    }
    fprintf(o, "%s}\n", ind);
    free(rbuf);
    free(vt.v);
}

/* ---- compile-time constructor switch dispatch ---- */

typedef struct {
    int col;        /* argument index a<col> */
    int sub;        /* -1 = tag(a<col>), >= 0 = tag(kid(a<col>, sub)) when parent tag is fixed */
    bool is_sym_k0; /* true = switch on symbol value kid(a<col>, 0) (for pf "Known" etc.) */
    uint16_t parent_tag;
} DiscKey;

/* Extract concrete tag discriminator of pattern p at top level (returns -1 if wildcard/var/non-node). */
static int pat_top_tag(BProg *P, const Sx *p) {
    if (!p || p->k != SX_LIST || tb_is_var(p) || tb_is_bvar_tok(p)) return -1;
    if (bp_is_unary_zero(P, p) || bp_is_unary_succ(P, p)) return -1;
    const char *h = p->v[0]->s;
    if (!strcmp(h, P->binder_name)) return 0; /* TB_TAG_LAM */
    if (bp_is_ap_form(P, p)) {
        Sx *items[16];
        Sx *tail = NULL;
        int n = bp_unpack_cells(P, p->v[2], items, 16, &tail);
        if (p->v[1]->k == SX_STR && bp_is_nil(P, tail))
            return (int)bp_tag_ap(P, p->v[1]->s, n);
        return -1;
    }
    if (p->n == 1) return -1;
    return (int)bp_tag_ctor(P, h, p->n - 1);
}

static const Sx *pat_get_kid(const BProg *P, const Sx *p, int idx) {
    if (!p || p->k != SX_LIST) return NULL;
    if (bp_is_ap_form(P, p)) {
        Sx *items[16];
        Sx *tail = NULL;
        int n = bp_unpack_cells(P, p->v[2], items, 16, &tail);
        if (idx < n && bp_is_nil(P, tail)) return items[idx];
        return NULL;
    }
    if (idx + 1 < p->n) return p->v[idx + 1];
    return NULL;
}

static void emit_dispatch(FILE *o, BProg *P, const BFunc *F, const int *rlist, int nr,
                          int depth, const char *ind) {
    if (nr <= 2 || depth >= 3) {
        for (int i = 0; i < nr; i++) emit_func_rule(o, P, F, rlist[i], ind);
        return;
    }

    /* Check top-level tag switch across input columns. */
    int best_col = -1, best_distinct = 0, best_concrete = 0;
    for (int col = 0; col < F->in_arity; col++) {
        int tags[64];
        int nt = 0, nc = 0;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *const *inputs = function_inputs(r, F);
            int tg = pat_top_tag(P, inputs[col]);
            if (tg >= 0) {
                nc++;
                bool seen = false;
                for (int k = 0; k < nt; k++) if (tags[k] == tg) { seen = true; break; }
                if (!seen && nt < 64) tags[nt++] = tg;
            }
        }
        if (nt >= 2 && (nt > best_distinct || (nt == best_distinct && nc > best_concrete))) {
            best_col = col;
            best_distinct = nt;
            best_concrete = nc;
        }
    }

    if (best_col >= 0) {
        int *tags = xmalloc((size_t)nr * sizeof *tags);
        int nt = 0;
        int *wild = xmalloc((size_t)nr * sizeof(int));
        int nw = 0;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *const *inputs = function_inputs(r, F);
            int tg = pat_top_tag(P, inputs[best_col]);
            if (tg < 0) wild[nw++] = rlist[i];
            else {
                bool seen = false;
                for (int k = 0; k < nt; k++) if (tags[k] == tg) { seen = true; break; }
                if (!seen) tags[nt++] = tg;
            }
        }
        char ind2[64];
        snprintf(ind2, sizeof ind2, "%.56s  ", ind);
        fprintf(o, "%sif (TB_IS_NODE(a%d)) {\n", ind, best_col);
        fprintf(o, "%s  switch (ctx->S.nodes[a%d].tag) {\n", ind, best_col);
        int *bucket = xmalloc((size_t)nr * sizeof(int));
        for (int t = 0; t < nt; t++) {
            int nb = 0;
            for (int i = 0; i < nr; i++) {
                const BRule *r = &P->rules[rlist[i]];
                Sx *const *inputs = function_inputs(r, F);
                if (pat_top_tag(P, inputs[best_col]) == tags[t]) bucket[nb++] = rlist[i];
            }
            const BTag *bt = bp_find_tag(P, (uint16_t)tags[t]);
            if (bt) fprintf(o, "%s  case %s:\n", ind, bt->cname);
            else fprintf(o, "%s  case %d:\n", ind, tags[t]);
            char ind3[64];
            snprintf(ind3, sizeof ind3, "%.56s    ", ind);
            emit_dispatch(o, P, F, bucket, nb, depth + 1, ind3);
            fprintf(o, "%s    break;\n", ind);
        }
        free(bucket);
        fprintf(o, "%s  default: break;\n%s  }\n%s}\n", ind, ind, ind);
        /* Try any overlapping wildcard / non-node rules if specific branch fell through. */
        if (nw > 0) emit_dispatch(o, P, F, wild, nw, depth + 1, ind);
        free(wild);
        free(tags);
        return;
    }

    /* Try 1-level child tag or string-symbol dispatch (handles CekEval_Tm(App/Lam/...), done(ap ...), pf "Kind"). */
    int sub_col = -1, sub_idx = -1, sub_distinct = 0;
    uint16_t sub_ptag = 0;
    bool sub_is_sym = false;
    for (int col = 0; col < F->in_arity; col++) {
        int common_tag = -2;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *const *inputs = function_inputs(r, F);
            int tg = pat_top_tag(P, inputs[col]);
            if (tg < 0) { common_tag = -1; break; }
            if (common_tag == -2) common_tag = tg;
            else if (common_tag != tg) { common_tag = -1; break; }
        }
        if (common_tag < 2) continue;
        const BTag *pbt = bp_find_tag(P, (uint16_t)common_tag);
        if (!pbt) continue;
        for (int k = 0; k < pbt->arity && k < 3; k++) {
            /* Test child node tag */
            int vals[64]; int nv = 0;
            for (int i = 0; i < nr; i++) {
                const BRule *r = &P->rules[rlist[i]];
                Sx *const *inputs = function_inputs(r, F);
                const Sx *ch = pat_get_kid(P, inputs[col], k);
                int ctg = pat_top_tag(P, ch);
                if (ctg >= 0) {
                    bool seen = false;
                    for (int q = 0; q < nv; q++) if (vals[q] == ctg) { seen = true; break; }
                    if (!seen && nv < 64) vals[nv++] = ctg;
                }
            }
            if (nv >= 2 && nv > sub_distinct) {
                sub_col = col; sub_idx = k; sub_distinct = nv; sub_ptag = (uint16_t)common_tag; sub_is_sym = false;
            }
            /* Test child string literal symbol (e.g. pf "Known" / "TermApp") */
            nv = 0;
            for (int i = 0; i < nr; i++) {
                const BRule *r = &P->rules[rlist[i]];
                Sx *const *inputs = function_inputs(r, F);
                const Sx *ch = pat_get_kid(P, inputs[col], k);
                if (ch && ch->k == SX_STR) {
                    int sid = (int)bp_sym(P, ch->s, true);
                    bool seen = false;
                    for (int q = 0; q < nv; q++) if (vals[q] == sid) { seen = true; break; }
                    if (!seen && nv < 64) vals[nv++] = sid;
                }
            }
            if (nv >= 2 && nv > sub_distinct) {
                sub_col = col; sub_idx = k; sub_distinct = nv; sub_ptag = (uint16_t)common_tag; sub_is_sym = true;
            }
        }
    }

    if (sub_col >= 0) {
        int *vals = xmalloc((size_t)nr * sizeof *vals);
        int nv = 0;
        int *wild = xmalloc((size_t)nr * sizeof(int));
        int nw = 0;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *const *inputs = function_inputs(r, F);
            const Sx *ch = pat_get_kid(P, inputs[sub_col], sub_idx);
            int v = sub_is_sym ? ((ch && ch->k == SX_STR) ? (int)bp_sym(P, ch->s, true) : -1) : pat_top_tag(P, ch);
            if (v < 0) wild[nw++] = rlist[i];
            else {
                bool seen = false;
                for (int q = 0; q < nv; q++) if (vals[q] == v) { seen = true; break; }
                if (!seen) vals[nv++] = v;
            }
        }
        const BTag *pbt = bp_find_tag(P, sub_ptag);
        int sk = P->tmp_id++;
        fprintf(o, "%sif (TB_IS_NODE(a%d) && ctx->S.nodes[a%d].tag == %s) {\n",
                ind, sub_col, sub_col, pbt->cname);
        fprintf(o, "%s  TbTerm t%d = tb_kid(&ctx->S, a%d, %uu);\n", ind, sk, sub_col, (unsigned)sub_idx);
        if (sub_is_sym) {
            fprintf(o, "%s  switch (t%d) {\n", ind, sk);
        } else {
            fprintf(o, "%s  if (TB_IS_NODE(t%d)) switch (ctx->S.nodes[t%d].tag) {\n", ind, sk, sk);
        }
        int *bucket = xmalloc((size_t)nr * sizeof(int));
        for (int q = 0; q < nv; q++) {
            int nb = 0;
            for (int i = 0; i < nr; i++) {
                const BRule *r = &P->rules[rlist[i]];
                Sx *const *inputs = function_inputs(r, F);
                const Sx *ch = pat_get_kid(P, inputs[sub_col], sub_idx);
                int v = sub_is_sym ? ((ch && ch->k == SX_STR) ? (int)bp_sym(P, ch->s, true) : -1) : pat_top_tag(P, ch);
                if (v == vals[q]) bucket[nb++] = rlist[i];
            }
            if (sub_is_sym) fprintf(o, "%s  case %s:\n", ind, P->syms[vals[q]].cname);
            else {
                const BTag *cbt = bp_find_tag(P, (uint16_t)vals[q]);
                if (cbt) fprintf(o, "%s  case %s:\n", ind, cbt->cname);
                else fprintf(o, "%s  case %d:\n", ind, vals[q]);
            }
            char ind3[64];
            snprintf(ind3, sizeof ind3, "%.56s    ", ind);
            emit_dispatch(o, P, F, bucket, nb, depth + 1, ind3);
            fprintf(o, "%s    break;\n", ind);
        }
        free(bucket);
        fprintf(o, "%s  default: break;\n%s  }\n", ind, ind);
        if (nw > 0) {
            char ind2[64];
            snprintf(ind2, sizeof ind2, "%s  ", ind);
            for (int i = 0; i < nw; i++) emit_func_rule(o, P, F, wild[i], ind2);
        }
        fprintf(o, "%s}\n", ind);
        free(wild);
        free(vals);
        return;
    }

    for (int i = 0; i < nr; i++) emit_func_rule(o, P, F, rlist[i], ind);
}

/* ---- emit action, forward, collect procedures ---- */

/* A whole map-only commit has no intervening observer of the removed key.
 * Require a unique put to this map and the same key expression. */
static int action_replacement(const BProg *P, const BRule *r, const Sx *take) {
    int found = -1;
    for (int i = 0; i < r->nmakes; ++i) {
        const Sx *make = r->makes[i];
        const char *pred = make->v[0]->s;
        int fn = map_get(&P->func_ask_map, pred);
        if (map_get(&P->map_by_pred, pred) < 0 || bp_is_ignored_make(P, pred) ||
            (P->bvar_pred && !strcmp(pred, P->bvar_pred)) ||
            (P->state_tok_pred && !strcmp(pred, P->state_tok_pred)) ||
            (fn >= 0 && !P->funcs[fn].is_state))
            return -1;
        if (!sx_is_sym(take->v[0], pred)) continue;
        if (found >= 0 || !tb_sx_eq(take->v[1], make->v[1])) return -1;
        found = i;
    }
    return found;
}

static int admission_sources(const BProg *P) {
    return admission_state_source(P, P->state_tok_arity);
}

static void emit_action_wrappers(FILE *o, const BProg *P, const BAction *A, const char *id) {
    const char *prefix = P->prefix;
    fprintf(o, "bool %sact_%s(%sCtx *ctx", prefix, id, prefix);
    for (int a = 0; a < A->arity; ++a) fprintf(o, ", TbTerm a%d", a);
    fprintf(o, ") {\n  if (ctx->read_cut) return false;\n  return %sdo_act_%s(ctx", prefix, id);
    for (int a = 0; a < A->arity; ++a) fprintf(o, ", a%d", a);
    fputs(");\n}\n\n", o);

    fprintf(o, "TbAdmissionStatus %sact_checked_%s(%sCtx *ctx, TbReadCut *receipt", prefix, id, prefix);
    for (int a = 0; a < A->arity; ++a) fprintf(o, ", TbTerm a%d", a);
    fprintf(o, ") {\n  if (!receipt || ctx->read_cut%s%s || ctx->S.ap_canon != %sap_canon)"
               " return TB_ADMISSION_UNAVAILABLE;\n",
            P->has_nondet ? " || ctx->calls" : "", P->has_contexts ? " || ctx->context != TB_NONE" : "", prefix);
    fputs("  ctx->read_cut = receipt;\n", o);
    fprintf(o, "  if (!tb_read_cut_start(receipt, %sadmission_sources(ctx))) {\n"
               "    ctx->read_cut = NULL;\n    return TB_ADMISSION_UNAVAILABLE;\n  }\n"
               "  receipt->generation = ctx->admission_generation;\n"
               "  TbMapReads **parent_reads = ctx->active_map_reads;\n"
               "  if (receipt->retain_firing) ctx->active_map_reads = &receipt->map_reads;\n"
               "  bool admitted = %sdo_act_%s(ctx", prefix, prefix, id);
    for (int a = 0; a < A->arity; ++a) fprintf(o, ", a%d", a);
    fputs(");\n  ctx->active_map_reads = parent_reads;\n  ctx->read_cut = NULL;\n"
          "  if (admitted) return receipt->prepared ? TB_ADMISSION_PREPARED : TB_ADMISSION_ADMITTED;\n"
          "  if (!tb_read_cut_seal(receipt))\n"
          "    return receipt->failure == TB_CALL_RUN_STALE ? TB_ADMISSION_STALE : TB_ADMISSION_UNAVAILABLE;\n"
          "  return ctx->S.exhausted ? TB_ADMISSION_EXHAUSTED : TB_ADMISSION_REFUSED;\n"
          "}\n\n", o);
}

static void emit_action(FILE *o, BProg *P, const BAction *A) {
    if (A->ok_rule < 0) die("tcalc-binder: action %s has no commit rule", A->pred);
    const BRule *r = &P->rules[A->ok_rule];
    bool raw_ok = rule_allows_raw_bvar(P, r);
    char aid[96];
    tb_cident(aid, sizeof aid, A->pred);

    fprintf(o, "%sbool %s%sact_%s(%sCtx *ctx", P->checked_admissions ? "static " : "",
            P->prefix, P->checked_admissions ? "do_" : "", aid, P->prefix);
    for (int a = 0; a < A->arity; a++) fprintf(o, ", TbTerm a%d", a);
    fputs(") {\n", o);
    FILE *out = o;
    char *body = NULL;
    size_t body_len = 0;
    o = open_memstream(&body, &body_len);
    if (!o) die("tcalc-binder: open_memstream failed");
    /* Closed/ground boundary check on every externally supplied admission argument. */
    for (int a = 0; a < A->arity; a++)
        fprintf(o, "  if (!tb_is_closed(&ctx->S, a%d)) return false;\n", a);
    if (P->checked_admissions) {
        if (A->arity > UINT8_MAX)
            die("tcalc-binder rule %s: command exceeds native tuple arity", r->label);
        fputs("  if (ctx->read_cut && ctx->read_cut->retain_firing) {\n    ctx->read_cut->rule = ", o);
        fput_cstring(o, r->label);
        fputs(";\n    ctx->read_cut->command = ", o);
        fput_cstring(o, A->pred);
        fprintf(o, ";\n    ctx->read_cut->arguments = tb_pack_results(&ctx->S, %du, %s",
                A->arity, A->arity ? "(const TbTerm[]){" : "NULL");
        for (int a = 0; a < A->arity; ++a)
            fprintf(o, "%sa%d", a ? ", " : "", a);
        fputs(A->arity ? "});\n  }\n" : ");\n  }\n", o);
    }

    int cmd_idx = -1;
    for (int i = 0; i < r->nreads; i++) {
        if (sx_is_sym(r->reads[i]->v[0], A->pred) && r->reads[i]->n == A->arity + 1) {
            cmd_idx = i;
            break;
        }
    }
    if (cmd_idx < 0) die("tcalc-binder rule %s: missing action command read %s", r->label, A->pred);

    RVarTab vt = {.fresh_names = rule_fresh_names(r)};
    Sx *cmd = r->reads[cmd_idx];
    for (int a = 0; a < A->arity; a++)
        check_term_binders(P, cmd->v[1 + a], 0, true, raw_ok, &vt, r->label);
    for (int t = 0; t < r->ntakes; t++) {
        Sx *tk = r->takes[t];
        if (P->state_tok_pred && sx_is_sym(tk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
                if (P->state_slot_is_set[s]) {
                    if (!tb_is_var(tk->v[1 + s]))
                        die("tcalc-binder rule %s: state-token set slot %d must be a variable", r->label, s);
                    int vid = rvt_get(&vt, tk->v[1 + s]->s);
                    vt.v[vid].kind = VK_STATE_SET;
                    vt.v[vid].state_slot = s;
                } else {
                    check_term_binders(P, tk->v[1 + s], 0, true, raw_ok, &vt, r->label);
                }
            }
        } else {
            for (int k = 1; k < tk->n; k++)
                check_term_binders(P, tk->v[k], 0, k == 2, raw_ok, &vt, r->label);
        }
    }
    for (int i = 0; i < r->nreads; i++) {
        if (i == cmd_idx) continue;
        Sx *a = r->reads[i];
        int mi = map_get(&P->map_by_pred, a->v[0]->s);
        int fi = map_get(&P->func_ans_map, a->v[0]->s);
        bool a_raw = atom_allows_raw_bvar(P, a, raw_ok);
        for (int k = 1; k < a->n; k++) {
            if (P->state_notin_pred && sx_is_sym(a->v[0], P->state_notin_pred) && k == 2 && tb_is_var(a->v[k])) {
                int sid = rvt_find(&vt, a->v[k]->s);
                if (sid >= 0 && vt.v[sid].kind == VK_STATE_SET) continue;
            }
            bool is_out = (mi >= 0 && k == 2) || (fi >= 0 && is_output_slot(&P->funcs[fi], k)) ||
                host_output_slot(P, a->v[0]->s, k);
            check_term_binders(P, a->v[k], 0, is_out, a_raw, &vt, r->label);
        }
    }
    for (int c = 0; c < r->nchecks; c++)
        check_guard_binders(P, r->checks[c], raw_ok, &vt, r->label);
    for (int a = 0; a < r->nabsents; a++)
        check_absent_binders(P, r->absents[a], raw_ok, &vt, r->label);
    check_premise_calls(P, r, raw_ok, &vt);
    for (int m = 0; m < r->nmakes; m++) {
        Sx *mk = r->makes[m];
        if (P->state_tok_pred && sx_is_sym(mk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
                if (P->state_slot_is_set[s]) {
                    Sx *se = mk->v[1 + s];
                    if (sx_head(se, P->cell_name) && se->n == 3)
                        check_term_binders(P, se->v[1], 0, false, raw_ok, &vt, r->label);
                } else {
                    check_term_binders(P, mk->v[1 + s], 0, false, raw_ok, &vt, r->label);
                }
            }
            continue;
        }
        bool m_raw = atom_allows_raw_bvar(P, mk, raw_ok);
        for (int k = 1; k < mk->n; k++)
            check_term_binders(P, mk->v[k], 0, false, m_raw, &vt, r->label);
    }

    /* Match command arguments. */
    for (int a = 0; a < A->arity; a++) {
        char ae[24];
        snprintf(ae, sizeof ae, "a%d", a);
        emit_match(o, P, cmd->v[1 + a], ae, &vt, "fail_", "  ");
    }
    /* Match live state token (read-only until commit!). */
    int *take_keys = xcalloc((size_t)r->ntakes + 1, sizeof *take_keys);
    for (int t = 0; t < r->ntakes; t++) {
        Sx *tk = r->takes[t];
        if (P->state_tok_pred && sx_is_sym(tk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
                emit_cut_use(o, P, admission_state_source(P, s), "fail_", "  ");
                if (P->state_slot_is_set[s]) {
                    int vid = rvt_find(&vt, tk->v[1 + s]->s);
                    vt.v[vid].bound = true;
                } else {
                    char se[32];
                    snprintf(se, sizeof se, "ctx->state_slot_%d", s);
                    emit_match(o, P, tk->v[1 + s], se, &vt, "fail_", "  ");
                }
            }
        } else {
            /* Pre-check taken store-map entry BEFORE running destructive mutation. */
            const char *mp = tk->v[0]->s;
            if (map_get(&P->map_by_pred, mp) < 0)
                die("tcalc-binder rule %s: unsupported take predicate %s", r->label, mp);
            emit_cut_use(o, P, map_get(&P->map_by_pred, mp), "fail_", "  ");
            int key = P->tmp_id++;
            take_keys[t] = key;
            fprintf(o, "  TbTerm t%d = ", key);
            emit_expr(o, P, tk->v[1], &vt, "ctx");
            fputs(";\n", o);
            if (P->checked_admissions)
                fprintf(o, "  if (ctx->read_cut && !tb_is_closed(&ctx->S, t%d)) goto fail_;\n", key);
            for (int prior = 0; prior < t; ++prior)
                if (sx_is_sym(r->takes[prior]->v[0], mp))
                    fprintf(o, "  if (t%d == t%d) goto fail_;\n", key, take_keys[prior]);
            int tr = P->tmp_id++;
            fprintf(o, "  TbTerm t%d = ", tr);
            emit_map_lookup(o, P, mp, "TB_READ_TAKE");
            fprintf(o, "t%d); if (t%d == TB_NONE) goto fail_;\n", key, tr);
            char re[32];
            snprintf(re, sizeof re, "t%d", tr);
            emit_match(o, P, tk->v[2], re, &vt, "fail_", "  ");
        }
    }

    /* Check all premises BEFORE mutating any store state (atomic admission!). */
    if (P->trace_call_ports && vt.fresh_names) {
        fputs("  TB_CALL_CLAUSE(ctx, ", o);
        fput_cstring(o, r->label);
        fputs(");\n", o);
    }
    emit_fresh_names(o, P, r, A->ok_rule, A->arity, false, P->trace_call_ports, "  ");
    BCallLoops loops = {0};
    emit_premises(o, P, r, cmd_idx, -1, &vt, "fail_", "  ", &loops, NULL);
    if (loops.count) fprintf(o, "  if (ctx->S.exhausted) goto %s;\n", loops.retry);
    if (rule_fresh_names(r)) {
        const char *retry = loops.count ? loops.retry : "fail_";
        for (int m = 0; m < r->nmakes; ++m) {
            const Sx *atom = r->makes[m];
            bool token = P->state_tok_pred && sx_is_sym(atom->v[0], P->state_tok_pred);
            for (int i = 1; i < atom->n; ++i) {
                const Sx *value = atom->v[i];
                if (token && P->state_slot_is_set[i - 1]) {
                    if (!sx_head(value, P->cell_name) || value->n != 3) continue;
                    value = value->v[1];
                }
                fputs("  if (!tb_scope_returns(&ctx->S, ", o);
                emit_expr(o, P, value, &vt, "ctx");
                fprintf(o, ", fresh_frame)) goto %s;\n", retry);
            }
        }
    }

    BPreparedPut *prepared = NULL;
    if (P->checked_admissions) {
        prepared = xcalloc((size_t)r->nmakes + 1, sizeof(*prepared));
        const char *retry = loops.count ? loops.retry : "fail_";
        for (int m = 0; m < r->nmakes; ++m) {
            const char *head = r->makes[m]->v[0]->s;
            if (bp_is_ignored_make(P, head) || (P->bvar_pred && !strcmp(head, P->bvar_pred))) continue;
            int map = map_get(&P->map_by_pred, head);
            if (map >= 0) {
                emit_cut_use(o, P, map, retry, "  ");
                int key = P->tmp_id++, value = P->tmp_id++;
                prepared[m] = (BPreparedPut){key, value};
                fprintf(o, "  TbTerm t%d = ", key);
                emit_expr(o, P, r->makes[m]->v[1], &vt, "ctx");
                fprintf(o, ";\n  TbTerm t%d = ", value);
                emit_expr(o, P, r->makes[m]->v[2], &vt, "ctx");
                fprintf(o, ";\n  if (ctx->read_cut && (!tb_is_closed(&ctx->S, t%d) || !tb_is_closed(&ctx->S, t%d))) goto %s;\n",
                        key, value, retry);
            }
        }
        fprintf(o, "  if (ctx->read_cut) {\n    if (ctx->S.exhausted || ctx->read_cut->failure) goto %s;\n"
                   "    ctx->read_cut->preparing = true;\n  }\n", retry);
    }

    /* Commit phase: apply destructive takes (bumping store_epoch if marked), then makes. */
    bool *replace = xcalloc((size_t)r->nmakes + 1, sizeof *replace);
    for (int t = 0; t < r->ntakes; t++) {
        Sx *tk = r->takes[t];
        if (P->state_tok_pred && sx_is_sym(tk->v[0], P->state_tok_pred)) continue;
        const char *mp = tk->v[0]->s;
        int mi = map_get(&P->map_by_pred, mp);
        int fused = action_replacement(P, r, tk);
        if (fused >= 0 && !replace[fused]) replace[fused] = true;
        else if (P->checked_admissions) {
            fprintf(o, "  tb_read_cut_stage(ctx->read_cut, &ctx->S, %du, (TbWrite){.kind = TB_WRITE_TAKE, .dst.map = &ctx->",
                    (unsigned)mi);
            emit_map_field(o, mp);
            fprintf(o, ", .key = t%d});\n", take_keys[t]);
        } else {
            fputs("  tb_map_del(&ctx->", o);
            emit_map_field(o, mp);
            fprintf(o, ", t%d);\n", take_keys[t]);
        }
        if (P->maps[mi].epoch_on_take) {
            if (P->checked_admissions)
                fprintf(o, "  tb_read_cut_write(ctx->read_cut, (TbWrite){.kind = TB_WRITE_EPOCH, .source = %du, .dst.epoch = &ctx->S.store_epoch});\n", (unsigned)mi);
            else fputs("  if (++ctx->S.store_epoch == 0u) ctx->S.store_epoch = 1u;\n", o);
        }
    }
    free(take_keys);

    emit_side_makes(o, P, r, &vt, -1, replace, prepared, true, "  ");
    free(prepared);
    free(replace);

    /* Advance state token. */
    for (int m = 0; m < r->nmakes; m++) {
        Sx *mk = r->makes[m];
        if (P->state_tok_pred && sx_is_sym(mk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
                if (P->state_slot_is_set[s]) {
                    Sx *se = mk->v[1 + s];
                    if (sx_head(se, P->cell_name) && se->n == 3) {
                        if (P->checked_admissions)
                            fprintf(o, "  tb_read_cut_stage(ctx->read_cut, &ctx->S, %du, (TbWrite){.kind = TB_WRITE_SET_ADD, .dst.set = &ctx->state_set_%d, .value = ",
                                    (unsigned)admission_state_source(P, s), s);
                        else fprintf(o, "  tb_set_add(&ctx->state_set_%d, ", s);
                        emit_expr(o, P, se->v[1], &vt, "ctx");
                        fputs(P->checked_admissions ? "});\n" : ");\n", o);
                    }
                } else {
                    if (P->checked_admissions)
                        fprintf(o, "  tb_read_cut_stage(ctx->read_cut, &ctx->S, %du, (TbWrite){.kind = TB_WRITE_STATE, .dst.state = &ctx->state_slot_%d, .revision = &ctx->state_revision[%d], .value = ",
                                (unsigned)admission_state_source(P, s), s, s);
                    else fprintf(o, "  ctx->state_slot_%d = ", s);
                    emit_expr(o, P, mk->v[1 + s], &vt, "ctx");
                    fputs(P->checked_admissions ? "});\n" : ";\n", o);
                }
            }
        }
    }
    if (P->checked_admissions) {
        const char *retry = loops.count ? loops.retry : "fail_";
        fprintf(o, "  if (ctx->read_cut) {\n    ctx->read_cut->preparing = false;\n"
                   "    if ((ctx->S.ap_canon != %sap_canon%s) && !tb_read_cut_allows_effect(ctx->read_cut, false)) goto %s;\n"
                   "    if (ctx->S.exhausted || !tb_read_cut_finish(ctx->read_cut)) goto %s;\n  }\n", P->prefix,
                P->has_contexts ? " || ctx->context != TB_NONE" : "", retry, retry);
    }
    emit_call_cleanup(o, &loops, "  ");
    fputs("  return true;\n", o);
    emit_call_ends(o, &loops, "  ");
    fclose(o);
    fwrite(body, 1, body_len, out);
    bool has_fail = strstr(body, "goto fail_;") != NULL;
    if (has_fail) fputs("fail_:\n", out);
    if (has_fail || loops.count) fputs("  return false;\n", out);
    fputs("}\n\n", out);
    free(body);
    free(vt.v);
    if (P->checked_admissions) emit_action_wrappers(out, P, A, aid);
}

static void emit_void_handler(FILE *o, BProg *P, const char *kind_pfx, const char *pred,
                              int arity, const int *rlist, int nr, bool exported) {
    char id[96];
    tb_cident(id, sizeof id, pred);
    fprintf(o, "%svoid %s%s_%s(%sCtx *ctx", exported ? "" : "static ", P->prefix, kind_pfx, id, P->prefix);
    for (int a = 0; a < arity; a++) fprintf(o, ", TbTerm a%d", a);
    fputs(") {\n", o);
    if (P->checked_admissions)
        fputs("  if (ctx->read_cut && ctx->read_cut->preparing && (ctx->S.exhausted || !tb_work_tick(&ctx->S))) return;\n", o);
    for (int i = 0; i < nr; i++) {
        const BRule *r = &P->rules[rlist[i]];
        RVarTab vt = {0};
        Sx *hd = r->reads[0];
        for (int a = 0; a < arity; a++)
            check_term_binders(P, hd->v[1 + a], 0, true, false, &vt, r->label);
        for (int m = 0; m < r->nmakes; m++)
            for (int k = 1; k < r->makes[m]->n; k++)
                check_term_binders(P, r->makes[m]->v[k], 0, false, false, &vt, r->label);
        int fl = P->lbl_id++;
        char flbl[40];
        snprintf(flbl, sizeof flbl, "Lv_%d", fl);
        char *vbuf = NULL; size_t vlen = 0;
        FILE *vo = open_memstream(&vbuf, &vlen);
        if (!vo) die("tcalc-binder: open_memstream failed");
        for (int a = 0; a < arity; a++) {
            char ae[24];
            snprintf(ae, sizeof ae, "a%d", a);
            emit_match(vo, P, hd->v[1 + a], ae, &vt, flbl, "    ");
        }
        BCallLoops loops = {0};
        emit_premises(vo, P, r, 0, -1, &vt, flbl, "    ", &loops, NULL);
        if (loops.count) fprintf(vo, "    if (ctx->S.exhausted) goto %s;\n", loops.retry);
        emit_side_makes(vo, P, r, &vt, -1, NULL, NULL, true, "    ");
        emit_call_cleanup(vo, &loops, "    ");
        fputs("    return;\n", vo);
        emit_call_ends(vo, &loops, "    ");
        fclose(vo);
        fprintf(o, "  { /* rule %s */\n", r->label);
        if (vlen > 0) fwrite(vbuf, 1, vlen, o);
        if (vbuf && strstr(vbuf, flbl))
            fprintf(o, "  %s: ;\n  }\n", flbl);
        else
            fputs("  }\n", o);
        free(vbuf);
        free(vt.v);
    }
    fputs("}\n\n", o);
}

/* ---- main entry point ---- */

static void read_binder_forms(BProg *P, const char *p, const char *source_name) {
    for (;;) {
        Sx *x = tb_sx_read(&p);
        if (!x) break;
        if (sx_head(x, "tcalc") || sx_head(x, "space") || sx_head(x, "step")) continue;
        if (sx_head(x, "native-binder")) {
            if (x->n != 2) die("tcalc-binder: malformed native-binder");
            free(P->binder_name);
            P->binder_name = xstrdup(sx_atom(x->v[1], "binder"));
            continue;
        }
        if (!sx_head(x, "transform")) {
            if (x->k != SX_LIST || x->n < 1 || x->v[0]->k != SX_SYM)
                die("tcalc-binder: malformed initial atom in %s", source_name);
            /* Pre-register symbols inside ground initial facts. */
            RVarTab ivt = {0};
            bool raw = (P->bvar_pred && sx_is_sym(x->v[0], P->bvar_pred));
            for (int k = 1; k < x->n; k++)
                check_term_binders(P, x->v[k], 0, false, raw, &ivt, "init-fact");
            if (ivt.len > 0) die("tcalc-binder: initial fact may not contain variables");
            free(ivt.v);
            VEC_PUSH(P->init_facts, P->ninit, P->icap, x);
            continue;
        }
        if (x->n < 4) die("tcalc-binder: malformed rule in %s", source_name);
        BRule r = {0};
        r.label = xstrdup(sx_atom(x->v[1], "transform label"));
        int tcap = 0, rcap = 0, ccap = 0, acap = 0, mcap = 0;
        for (int i = 2; i < x->n; i++) {
            Sx *cl = x->v[i];
            if (sx_head(cl, "take")) {
                for (int j = 1; j < cl->n; j++) VEC_PUSH(r.takes, r.ntakes, tcap, cl->v[j]);
            } else if (sx_head(cl, "read")) {
                for (int j = 1; j < cl->n; j++) VEC_PUSH(r.reads, r.nreads, rcap, cl->v[j]);
            } else if (sx_head(cl, "check")) {
                for (int j = 1; j < cl->n; j++) VEC_PUSH(r.checks, r.nchecks, ccap, cl->v[j]);
            } else if (sx_head(cl, "absent")) {
                for (int j = 1; j < cl->n; j++) VEC_PUSH(r.absents, r.nabsents, acap, cl->v[j]);
            } else if (sx_head(cl, "make")) {
                for (int j = 1; j < cl->n; j++) VEC_PUSH(r.makes, r.nmakes, mcap, cl->v[j]);
            } else {
                die("tcalc-binder rule %s: unsupported clause", r.label);
            }
        }
        VEC_PUSH(P->rules, P->nrules, P->rcap, r);
    }
}

/* A saturation round may replay any reachable rule. All of these rules
 * must read the same store and commit only their private returns. */
static void check_call_tables(const BProg *P) {
    bool *selected = xcalloc((size_t)P->nfuncs, sizeof *selected);
    int *pending = xcalloc((size_t)P->nfuncs, sizeof *pending);
    int count = 0;
    for (int i = 0; i < P->nfuncs; ++i) {
        const BFunc *f = &P->funcs[i];
        if (!f->nondet) continue;
        if (f->is_state || f->is_halt || f->is_dup_init || f->memo_bit >= 0)
            die("tcalc-binder: nondet mode %s needs a direct inference plan and its own table", f->ask);
        pending[count++] = i;
        selected[i] = true;
    }
    for (int pos = 0; pos < count; ++pos) {
        const BFunc *f = &P->funcs[pending[pos]];
        for (int i = 0; i < f->nrules; ++i) {
            const BRule *r = &P->rules[f->rules[i]];
            if (r->ntakes || (f->nondet && !r->premised))
                die("tcalc-binder rule %s: nondet calls require read-only inference", r->label);
            for (int j = 0; j < r->nmakes; ++j) {
                const char *pred = r->makes[j]->v[0]->s;
                if (!strcmp(pred, f->ans)) continue;
                int next = map_get(&P->func_ask_map, pred);
                if (next == pending[pos] && (f->is_state || f->is_halt || f->is_dup_init)) continue;
                if (next < 0 || !P->funcs[next].is_state || strcmp(P->funcs[next].ans, f->ans))
                    die("tcalc-binder rule %s: write %s under a nondet call", r->label, pred);
                if (!selected[next]) {
                    pending[count++] = next;
                    selected[next] = true;
                }
            }
            for (int j = 0; j < r->nreads; ++j) {
                int next = map_get(&P->func_ans_map, r->reads[j]->v[0]->s);
                if (next >= 0 && !selected[next]) {
                    pending[count++] = next;
                    selected[next] = true;
                }
            }
            if (!r->premised) continue;
            for (int j = 0; j < r->premised->ncalls; ++j) {
                const TcPremiseCall *call = &r->premised->calls[j];
                if (call->kind != TC_PREMISE_INVOKE && call->kind != TC_PREMISE_EACH) continue;
                int next = (int)(premise_function(P, call, r->label) - P->funcs);
                if (!selected[next]) {
                    pending[count++] = next;
                    selected[next] = true;
                }
            }
        }
    }
    free(pending);
    free(selected);
}

/* Collect the effects from the very same rule groups used by dispatch.
 * The sources are local maps, host relations, and the optional state
 * token. The worklist follows both private premises and legacy helpers. */
typedef struct {
    const BRule *rule;
    int function;
} BMemoUse;

typedef struct {
    bool *seen;
    int *pending;
    int *parent;
    int count;
    BMemoUse *sources;
    BMemoUse effect;
    const char *effect_predicate;
} BMemoWork;

static void memo_visit(BMemoWork *work, int caller, int function) {
    if (function < 0 || work->seen[function]) return;
    work->seen[function] = true;
    work->parent[function] = caller;
    work->pending[work->count++] = function;
}

static void memo_use(BMemoWork *work, int source, const BRule *rule, int caller) {
    if (!work->sources[source].rule) work->sources[source] = (BMemoUse){rule, caller};
}

static void memo_rule_reads(BProg *P, const BFunc *owner, const BRule *r,
                            BMemoWork *work) {
    int caller = (int)(owner - P->funcs);
    if (r->ntakes) {
        work->effect = (BMemoUse){r, caller};
        work->effect_predicate = r->takes[0]->v[0]->s;
        return;
    }
    int head = r->premised ? -1 : find_head_read(r, owner);
    for (int i = 0; i < r->nreads; ++i) {
        if (i == head) continue;
        const Sx *atom = r->reads[i];
        const char *pred = atom->v[0]->s;
        int map = map_get(&P->map_by_pred, pred);
        int host = map_get(&P->hrel_by_pred, pred);
        int callee = map_get(&P->func_ans_map, pred);
        bool state_read = P->state_notin_pred && !strcmp(pred, P->state_notin_pred) && atom->n == 3;
        if (state_read)
            memo_use(work, P->nmaps + P->nhrels, r, caller);
        if (bp_is_static_fact_pred(P, pred, atom->n - 1) ||
            (P->bvar_pred && !strcmp(pred, P->bvar_pred) && atom->n == 2)) continue;
        else if (map >= 0) memo_use(work, map, r, caller);
        else if (host >= 0) memo_use(work, P->nmaps + host, r, caller);
        else if (callee >= 0) memo_visit(work, caller, callee);
        else if (!state_read)
            die("tcalc-binder: memo path through %s has an untracked read of %s in %s",
                owner->ask, pred, r->label);
    }
    for (int i = 0; i < r->nabsents; ++i) {
        int map = map_get(&P->map_by_pred, r->absents[i]->v[0]->s);
        if (map < 0) die("tcalc-binder: invalid absence premise in %s", r->label);
        memo_use(work, map, r, caller);
    }
    if (r->premised)
        for (int i = 0; i < r->premised->ncalls; ++i) {
            const TcPremiseCall *call = &r->premised->calls[i];
            int provider = each_provider(P, call);
            if (provider >= 0) memo_use(work, P->nmaps + provider, r, caller);
            if (call->kind == TC_PREMISE_INVOKE || call->kind == TC_PREMISE_EACH)
                memo_visit(work, caller, (int)(premise_function(P, call, r->label) - P->funcs));
        }

    int transfer;
    int result = function_return(P, owner, r, &transfer);
    memo_visit(work, caller, transfer);
    for (int i = 0; i < r->nmakes; ++i) {
        const char *pred = r->makes[i]->v[0]->s;
        if (i == result || bp_is_ignored_make(P, pred) ||
            (P->bvar_pred && !strcmp(pred, P->bvar_pred)) ||
            (P->state_tok_pred && !strcmp(pred, P->state_tok_pred))) continue;
        int next = map_get(&P->func_ask_map, pred);
        if (next >= 0 && !P->funcs[next].is_state) continue;
        work->effect = (BMemoUse){r, caller};
        work->effect_predicate = pred;
        return;
    }
}

static void memo_diagnostic(const BProg *P, BMemoWork *work, const char *request,
                            const char *reason, const char *source, BMemoUse use) {
    int length = 0;
    for (int i = use.function; i >= 0; i = work->parent[i]) work->pending[length++] = i;
    fprintf(stderr, "rulec: memo %s: %s %s in %s (",
            request, reason, source, use.rule->label);
    for (int i = length; i > 0; --i)
        fprintf(stderr, "%s%s", i == length ? "" : " -> ", P->funcs[work->pending[i - 1]].ask);
    fputs(")\n", stderr);
}

static int check_memo_sources(BProg *P) {
    int state = P->nmaps + P->nhrels;
    int accepted = 0;
    for (int i = 0; i < P->nfuncs; ++i) {
        BFunc *f = &P->funcs[i];
        if (f->memo_bit < 0) continue;
        if (f->in_arity < 1 || f->in_arity > 4)
            die("tcalc-binder: memo %s arity %d must be 1..4", f->ask, f->in_arity);
        BMemoWork work = {
            .seen = xcalloc((size_t)P->nfuncs, sizeof(*work.seen)),
            .pending = xcalloc((size_t)P->nfuncs, sizeof(*work.pending)),
            .parent = xcalloc((size_t)P->nfuncs, sizeof(*work.parent)),
            .sources = xcalloc((size_t)state + 1, sizeof(*work.sources)),
        };
        memo_visit(&work, -1, i);
        for (int cursor = 0; cursor < work.count && !work.effect.rule; ++cursor) {
            const BFunc *callee = &P->funcs[work.pending[cursor]];
            f->memo_reaches_nondet |= callee->nondet;
            for (int r = 0; r < callee->nrules && !work.effect.rule; ++r)
                memo_rule_reads(P, callee, &P->rules[callee->rules[r]], &work);
        }

        if (work.effect.rule) {
            memo_diagnostic(P, &work, f->ask, "declined write to", work.effect_predicate, work.effect);
            f->memo_declined = true;
        }

        if (!f->memo_declined) {
            f->memo_reads = xcalloc((size_t)state + 1, sizeof(*f->memo_reads));
            for (int j = 0; j <= state; ++j) {
                if (!work.sources[j].rule) continue;
                const char *source = j < P->nmaps ? P->maps[j].pred :
                    j < state ? P->hrels[j - P->nmaps].pred : P->state_notin_pred;
                if (!f->memo_epoch) {
                    memo_diagnostic(P, &work, f->ask, "declined pure read of", source, work.sources[j]);
                    f->memo_declined = true;
                    break;
                }
                f->memo_reads[j] = true;
                if (j < P->nmaps) ++f->memo_versions;
                else if (j < state) {
                    memo_diagnostic(P, &work, f->ask, "requires a versioned host read of", source, work.sources[j]);
                    P->hrels[j - P->nmaps].memo_read = true;
                    f->memo_versions += 2;
                } else f->memo_versions += P->state_tok_arity;
            }
        }
        if (!f->memo_declined) ++accepted;
        else {
            free(f->memo_reads);
            f->memo_reads = NULL;
        }
        free(work.sources);
        free(work.parent);
        free(work.pending);
        free(work.seen);
    }
    return accepted;
}

static void emit_host_pointer(FILE *o, const BHostRel *host, const char *field_prefix, const char *id) {
    fprintf(o, "  %s (*%s%s)(void *ud", host->outputs ? "TbTerm" : "bool", field_prefix, id);
    for (int i = 0; i < host->arity - host->outputs; ++i) fprintf(o, ", TbTerm a%d", i);
    fputs(");\n", o);
}

static bool memo_reads_host(const BProg *P, const BFunc *f) {
    for (int i = 0; i < P->nhrels; ++i)
        if (f->memo_reads[P->nmaps + i]) return true;
    return false;
}

static bool memo_observes_maps(const BProg *P, const BFunc *f) {
    if (!P->checked_admissions || !f->memo_versions) return false;
    for (int i = 0; i < P->nmaps; ++i)
        if (f->memo_reads[i]) return true;
    return false;
}

static void emit_memo_versions(FILE *o, const BProg *P, const BFunc *f, const char *fid) {
    fprintf(o, "static bool %smemo_versions_%s(const %sCtx *ctx, uint64_t *versions) {\n",
            P->prefix, fid, P->prefix);
    int at = 0;
    for (int i = 0; i < P->nmaps; ++i) {
        if (!f->memo_reads[i]) continue;
        fprintf(o, "  versions[%d] = ctx->", at++);
        emit_map_field(o, P->maps[i].pred);
        fputs(".revision;\n", o);
    }
    for (int i = 0; i < P->nhrels; ++i) {
        if (!f->memo_reads[P->nmaps + i]) continue;
        char id[96];
        tb_cident(id, sizeof id, P->hrels[i].pred);
        fprintf(o, "  if (!ctx->rel_%s || ctx->rel_%s != ctx->read_rel_%s ||\n"
                   "      !tb_memo_read_versions(&ctx->read_source_%s, ctx->host_ud, &versions[%d])) return false;\n",
                id, id, id, id, at);
        at += 2;
    }
    if (f->memo_reads[P->nmaps + P->nhrels])
        for (int i = 0; i < P->state_tok_arity; ++i) {
            if (P->state_slot_is_set[i])
                fprintf(o, "  versions[%d] = ctx->state_set_%d.revision;\n", at++, i);
            else if (P->checked_admissions)
                fprintf(o, "  versions[%d] = ctx->state_revision[%d];\n", at++, i);
            else fprintf(o, "  versions[%d] = ctx->state_slot_%d;\n", at++, i);
        }
    fputs("  return true;\n}\n\n", o);
}

static const char *binder_result_type(const BFunc *f) {
    if (f->nondet) return "TbList";
    return f->out_arity ? "TbTerm" : "bool";
}

static void retained_read(BProg *P, int index) {
    BHostRel *rel = &P->hrels[index];
    if (!rel->retained_read) rel->retained_read = ++P->retained_reads;
}

static bool retained_body_eligible(const BProg *P, const BFunc *f) {
    if (f->nask || f->is_state || f->is_dup_init || f->is_halt || f->self_tail ||
        (!f->nondet && (f->memo_bit >= 0 || f->assumed)))
        return false;
    for (int i = 0; i < f->nrules; ++i) {
        const BRule *r = &P->rules[f->rules[i]];
        if (!r->premised || r->ntakes || r->nmakes || r->nabsents || r->nguard_asks)
            return false;
        for (int j = 0; j < r->nreads; ++j) {
            const Sx *read = r->reads[j];
            const char *pred = read->v[0]->s;
            /* Store reads take precedence when emitting the body. A
             * same-named host declaration cannot license them here. */
            if (map_get(&P->hrel_by_pred, pred) < 0 || map_get(&P->map_by_pred, pred) >= 0 ||
                (P->state_notin_pred && read->n == 3 && !strcmp(pred, P->state_notin_pred))) return false;
        }
    }
    return true;
}

static bool retained_calls_eligible(const BProg *P, const BFunc *f, bool *leaf) {
    *leaf = true;
    for (int i = 0; i < f->nrules; ++i) {
        const BRule *r = &P->rules[f->rules[i]];
        if (r->nreads) *leaf = false;
        for (int j = 0; j < r->premised->ncalls; ++j) {
            const TcPremiseCall *call = &r->premised->calls[j];
            if (call->kind != TC_PREMISE_EACH && call->kind != TC_PREMISE_INVOKE) continue;
            *leaf = false;
            const BFunc *callee = premise_function(P, call, r->label);
            if (!callee->nondet && callee->retained_call < RETAINED_LEAF) return false;
        }
    }
    return true;
}

/* A table call subscribes without growing the stack. Synchronous calls
 * use continuation frames, and the driver charges entry to each frame.
 * Retain recursive groups whose bodies and callees all have a resumable
 * implementation. Propagate unsupported callees until the set is closed. */
static bool retained_table_admitted(BProg *P) {
    if (!P->has_nondet) return false;
    for (int i = 0; i < P->nfuncs; ++i) {
        BFunc *f = &P->funcs[i];
        bool eligible = retained_body_eligible(P, f);
        if (f->nondet) {
            if (!eligible) return false;
        } else if (eligible) f->retained_call = RETAINED_FRAME;
    }
    bool changed;
    do {
        changed = false;
        for (int i = 0; i < P->nfuncs; ++i) {
            BFunc *f = &P->funcs[i];
            bool leaf;
            if (f->retained_call != RETAINED_FRAME) continue;
            if (!retained_calls_eligible(P, f, &leaf)) {
                f->retained_call = RETAINED_UNSUPPORTED;
                changed = true;
            } else if (leaf) f->retained_call = RETAINED_LEAF;
        }
    } while (changed);
    for (int i = 0; i < P->nfuncs; ++i) {
        bool leaf;
        if (P->funcs[i].nondet && !retained_calls_eligible(P, &P->funcs[i], &leaf))
            return false;
    }

    /* Capture the actual host sources in every reachable retained body. */
    int *pending = xcalloc((size_t)P->nfuncs, sizeof(*pending));
    int count = 0;
    for (int i = 0; i < P->nfuncs; ++i) {
        if (P->funcs[i].nondet) {
            P->funcs[i].retained_reachable = true;
            pending[count++] = i;
        }
    }
    for (int i = 0; i < count; ++i) {
        const BFunc *f = &P->funcs[pending[i]];
        if (f->retained_call == RETAINED_FRAME) P->has_retained_frames = true;
        for (int j = 0; j < f->nrules; ++j) {
            const BRule *r = &P->rules[f->rules[j]];
            for (int k = 0; k < r->nreads; ++k)
                retained_read(P, map_get(&P->hrel_by_pred, r->reads[k]->v[0]->s));
            for (int k = 0; k < r->premised->ncalls; ++k) {
                const TcPremiseCall *call = &r->premised->calls[k];
                int provider = each_provider(P, call);
                if (provider >= 0) retained_read(P, provider);
                if (call->kind != TC_PREMISE_EACH && call->kind != TC_PREMISE_INVOKE) continue;
                const BFunc *callee = premise_function(P, call, r->label);
                if (!callee->retained_reachable && callee->retained_call == RETAINED_FRAME) {
                    int index = (int)(callee - P->funcs);
                    P->funcs[index].retained_reachable = true;
                    pending[count++] = index;
                }
            }
        }
    }
    free(pending);
    return true;
}

static void emit_call_body(FILE *o, BProg *P, const BFunc *f, int index, bool retained) {
    const bool child = !f->nondet;
    fprintf(o, "static void %s%s_%d(%sCtx *ctx, %s%s) {\n",
            P->prefix, retained ? "resume" : "derive", index, P->prefix,
            child ? "TbCallFrame *frame" : "TbCallEntry *entry", retained ? ", TbCallRun *run" : "");
    fputs(child ? "  (void)ctx; (void)frame;\n" : "  (void)ctx; (void)entry;\n", o);
    if (retained && !child) fputs("  TbCallFrame *frame = &run->frame;\n  (void)frame;\n", o);
    if (f->assumed)
        fprintf(o, "  %stb_context_answers(&ctx->S, ctx->calls, entry, %du);\n",
                retained ? "if (!frame->stage) " : "", f->assumption_offset);
    for (int a = 0; a < f->in_arity; ++a)
        fprintf(o, "  TbTerm a%d = %s->inputs[%d]; (void)a%d;\n", a, child ? "frame" : "entry", a, a);
    P->emit_retained = retained;
    emit_dispatch(o, P, f, f->rules, f->nrules, 0, "  ");
    P->emit_retained = false;
    if (child) fputs("  tb_call_run_return(run, TB_NONE);\n", o);
    fputs("}\n\n", o);
}

static void emit_table_driver(FILE *o, BProg *P) {
    const char *prefix = P->prefix;
    fprintf(o, "static TbList %squery(%sCtx *ctx, uint32_t mode, uint32_t arity, const TbTerm *args) {\n",
            prefix, prefix);
    fprintf(o, "  TbTerm context = %s;\n", P->has_contexts ? "ctx->context" : "TB_NONE");
    fputs("  if (ctx->calls) {\n"
          "    TbCallEntry *entry = tb_call_request(ctx->calls, mode, arity, args, context);\n"
          "    return tb_list_copy(&entry->answers);\n"
          "  }\n"
          "  TbCallTable table = {0};\n"
          "  ctx->calls = &table;\n"
          "  TbCallEntry *root = tb_call_request(&table, mode, arity, args, context);\n"
          "  TbCallEntry *entry;\n"
          "  while (!ctx->S.exhausted && (entry = tb_call_poll(&table))) {\n"
          "    if (!tb_work_tick(&ctx->S)) break;\n"
          "    table.active = entry;\n", o);
    if (P->has_contexts) fputs("    ctx->context = entry->context;\n", o);
    fputs("    switch (entry->mode) {\n", o);
    for (int i = 0; i < P->nfuncs; ++i)
        if (P->funcs[i].nondet) fprintf(o, "    case %d: %sderive_%d(ctx, entry); break;\n", i, prefix, i);
    fputs("    }\n"
          "  }\n"
          "  ctx->calls = NULL;\n", o);
    if (P->has_contexts) fputs("  ctx->context = context;\n", o);
    fputs("  return tb_call_finish(&table, root);\n"
          "}\n\n", o);
    for (int i = 0; i < P->nfuncs; ++i) {
        const BFunc *f = &P->funcs[i];
        if (!f->nondet) continue;
        fprintf(o, "%sTbList ", f->exported ? "" : "TB_FN ");
        emit_fn_name(o, P, f->ask);
        fprintf(o, "(%sCtx *ctx", prefix);
        for (int a = 0; a < f->in_arity; ++a) fprintf(o, ", TbTerm a%d", a);
        fprintf(o, ") {\n  return %squery(ctx, %du, %du, ", prefix, i, f->in_arity);
        if (f->in_arity) {
            fputs("(TbTerm[]){", o);
            for (int a = 0; a < f->in_arity; ++a) fprintf(o, "%sa%d", a ? ", " : "", a);
            fputs("}", o);
        } else fputs("NULL", o);
        fputs(");\n}\n\n", o);
    }
}

static void emit_retained_entry(FILE *o, const BProg *P, const BFunc *f) {
    char name[96];
    tb_cident(name, sizeof name, f->ask);
    fprintf(o, "bool %sstart_%s(%sCtx *ctx, TbCallRun *run", P->prefix, name, P->prefix);
    for (int i = 0; i < f->in_arity; ++i) fprintf(o, ", TbTerm a%d", i);
    fputc(')', o);
}

static void emit_host_source_case(FILE *o, const BHostRel *host, unsigned source) {
    char name[96];
    tb_cident(name, sizeof name, host->pred);
    fprintf(o, "  case %du: return ctx->rel_%s && ctx->rel_%s == ctx->read_rel_%s &&\n"
               "    tb_memo_read_versions(&ctx->read_source_%s, ctx->host_ud, versions);\n",
            source, name, name, name, name);
}

static void emit_retained_driver(FILE *o, const BProg *P) {
    const char *prefix = P->prefix;
    if (P->retained_reads) {
        fprintf(o, "static bool %sread_versions(const void *opaque, uint32_t source, uint64_t versions[2]) {\n"
                   "  const %sCtx *ctx = opaque;\n  switch (source) {\n", prefix, prefix);
        for (int i = 0; i < P->nhrels; ++i) {
            const BHostRel *host = &P->hrels[i];
            if (!host->retained_read) continue;
            emit_host_source_case(o, host, (unsigned)(host->retained_read - 1));
        }
        fputs("  default: return false;\n  }\n}\n\n", o);
    }
    fprintf(o, "TbCallRunStatus %sadvance(%sCtx *ctx, TbCallRun *run) {\n", prefix, prefix);
    fprintf(o, "  if (run->owner != &ctx->S || ctx->calls%s) return TB_CALL_RUN_INVALID;\n",
            P->checked_admissions ? " || ctx->read_cut" : "");
    fputs("  if (run->failure) return run->failure;\n"
          "  if (!run->root) return TB_CALL_RUN_INVALID;\n"
          "  if (!tb_call_run_current(run)) return run->failure;\n"
          "  ctx->calls = &run->table;\n", o);
    if (P->has_contexts) fputs("  TbTerm saved_context = ctx->context;\n", o);
    fputs("  while (!ctx->S.exhausted) {\n", o);
    if (P->has_retained_frames) {
        fputs("    if (run->call_depth) {\n"
              "      TbCallFrame *frame = tb_call_run_frame(run);\n"
              "      if (!frame->entered) {\n"
              "        if (!tb_work_tick(&ctx->S)) break;\n"
              "        frame->entered = true;\n"
              "      }\n", o);
        if (P->has_contexts) fputs("      ctx->context = frame->context;\n", o);
        fputs("      switch (frame->mode) {\n", o);
        for (int i = 0; i < P->nfuncs; ++i) {
            const BFunc *f = &P->funcs[i];
            if (f->retained_reachable && f->retained_call == RETAINED_FRAME)
                fprintf(o, "      case %d: %sresume_%d(ctx, frame, run); break;\n", i, prefix, i);
        }
        fputs("      default: run->failure = TB_CALL_RUN_UNAVAILABLE; break;\n"
              "      }\n"
              "      if (run->failure) break;\n"
              "      continue;\n"
              "    }\n", o);
    }
    fputs("    if (!run->table.active) {\n"
          "      if (!run->table.first || !tb_work_tick(&ctx->S)) break;\n"
          "      run->table.active = tb_call_poll(&run->table);\n"
          "    }\n"
          "    TbCallEntry *entry = run->table.active;\n", o);
    if (P->has_contexts) fputs("    ctx->context = entry->context;\n", o);
    fputs("    switch (entry->mode) {\n", o);
    for (int i = 0; i < P->nfuncs; ++i)
        if (P->funcs[i].nondet)
            fprintf(o, "    case %d: %sresume_%d(ctx, entry, run); break;\n", i, prefix, i);
    fputs("    }\n"
          "    if (run->failure) break;\n", o);
    if (P->has_retained_frames) fputs("    if (run->call_depth) continue;\n", o);
    fputs("    if (run->frame.stage) break;\n"
          "    run->table.active = NULL;\n"
          "  }\n"
          "  ctx->calls = NULL;\n", o);
    if (P->has_contexts) fputs("  ctx->context = saved_context;\n", o);
    fputs("  if (!tb_call_run_current(run)) return run->failure;\n"
          "  return run->table.active || run->table.first ? TB_CALL_RUN_PENDING : TB_CALL_RUN_DONE;\n}\n\n", o);
    for (int i = 0; i < P->nfuncs; ++i) {
        const BFunc *f = &P->funcs[i];
        if (!f->exported || !f->nondet) continue;
        emit_retained_entry(o, P, f);
        fprintf(o, " {\n  return !ctx->calls%s && tb_call_run_start(run, &ctx->S, %du, %du, ",
                P->checked_admissions ? " && !ctx->read_cut" : "", i, f->in_arity);
        if (f->in_arity) {
            fputs("(const TbTerm[]){", o);
            for (int a = 0; a < f->in_arity; ++a) fprintf(o, "%sa%d", a ? ", " : "", a);
            fputc('}', o);
        } else fputs("NULL", o);
        fprintf(o, ", %s, ", P->has_contexts ? "ctx->context" : "TB_NONE");
        if (P->retained_reads)
            fprintf(o, "(TbCallSources){ctx, %sread_versions, %du}", prefix, P->retained_reads);
        else fputs("(TbCallSources){0}", o);
        fputs(");\n}\n\n", o);
    }
}

static void emit_admission_authority(FILE *o, const BProg *P) {
    const char *prefix = P->prefix;
    fprintf(o, "static bool %sadmission_versions(const void *opaque, uint32_t source, uint64_t versions[2]) {\n"
               "  const %sCtx *ctx = opaque;\n  (void)ctx; (void)versions;\n  switch (source) {\n", prefix, prefix);
    for (int i = 0; i < P->nmaps; ++i) {
        fprintf(o, "  case %du: versions[0] = 0; versions[1] = ctx->", (unsigned)i);
        emit_map_field(o, P->maps[i].pred);
        fputs(".revision; return true;\n", o);
    }
    for (int i = 0; i < P->nhrels; ++i)
        emit_host_source_case(o, &P->hrels[i], (unsigned)(P->nmaps + i));
    for (int i = 0; i < P->nrelmaps; ++i) {
        fprintf(o, "  case %du: versions[0] = 0; versions[1] = ctx->", (unsigned)admission_rel_source(P, i));
        emit_rel_field(o, P->relmaps[i]);
        fputs(".revision; return true;\n", o);
    }
    for (int i = 0; i < P->state_tok_arity; ++i) {
        fprintf(o, "  case %du: ", (unsigned)admission_state_source(P, i));
        if (P->state_slot_is_set[i])
            fprintf(o, "versions[0] = 0; versions[1] = ctx->state_set_%d.revision; return true;\n", i);
        else fprintf(o, "versions[0] = ctx->state_revision[%d]; versions[1] = ctx->state_slot_%d; return true;\n", i, i);
    }
    fputs("  default: return false;\n  }\n}\n\n", o);

    fprintf(o, "static TbCallSources %sadmission_sources(%sCtx *ctx) {\n"
               "  return (TbCallSources){ctx, %sadmission_versions, %du};\n}\n\n",
            prefix, prefix, prefix, (unsigned)admission_sources(P));
    fprintf(o, "TbAdmissionStatus %spublish_cut(%sCtx *ctx, TbReadCut *receipt) {\n"
               "  if (!ctx || ctx->read_cut%s%s) return TB_ADMISSION_UNAVAILABLE;\n"
               "  if (ctx->admission_generation && ctx->S.ap_canon != %sap_canon) return TB_ADMISSION_UNAVAILABLE;\n"
               "  return tb_read_cut_publish(receipt, %sadmission_sources(ctx), ctx->admission_generation);\n}\n\n",
            prefix, prefix, P->has_nondet ? " || ctx->calls" : "",
            P->has_contexts ? " || ctx->context != TB_NONE" : "", prefix, prefix);

    fprintf(o, "const char *%sadmission_source(uint32_t source) {\n  switch (source) {\n", prefix);
    for (int i = 0; i < admission_state_source(P, 0); ++i) {
        const char *name = i < P->nmaps ? P->maps[i].pred :
            i < P->nmaps + P->nhrels ? P->hrels[i - P->nmaps].pred : P->relmaps[i - admission_rel_source(P, 0)];
        fprintf(o, "  case %du: return ", (unsigned)i);
        fput_cstring(o, name);
        fputs(";\n", o);
    }
    for (int i = 0; i < P->state_tok_arity; ++i) {
        fprintf(o, "  case %du: return ", (unsigned)admission_state_source(P, i));
        fput_cstring(o, P->state_tok_pred);
        fprintf(o, " \"/%d\";\n", i);
    }
    fputs("  default: return NULL;\n  }\n}\n\n", o);

    if (P->state_tok_arity) {
        fprintf(o, "bool %sadmission_set_state(%sCtx *ctx, uint32_t slot, TbTerm word) {\n"
                   "  if (!tb_is_closed(&ctx->S, word)) return false;\n  switch (slot) {\n", prefix, prefix);
        for (int i = 0; i < P->state_tok_arity; ++i)
            if (!P->state_slot_is_set[i])
                fprintf(o, "  case %du: ctx->state_slot_%d = word; tb_revision_advance(&ctx->state_revision[%d]); return true;\n",
                        (unsigned)i, i, i);
        fputs("  default: return false;\n  }\n}\n\n", o);
    }
}

static void emit_binder_program(BProg P, const char *const *inputs, int ninputs, bool direct,
                                const char *emit_c_path, const char *emit_h_path,
                                const char *binder_rt_inc) {
    P.checked_admissions = P.checked_admissions && P.nacts != 0;
    if (!P.checked_admissions) P.strategy_frames = NULL;
    for (int i = 0; i < P.nfuncs; i++) {
        BFunc *func = &P.funcs[i];
        if (!func->is_state) continue;
        int owner = map_get(&P.func_ans_map, func->ans);
        if (owner >= 0 && P.funcs[owner].out_arity > 1)
            die("tcalc-binder: explicit continuation %s for %s requires a single-result protocol",
                func->ask, func->ans);
    }

    /* Identify raw binder-traversal predicates (those defined by reading @text or bvar-pred). */
    for (int i = 0; i < P.nrules; i++) {
        const BRule *r = &P.rules[i];
        if (!rule_allows_raw_bvar(&P, r)) continue;
        if (r->nreads > 0 && r->reads[0]->k == SX_LIST && r->reads[0]->n >= 1 && r->reads[0]->v[0]->k == SX_SYM)
            bp_mark_raw_pred(&P, r->reads[0]->v[0]->s);
        for (int j = 0; j < r->nmakes; j++) {
            Sx *m = r->makes[j];
            if (m->k == SX_LIST && m->n >= 1 && m->v[0]->k == SX_SYM &&
                map_get(&P.func_ans_map, m->v[0]->s) >= 0)
                bp_mark_raw_pred(&P, m->v[0]->s);
        }
    }

    /* Pass 1: run strict static binder soundness check on EVERY input rule immediately. */
    for (int i = 0; i < P.nrules; i++) {
        BRule *r = &P.rules[i];
        bool raw_ok = rule_allows_raw_bvar(&P, r);
        RVarTab vt = {0};
        if (r->premised && r->premised->conclusion.predicate) {
            const TcPremiseCall *head = &r->premised->conclusion;
            (void)premise_function(&P, head, r->label);
            for (int j = 0; j < head->ninputs; j++)
                check_term_binders(&P, head->inputs[j], 0, true, raw_ok, &vt, r->label);
            for (int j = 0; j < head->noutputs; j++)
                check_term_binders(&P, head->outputs[j], 0, false, raw_ok, &vt, r->label);
        }
        check_premise_calls(&P, r, raw_ok, &vt);
        for (int j = 0; j < r->ntakes; j++) {
            bool t_raw = atom_allows_raw_bvar(&P, r->takes[j], raw_ok);
            for (int k = 1; k < r->takes[j]->n; k++)
                check_term_binders(&P, r->takes[j]->v[k], 0, true, t_raw, &vt, r->label);
        }
        for (int j = 0; j < r->nreads; j++) {
            Sx *a = r->reads[j];
            check_result_arity(&P, r, a);
            int fi = map_get(&P.func_ans_map, a->v[0]->s);
            int hi = map_get(&P.hrel_by_pred, a->v[0]->s);
            bool a_raw = atom_allows_raw_bvar(&P, a, raw_ok);
            for (int k = 1; k < a->n; k++) {
                bool is_pat = true;
                if (fi >= 0 && j > 0) {
                    is_pat = is_output_slot(&P.funcs[fi], k);
                } else if (hi >= 0 && P.hrels[hi].outputs) {
                    is_pat = host_output_slot(&P, a->v[0]->s, k);
                }
                check_term_binders(&P, a->v[k], 0, is_pat, a_raw, &vt, r->label);
            }
        }
        for (int j = 0; j < r->nchecks; j++)
            check_guard_binders(&P, r->checks[j], raw_ok, &vt, r->label);
        for (int j = 0; j < r->nabsents; j++)
            check_absent_binders(&P, r->absents[j], raw_ok, &vt, r->label);
        for (int j = 0; j < r->nmakes; j++) {
            check_result_arity(&P, r, r->makes[j]);
            bool m_raw = atom_allows_raw_bvar(&P, r->makes[j], raw_ok);
            for (int k = 1; k < r->makes[j]->n; k++)
                check_term_binders(&P, r->makes[j]->v[k], 0, false, m_raw, &vt, r->label);
        }
        free(vt.v);
    }

    /* Pass 2: classify every rule into its owning handler/function/ask-witness. */
    int n_active_func_rules = 0, n_ask_witnesses = 0, n_other_rules = 0;
    for (int i = 0; i < P.nrules; i++) {
        BRule *r = &P.rules[i];
        if (bp_is_ignored_rule(&P, r->label)) { r->accounted = true; n_other_rules++; continue; }
        if (r->premised && r->premised->conclusion.predicate) {
            const BFunc *f = premise_function(&P, &r->premised->conclusion, r->label);
            BFunc *owner = &P.funcs[f - P.funcs];
            VEC_PUSH(owner->rules, owner->nrules, owner->rcap, i);
            r->accounted = true;
            n_active_func_rules++;
            continue;
        }

        /* Closure rules (e.g. dep/ax-step, dep/hole-step). */
        bool is_cl = false;
        for (int c = 0; c < P.nclosures; c++) {
            if (!strcmp(P.closures[c].pred, r->label)) {
                r->accounted = true; is_cl = true; n_other_rules++; break;
            }
        }
        if (is_cl) continue;

        /* Action rules (sequential admission transitions reading an action command). */
        int act_i = -1;
        for (int j = 0; j < r->nreads; j++) {
            int ai = map_get(&P.act_by_pred, r->reads[j]->v[0]->s);
            if (ai >= 0) { act_i = ai; break; }
        }
        if (act_i >= 0) {
            bool is_commit = (r->ntakes > 0 || r->premised);
            if (!is_commit) {
                for (int j = 0; j < r->nmakes; j++) {
                    const char *mp = r->makes[j]->v[0]->s;
                    if (map_get(&P.map_by_pred, mp) >= 0 || map_get(&P.relmap_by_pred, mp) >= 0 ||
                        map_get(&P.fwd_by_pred, mp) >= 0 || map_get(&P.col_by_pred, mp) >= 0) {
                        is_commit = true;
                        break;
                    }
                }
            }
            if (is_commit) {
                if (P.acts[act_i].ok_rule >= 0)
                    die("tcalc-binder: duplicate commit rule for action %s", P.acts[act_i].pred);
                P.acts[act_i].ok_rule = i;
                n_other_rules++;
            } else {
                VEC_PUSH(P.acts[act_i].ask_rules, P.acts[act_i].nask, P.acts[act_i].acap, i);
                n_ask_witnesses++;
            }
            r->accounted = true;
            continue;
        }
        if (r->premised) die("tcalc-paper rule %s: admission requires a command read", r->label);

        if (r->nreads == 0) die("tcalc-binder rule %s: empty read clause", r->label);
        const char *h0 = r->reads[0]->v[0]->s;

        /* Forward trigger rules (e.g. Unfold on holds). */
        int fwi = map_get(&P.fwd_by_pred, h0);
        if (fwi >= 0) {
            VEC_PUSH(P.fwds[fwi].rules, P.fwds[fwi].nrules, P.fwds[fwi].rcap, i);
            r->accounted = true; n_other_rules++;
            continue;
        }

        /* Collector rules (e.g. pf-collect). */
        int cli = map_get(&P.col_by_pred, h0);
        if (cli >= 0) {
            VEC_PUSH(P.cols[cli].rules, P.cols[cli].nrules, P.cols[cli].rcap, i);
            r->accounted = true; n_other_rules++;
            continue;
        }

        /* Function / continuation-state rule. */
        int fi = map_get(&P.func_ask_map, h0);
        if (fi < 0) {
            for (int j = 1; j < r->nreads; j++) {
                fi = map_get(&P.func_ask_map, r->reads[j]->v[0]->s);
                if (fi >= 0) break;
            }
        }
        if (fi < 0) die("tcalc-binder rule %s: unclassified head predicate %s", r->label, h0);

        BFunc *F = &P.funcs[fi];
        bool allow_self_step = F->is_state || F->is_halt || F->is_dup_init;
        bool produces_ret_or_state = false;
        for (int m = 0; m < r->nmakes; m++) {
            const char *mp = r->makes[m]->v[0]->s;
            if (!strcmp(mp, F->ans) && !F->is_halt) {
                if (F->out_arity > 1) {
                    Sx *head = NULL;
                    for (int j = 0; j < r->nreads; j++)
                        if (r->reads[j]->n == F->in_arity + 1 && sx_is_sym(r->reads[j]->v[0], F->ask)) {
                            head = r->reads[j];
                            break;
                        }
                    if (!head) die("tcalc-binder rule %s: missing demand for %s", r->label, F->ans);
                    for (int k = 1; k <= F->in_arity; k++)
                        if (!tb_sx_eq(head->v[k], r->makes[m]->v[k]))
                            die("tcalc-binder rule %s: return changes input %d of %s", r->label, k, F->ans);
                }
                produces_ret_or_state = true;
                break;
            }
            int tfi = map_get(&P.func_ask_map, mp);
            if (tfi >= 0 && ((tfi == fi && allow_self_step) ||
                             (P.funcs[tfi].is_state && !strcmp(P.funcs[tfi].ans, F->ans)))) {
                produces_ret_or_state = true;
                if (tfi == fi) F->self_tail = true;
                break;
            }
        }
        if (produces_ret_or_state) {
            VEC_PUSH(F->rules, F->nrules, F->rcap, i);
            n_active_func_rules++;
        } else {
            /* Verify every make atom is a pure demand-spawn for a declared function. */
            for (int m = 0; m < r->nmakes; m++) {
                const char *mp = r->makes[m]->v[0]->s;
                int dfi = map_get(&P.func_ask_map, mp);
                if (dfi < 0 || P.funcs[dfi].is_state)
                    die("tcalc-binder rule %s: non-returning rule makes non-demand (%s ...)", r->label, mp);
            }
            VEC_PUSH(F->ask_rules, F->nask, F->acap, i);
            n_ask_witnesses++;
        }
        r->accounted = true;
    }

    for (int i = 0; i < P.nrules; i++)
        if (!P.rules[i].accounted) die("tcalc-binder: orphan rule %s", P.rules[i].label);
    if (P.has_nondet) check_call_tables(&P);
    const bool retained = direct && retained_table_admitted(&P);

    /* Detect ret rules whose head pattern is all-variables while the matching ask rules
     * spawning its first call premise carry narrower head patterns/checks (e.g. pfc/elim-ret). */
    for (int fi = 0; fi < P.nfuncs; fi++) {
        BFunc *F = &P.funcs[fi];
        if (F->nrules < 2 || F->nask == 0) continue;
        for (int ri = 0; ri < F->nrules; ri++) {
            BRule *r = &P.rules[F->rules[ri]];
            if (r->premised || r->nreads < 2 || r->nchecks > 0) continue;
            Sx *hd = r->reads[0];
            bool all_vars = true;
            for (int a = 0; a < F->in_arity; a++)
                if (!tb_is_var(hd->v[1 + a])) { all_vars = false; break; }
            if (!all_vars) continue;
            /* Collect ask rules that spawn r->reads[1]'s function predicate with narrower pattern/check. */
            int pfi = map_get(&P.func_ans_map, r->reads[1]->v[0]->s);
            if (pfi < 0) continue;
            const char *want_ask = P.funcs[pfi].ask;
            int gcap = 0;
            bool has_unrestricted = false;
            for (int ai = 0; ai < F->nask; ai++) {
                const BRule *ar = &P.rules[F->ask_rules[ai]];
                if (ar->nreads != 1) continue;
                bool spawns = false;
                for (int m = 0; m < ar->nmakes; m++)
                    if (sx_is_sym(ar->makes[m]->v[0], want_ask)) { spawns = true; break; }
                if (!spawns) continue;
                bool narrow = ar->nchecks > 0;
                for (int a = 0; a < F->in_arity && !narrow; a++)
                    if (!tb_is_var(ar->reads[0]->v[1 + a])) narrow = true;
                if (!narrow) has_unrestricted = true;
                else VEC_PUSH(r->guard_asks, r->nguard_asks, gcap, F->ask_rules[ai]);
            }
            if (has_unrestricted) { free(r->guard_asks); r->guard_asks = NULL; r->nguard_asks = 0; }
        }
    }

    int memo_tables = check_memo_sources(&P);
    if (!emit_c_path) {
        for (int i = 0; i < P.nfuncs; ++i) free(P.funcs[i].memo_reads);
        return;
    }

    /* Ensure halt_ap_tag constructors are registered. */
    for (int fi = 0; fi < P.nfuncs; fi++)
        if (P.funcs[fi].is_halt) bp_tag_ap(&P, P.funcs[fi].halt_ap_tag, 0);

    /* ---- Emit header file into memory first (no partial file on refusal) ---- */
    const char *rt_inc = binder_rt_inc ? binder_rt_inc : "native/rule_components/rc_tcalc_binder.h";
    char *hbuf = NULL;
    size_t hlen = 0;
    if (emit_h_path) {
        FILE *h = open_memstream(&hbuf, &hlen);
        if (!h) die("tcalc-binder: open_memstream failed");
        char guard[128];
        tb_cident(guard, sizeof guard, P.prefix);
        fprintf(h, "/* Generated by rulec --tcalc-%s; do not edit.\n", direct ? "paper" : "binder");
        fprintf(h, " * %d input rules -> %d compiled judgment rules + %d ask witnesses + %d store/action rules.\n */\n",
                P.nrules, n_active_func_rules, n_ask_witnesses, n_other_rules);
        fprintf(h, "#ifndef RC_TB_%sH\n#define RC_TB_%sH\n\n", guard, guard);
        fprintf(h, "#include \"%s\"\n\n", rt_inc);
        if (P.strategy_frames) fputs("#include \"native/rule_components/rc_tcalc_strategy.h\"\n\n", h);
        for (int i = 0; i < P.nsyms; i++)
            fprintf(h, "#define %s TB_SYM(%uu)\n", P.syms[i].cname, P.syms[i].id);
        fputc('\n', h);
        for (int i = 0; i < P.ntags; i++)
            fprintf(h, "#define %s ((uint16_t)%uu)\n", P.tags[i].cname, P.tags[i].tag);
        fputc('\n', h);
        if (direct) {
            fprintf(h, "static inline const TbConstructor *%sconstructors(size_t *count) {\n"
                       "  static const TbConstructor entries[] = {\n", P.prefix);
            for (int i = 0; i < P.ntags; ++i) {
                const BTag *tag = &P.tags[i];
                if (tag->is_ap) continue;
                fputs("    {", h);
                fput_cstring(h, tag->name);
                fprintf(h, ", %s, %du},\n", tag->cname, tag->arity);
            }
            fputs("    {NULL, 0, 0}\n"
                  "  };\n"
                  "  *count = sizeof entries / sizeof *entries - 1;\n"
                  "  return entries;\n"
                  "}\n\n", h);
        }
        for (int i = 0; i < P.nfuncs; i++) {
            if (P.funcs[i].memo_bit >= 0) {
                char fid[96];
                tb_cident(fid, sizeof fid, P.funcs[i].ask);
                fprintf(h, "#define %sMEMO_%s (UINT32_C(1) << %d)\n", P.prefix, fid, P.funcs[i].memo_bit);
            }
        }
        fprintf(h, "\ntypedef struct %sCtx {\n  TbStore S;\n", P.prefix);
        if (P.checked_admissions)
            fputs("  TbReadCut *read_cut;\n  TbMapReads **active_map_reads;\n  uint64_t admission_generation;\n", h);
        if (P.strategy_frames)
            fputs("  TbStrategyStore strategy_proofs;\n  TbStrategyComparison *comparing;\n  TbTerm *head_proof;\n"
                  "  TbTerm strategy_scope, last_head;\n"
                  "  TbStrategyAnswer strategy_answer, *reducing;\n", h);
        if (P.has_nondet) fputs("  TbCallTable *calls;\n", h);
        if (P.has_contexts) fputs("  TbTerm context;\n", h);
        if (P.state_tok_pred) {
            if (P.checked_admissions) fprintf(h, "  uint64_t state_revision[%d];\n", P.state_tok_arity);
            for (int s = 0; s < P.state_tok_arity; s++) {
                if (P.state_slot_is_set[s]) fprintf(h, "  TbSet state_set_%d;\n", s);
                else fprintf(h, "  TbTerm state_slot_%d;\n", s);
            }
        }
        for (int i = 0; i < P.nmaps; i++) {
            fputs("  TbMap ", h);
            emit_map_field(h, P.maps[i].pred);
            fputs(";\n", h);
        }
        for (int i = 0; i < P.nrelmaps; i++) {
            fputs("  TbRelMap ", h);
            emit_rel_field(h, P.relmaps[i]);
            fputs(";\n", h);
        }
        for (int i = 0; i < P.nfuncs; i++) {
            if (P.funcs[i].memo_bit < 0) continue;
            char fid[96];
            tb_cident(fid, sizeof fid, P.funcs[i].ask);
            int ka = P.funcs[i].in_arity;
            fprintf(h, "  TbMemo%d memo_%s;\n", ka, fid);
            if (strategy_answer_kind(&P, &P.funcs[i])) fprintf(h, "  TbStrategyAnswer *memo_strategy_%s;\n", fid);
            if (P.funcs[i].memo_versions)
                fprintf(h, "  uint32_t memo_epoch_%s;\n  uint64_t memo_seen_%s[%d];\n"
                           "  uint64_t memo_bypasses_%s;\n",
                        fid, fid, P.funcs[i].memo_versions, fid);
            if (memo_observes_maps(&P, &P.funcs[i])) fprintf(h, "  TbMapReads **memo_reads_%s;\n", fid);
        }
        fputs("  void *host_ud;\n", h);
        for (int i = 0; i < P.nhrels; i++) {
            const BHostRel *host = &P.hrels[i];
            char hid[96];
            tb_cident(hid, sizeof hid, host->pred);
            emit_host_pointer(h, host, "rel_", hid);
            if (host->memo_read || host->retained_read || P.checked_admissions) {
                emit_host_pointer(h, host, "read_rel_", hid);
                fprintf(h, "  TbMemoReadSource read_source_%s;\n", hid);
            }
        }
        fprintf(h, "} %sCtx;\n\n", P.prefix);
        fprintf(h, "void %sinit(%sCtx *ctx, uint32_t init_ht_cap);\n", P.prefix, P.prefix);
        fprintf(h, "void %sfree(%sCtx *ctx);\n", P.prefix, P.prefix);
        fprintf(h, "void %sprint_memo_stats(const %sCtx *ctx, FILE *out);\n", P.prefix, P.prefix);
        for (int i = 0; i < P.nhrels; ++i) {
            if (!P.hrels[i].memo_read && !P.hrels[i].retained_read && !P.checked_admissions) continue;
            char hid[96];
            tb_cident(hid, sizeof hid, P.hrels[i].pred);
            fprintf(h, "void %sbind_read_%s(%sCtx *ctx, TbMemoReadStamp stamp);\n",
                    P.prefix, hid, P.prefix);
        }
        if (P.checked_admissions) {
            fprintf(h, "#define %sCHECKED_ADMISSIONS 1\n", P.prefix);
            if (P.strategy_frames) fprintf(h, "#define %sSTRATEGY_RECEIPTS 1\n", P.prefix);
            fprintf(h, "const char *%sadmission_source(uint32_t source);\n", P.prefix);
            fprintf(h, "TbAdmissionStatus %spublish_cut(%sCtx *ctx, TbReadCut *receipt);\n", P.prefix, P.prefix);
            if (P.state_tok_arity)
                fprintf(h, "bool %sadmission_set_state(%sCtx *ctx, uint32_t slot, TbTerm word);\n", P.prefix, P.prefix);
        }
        for (int i = 0; i < P.nacts; i++) {
            char aid[96];
            tb_cident(aid, sizeof aid, P.acts[i].pred);
            fprintf(h, "bool %sact_%s(%sCtx *ctx", P.prefix, aid, P.prefix);
            for (int a = 0; a < P.acts[i].arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
            if (P.checked_admissions) {
                fprintf(h, "TbAdmissionStatus %sact_checked_%s(%sCtx *ctx, TbReadCut *receipt", P.prefix, aid, P.prefix);
                for (int a = 0; a < P.acts[i].arity; ++a) fprintf(h, ", TbTerm a%d", a);
                fputs(");\n", h);
            }
        }
        for (int i = 0; i < P.nfuncs; i++) {
            if (!P.funcs[i].exported) continue;
            fprintf(h, "%s ", binder_result_type(&P.funcs[i]));
            emit_fn_name(h, &P, P.funcs[i].ask);
            fprintf(h, "(%sCtx *ctx", P.prefix);
            for (int a = 0; a < P.funcs[i].in_arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
        }
        if (retained) {
            fprintf(h, "#define %sHAS_RETAINED_CALLS 1\n", P.prefix);
            fprintf(h, "TbCallRunStatus %sadvance(%sCtx *ctx, TbCallRun *run);\n", P.prefix, P.prefix);
            for (int i = 0; i < P.nfuncs; ++i) {
                if (!P.funcs[i].exported || !P.funcs[i].nondet) continue;
                emit_retained_entry(h, &P, &P.funcs[i]);
                fputs(";\n", h);
            }
        }
        for (int i = 0; i < P.ncols; i++) {
            if (!P.cols[i].exported) continue;
            char id[96];
            tb_cident(id, sizeof id, P.cols[i].pred);
            fprintf(h, "void %scol_%s(%sCtx *ctx", P.prefix, id, P.prefix);
            for (int a = 0; a < P.cols[i].arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
        }
        fprintf(h, "\n#endif /* RC_TB_%sH */\n", guard);
        if (fclose(h) != 0) die("tcalc-binder: failed finalizing header buffer");
    }

    /* ---- Emit C implementation file into memory first (no partial file on refusal) ---- */
    char *cbuf = NULL;
    size_t clen = 0;
    FILE *o = open_memstream(&cbuf, &clen);
    if (!o) die("tcalc-binder: open_memstream failed");
    fprintf(o, "/* Generated by rulec --tcalc-%s; do not edit.\n", direct ? "paper" : "binder");
    fprintf(o, " * Sources:");
    for (int f = 0; f < ninputs; f++) {
        const char *bn = strrchr(inputs[f], '/');
        fprintf(o, " %s", bn ? bn + 1 : inputs[f]);
    }
    fprintf(o, "\n * %d input rules -> %d compiled judgment rules, %d verified ask witnesses, %d store/action rules.\n",
            P.nrules, n_active_func_rules, n_ask_witnesses, n_other_rules);
    int n_ap_flat = 0;
    for (int i = 0; i < P.ntags; i++) if (P.tags[i].is_ap) n_ap_flat++;
    fprintf(o, " * %d static symbols, %d constructor tags (%d flattened ap), %d memo tables.\n */\n",
            P.nsyms, P.ntags, n_ap_flat, memo_tables);
    if (emit_h_path) {
        const char *bn = strrchr(emit_h_path, '/');
        fprintf(o, "#include \"%s\"\n\n", bn ? bn + 1 : emit_h_path);
    } else {
        fprintf(o, "#include \"%s\"\n\n", rt_inc);
    }
    if (P.has_scope_vectors)
        fputs("#include \"native/rule_components/rc_tcalc_miller.h\"\n\n", o);
    if (P.trace_call_ports)
        fputs("#ifndef TB_CALL_CLAUSE\n"
              "#define TB_CALL_CLAUSE(ctx, name) ((void)0)\n"
              "#endif\n"
              "#ifndef TB_CALL_PREMISE\n"
              "#define TB_CALL_PREMISE(ctx, written, prepared) ((void)0)\n"
              "#endif\n"
              "#ifndef TB_CALL_FRESH\n"
              "#define TB_CALL_FRESH(ctx, frame, slot, name) ((void)0)\n"
              "#endif\n"
              "#ifndef TB_CALL_FRESH_USE\n"
              "#define TB_CALL_FRESH_USE(ctx, frame, written, prepared, leaf, count, slots, names) ((void)0)\n"
              "#endif\n\n", o);

    /* Dynamic (ap head args...) -> flattened tag canonicalizer. */
    fprintf(o, "static uint16_t %sap_canon(uint32_t head_sym, uint8_t arity) {\n", P.prefix);
    fputs("  switch ((head_sym << 8) | arity) {\n", o);
    for (int i = 0; i < P.ntags; i++) {
        if (!P.tags[i].is_ap) continue;
        fprintf(o, "  case (%uu << 8) | %uu: return %s;\n",
                P.tags[i].ap_head_sym, (unsigned)P.tags[i].arity, P.tags[i].cname);
    }
    fputs("  default: return TB_TAG_AP_DYN;\n  }\n}\n\n", o);
    if (P.strategy_frames) {
        fprintf(o, "static TbTerm %sstrategy_depth(%sCtx *ctx, TbTerm spine) {\n"
                   "  static const uint16_t frames[] = {", P.prefix, P.prefix);
        for (int i = 1; i < P.strategy_frames->n; ++i)
            fprintf(o, "%s%uu", i == 1 ? "" : ", ",
                    bp_tag_ctor(&P, sx_atom(P.strategy_frames->v[i], "spine frame"), 2));
        fprintf(o, "};\n  return tb_strategy_depth(&ctx->strategy_proofs, &ctx->S, spine, TB_SYM(%uu), frames, %du);\n}\n\n",
                bp_sym(&P, "CekHalt", false), P.strategy_frames->n - 1);
    }

    /* Forward declarations for all functions, states, forwards, collectors. */
    for (int i = 0; i < P.nfwds; i++) {
        char id[96];
        tb_cident(id, sizeof id, P.fwds[i].pred);
        fprintf(o, "static void %sfwd_%s(%sCtx *ctx", P.prefix, id, P.prefix);
        for (int a = 0; a < P.fwds[i].arity; a++) fprintf(o, ", TbTerm a%d", a);
        fputs(");\n", o);
    }
    for (int i = 0; i < P.ncols; i++) {
        char id[96];
        tb_cident(id, sizeof id, P.cols[i].pred);
        fprintf(o, "%svoid %scol_%s(%sCtx *ctx", P.cols[i].exported ? "" : "static ", P.prefix, id, P.prefix);
        for (int a = 0; a < P.cols[i].arity; a++) fprintf(o, ", TbTerm a%d", a);
        fputs(");\n", o);
    }
    for (int i = 0; i < P.nfuncs; i++) {
        const BFunc *F = &P.funcs[i];
        fprintf(o, "%s%s ", F->exported ? "" : "TB_FN ", binder_result_type(F));
        emit_fn_name(o, &P, F->ask);
        fprintf(o, "(%sCtx *ctx", P.prefix);
        for (int a = 0; a < F->in_arity; a++) fprintf(o, ", TbTerm a%d", a);
        fputs(");\n", o);
    }
    fputc('\n', o);

    /* Context init / free / memo stats. */
    if (P.checked_admissions) fprintf(o, "static _Atomic uint64_t %snext_generation = 1u;\n\n", P.prefix);
    fprintf(o, "void %sinit(%sCtx *ctx, uint32_t init_ht_cap) {\n", P.prefix, P.prefix);
    fputs("  memset(ctx, 0, sizeof *ctx);\n", o);
    if (P.checked_admissions)
        fprintf(o, "  ctx->admission_generation = atomic_fetch_add_explicit(&%snext_generation, 1u, memory_order_relaxed);\n"
                   "  if (!ctx->admission_generation || ctx->admission_generation == UINT64_MAX) abort();\n", P.prefix);
    fprintf(o, "  tb_store_init(&ctx->S, init_ht_cap, %sap_canon);\n", P.prefix);
    for (int i = 0; i < P.nsyms; i++) {
        fputs("  (void)tb_sym_intern(&ctx->S, ", o);
        fput_cstring(o, P.syms[i].text);
        fputs(");\n", o);
    }
    if (P.state_tok_pred) {
        for (int s = 0; s < P.state_tok_arity; s++)
            if (!P.state_slot_is_set[s]) fprintf(o, "  ctx->state_slot_%d = TB_INT(0u);\n", s);
    }
    for (int i = 0; i < P.nfuncs; i++) {
        if (P.funcs[i].memo_bit < 0 || P.funcs[i].memo_declined) continue;
        char fid[96];
        tb_cident(fid, sizeof fid, P.funcs[i].ask);
        fprintf(o, "  tb_memo%d_init(&ctx->memo_%s, %uu);\n", P.funcs[i].in_arity, fid, P.funcs[i].memo_sz);
        if (strategy_answer_kind(&P, &P.funcs[i]))
            fprintf(o, "  ctx->memo_strategy_%s = calloc(%uu, sizeof(TbStrategyAnswer));\n", fid, P.funcs[i].memo_sz);
        if (memo_observes_maps(&P, &P.funcs[i]))
            fprintf(o, "  ctx->memo_reads_%s = tb_map_reads_slots(%uu);\n", fid, P.funcs[i].memo_sz);
    }
    fputs("}\n\n", o);

    fprintf(o, "void %sfree(%sCtx *ctx) {\n", P.prefix, P.prefix);
    if (P.checked_admissions) fputs("  ctx->admission_generation = 0;\n", o);
    if (P.state_tok_pred) {
        for (int s = 0; s < P.state_tok_arity; s++)
            if (P.state_slot_is_set[s]) fprintf(o, "  tb_set_free(&ctx->state_set_%d);\n", s);
    }
    for (int i = 0; i < P.nmaps; i++) {
        fputs("  tb_map_free(&ctx->", o);
        emit_map_field(o, P.maps[i].pred);
        fputs(");\n", o);
    }
    for (int i = 0; i < P.nrelmaps; i++) {
        fputs("  tb_relmap_free(&ctx->", o);
        emit_rel_field(o, P.relmaps[i]);
        fputs(");\n", o);
    }
    for (int i = 0; i < P.nfuncs; i++) {
        if (P.funcs[i].memo_bit < 0) continue;
        char fid[96];
        tb_cident(fid, sizeof fid, P.funcs[i].ask);
        if (memo_observes_maps(&P, &P.funcs[i]))
            fprintf(o, "  tb_map_reads_free_slots(ctx->memo_reads_%s, %uu);\n", fid, P.funcs[i].memo_sz);
        if (strategy_answer_kind(&P, &P.funcs[i])) fprintf(o, "  free(ctx->memo_strategy_%s);\n", fid);
        fprintf(o, "  tb_memo%d_free(&ctx->memo_%s);\n", P.funcs[i].in_arity, fid);
    }
    if (P.strategy_frames) fputs("  tb_strategy_free(&ctx->strategy_proofs);\n", o);
    fputs("  tb_store_free(&ctx->S);\n}\n\n", o);

    for (int i = 0; i < P.nhrels; ++i) {
        if (!P.hrels[i].memo_read && !P.hrels[i].retained_read && !P.checked_admissions) continue;
        char hid[96];
        tb_cident(hid, sizeof hid, P.hrels[i].pred);
        fprintf(o, "void %sbind_read_%s(%sCtx *ctx, TbMemoReadStamp stamp) {\n"
                   "  ctx->read_rel_%s = ctx->rel_%s;\n"
                   "  tb_memo_bind_read(&ctx->read_source_%s, ctx->host_ud, stamp);\n}\n\n",
                P.prefix, hid, P.prefix, hid, hid, hid);
    }
    fprintf(o, "void %sprint_memo_stats(const %sCtx *ctx, FILE *out) {\n", P.prefix, P.prefix);
    fputs("  (void)ctx; (void)out;\n", o);
    for (int i = 0; i < P.nfuncs; i++) {
        if (P.funcs[i].memo_bit < 0) continue;
        char fid[96];
        tb_cident(fid, sizeof fid, P.funcs[i].ask);
        fprintf(o, "  fprintf(out, \"  memo %-16s hits=%%llu misses=%%llu (%%.1f%%%%)\\n\", "
                "(unsigned long long)ctx->memo_%s.hits, (unsigned long long)ctx->memo_%s.misses, "
                "(ctx->memo_%s.hits + ctx->memo_%s.misses) ? 100.0 * (double)ctx->memo_%s.hits / "
                "(double)(ctx->memo_%s.hits + ctx->memo_%s.misses) : 0.0);\n",
                P.funcs[i].ask, fid, fid, fid, fid, fid, fid, fid);
        if (P.funcs[i].memo_declined)
            fprintf(o, "  fputs(\"  memo %-16s declined\\n\", out);\n", P.funcs[i].ask);
        if (P.funcs[i].memo_versions)
            fprintf(o, "  fprintf(out, \"  memo %-16s bypasses=%%llu\\n\", "
                       "(unsigned long long)ctx->memo_bypasses_%s);\n",
                    P.funcs[i].ask, fid);
    }
    fputs("}\n\n", o);

    /* Forward triggers & collectors. */
    for (int i = 0; i < P.nfwds; i++)
        emit_void_handler(o, &P, "fwd", P.fwds[i].pred, P.fwds[i].arity, P.fwds[i].rules, P.fwds[i].nrules, false);
    for (int i = 0; i < P.ncols; i++)
        emit_void_handler(o, &P, "col", P.cols[i].pred, P.cols[i].arity, P.cols[i].rules, P.cols[i].nrules, P.cols[i].exported);

    /* Functions and continuation states. */
    for (int i = 0; i < P.nfuncs; i++) {
        const BFunc *F = &P.funcs[i];
        if (F->nondet) {
            emit_call_body(o, &P, F, i, false);
            if (retained) emit_call_body(o, &P, F, i, true);
            continue;
        }
        bool has_memo = F->memo_bit >= 0 && !F->memo_declined;
        const char *answer_kind = strategy_answer_kind(&P, F);
        bool strategy_compare = answer_kind && !strcmp(F->ask, "compare");
        bool strategy_head = P.strategy_frames && !strcmp(F->ask, "at");
        char fid[96];
        tb_cident(fid, sizeof fid, F->ask);

        if (has_memo || answer_kind || strategy_head) {
            fprintf(o, "static %s %sbody_%s(%sCtx *ctx",
                    F->out_arity == 0 ? "bool" : "TbTerm", P.prefix, fid, P.prefix);
        } else {
            fprintf(o, "%s%s ", F->exported ? "" : "TB_FN ", F->out_arity == 0 ? "bool" : "TbTerm");
            emit_fn_name(o, &P, F->ask);
            fprintf(o, "(%sCtx *ctx", P.prefix);
        }
        for (int a = 0; a < F->in_arity; a++) fprintf(o, ", TbTerm a%d", a);
        fputs(") {\n", o);
        if (F->self_tail) fputs("head_:\n", o);
        fprintf(o, "  if (!tb_work_tick(&ctx->S)) return %s;\n", F->out_arity == 0 ? "false" : "TB_NONE");
        if (F->is_halt) {
            uint16_t htag = bp_tag_ap(&P, F->halt_ap_tag, 0);
            const BTag *hbt = bp_find_tag(&P, htag);
            fprintf(o, "  if (TB_IS_NODE(a%d) && ctx->S.nodes[a%d].tag == %s) return a%d;\n",
                    F->halt_pos, F->halt_pos, hbt->cname, F->out_pos);
        }
        emit_dispatch(o, &P, F, F->rules, F->nrules, 0, "  ");
        fprintf(o, "  return %s;\n}\n\n", F->out_arity == 0 ? "false" : "TB_NONE");

        unsigned yes = strategy_compare ? bp_sym(&P, "yes", false) : 0;
        const char *scope = "ctx->strategy_scope";
        if (strategy_head) {
            fprintf(o, "TB_FN TbTerm %sfn_%s(%sCtx *ctx, TbTerm a0, TbTerm a1) {\n"
                       "  if (!ctx->comparing && !ctx->reducing) return %sbody_%s(ctx, a0, a1);\n"
                       "  TbTerm proof = TB_NONE;\n  TbTerm *saved = ctx->head_proof;\n  ctx->head_proof = &proof;\n"
                       "  TbTerm result = %sbody_%s(ctx, a0, a1);\n"
                       "  ctx->head_proof = saved;\n  ctx->last_head = proof;\n  return result;\n}\n\n",
                    P.prefix, fid, P.prefix, P.prefix, fid, P.prefix, fid);
        } else if (strategy_compare) {
            fprintf(o, "%sTbTerm %s%s_%s(%sCtx *ctx, TbTerm a0, TbTerm a1) {\n"
                       "  TbStrategyComparison frame = {0};\n  TbStrategyComparison *parent = ctx->comparing;\n"
                       "  ctx->comparing = &frame;\n  TbTerm result = %sbody_%s(ctx, a0, a1);\n"
                       "  ctx->comparing = parent;\n"
                       "  ctx->strategy_answer = result == TB_SYM(%uu) ? (TbStrategyAnswer){frame.proof, true} : (TbStrategyAnswer){0};\n"
                       "  if (!parent) tb_strategy_record(&ctx->strategy_proofs, ctx->read_cut, %s, a0, a1, %s, ctx->strategy_answer);\n"
                       "  return result;\n}\n\n",
                    has_memo ? "static " : F->exported ? "" : "TB_FN ", P.prefix,
                    has_memo ? "strategy" : "fn", fid, P.prefix, P.prefix, fid, yes, answer_kind, scope);
        } else if (answer_kind) {
            fprintf(o, "%sTbTerm %s%s_%s(%sCtx *ctx, TbTerm a0) {\n"
                       "  TbStrategyAnswer frame = {0};\n  TbStrategyAnswer *parent = ctx->reducing;\n"
                       "  ctx->reducing = &frame;\n  TbTerm result = %sbody_%s(ctx, a0);\n"
                       "  ctx->reducing = parent;\n  ctx->strategy_answer = frame;\n"
                       "  if (!parent && result) tb_strategy_record(&ctx->strategy_proofs, ctx->read_cut, %s, a0, result, %s, frame);\n"
                       "  return result;\n}\n\n",
                    has_memo ? "static " : F->exported ? "" : "TB_FN ", P.prefix,
                    has_memo ? "strategy" : "fn", fid, P.prefix, P.prefix, fid, answer_kind, scope);
        }
        if (has_memo) {
            bool versioned = F->memo_versions != 0;
            bool host_read = versioned && memo_reads_host(&P, F);
            bool map_reads = memo_observes_maps(&P, F);
            const char *current_cut = P.checked_admissions && versioned ? " && (!ctx->read_cut || !ctx->read_cut->failure)" : "";
            if (versioned) emit_memo_versions(o, &P, F, fid);
            fprintf(o, "%s%s ", F->exported ? "" : "TB_FN ", F->out_arity == 0 ? "bool" : "TbTerm");
            emit_fn_name(o, &P, F->ask);
            fprintf(o, "(%sCtx *ctx", P.prefix);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", TbTerm a%d", a);
            fputs(") {\n", o);
            fprintf(o, "  if (%s%s%s!ctx->S.exhausted && ctx->S.ap_canon == %sap_canon &&\n"
                       "      (ctx->S.memo_mask & (UINT32_C(1) << %d))) {\n",
                    F->memo_reaches_nondet ? "!ctx->calls && " : "",
                    P.has_contexts ? "ctx->context == TB_NONE && " : "",
                    P.checked_admissions && versioned ? "(!ctx->read_cut || !ctx->read_cut->preparing) && " : "",
                    P.prefix, F->memo_bit);
            if (versioned) {
                fprintf(o, "    uint64_t versions[%d];\n"
                           "    size_t slot_bytes = ((size_t)ctx->memo_%s.mask + 1) * sizeof(*ctx->memo_%s.s);\n"
                           "    uint32_t ep = %smemo_versions_%s(ctx, versions)\n"
                           "      ? tb_memo_observe(&ctx->memo_epoch_%s, ctx->memo_seen_%s, versions, %d,\n"
                           "          ctx->memo_%s.s, slot_bytes) : 0;\n"
                           "    if (!ep) {\n"
                           "      tb_memo_forget(&ctx->memo_epoch_%s, ctx->memo_%s.s, slot_bytes);\n"
                           "      ++ctx->memo_bypasses_%s;\n"
                           "      goto uncached;\n"
                           "    }\n",
                        F->memo_versions, fid, fid, P.prefix, fid, fid, fid, F->memo_versions, fid,
                        fid, fid, fid);
            } else fputs("    uint32_t ep = 1u;\n", o);
            if (map_reads || answer_kind) {
                fprintf(o, "    uint32_t slot = tb_memo%d_slot(&ctx->memo_%s", F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fputs(");\n", o);
            }
            fprintf(o, "    TbTerm hit = tb_memo%d_get(&ctx->memo_%s, ep", F->in_arity, fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n", o);
            if ((P.checked_admissions && versioned) || answer_kind) {
                fprintf(o, "    if (hit %s) {\n", F->out_arity ? "!= TB_NONE" : "== TB_MEMO_OK");
                if (versioned) {
                    for (int source = 0; source < admission_rel_source(&P, 0); ++source)
                        if (F->memo_reads[source])
                            fprintf(o, "      if (!tb_read_cut_use(ctx->read_cut, %du)) return %s;\n",
                                    (unsigned)source, F->out_arity ? "TB_NONE" : "false");
                    if (F->memo_reads[P.nmaps + P.nhrels])
                        for (int s = 0; s < P.state_tok_arity; ++s)
                            fprintf(o, "      if (!tb_read_cut_use(ctx->read_cut, %du)) return %s;\n",
                                    (unsigned)admission_state_source(&P, s), F->out_arity ? "TB_NONE" : "false");
                }
                if (map_reads || answer_kind) {
                    fprintf(o, "      if (!tb_work_tick(&ctx->S)) return %s;\n", F->out_arity ? "TB_NONE" : "false");
                    if (map_reads) fprintf(o, "      tb_map_reads_share(ctx->active_map_reads, ctx->memo_reads_%s[slot]);\n", fid);
                    if (answer_kind) {
                        fprintf(o, "      ctx->strategy_answer = ctx->memo_strategy_%s ? ctx->memo_strategy_%s[slot]\n"
                                   "        : (TbStrategyAnswer){TB_STRATEGY_UNAVAILABLE, true};\n"
                                   "      if (!ctx->%s) tb_strategy_record(&ctx->strategy_proofs, ctx->read_cut, %s, a0, %s, %s, ctx->strategy_answer);\n",
                                fid, fid, strategy_compare ? "comparing" : "reducing", answer_kind,
                                strategy_compare ? "a1" : "hit", scope);
                    }
                    fprintf(o, "      return %s;\n    }\n", F->out_arity ? "hit" : "true");
                }
                else fprintf(o, "      return %s;\n    }\n", F->out_arity ? "tb_work_tick(&ctx->S) ? hit : TB_NONE"
                                                                           : "tb_work_tick(&ctx->S)");
            } else if (F->out_arity == 0)
                fputs("    if (hit == TB_MEMO_OK) return tb_work_tick(&ctx->S);\n", o);
            else
                fputs("    if (hit != TB_NONE) return tb_work_tick(&ctx->S) ? hit : TB_NONE;\n", o);
            if (map_reads) fputs("    TbMapReads *observed = NULL;\n"
                                "    TbMapReads **parent = ctx->active_map_reads;\n"
                                "    ctx->active_map_reads = &observed;\n", o);
            fprintf(o, "    %s res = %s%s_%s(ctx", F->out_arity == 0 ? "bool" : "TbTerm", P.prefix,
                    answer_kind ? "strategy" : "body", fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n", o);
            if (map_reads) fputs("    ctx->active_map_reads = parent;\n"
                                "    tb_map_reads_share(parent, observed);\n", o);
            if (host_read)
                fprintf(o, "    uint64_t after[%d];\n"
                           "    if (ep != ctx->memo_epoch_%s || !%smemo_versions_%s(ctx, after) ||\n"
                           "        memcmp(after, versions, sizeof versions))%s\n",
                        F->memo_versions, fid, P.prefix, fid,
                        map_reads ? " { tb_map_reads_drop(observed); return res; }" : " return res;");
            /* A refusal or a cut is not published as a reusable answer. */
            if (map_reads || answer_kind) {
                fprintf(o, "    if (%s && !ctx->S.exhausted%s) {\n"
                           "      tb_memo%d_put(&ctx->memo_%s, ep", F->out_arity ? "res != TB_NONE" : "res",
                        current_cut, F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fprintf(o, ", %s);\n", F->out_arity ? "res" : "TB_MEMO_OK");
                if (map_reads) fprintf(o, "      tb_map_reads_save(&ctx->memo_reads_%s[slot], observed);\n", fid);
                if (answer_kind)
                    fprintf(o, "      if (ctx->memo_strategy_%s) ctx->memo_strategy_%s[slot] = ctx->strategy_answer;\n", fid, fid);
                fputs("    }\n", o);
                if (map_reads) fputs("    tb_map_reads_drop(observed);\n", o);
            } else if (F->out_arity == 0) {
                fprintf(o, "    if (res && !ctx->S.exhausted%s) tb_memo%d_put(&ctx->memo_%s, ep",
                        current_cut, F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fputs(", TB_MEMO_OK);\n", o);
            } else {
                fprintf(o, "    if (res != TB_NONE && !ctx->S.exhausted%s) tb_memo%d_put(&ctx->memo_%s, ep",
                        current_cut, F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fputs(", res);\n", o);
            }
            fputs("    return res;\n  }\n", o);
            if (versioned) fputs("uncached:\n", o);
            fprintf(o, "  return %s%s_%s(ctx", P.prefix, answer_kind ? "strategy" : "body", fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n}\n\n", o);
        }
        if (retained && F->retained_reachable && F->retained_call == RETAINED_FRAME)
            emit_call_body(o, &P, F, i, true);
    }

    if (P.has_nondet) emit_table_driver(o, &P);
    if (retained) emit_retained_driver(o, &P);

    /* Sequential admission actions. */
    if (P.checked_admissions) emit_admission_authority(o, &P);
    for (int i = 0; i < P.nacts; i++) emit_action(o, &P, &P.acts[i]);

    if (fclose(o) != 0) die("tcalc-binder: failed finalizing generated C buffer");
    if (emit_h_path) {
        FILE *hf = fopen(emit_h_path, "w");
        if (!hf) die("tcalc-binder: cannot write %s", emit_h_path);
        if (fwrite(hbuf, 1, hlen, hf) != hlen || fclose(hf) != 0)
            die("tcalc-binder: failed writing %s", emit_h_path);
        free(hbuf);
    }
    FILE *cf = fopen(emit_c_path, "w");
    if (!cf) die("tcalc-binder: cannot write %s", emit_c_path);
    if (fwrite(cbuf, 1, clen, cf) != clen || fclose(cf) != 0)
        die("tcalc-binder: failed writing %s", emit_c_path);
    free(cbuf);

    fprintf(stderr, "rulec --tcalc-binder: %d rules -> %d compiled judgment rules (%d ask witnesses, %d store/action rules), "
            "%d functions/states, %d symbols, %d tags (%d flattened ap), %d memo tables\n",
            P.nrules, n_active_func_rules, n_ask_witnesses, n_other_rules,
            P.nfuncs, P.nsyms, P.ntags, n_ap_flat, memo_tables);
    for (int i = 0; i < P.nfuncs; ++i) free(P.funcs[i].memo_reads);
}

void compile_tcalc_binder(const char *const *inputs, int ninputs, const char *bindings_path,
                          const char *emit_c_path, const char *emit_h_path,
                          const char *binder_rt_inc) {
    if (ninputs <= 0) die("tcalc-binder: no input .tcalc files");
    if (!bindings_path) die("tcalc-binder: --bindings FILE is required");
    if (!emit_c_path) die("tcalc-binder: --emit FILE.c is required");
    BProg P = {.prefix = xstrdup("tbk_"), .binder_name = xstrdup("lam")};
    char *bindings = tb_read_file(bindings_path);
    read_binder_bindings(&P, bindings, bindings_path);
    free(bindings);
    for (int i = 0; i < ninputs; i++) {
        char *source = tb_read_file(inputs[i]);
        read_binder_forms(&P, source, inputs[i]);
        free(source);
    }
    emit_binder_program(P, inputs, ninputs, false, emit_c_path, emit_h_path, binder_rt_inc);
}

void compile_tcalc_premises(const char *source_name, const char *binder_name,
                            const TcPremisedRule *rules, int nrules,
                            const char *helpers, const char *store_rules, const char *bindings,
                            const char *emit_c_path, const char *emit_h_path,
                            const char *binder_rt_inc, const char *emit_call_schedule,
                            bool trace_call_ports, bool checked_admissions) {
    BProg P = {.prefix = xstrdup("tbk_"), .binder_name = xstrdup(binder_name),
               .trace_call_ports = trace_call_ports, .checked_admissions = checked_admissions};
    read_binder_bindings(&P, bindings, source_name);
    read_binder_forms(&P, helpers, source_name);
    for (int i = 0; i < nrules; i++) {
        const TcPremisedRule *plan = &rules[i];
        BRule rule = {
            .label = xstrdup(plan->label), .premised = plan,
            .takes = plan->takes, .ntakes = plan->ntakes,
            .reads = plan->reads, .nreads = plan->nreads,
            .checks = plan->checks, .nchecks = plan->nchecks,
            .absents = plan->absents, .nabsents = plan->nabsents,
            .makes = plan->makes, .nmakes = plan->nmakes,
        };
        VEC_PUSH(P.rules, P.nrules, P.rcap, rule);
    }
    read_binder_forms(&P, store_rules, source_name);
    if (emit_call_schedule) {
        P.call_schedule = fopen(emit_call_schedule, "w");
        if (!P.call_schedule) die("tcalc-binder: cannot open call schedule %s", emit_call_schedule);
    }
    emit_binder_program(P, &source_name, 1, true, emit_c_path, emit_h_path, binder_rt_inc);
    if (P.call_schedule && fclose(P.call_schedule))
        die("tcalc-binder: could not write call schedule %s", emit_call_schedule);
}
