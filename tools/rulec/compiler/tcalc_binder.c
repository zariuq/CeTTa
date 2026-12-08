/* tcalc_binder.c - generic compiler from binder-native .tcalc rule sets to
 * readable, direct-style C11 via rulec (--tcalc-binder).
 *
 * Compiles fixed Transform rules with native nameless binders (lam, ^k,
 * @apply Miller patterns, scoped @text) into:
 *   1. Compile-time constructor switch dispatch (no failed linear rule tries).
 *   2. Direct C-stack calls for ask/answer judgments and continuation state
 *      predicates, with self-tail-call goto loops (zero store facts for calls).
 *   3. Selective epoch-stamped memo tables keyed by hash-consed uint32_t TbTerm IDs.
 *   4. Append-only indexed store maps/sets (adding theorems never recompiles;
 *      destructive take-upgrades automatically bump store_epoch for memo safety).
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
static bool tb_is_wild_var(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] == '_' && x->s[2] != '\0'; }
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
    int *rules;
    int nrules, rcap;
    int *ask_rules;
    int nask, acap;
    bool self_tail;
    bool exported;
} BFunc;

typedef struct {
    char *pred;
    int key_arity;     /* currently 1 */
    int val_arity;     /* 1 (TbMap) */
    bool epoch_on_take;
} BMapDecl;

typedef struct {
    char *pred;
    int arity;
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
    VK_ABS1  = 2,
    VK_RAW   = 3,
    VK_AP_TAIL = 4,
    VK_STATE_SET = 5
};

typedef struct {
    char *name;
    int kind;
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

/* Strict static binder validation for patterns (is_pat=true) and expressions (is_pat=false). */
static void check_term_binders(BProg *P, const Sx *x, int depth, bool is_pat, bool raw_ctx,
                               RVarTab *vt, const char *where) {
    if (!x) die("tcalc-binder (%s): null term", where);
    if (tb_is_var(x)) {
        int id = rvt_get(vt, x->s);
        if (vt->v[id].kind == VK_ABS1) {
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
        if (x->n < 2) die("tcalc-binder (%s): malformed @apply", where);
        if (!tb_is_var(x->v[1])) {
            if (sx_head(x->v[1], "@text"))
                die("tcalc-binder (%s): refused non-MGU (@text ...) head inside @apply", where);
            if (sx_head(x->v[1], P->binder_name))
                die("tcalc-binder (%s): refused non-pattern beta-redex (@apply (%s ...) ...)",
                    where, P->binder_name);
            die("tcalc-binder (%s): refused non-variable head in @apply", where);
        }
        if (x->n != 3)
            die("tcalc-binder (%s): only unary Miller @apply is supported (got %d args)", where, x->n - 2);
        int fid = rvt_get(vt, x->v[1]->s);
        if (vt->v[fid].kind == VK_RAW)
            die("tcalc-binder (%s): refused @apply on @text raw variable %s", where, x->v[1]->s);
        if (is_pat) {
            if (!tb_is_bvar_tok(x->v[2]))
                die("tcalc-binder (%s): refused non-Miller pattern (@apply %s ...) with non-bvar argument",
                    where, x->v[1]->s);
            uint32_t k = tb_parse_bvar(x->v[2], where);
            if (k != 0u || depth < 1)
                die("tcalc-binder (%s): refused Miller pattern (@apply %s ^%u) at depth %d (expected ^0 directly under %s)",
                    where, x->v[1]->s, k, depth, P->binder_name);
            rvt_set_kind(vt, fid, VK_ABS1, where);
        } else {
            rvt_set_kind(vt, fid, VK_ABS1, where);
            check_term_binders(P, x->v[2], depth, false, false, vt, where);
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
        if (sx_head(body, "@apply")) {
            if (is_pat) {
                check_term_binders(P, body, depth + 1, true, false, vt, where);
            } else {
                /* Echoing a Miller abstraction (lam (@apply $v ^0)) in a make template == (lam body_v). */
                if (body->n != 3 || !tb_is_var(body->v[1]) || !tb_is_bvar_tok(body->v[2]) ||
                    tb_parse_bvar(body->v[2], where) != 0u)
                    die("tcalc-binder (%s): unsupported (%s (@apply ...)) in template", where, P->binder_name);
                int fid = rvt_get(vt, body->v[1]->s);
                if (vt->v[fid].kind == VK_RAW)
                    die("tcalc-binder (%s): refused @apply on @text raw variable %s", where, body->v[1]->s);
                rvt_set_kind(vt, fid, VK_ABS1, where);
            }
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
        die("tcalc-binder (%s): unsupported (%s ...) body shape", where, P->binder_name);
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

static void read_binder_bindings(BProg *P, const char *path) {
    char *buf = tb_read_file(path);
    const char *p = buf;
    for (;;) {
        Sx *x = tb_sx_read(&p);
        if (!x) break;
        if (sx_head(x, "prefix") && x->n == 2) {
            P->prefix = xstrdup(sx_atom(x->v[1], "prefix"));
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
            if (P->next_memo_bit >= 32) die("tcalc-binder: max 32 memo tables");
            P->funcs[fi].memo_bit = P->next_memo_bit++;
            P->funcs[fi].memo_sz = sz;
            P->funcs[fi].memo_epoch = !strcmp(mode, "epoch");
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
        } else if (sx_head(x, "host-rel") && x->n == 3) {
            BHostRel hr = { xstrdup(sx_atom(x->v[1], "pred")), atoi(sx_atom(x->v[2], "arity")) };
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
                xstrdup(sx_atom(x->v[1], "rule")),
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
            char *nm = xstrdup(sx_atom(x->v[1], "rule"));
            VEC_PUSH(P->ignored_rules, P->nignr, P->ignrcap, nm);
        } else {
            die("tcalc-binder: unknown binding entry in %s", path);
        }
    }
    free(buf);
}

/* ---- C code emission for expressions & patterns ---- */

static void emit_expr(FILE *o, BProg *P, const Sx *x, const RVarTab *vt, const char *ctx_var) {
    if (tb_is_var(x)) {
        int id = rvt_find(vt, x->s);
        if (id < 0 || !vt->v[id].bound) die("tcalc-binder: unbound variable %s in expr", x->s);
        if (vt->v[id].kind == VK_ABS1) {
            /* First-class closed lambda value matching (lam (@apply $v ^0)). */
            fprintf(o, "tb_mk_lam(&%s->S, v%d)", ctx_var, id);
            return;
        }
        if (vt->v[id].kind == VK_AP_TAIL && vt->v[id].has_ap_node) {
            if (vt->v[id].ap_prefix_len != 0)
                die("tcalc-binder: materializing open ap tail %s after non-empty prefix is unsupported", x->s);
            uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
            uint32_t snil = bp_sym(P, P->nil_name, false);
            fprintf(o, "tb_ap_tail_list(&%s->S, v%d, %u, TB_SYM(%u))", ctx_var, id, tcell, snil);
            return;
        }
        fprintf(o, "v%d", id);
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
        emit_expr(o, P, x->v[1], vt, ctx_var);
        fputs(") + 1u)", o);
        return;
    }
    if (!strcmp(h, "@apply")) {
        int fid = rvt_find(vt, x->v[1]->s);
        if (fid < 0 || !vt->v[fid].bound) die("tcalc-binder: unbound HO var %s", x->v[1]->s);
        fprintf(o, "tb_open1(&%s->S, v%d, ", ctx_var, fid);
        emit_expr(o, P, x->v[2], vt, ctx_var);
        fputc(')', o);
        return;
    }
    if (!strcmp(h, P->binder_name)) {
        Sx *body = x->v[1];
        if (sx_head(body, "@text")) {
            fprintf(o, "tb_mk_lam(&%s->S, ", ctx_var);
            emit_expr(o, P, body->v[1], vt, ctx_var);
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
        /* (lam $r): lift free bvars by +1 under binder */
        fprintf(o, "tb_mk_lam_lift(&%s->S, ", ctx_var);
        emit_expr(o, P, body, vt, ctx_var);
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
                if (same_head) { fprintf(o, "v%d", tid); return; }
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
                for (int i = 0; i < n; i++) { fputs(", ", o); emit_expr(o, P, items[i], vt, ctx_var); }
                fputc(')', o);
            } else {
                fprintf(o, "tb_intern(&%s->S, %s, %uu, TB_NF_AP, %uu, (const TbTerm[]){",
                        ctx_var, bt->cname, (unsigned)n, bt->ap_head_sym);
                for (int i = 0; i < n; i++) { if (i) fputs(", ", o); emit_expr(o, P, items[i], vt, ctx_var); }
                fputs("})", o);
            }
            return;
        }
        if (bp_is_nil(P, tail)) {
            fprintf(o, "tb_mk_ap_dyn(&%s->S, ", ctx_var);
            emit_expr(o, P, x->v[1], vt, ctx_var);
            if (n == 0) fputs(", NULL, 0u)", o);
            else {
                fputs(", (const TbTerm[]){", o);
                for (int i = 0; i < n; i++) { if (i) fputs(", ", o); emit_expr(o, P, items[i], vt, ctx_var); }
                fprintf(o, "}, %uu)", (unsigned)n);
            }
            return;
        }
        uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
        uint32_t snil = bp_sym(P, P->nil_name, false);
        fprintf(o, "tb_mk_ap_from_list(&%s->S, ", ctx_var);
        emit_expr(o, P, x->v[1], vt, ctx_var);
        fputs(", ", o);
        emit_expr(o, P, x->v[2], vt, ctx_var);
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
        for (int i = 0; i < ar; i++) { fputs(", ", o); emit_expr(o, P, x->v[i + 1], vt, ctx_var); }
        fputc(')', o);
    } else {
        fprintf(o, "tb_intern(&%s->S, %s, %uu, 0u, 0u, (const TbTerm[]){", ctx_var, bt->cname, (unsigned)ar);
        for (int i = 0; i < ar; i++) { if (i) fputs(", ", o); emit_expr(o, P, x->v[i + 1], vt, ctx_var); }
        fputs("})", o);
    }
}

static void emit_match(FILE *o, BProg *P, const Sx *pat, const char *val_expr,
                       RVarTab *vt, const char *fail_lbl, const char *ind) {
    if (tb_is_var(pat)) {
        int id = rvt_find(vt, pat->s);
        if (id < 0) die("tcalc-binder: internal missing var %s", pat->s);
        if (vt->v[id].bound) {
            fprintf(o, "%sif ((%s) != v%d) goto %s;\n", ind, val_expr, id, fail_lbl);
        } else {
            fprintf(o, "%sTbTerm v%d = (%s); (void)v%d;\n", ind, id, val_expr, id);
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
        emit_match(o, P, pat->v[1], sub, vt, fail_lbl, ind);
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
            else { fprintf(o, "%sTbTerm v%d = t%d; (void)v%d;\n", ind, vid, tid, vid); vt->v[vid].bound = true; }
            return;
        }
        if (sx_head(body, "@apply")) {
            int fid = rvt_find(vt, body->v[1]->s);
            fprintf(o, "%sTbTerm t%d = tb_match_miller1(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                    ind, tid, val_expr, tid, fail_lbl);
            if (vt->v[fid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, fid, fail_lbl);
            else { fprintf(o, "%sTbTerm v%d = t%d; (void)v%d;\n", ind, fid, tid, fid); vt->v[fid].bound = true; }
            return;
        }
        /* Bare (lam $v): $v cannot depend on ^0. */
        int vid = rvt_find(vt, body->s);
        fprintf(o, "%sTbTerm t%d = tb_match_lam_const(&ctx->S, %s); if (t%d == TB_NONE) goto %s;\n",
                ind, tid, val_expr, tid, fail_lbl);
        if (vt->v[vid].bound) fprintf(o, "%sif (t%d != v%d) goto %s;\n", ind, tid, vid, fail_lbl);
        else { fprintf(o, "%sTbTerm v%d = t%d; (void)v%d;\n", ind, vid, tid, vid); vt->v[vid].bound = true; }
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
                emit_match(o, P, items[i], ke, vt, fail_lbl, ind);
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
            emit_match(o, P, pat->v[1], he, vt, fail_lbl, ind);
        }
        for (int i = 0; i < n; i++) {
            char ke[64];
            snprintf(ke, sizeof ke, "tb_kid(&ctx->S, t%d, %uu)", tid, (unsigned)i);
            emit_match(o, P, items[i], ke, vt, fail_lbl, ind);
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
                    fprintf(o, "%sTbTerm v%d = t%d; (void)v%d;\n", ind, vid, tid, vid);
                    vt->v[vid].bound = true;
                    vt->v[vid].has_ap_node = true;
                } else {
                    /* Open tail after n prefix items (only materialized if used later). */
                    fprintf(o, "%sTbTerm v%d = t%d; (void)v%d;\n", ind, vid, tid, vid);
                    vt->v[vid].bound = true;
                    vt->v[vid].has_ap_node = true;
                }
            } else {
                uint16_t tcell = bp_tag_ctor(P, P->cell_name, 2);
                uint32_t snil = bp_sym(P, P->nil_name, false);
                char le[96];
                snprintf(le, sizeof le, "tb_ap_tail_list(&ctx->S, t%d, %u, TB_SYM(%u))", tid, tcell, snil);
                emit_match(o, P, tail, le, vt, fail_lbl, ind);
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
        emit_match(o, P, pat->v[i + 1], ke, vt, fail_lbl, ind);
    }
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
        rvt_set_kind(vt, fid, VK_ABS1, where);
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
    if (map_get(&P->hrel_by_pred, pred) >= 0) {
        for (int i = 1; i <= ar; i++) if (!all_vars_bound(atom->v[i], vt)) return false;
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

/* Emit side-effect makes (store-map put, rel-set add, forward trigger, collect call). */
static void emit_side_makes(FILE *o, BProg *P, const BRule *r, const RVarTab *vt,
                            int skip_make_idx, const char *ind) {
    for (int i = 0; i < r->nmakes; i++) {
        if (i == skip_make_idx) continue;
        Sx *m = r->makes[i];
        const char *pred = m->v[0]->s;
        if (bp_is_ignored_make(P, pred)) continue;
        if (P->bvar_pred && !strcmp(pred, P->bvar_pred)) continue;
        if (P->state_tok_pred && !strcmp(pred, P->state_tok_pred)) continue;
        /* Pure demand spawns for declared functions are realized by C-stack calls. */
        int fi = map_get(&P->func_ask_map, pred);
        if (fi >= 0 && !P->funcs[fi].is_state) {
            if (P->funcs[fi].is_dup_init && m->n == 3 && !tb_sx_eq(m->v[1], m->v[2]))
                die("tcalc-binder rule %s: dup-init spawn (%s x y) requires x == y", r->label, pred);
            continue;
        }
        int mi = map_get(&P->map_by_pred, pred);
        if (mi >= 0) {
            fprintf(o, "%stb_map_put(&ctx->", ind);
            emit_map_field(o, pred);
            fputs(", ", o);
            emit_expr(o, P, m->v[1], vt, "ctx");
            fputs(", ", o);
            emit_expr(o, P, m->v[2], vt, "ctx");
            fputs(");\n", o);
            continue;
        }
        int rmi = map_get(&P->relmap_by_pred, pred);
        if (rmi >= 0) {
            fprintf(o, "%stb_relmap_add(&ctx->", ind);
            emit_rel_field(o, pred);
            fputs(", ", o);
            emit_expr(o, P, m->v[1], vt, "ctx");
            fputs(", ", o);
            emit_expr(o, P, m->v[2], vt, "ctx");
            fputs(");\n", o);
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
                fprintf(o, "%stb_relmap_union(&ctx->", ind);
                emit_rel_field(o, P->closures[ci].dst_rel);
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
}

/* Topologically schedule and emit side reads & check guards. */
static void emit_premises(FILE *o, BProg *P, const BRule *r, int head_read_idx,
                          int extra_skip_idx, RVarTab *vt, const char *fail_lbl, const char *ind) {
    bool rdone[32] = {0};
    bool cdone[32] = {0};
    bool adone[16] = {0};
    if (r->nreads > 32 || r->nchecks > 32 || r->nabsents > 16) die("tcalc-binder rule %s: too many premises", r->label);
    if (head_read_idx >= 0) rdone[head_read_idx] = true;
    if (extra_skip_idx >= 0) rdone[extra_skip_idx] = true;

    for (;;) {
        bool progress = false;
        /* 1. Fire any ready check and absent guards immediately (cheapest, prune before calls!). */
        for (int c = 0; c < r->nchecks; c++) {
            if (cdone[c]) continue;
            if (check_guard_ready(P, r->checks[c], vt)) {
                emit_check_guard(o, P, r->checks[c], vt, fail_lbl, ind);
                cdone[c] = true;
                progress = true;
            }
        }
        for (int a = 0; a < r->nabsents; a++) {
            if (adone[a]) continue;
            if (all_vars_bound(r->absents[a]->v[1], vt)) {
                fprintf(o, "%sif (tb_map_get(&ctx->", ind);
                emit_map_field(o, r->absents[a]->v[0]->s);
                fputs(", ", o);
                emit_expr(o, P, r->absents[a]->v[1], vt, "ctx");
                fprintf(o, ") != TB_NONE) goto %s;\n", fail_lbl);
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
        if (pick >= 0) {
            Sx *a = r->reads[pick];
            const char *pred = a->v[0]->s;
            int ar = a->n - 1;
            if (P->state_notin_pred && !strcmp(pred, P->state_notin_pred) && ar == 2 && tb_is_var(a->v[2])) {
                int sid = rvt_find(vt, a->v[2]->s);
                if (sid >= 0 && vt->v[sid].kind == VK_STATE_SET) {
                    fprintf(o, "%sif (tb_set_has(&ctx->state_set_%d, ", ind, vt->v[sid].state_slot);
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
                int tr = P->tmp_id++;
                fprintf(o, "%sTbTerm t%d = tb_map_get(&ctx->", ind, tr);
                emit_map_field(o, pred);
                fputs(", ", o);
                emit_expr(o, P, a->v[1], vt, "ctx");
                fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", tr, fail_lbl);
                char re[32];
                snprintf(re, sizeof re, "t%d", tr);
                emit_match(o, P, a->v[2], re, vt, fail_lbl, ind);
            } else if (map_get(&P->hrel_by_pred, pred) >= 0) {
                char hid[96];
                tb_cident(hid, sizeof hid, pred);
                fprintf(o, "%sif (!ctx->rel_%s || !ctx->rel_%s(ctx->host_ud", ind, hid, hid);
                for (int k = 1; k <= ar; k++) { fputs(", ", o); emit_expr(o, P, a->v[k], vt, "ctx"); }
                fprintf(o, ")) goto %s;\n", fail_lbl);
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
                } else if (f->out_arity == 0) {
                    fprintf(o, "%sif (!", ind);
                    emit_fn_name(o, P, f->ask);
                    fputs("(ctx", o);
                    for (int k = 0; k < f->in_arity; k++) { fputs(", ", o); emit_expr(o, P, a->v[1 + k], vt, "ctx"); }
                    fprintf(o, ")) goto %s;\n", fail_lbl);
                } else {
                    int tr = P->tmp_id++;
                    fprintf(o, "%sTbTerm t%d = ", ind, tr);
                    emit_fn_name(o, P, f->ask);
                    fputs("(ctx", o);
                    for (int k = 0; k < f->in_arity; k++) { fputs(", ", o); emit_expr(o, P, a->v[1 + k], vt, "ctx"); }
                    if (f->out_arity == 1) {
                        fprintf(o, "); if (t%d == TB_NONE) goto %s;\n", tr, fail_lbl);
                        char re[32];
                        snprintf(re, sizeof re, "t%d", tr);
                        emit_match(o, P, a->v[1 + f->in_arity], re, vt, fail_lbl, ind);
                    } else {
                        fprintf(o, "); if (!tb_has_results(&ctx->S, t%d, %du)) goto %s;\n",
                                tr, f->out_arity, fail_lbl);
                        for (int k = 0; k < f->out_arity; k++) {
                            char re[64];
                            snprintf(re, sizeof re, "tb_result_field(&ctx->S, t%d, %du, %du)",
                                     tr, f->out_arity, k);
                            emit_match(o, P, a->v[1 + f->in_arity + k], re, vt, fail_lbl, ind);
                        }
                    }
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

static void emit_func_rule(FILE *o, BProg *P, const BFunc *F, int ridx, const char *ind) {
    const BRule *r = &P->rules[ridx];
    bool raw_ok = rule_allows_raw_bvar(P, r);
    int head_idx = -1;
    for (int i = 0; i < r->nreads; i++) {
        if (sx_is_sym(r->reads[i]->v[0], F->ask) && r->reads[i]->n == F->in_arity + 1) {
            head_idx = i;
            break;
        }
    }
    if (head_idx < 0) die("tcalc-binder rule %s: missing head read %s", r->label, F->ask);

    RVarTab vt = {0};
    Sx *hd = r->reads[head_idx];
    bool hd_raw = atom_allows_raw_bvar(P, hd, raw_ok);
    for (int a = 0; a < F->in_arity; a++)
        check_term_binders(P, hd->v[1 + a], 0, true, hd_raw, &vt, r->label);
    for (int i = 0; i < r->nreads; i++) {
        if (i == head_idx) continue;
        Sx *a = r->reads[i];
        const char *pred = a->v[0]->s;
        int fi = map_get(&P->func_ans_map, pred);
        int mi = map_get(&P->map_by_pred, pred);
        bool a_raw = atom_allows_raw_bvar(P, a, raw_ok);
        for (int k = 1; k < a->n; k++) {
            bool is_out = (mi >= 0 && k == 2) || (fi >= 0 && is_output_slot(&P->funcs[fi], k));
            check_term_binders(P, a->v[k], 0, is_out, a_raw, &vt, r->label);
        }
    }
    for (int c = 0; c < r->nchecks; c++)
        check_guard_binders(P, r->checks[c], raw_ok, &vt, r->label);
    for (int a = 0; a < r->nabsents; a++)
        check_absent_binders(P, r->absents[a], raw_ok, &vt, r->label);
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

    fprintf(o, "%s{ /* rule %s */\n", ind, r->label);
    /* Buffer rule body so unused failure labels are omitted cleanly. */
    char *rbuf = NULL;
    size_t rlen = 0;
    FILE *ro = open_memstream(&rbuf, &rlen);
    if (!ro) die("tcalc-binder: open_memstream failed");
    emit_ask_guards(ro, P, r, F->in_arity, flbl, ind2);
    for (int a = 0; a < F->in_arity; a++) {
        char ae[24];
        snprintf(ae, sizeof ae, "a%d", a);
        emit_match(ro, P, hd->v[1 + a], ae, &vt, flbl, ind2);
    }
    emit_premises(ro, P, r, head_idx, -1, &vt, flbl, ind2);

    /* Find return atom or continuation-state transition in r->makes. */
    bool allow_self_step = F->is_state || F->is_halt || F->is_dup_init;
    int ret_mk = -1;
    int trans_fi = -1;
    for (int m = 0; m < r->nmakes; m++) {
        const char *mp = r->makes[m]->v[0]->s;
        if (!strcmp(mp, F->ans) && !F->is_halt) {
            ret_mk = m;
            break;
        }
        int tfi = map_get(&P->func_ask_map, mp);
        if (tfi >= 0 && ((tfi == (int)(F - P->funcs) && allow_self_step) ||
                         (P->funcs[tfi].is_state && !strcmp(P->funcs[tfi].ans, F->ans)))) {
            ret_mk = m;
            trans_fi = tfi;
            break;
        }
    }
    if (ret_mk < 0) { fclose(ro); free(rbuf); die("tcalc-binder rule %s: no return or continuation state in make", r->label); }

    if (trans_fi >= 0 || F->out_arity <= 1) emit_side_makes(ro, P, r, &vt, ret_mk, ind2);

    Sx *rm = r->makes[ret_mk];
    if (trans_fi >= 0) {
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
        fprintf(ro, "%sreturn true;\n", ind2);
    } else if (F->out_arity > 1) {
        fprintf(ro, "%sTbTerm result = tb_pack_results(&ctx->S, %du, (TbTerm[]){",
                ind2, F->out_arity);
        for (int k = rm->n - F->out_arity; k < rm->n; k++) {
            if (k > rm->n - F->out_arity) fputs(", ", ro);
            emit_expr(ro, P, rm->v[k], &vt, "ctx");
        }
        fprintf(ro, "}); if (result == TB_NONE) goto %s;\n", flbl);
        emit_side_makes(ro, P, r, &vt, ret_mk, ind2);
        fprintf(ro, "%sreturn result;\n", ind2);
    } else {
        int res_pos = F->is_dup_init ? 2 : (rm->n - 1);
        fprintf(ro, "%sreturn ", ind2);
        emit_expr(ro, P, rm->v[res_pos], &vt, "ctx");
        fputs(";\n", ro);
    }
    fclose(ro);
    fwrite(rbuf, 1, rlen, o);
    if (strstr(rbuf, flbl)) fprintf(o, "%s%s: ;\n", ind, flbl);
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
            Sx *hd = NULL;
            for (int j = 0; j < r->nreads; j++)
                if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
            int tg = pat_top_tag(P, hd->v[1 + col]);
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
        int tags[64];
        int nt = 0;
        int *wild = xmalloc((size_t)nr * sizeof(int));
        int nw = 0;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *hd = NULL;
            for (int j = 0; j < r->nreads; j++)
                if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
            int tg = pat_top_tag(P, hd->v[1 + best_col]);
            if (tg < 0) wild[nw++] = rlist[i];
            else {
                bool seen = false;
                for (int k = 0; k < nt; k++) if (tags[k] == tg) { seen = true; break; }
                if (!seen && nt < 64) tags[nt++] = tg;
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
                Sx *hd = NULL;
                for (int j = 0; j < r->nreads; j++)
                    if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
                if (pat_top_tag(P, hd->v[1 + best_col]) == tags[t]) bucket[nb++] = rlist[i];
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
            Sx *hd = NULL;
            for (int j = 0; j < r->nreads; j++)
                if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
            int tg = pat_top_tag(P, hd->v[1 + col]);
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
                Sx *hd = NULL;
                for (int j = 0; j < r->nreads; j++)
                    if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
                const Sx *ch = pat_get_kid(P, hd->v[1 + col], k);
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
                Sx *hd = NULL;
                for (int j = 0; j < r->nreads; j++)
                    if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
                const Sx *ch = pat_get_kid(P, hd->v[1 + col], k);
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
        int vals[64]; int nv = 0;
        int *wild = xmalloc((size_t)nr * sizeof(int));
        int nw = 0;
        for (int i = 0; i < nr; i++) {
            const BRule *r = &P->rules[rlist[i]];
            Sx *hd = NULL;
            for (int j = 0; j < r->nreads; j++)
                if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
            const Sx *ch = pat_get_kid(P, hd->v[1 + sub_col], sub_idx);
            int v = sub_is_sym ? ((ch && ch->k == SX_STR) ? (int)bp_sym(P, ch->s, true) : -1) : pat_top_tag(P, ch);
            if (v < 0) wild[nw++] = rlist[i];
            else {
                bool seen = false;
                for (int q = 0; q < nv; q++) if (vals[q] == v) { seen = true; break; }
                if (!seen && nv < 64) vals[nv++] = v;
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
                Sx *hd = NULL;
                for (int j = 0; j < r->nreads; j++)
                    if (sx_is_sym(r->reads[j]->v[0], F->ask) && r->reads[j]->n == F->in_arity + 1) { hd = r->reads[j]; break; }
                const Sx *ch = pat_get_kid(P, hd->v[1 + sub_col], sub_idx);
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
        return;
    }

    for (int i = 0; i < nr; i++) emit_func_rule(o, P, F, rlist[i], ind);
}

/* ---- emit action, forward, collect procedures ---- */

static void emit_action(FILE *o, BProg *P, const BAction *A) {
    if (A->ok_rule < 0) die("tcalc-binder: action %s has no commit rule", A->pred);
    const BRule *r = &P->rules[A->ok_rule];
    bool raw_ok = rule_allows_raw_bvar(P, r);
    char aid[96];
    tb_cident(aid, sizeof aid, A->pred);

    fprintf(o, "bool %sact_%s(%sCtx *ctx", P->prefix, aid, P->prefix);
    for (int a = 0; a < A->arity; a++) fprintf(o, ", TbTerm a%d", a);
    fputs(") {\n", o);
    /* Closed/ground boundary check on every externally supplied admission argument. */
    for (int a = 0; a < A->arity; a++)
        fprintf(o, "  if (!tb_is_closed(&ctx->S, a%d)) return false;\n", a);

    int cmd_idx = -1;
    for (int i = 0; i < r->nreads; i++) {
        if (sx_is_sym(r->reads[i]->v[0], A->pred) && r->reads[i]->n == A->arity + 1) {
            cmd_idx = i;
            break;
        }
    }
    if (cmd_idx < 0) die("tcalc-binder rule %s: missing action command read %s", r->label, A->pred);

    RVarTab vt = {0};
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
            bool is_out = (mi >= 0 && k == 2) || (fi >= 0 && is_output_slot(&P->funcs[fi], k));
            check_term_binders(P, a->v[k], 0, is_out, a_raw, &vt, r->label);
        }
    }
    for (int c = 0; c < r->nchecks; c++)
        check_guard_binders(P, r->checks[c], raw_ok, &vt, r->label);
    for (int a = 0; a < r->nabsents; a++)
        check_absent_binders(P, r->absents[a], raw_ok, &vt, r->label);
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
    for (int t = 0; t < r->ntakes; t++) {
        Sx *tk = r->takes[t];
        if (P->state_tok_pred && sx_is_sym(tk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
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
            int tr = P->tmp_id++;
            fprintf(o, "  TbTerm t%d = tb_map_get(&ctx->", tr);
            emit_map_field(o, mp);
            fputs(", ", o);
            emit_expr(o, P, tk->v[1], &vt, "ctx");
            fprintf(o, "); if (t%d == TB_NONE) goto fail_;\n", tr);
            char re[32];
            snprintf(re, sizeof re, "t%d", tr);
            emit_match(o, P, tk->v[2], re, &vt, "fail_", "  ");
        }
    }

    /* Check all premises BEFORE mutating any store state (atomic admission!). */
    emit_premises(o, P, r, cmd_idx, -1, &vt, "fail_", "  ");

    /* Commit phase: apply destructive takes (bumping store_epoch if marked), then makes. */
    for (int t = 0; t < r->ntakes; t++) {
        Sx *tk = r->takes[t];
        if (P->state_tok_pred && sx_is_sym(tk->v[0], P->state_tok_pred)) continue;
        const char *mp = tk->v[0]->s;
        int mi = map_get(&P->map_by_pred, mp);
        fprintf(o, "  tb_map_del(&ctx->");
        emit_map_field(o, mp);
        fputs(", ", o);
        emit_expr(o, P, tk->v[1], &vt, "ctx");
        fputs(");\n", o);
        if (P->maps[mi].epoch_on_take)
            fputs("  if (++ctx->S.store_epoch == 0u) ctx->S.store_epoch = 1u;\n", o);
    }

    emit_side_makes(o, P, r, &vt, -1, "  ");

    /* Advance state token. */
    for (int m = 0; m < r->nmakes; m++) {
        Sx *mk = r->makes[m];
        if (P->state_tok_pred && sx_is_sym(mk->v[0], P->state_tok_pred)) {
            for (int s = 0; s < P->state_tok_arity; s++) {
                if (P->state_slot_is_set[s]) {
                    Sx *se = mk->v[1 + s];
                    if (sx_head(se, P->cell_name) && se->n == 3) {
                        fprintf(o, "  tb_set_add(&ctx->state_set_%d, ", s);
                        emit_expr(o, P, se->v[1], &vt, "ctx");
                        fputs(");\n", o);
                    }
                } else {
                    fprintf(o, "  ctx->state_slot_%d = ", s);
                    emit_expr(o, P, mk->v[1 + s], &vt, "ctx");
                    fputs(";\n", o);
                }
            }
        }
    }
    fputs("  return true;\nfail_:\n  return false;\n}\n\n", o);
    free(vt.v);
}

static void emit_void_handler(FILE *o, BProg *P, const char *kind_pfx, const char *pred,
                              int arity, const int *rlist, int nr, bool exported) {
    char id[96];
    tb_cident(id, sizeof id, pred);
    fprintf(o, "%svoid %s%s_%s(%sCtx *ctx", exported ? "" : "static ", P->prefix, kind_pfx, id, P->prefix);
    for (int a = 0; a < arity; a++) fprintf(o, ", TbTerm a%d", a);
    fputs(") {\n", o);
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
        emit_premises(vo, P, r, 0, -1, &vt, flbl, "    ");
        emit_side_makes(vo, P, r, &vt, -1, "    ");
        fclose(vo);
        fprintf(o, "  { /* rule %s */\n", r->label);
        if (vlen > 0) fwrite(vbuf, 1, vlen, o);
        if (vbuf && strstr(vbuf, flbl))
            fprintf(o, "    return;\n  %s: ;\n  }\n", flbl);
        else
            fputs("    return;\n  }\n", o);
        free(vbuf);
        free(vt.v);
    }
    fputs("}\n\n", o);
}

/* ---- main entry point ---- */

void compile_tcalc_binder(const char *const *inputs, int ninputs, const char *bindings_path,
                          const char *emit_c_path, const char *emit_h_path,
                          const char *binder_rt_inc) {
    if (ninputs <= 0) die("tcalc-binder: no input .tcalc files");
    if (!bindings_path) die("tcalc-binder: --bindings FILE is required");
    if (!emit_c_path) die("tcalc-binder: --emit FILE.c is required");

    BProg P = {0};
    P.prefix = xstrdup("tbk_");
    P.binder_name = xstrdup("lam");

    read_binder_bindings(&P, bindings_path);
    for (int i = 0; i < P.nfuncs; i++) {
        BFunc *func = &P.funcs[i];
        if (!func->is_state) continue;
        int owner = map_get(&P.func_ans_map, func->ans);
        if (owner >= 0 && P.funcs[owner].out_arity > 1)
            die("tcalc-binder: explicit continuation %s for %s requires a single-result protocol",
                func->ask, func->ans);
    }

    /* Parse all input .tcalc files in order. */
    for (int f = 0; f < ninputs; f++) {
        char *buf = tb_read_file(inputs[f]);
        const char *p = buf;
        for (;;) {
            Sx *x = tb_sx_read(&p);
            if (!x) break;
            if (sx_head(x, "tcalc") || sx_head(x, "store") || sx_head(x, "step")) continue;
            if (sx_head(x, "native-binder")) {
                if (x->n != 2) die("tcalc-binder: malformed native-binder");
                free(P.binder_name);
                P.binder_name = xstrdup(sx_atom(x->v[1], "binder"));
                continue;
            }
            if (!sx_head(x, "rule")) {
                if (x->k != SX_LIST || x->n < 1 || x->v[0]->k != SX_SYM)
                    die("tcalc-binder: malformed initial fact in %s", inputs[f]);
                /* Pre-register symbols inside ground initial facts. */
                RVarTab ivt = {0};
                bool raw = (P.bvar_pred && sx_is_sym(x->v[0], P.bvar_pred));
                for (int k = 1; k < x->n; k++)
                    check_term_binders(&P, x->v[k], 0, false, raw, &ivt, "init-fact");
                if (ivt.len > 0) die("tcalc-binder: initial fact may not contain variables");
                free(ivt.v);
                VEC_PUSH(P.init_facts, P.ninit, P.icap, x);
                continue;
            }
            if (x->n < 4) die("tcalc-binder: malformed rule in %s", inputs[f]);
            BRule r = {0};
            r.label = xstrdup(sx_atom(x->v[1], "rule label"));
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
            VEC_PUSH(P.rules, P.nrules, P.rcap, r);
        }
        free(buf);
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
        for (int j = 0; j < r->ntakes; j++) {
            bool t_raw = atom_allows_raw_bvar(&P, r->takes[j], raw_ok);
            for (int k = 1; k < r->takes[j]->n; k++)
                check_term_binders(&P, r->takes[j]->v[k], 0, true, t_raw, &vt, r->label);
        }
        for (int j = 0; j < r->nreads; j++) {
            Sx *a = r->reads[j];
            check_result_arity(&P, r, a);
            int fi = map_get(&P.func_ans_map, a->v[0]->s);
            bool a_raw = atom_allows_raw_bvar(&P, a, raw_ok);
            for (int k = 1; k < a->n; k++) {
                bool is_pat = true;
                if (fi >= 0 && j > 0) {
                    is_pat = is_output_slot(&P.funcs[fi], k);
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
            bool is_commit = (r->ntakes > 0);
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

    /* Detect ret rules whose head pattern is all-variables while the matching ask rules
     * spawning its first call premise carry narrower head patterns/checks (e.g. pfc/elim-ret). */
    for (int fi = 0; fi < P.nfuncs; fi++) {
        BFunc *F = &P.funcs[fi];
        if (F->nrules < 2 || F->nask == 0) continue;
        for (int ri = 0; ri < F->nrules; ri++) {
            BRule *r = &P.rules[F->rules[ri]];
            if (r->nreads < 2 || r->nchecks > 0) continue;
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
        fprintf(h, "/* Generated by rulec --tcalc-binder; do not edit.\n");
        fprintf(h, " * %d input rules -> %d compiled judgment rules + %d ask witnesses + %d store/action rules.\n */\n",
                P.nrules, n_active_func_rules, n_ask_witnesses, n_other_rules);
        fprintf(h, "#ifndef RC_TB_%sH\n#define RC_TB_%sH\n\n", guard, guard);
        fprintf(h, "#include \"%s\"\n\n", rt_inc);
        for (int i = 0; i < P.nsyms; i++)
            fprintf(h, "#define %s TB_SYM(%uu)\n", P.syms[i].cname, P.syms[i].id);
        fputc('\n', h);
        for (int i = 0; i < P.ntags; i++)
            fprintf(h, "#define %s ((uint16_t)%uu)\n", P.tags[i].cname, P.tags[i].tag);
        fputc('\n', h);
        for (int i = 0; i < P.nfuncs; i++) {
            if (P.funcs[i].memo_bit >= 0) {
                char fid[96];
                tb_cident(fid, sizeof fid, P.funcs[i].ask);
                fprintf(h, "#define %sMEMO_%s (UINT32_C(1) << %d)\n", P.prefix, fid, P.funcs[i].memo_bit);
            }
        }
        fprintf(h, "\ntypedef struct %sCtx {\n  TbStore S;\n", P.prefix);
        if (P.state_tok_pred) {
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
            if (ka < 1 || ka > 4) die("tcalc-binder: memo %s arity %d must be 1..4", P.funcs[i].ask, ka);
            fprintf(h, "  TbMemo%d memo_%s;\n", ka, fid);
        }
        fputs("  void *host_ud;\n", h);
        for (int i = 0; i < P.nhrels; i++) {
            char hid[96];
            tb_cident(hid, sizeof hid, P.hrels[i].pred);
            fprintf(h, "  bool (*rel_%s)(void *ud", hid);
            for (int a = 0; a < P.hrels[i].arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
        }
        fprintf(h, "} %sCtx;\n\n", P.prefix);
        fprintf(h, "void %sinit(%sCtx *ctx, uint32_t init_ht_cap);\n", P.prefix, P.prefix);
        fprintf(h, "void %sfree(%sCtx *ctx);\n", P.prefix, P.prefix);
        fprintf(h, "void %sprint_memo_stats(const %sCtx *ctx, FILE *out);\n", P.prefix, P.prefix);
        for (int i = 0; i < P.nacts; i++) {
            char aid[96];
            tb_cident(aid, sizeof aid, P.acts[i].pred);
            fprintf(h, "bool %sact_%s(%sCtx *ctx", P.prefix, aid, P.prefix);
            for (int a = 0; a < P.acts[i].arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
        }
        for (int i = 0; i < P.nfuncs; i++) {
            if (!P.funcs[i].exported) continue;
            fprintf(h, "%s ", P.funcs[i].out_arity == 0 ? "bool" : "TbTerm");
            emit_fn_name(h, &P, P.funcs[i].ask);
            fprintf(h, "(%sCtx *ctx", P.prefix);
            for (int a = 0; a < P.funcs[i].in_arity; a++) fprintf(h, ", TbTerm a%d", a);
            fputs(");\n", h);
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
    fprintf(o, "/* Generated by rulec --tcalc-binder; do not edit.\n");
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
            P.nsyms, P.ntags, n_ap_flat, P.next_memo_bit);
    if (emit_h_path) {
        const char *bn = strrchr(emit_h_path, '/');
        fprintf(o, "#include \"%s\"\n\n", bn ? bn + 1 : emit_h_path);
    } else {
        fprintf(o, "#include \"%s\"\n\n", rt_inc);
    }

    /* Dynamic (ap head args...) -> flattened tag canonicalizer. */
    fprintf(o, "static uint16_t %sap_canon(uint32_t head_sym, uint8_t arity) {\n", P.prefix);
    fputs("  switch ((head_sym << 8) | arity) {\n", o);
    for (int i = 0; i < P.ntags; i++) {
        if (!P.tags[i].is_ap) continue;
        fprintf(o, "  case (%uu << 8) | %uu: return %s;\n",
                P.tags[i].ap_head_sym, (unsigned)P.tags[i].arity, P.tags[i].cname);
    }
    fputs("  default: return TB_TAG_AP_DYN;\n  }\n}\n\n", o);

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
        fprintf(o, "%s%s ", F->exported ? "" : "TB_FN ", F->out_arity == 0 ? "bool" : "TbTerm");
        emit_fn_name(o, &P, F->ask);
        fprintf(o, "(%sCtx *ctx", P.prefix);
        for (int a = 0; a < F->in_arity; a++) fprintf(o, ", TbTerm a%d", a);
        fputs(");\n", o);
    }
    fputc('\n', o);

    /* Context init / free / memo stats. */
    fprintf(o, "void %sinit(%sCtx *ctx, uint32_t init_ht_cap) {\n", P.prefix, P.prefix);
    fputs("  memset(ctx, 0, sizeof *ctx);\n", o);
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
        if (P.funcs[i].memo_bit < 0) continue;
        char fid[96];
        tb_cident(fid, sizeof fid, P.funcs[i].ask);
        fprintf(o, "  tb_memo%d_init(&ctx->memo_%s, %uu);\n", P.funcs[i].in_arity, fid, P.funcs[i].memo_sz);
    }
    fputs("}\n\n", o);

    fprintf(o, "void %sfree(%sCtx *ctx) {\n", P.prefix, P.prefix);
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
        fprintf(o, "  tb_memo%d_free(&ctx->memo_%s);\n", P.funcs[i].in_arity, fid);
    }
    fputs("  tb_store_free(&ctx->S);\n}\n\n", o);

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
        bool has_memo = (F->memo_bit >= 0);
        char fid[96];
        tb_cident(fid, sizeof fid, F->ask);

        /* Inner unmemoized body (if memoized, wrap cleanly so return sites stay simple). */
        if (has_memo) {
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

        if (has_memo) {
            const char *ep = F->memo_epoch ? "ctx->S.store_epoch" : "1u";
            fprintf(o, "%s%s ", F->exported ? "" : "TB_FN ", F->out_arity == 0 ? "bool" : "TbTerm");
            emit_fn_name(o, &P, F->ask);
            fprintf(o, "(%sCtx *ctx", P.prefix);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", TbTerm a%d", a);
            fputs(") {\n", o);
            fprintf(o, "  if (ctx->S.memo_mask & (UINT32_C(1) << %d)) {\n", F->memo_bit);
            fprintf(o, "    uint32_t ep = %s;\n", ep);
            fprintf(o, "    TbTerm hit = tb_memo%d_get(&ctx->memo_%s, ep", F->in_arity, fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n", o);
            if (F->out_arity == 0)
                fputs("    if (hit == TB_MEMO_OK) return true;\n", o);
            else
                fputs("    if (hit != TB_NONE) return hit;\n", o);
            fprintf(o, "    %s res = %sbody_%s(ctx", F->out_arity == 0 ? "bool" : "TbTerm", P.prefix, fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n", o);
            /* Cache only positive/determined answers so absent-name refusals never stale across appends. */
            if (F->out_arity == 0) {
                fprintf(o, "    if (res) tb_memo%d_put(&ctx->memo_%s, ep", F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fputs(", TB_MEMO_OK);\n", o);
            } else {
                fprintf(o, "    if (res != TB_NONE) tb_memo%d_put(&ctx->memo_%s, ep", F->in_arity, fid);
                for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
                fputs(", res);\n", o);
            }
            fputs("    return res;\n  }\n", o);
            fprintf(o, "  return %sbody_%s(ctx", P.prefix, fid);
            for (int a = 0; a < F->in_arity; a++) fprintf(o, ", a%d", a);
            fputs(");\n}\n\n", o);
        }
    }

    /* Sequential admission actions. */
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
            P.nfuncs, P.nsyms, P.ntags, n_ap_flat, P.next_memo_bit);
}
