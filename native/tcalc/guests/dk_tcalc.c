/* Dedukti (Lambda-Pi Calculus Modulo Rewriting) verifier on tcalc (Row 5).
   Sorts, terms (Type, Kind, DB, Const, PVar, Joker, App, Lam, Pi), contexts,
   host-checked inputs (SPACE_HELPER), rule-derived head evidence (SPACE_HEAD), and typing judgments
   TYPED(ctx, term, type) (SPACE_THM, protected) are hash-consed tcalc terms
   and occurrences. Once sealed (tc_seal), SPACE_THM can only be populated by
   committing prepared steps (tc_commit_prepared) for the 8 Lambda-Pi-Modulo
   inference rules:
     1. R_SORT          (|- Type : Kind)
     2. R_CONST         (Gamma |- c : T_c)
     3. R_VAR           (Gamma |- x_i : T_i)
     4. R_PI            (Gamma |- A : Type, Gamma, x:A |- B : s ==> Gamma |- Pi x:A. B : s)
     5. R_LAM           (Gamma |- A : Type, Gamma, x:A |- t : B ==> Gamma |- \x:A. t : Pi x:A. B)
     6. R_APP           (Gamma |- f : Pi x:A. B, Gamma |- a : A ==> Gamma |- f a : B[x := a])
     7. R_CONV          (Gamma |- t : A, A ===_beta,delta,R B ==> Gamma |- t : B)
     8. R_REWRITE_ADMIT (Delta |- lhs : T, Delta |- rhs : T ==> admits [Delta] lhs --> rhs) */
#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700
#include <ctype.h>
#include <inttypes.h>
#include <setjmp.h>
#include <pthread.h>
#include <stddef.h>
#include "dk_guest.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "tcalc.h"
#include "tc_stack_guard.h"
#ifdef TC_USE_CESTA_EXPORT
#include "cesta/tc_scanner.export.h"
void tc_scanner_failure(void) { abort(); }
#endif

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

#include "dk_state.inc"

enum { SPACE_SORT = 0, SPACE_SIG = 1, SPACE_THM = 2, SPACE_HELPER = 3, SPACE_HEAD = 4 };

/* Only the selected guest can import completed conversion, substitution and lookup facts. */
static Occ dk_checked_input(Term fact) {
  return tc_import_fact(SPACE_HELPER, &dk->C_HELPER_CONV, fact);
}

/* Batch checking is unrestricted. A live caller may bound the WHNF/conv
 * search performed by one request and retry with a different allowance. */

static inline bool dk_tick(void) {
  if (!dk->g_bounded) return true;
  if (!dk->g_remaining) { dk->g_exhausted = true; return false; }
  --dk->g_remaining;
  return true;
}

static inline Occ commit_dk_step(int rule, const Occ *keep, const Term *inst) {
  if (dk->g_exhausted) return 0;
  TcPreparedStep step = { .rule = rule, .keep = keep, .inst = inst };
  TcAdmissionReceipt rec;
  return tc_commit_prepared(&step, &rec) ? rec.out : 0;
}

static inline bool commit_dk_step_rec(int rule, const Occ *keep, const Term *inst, TcAdmissionReceipt *rec) {
  if (dk->g_exhausted) return false;
  TcPreparedStep step = { .rule = rule, .keep = keep, .inst = inst };
  return tc_commit_prepared(&step, rec);
}

#define DK_STR2(x) #x
#define DK_STR(x) DK_STR2(x)

static uint32_t hash_bytes(const char *s, size_t n) {
#ifdef TC_USE_CESTA_EXPORT
  return tc_scanner_fnv1a32((cesta_read_bytes){ (const uint8_t *)s, n });
#else
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint8_t)s[i];
    h *= 16777619u;
  }
  return h ? h : 1u;
#endif
}

/* The run cannot go on for want of memory.  Nothing it has not decided becomes a refusal:
 * a conversion that could not be computed is not a conversion that fails. */
static void stop_without_verdict(const char *what) {
  if (dk->boundary) { dk->poisoned = true; longjmp(*dk->boundary,1); }
  fprintf(stderr, "dk_tcalc: no verdict: out of memory (%s)\n", what);
  exit(TC_STACK_GUARD_EXIT);
}

/* Keep recursive guest walks within the hosting thread's actual stack. A
 * resource stop abandons this call before any public authority is returned. */
static inline void dk_stack_room(void) {
  if (!dk->boundary) return;
  char marker;
  uintptr_t here=(uintptr_t)&marker;
  if (here < dk->stack_low || here >= dk->stack_high || here-dk->stack_low < 65536) {
    dk->poisoned=true;
    longjmp(*dk->boundary,1);
  }
}

static void dk_release(void *block) {
  if (!block) return;
  DkAllocation *p=(DkAllocation*)block-1;
  if (p->links.prev) p->links.prev->links.next=p->links.next;
  else dk->allocations=p->links.next;
  if (p->links.next) p->links.next->links.prev=p->links.prev;
  free(p);
}

static void *dk_resize(void *old, size_t bytes, const char *what) {
  if (bytes>SIZE_MAX-sizeof(DkAllocation)) stop_without_verdict(what);
  DkAllocation *p=old ? (DkAllocation*)old-1 : NULL;
  DkAllocation *prev=p ? p->links.prev : NULL, *next=p ? p->links.next : dk->allocations;
  p=realloc(p,sizeof(*p)+bytes);
  if (!p) stop_without_verdict(what);
  p->links.prev=prev; p->links.next=next;
  if (prev) prev->links.next=p; else dk->allocations=p;
  if (next) next->links.prev=p;
  return p+1;
}

static void *dk_zero(size_t entries, size_t width, const char *what) {
  if (width && entries>SIZE_MAX/width) stop_without_verdict(what);
  void *p=dk_resize(NULL,entries*width,what);
  return memset(p,0,entries*width);
}

/* A term the kernel has just built from arguments that were all present.  The kernel
 * answers 0 when its store cannot grow; a 0 that comes from an absent argument is an
 * ordinary failure and is passed on. */
static Term built(Term t, bool args_present) {
  if (!t && args_present) stop_without_verdict("term store");
  return t;
}

static inline NodeMeta *meta_of(Term t) {
  if ((size_t)t >= dk->nmeta_cap) {
    size_t nc = dk->nmeta_cap ? dk->nmeta_cap * 2 : (dk->g_live ? 256u : 1u << 20);
    while (nc <= (size_t)t) nc *= 2;
    NodeMeta *nm = dk_resize(dk->NMETA,nc * sizeof(NodeMeta),"term annotations");
    memset(nm + dk->nmeta_cap, 0, (nc - dk->nmeta_cap) * sizeof(NodeMeta));
    dk->NMETA = nm;
    dk->nmeta_cap = nc;
  }
  return &dk->NMETA[t];
}

/* ---- Modules ----
 * Every file is a module named after it, as in Dedukti.  A symbol is stored under
 * the key "module.name": `m.x` is the x that module m declared and nothing else.
 * An unqualified x is the current module's x; when the current module has none,
 * it is the x of the module loaded most recently before it in the same --chain
 * (Kontroli's shared context, which the chained corpora use). */

static bool module_enter(const char *path) {
  const char *base = path, *end;
  for (const char *p = path; *p; p++) if (*p == '/') base = p + 1;
  end = base + strlen(base);
  if (end - base > 3 && memcmp(end - 3, ".dk", 3) == 0) end -= 3;
  if (*base == '<') { base = "selftest"; end = base + 8; }
  size_t len = (size_t)(end - base);
  for (uint32_t i = 0; i < dk->g_nmodules; i++) {
    if (strlen(dk->g_modules[i]) == len && memcmp(dk->g_modules[i], base, len) == 0) {
      dk->g_cur_module = i;
      return true;
    }
  }
  if (dk->g_nmodules == DK_MAX_MODULES) { dk->g_no_verdict = "a run over more than " DK_STR(DK_MAX_MODULES) " modules"; return false; }
  char *name = dk_resize(NULL,len + 1,"module name");
  memcpy(name, base, len);
  name[len] = '\0';
  dk->g_cur_module = dk->g_nmodules;
  dk->g_modules[dk->g_nmodules++] = name;
  return true;
}

static int module_lookup(const char *s, size_t len) {
  for (uint32_t i=0; i<dk->g_nmodules; ++i)
    if (strlen(dk->g_modules[i]) == len && !memcmp(dk->g_modules[i],s,len)) return (int)i;
  return -1;
}

static uint32_t sym_hash(uint32_t mod, const char *name, size_t len) {
  return hash_bytes(name,len) ^ (mod*UINT32_C(2654435761));
}

static uint32_t sym_lookup(uint32_t mod, const char *s, size_t len) {
  if (!dk->sym_tab_cap) return 0;
  uint32_t h = sym_hash(mod,s,len);
  size_t mask = dk->sym_tab_cap - 1;
  for (size_t i=h & mask;; i=(i+1)&mask) {
    uint32_t id=dk->sym_tab[i];
    if (!id) return 0;
    if (dk->syms[id].hash==h && dk->syms[id].module==mod && dk->syms[id].len==len && !memcmp(dk->syms[id].text,s,len)) return id;
  }
}

static uint32_t sym_visible(uint32_t mod, const char *s, size_t len) {
  uint32_t id=sym_lookup(mod,s,len);
  return id && dk->syms[id].declared && (!dk->syms[id].is_private || mod==dk->g_cur_module) ? id : 0;
}

static uint32_t sym_intern_n(const char *s, size_t len);

static uint32_t sym_resolve(const char *s, size_t len, bool plain) {
  const char *dot = plain ? memchr(s,'.',len) : NULL;
  if (dot) {
    size_t modlen=(size_t)(dot-s);
    int mod=module_lookup(s,modlen);
    return mod < 0 ? 0 : sym_visible((uint32_t)mod,dot+1,len-modlen-1);
  }
  uint32_t id=sym_visible(dk->g_cur_module,s,len);
  if (id || dk->g_live) return id;
  /* Retain the shared unqualified namespace of the legacy batch --chain
   * route. In a live session imported declarations require their module. */
  for (uint32_t i=dk->g_nmodules; i>0; --i) {
    if (i-1!=dk->g_cur_module && (id=sym_visible(i-1,s,len))) return id;
  }
  return 0;
}

static uint32_t sym_declare(const char *s, size_t len, bool plain) {
  if (plain && memchr(s,'.',len)) return 0;
  return sym_intern_n(s,len);
}

static uint32_t sym_intern_n(const char *s, size_t len) {
  uint32_t existing = sym_lookup(dk->g_cur_module,s,len);
  if (existing) return existing;
  uint32_t h = sym_hash(dk->g_cur_module,s,len);
  if (dk->nsyms + 1 >= dk->capsyms) {
    uint32_t nc = dk->capsyms ? dk->capsyms * 2 : 1024;
    dk->syms = dk_resize(dk->syms,(size_t)nc * sizeof(DkSym),"symbols");
    dk->capsyms = nc;
  }
  if ((size_t)(dk->nsyms + 1) * 2 >= dk->sym_tab_cap) {
    size_t nc = dk->sym_tab_cap ? dk->sym_tab_cap * 2 : 2048;
    dk_release(dk->sym_tab);
    dk->sym_tab = dk_zero(nc,sizeof(uint32_t),"symbol index");
    dk->sym_tab_cap = nc;
    size_t mask = nc - 1;
    for (uint32_t j = 1; j <= dk->nsyms; j++) {
      size_t k = dk->syms[j].hash & mask;
      while (dk->sym_tab[k]) k = (k + 1) & mask;
      dk->sym_tab[k] = j;
    }
  }
  uint32_t id = ++dk->nsyms;
  DkSym *e = &dk->syms[id];
  memset(e, 0, sizeof(*e));
  e->text = dk_resize(NULL,len + 1,"symbol name");
  memcpy(e->text, s, len);
  e->text[len] = '\0';
  e->len = (uint32_t)len;
  e->hash = h;
  e->module = dk->g_cur_module;
  e->nterm = built(tc_name((uint16_t)dk->S_NAME, tc_fresh_name()), true);
  meta_of(e->nterm)->uval = id;
  size_t mask = dk->sym_tab_cap - 1;
  size_t slot = h & mask;
  while (dk->sym_tab[slot]) slot = (slot + 1) & mask;
  dk->sym_tab[slot] = id;
  return id;
}

/* ---- Term constructors on tcalc ---- */
/* A submitted index is a syntax label. Sparse storage keeps the size of the
 * index separate from the number of labels the session has actually used. */
static size_t int_slot(IntTerm *table, size_t capacity, uint32_t index) {
  size_t slot = ((uint64_t)index * UINT64_C(2654435761)) & (capacity - 1);
  while (table[slot].term && table[slot].index != index)
    slot = (slot + 1) & (capacity - 1);
  return slot;
}

static inline Term mk_int(uint32_t n) {
  if (dk->int_terms_count * 2 >= dk->int_terms_cap) {
    size_t capacity = dk->int_terms_cap ? dk->int_terms_cap * 2 : 32;
    IntTerm *table = dk_zero(capacity,sizeof(*table),"integer terms");
    for (size_t i = 0; i < dk->int_terms_cap; ++i) {
      if (dk->int_terms[i].term)
        table[int_slot(table, capacity, dk->int_terms[i].index)] = dk->int_terms[i];
    }
    dk_release(dk->int_terms);
    dk->int_terms = table;
    dk->int_terms_cap = capacity;
  }
  size_t slot = int_slot(dk->int_terms, dk->int_terms_cap, n);
  if (!dk->int_terms[slot].term) {
    Term t = built(tc_name((uint16_t)dk->S_INT, tc_fresh_name()), true);
    meta_of(t)->uval = n;
    dk->int_terms[slot] = (IntTerm){n,t};
    ++dk->int_terms_count;
  }
  return dk->int_terms[slot].term;
}

static inline uint32_t int_val(Term t) {
  return meta_of(t)->uval;
}

static Term mk_tm_db(uint32_t idx) {
  Term a[1] = { mk_int(idx) };
  Term t = built(tc_app(dk->C_TM_DB, a), true);
  NodeMeta *m = meta_of(t);
  if (!m->init) { m->init = 1; m->fv = idx + 1u; m->has_pvar = 0; }
  return t;
}

static Term mk_tm_const(uint32_t sym_id) {
  Term a[1] = { dk->syms[sym_id].nterm };
  Term t = built(tc_app(dk->C_TM_CONST, a), a[0] != 0);
  NodeMeta *m = meta_of(t);
  if (!m->init) { m->init = 1; m->fv = 0; m->has_pvar = 0; m->uval = sym_id; }
  return t;
}

static Term mk_tm_pvar(uint32_t idx) {
  Term a[1] = { mk_int(idx) };
  Term t = built(tc_app(dk->C_TM_PVAR, a), true);
  NodeMeta *m = meta_of(t);
  if (!m->init) { m->init = 1; m->fv = 0; m->has_pvar = 1; m->uval = idx; }
  return t;
}

static Term mk_tm_joker(uint32_t idx) {
  Term a[1] = { mk_int(idx) };
  Term t = built(tc_app(dk->C_TM_JOKER, a), true);
  NodeMeta *m = meta_of(t);
  if (!m->init) { m->init = 1; m->fv = 0; m->has_pvar = 1; m->uval = idx; }
  return t;
}

static Term mk_tm_ap(Term f, Term x) {
  Term a[2] = { f, x };
  Term t = built(tc_app(dk->C_TM_AP, a), f && x);
  NodeMeta *m = meta_of(t);
  if (!m->init) {
    NodeMeta mf = *meta_of(f), mx = *meta_of(x);
    m = meta_of(t);
    m->init = 1;
    m->fv = mf.fv > mx.fv ? mf.fv : mx.fv;
    m->has_pvar = (uint8_t)(mf.has_pvar | mx.has_pvar);
  }
  return t;
}

static Term mk_tm_lam(Term opt_dom, Term body) {
  if (!opt_dom) opt_dom = dk->T_NONE;
  Term a[2] = { opt_dom, body };
  Term t = built(tc_app(dk->C_TM_LAM, a), opt_dom && body);
  NodeMeta *m = meta_of(t);
  if (!m->init) {
    NodeMeta md = *meta_of(opt_dom), mb = *meta_of(body);
    m = meta_of(t);
    m->init = 1;
    uint32_t bfv = mb.fv > 0 ? mb.fv - 1u : 0u;
    m->fv = md.fv > bfv ? md.fv : bfv;
    m->has_pvar = (uint8_t)(md.has_pvar | mb.has_pvar);
  }
  return t;
}

static Term mk_tm_pi(Term dom, Term cod) {
  Term a[2] = { dom, cod };
  Term t = built(tc_app(dk->C_TM_PI, a), dom && cod);
  NodeMeta *m = meta_of(t);
  if (!m->init) {
    NodeMeta md = *meta_of(dom), mc = *meta_of(cod);
    m = meta_of(t);
    m->init = 1;
    uint32_t cfv = mc.fv > 0 ? mc.fv - 1u : 0u;
    m->fv = md.fv > cfv ? md.fv : cfv;
    m->has_pvar = (uint8_t)(md.has_pvar | mc.has_pvar);
  }
  return t;
}

static Term mk_ctx_cons(Term tp, Term tail) {
  Term a[2] = { tp, tail };
  return built(tc_app(dk->C_CTX_CONS, a), tp && tail);
}

static Term ctx_nth_shifted(Term ctx, uint32_t idx);

/* ---- Operation cache for shift & instantiate ---- */
enum { OP_TM_SHIFT = 1, OP_TM_INST = 2 };

static inline uint32_t op_slot_idx(uint8_t op, Term a, Term b, uint32_t p, int32_t amt) {
  uint64_t h = (uint64_t)a * 0x9e3779b97f4a7c15ULL ^
               (uint64_t)b * 0xc2b2ae3d27d4eb4fULL ^
               ((uint64_t)op << 52) ^ ((uint64_t)p << 18) ^ (uint32_t)amt;
  h ^= h >> 29;
  return (uint32_t)h & (OP_CACHE_SIZE - 1u);
}

static Term tm_shift(Term m, uint32_t cutoff, int32_t amount) {
  dk_stack_room();
  if (!m || amount == 0 || meta_of(m)->fv <= cutoff) return m;
  if (cutoff == 0 && amount == 1 && meta_of(m)->shift1) return meta_of(m)->shift1;
  uint32_t slot = op_slot_idx(OP_TM_SHIFT, m, 0, cutoff, amount);
  OpSlot *s = &dk->op_cache[slot];
  if (s->op == OP_TM_SHIFT && s->a == m && s->param == cutoff && s->amount == amount)
    return s->res;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  Term r = m;
  if (hc == dk->C_TM_DB) {
    uint32_t idx = int_val(a[0]);
    if (idx >= cutoff) {
      int64_t shifted = (int64_t)idx + amount;
      if (shifted < 0 || shifted >= UINT32_MAX) {
        if (dk->boundary) { dk->g_exhausted=true; longjmp(*dk->boundary,1); }
        fputs("dk_tcalc: no verdict: de Bruijn index outside representable range\n",stderr);
        exit(TC_STACK_GUARD_EXIT);
      }
      r = mk_tm_db((uint32_t)shifted);
    }
  } else if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term f2 = tm_shift(f, cutoff, amount);
    Term x2 = tm_shift(x, cutoff, amount);
    if (f2 != f || x2 != x) r = mk_tm_ap(f2, x2);
  } else if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], b = a[1];
    Term dom2 = (dom == dk->T_NONE) ? dk->T_NONE : tm_shift(dom, cutoff, amount);
    Term b2 = tm_shift(b, cutoff + 1u, amount);
    if (dom2 != dom || b2 != b)
      r = hc == dk->C_TM_LAM ? mk_tm_lam(dom2, b2) : mk_tm_pi(dom2, b2);
  }
  if (cutoff == 0 && amount == 1) meta_of(m)->shift1 = r;
  else *s = (OpSlot){ m, 0, r, cutoff, amount, OP_TM_SHIFT };
  return r;
}

static Term tm_instantiate(Term m, uint32_t depth, Term sub) {
  dk_stack_room();
  if (!m || !sub || meta_of(m)->fv <= depth) return m;
  uint32_t slot = op_slot_idx(OP_TM_INST, m, sub, depth, 0);
  OpSlot *s = &dk->op_cache[slot];
  if (s->op == OP_TM_INST && s->a == m && s->b == sub && s->param == depth)
    return s->res;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  Term r = m;
  if (hc == dk->C_TM_DB) {
    uint32_t idx = int_val(a[0]);
    if (idx < depth) r = m;
    else if (idx == depth) r = tm_shift(sub, 0, (int32_t)depth);
    else r = mk_tm_db(idx - 1u);
  } else if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term f2 = tm_instantiate(f, depth, sub);
    Term x2 = tm_instantiate(x, depth, sub);
    if (f2 != f || x2 != x) r = mk_tm_ap(f2, x2);
  } else if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], b = a[1];
    Term dom2 = (dom == dk->T_NONE) ? dk->T_NONE : tm_instantiate(dom, depth, sub);
    Term b2 = tm_instantiate(b, depth + 1u, sub);
    if (dom2 != dom || b2 != b)
      r = hc == dk->C_TM_LAM ? mk_tm_lam(dom2, b2) : mk_tm_pi(dom2, b2);
  }
  *s = (OpSlot){ m, sub, r, depth, 0, OP_TM_INST };
  return r;
}

static Term tm_subst_pvars(Term m, const Term *bound, uint32_t lift) {
  dk_stack_room();
  if (!m || !meta_of(m)->has_pvar) return m;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_PVAR) {
    uint32_t idx = int_val(a[0]);
    Term b = bound[idx];
    return b ? tm_shift(b, 0, (int32_t)lift) : m;
  }
  if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term f2 = tm_subst_pvars(f, bound, lift);
    Term x2 = tm_subst_pvars(x, bound, lift);
    return (f2 == f && x2 == x) ? m : mk_tm_ap(f2, x2);
  }
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], b = a[1];
    Term dom2 = (dom == dk->T_NONE) ? dk->T_NONE : tm_subst_pvars(dom, bound, lift);
    Term b2 = tm_subst_pvars(b, bound, lift + 1u);
    if (dom2 == dom && b2 == b) return m;
    return hc == dk->C_TM_LAM ? mk_tm_lam(dom2, b2) : mk_tm_pi(dom2, b2);
  }
  return m;
}

static Term ctx_nth_shifted(Term ctx, uint32_t idx) {
  uint32_t cur = 0;
  for (;;) {
    uint8_t k; uint32_t h; int ar; const Term *a;
    tc_node(ctx, &k, &h, &ar, &a);
    if ((int)h != dk->C_CTX_CONS) return 0;
    if (cur == idx) return tm_shift(a[0], 0, (int32_t)(idx + 1u));
    ctx = a[1];
    cur++;
  }
}

/* ---- WHNF reduction & Pattern Matching ---- */
static Term dk_whnf(Term m);

/* Matching profile.  By default a left-hand side matches every instance of it, as the matching
 * relation of lambda-Pi modulo rewriting defines (a pattern variable stands for any term whose
 * free variables, among the pattern's own binders, are the ones it is applied to; a repeated
 * variable stands for equal terms), modulo eta when eta is part of the conversion.  Dedukti
 * (0b67dab) leaves two kinds of instance unmatched (dk-controls/known-differences/):
 *  - a pattern variable occurring at least twice under the pattern's binders, whose instance
 *    has a normal form that mentions a variable of the redex's own context;
 *  - with --eta, a target that is not an abstraction, against an abstraction pattern.
 * --dk-matching leaves them unmatched too, for pattern variables applied to no bound variable.
 * It does not reproduce Dedukti's invalid matches (a missing binder-index adjustment in its
 * matcher also matches, for example, g (u => c u q) against g (x => c F F)); every mode of
 * this checker refuses those. */

static bool dk_conv(Term a, Term b);

/* Does m mention one of the d variables bound most recently around it?
 * lo counts the binders of m itself that the walk has gone under. */
static bool tm_mentions_inner(Term m, uint32_t lo, uint32_t d) {
  dk_stack_room();
  if (!m || d == 0 || meta_of(m)->fv <= lo) return false;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_DB) {
    uint32_t idx = int_val(a[0]);
    return idx >= lo && idx - lo < d;
  }
  if (hc == dk->C_TM_AP)
    return tm_mentions_inner(a[0], lo, d) || tm_mentions_inner(a[1], lo, d);
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI)
    return (a[0] != dk->T_NONE && tm_mentions_inner(a[0], lo, d)) ||
           tm_mentions_inner(a[1], lo + 1u, d);
  return false;
}

/* Does the normal form of m mention a variable of the context m lives in?  lo counts the
 * binders of m the walk has gone under.  Reduction never adds a free variable, so a part of m
 * that mentions none is not normalized. */
static bool nf_mentions_context(Term m, uint32_t lo) {
  dk_stack_room();
  if (!m || meta_of(m)->fv <= lo) return false;
  m = dk_whnf(m);
  if (meta_of(m)->fv <= lo) return false;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_DB) return int_val(a[0]) >= lo;
  if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];                         /* copied: normalizing creates terms */
    return nf_mentions_context(f, lo) || nf_mentions_context(x, lo);
  }
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], body = a[1];
    return (dom != dk->T_NONE && nf_mentions_context(dom, lo)) || nf_mentions_context(body, lo + 1u);
  }
  return false;
}

/* Bind pattern variable idx to tgt, which sits under `depth` binders of the
 * pattern.  The variable is not applied to those binders' variables, so tgt may
 * not mention them; it is recorded as a term of the redex's own context. */
static bool bind_pat_var(uint32_t idx, Term tgt, uint32_t depth, PatMatch *pm) {
  if (depth > 0) {
    if (tm_mentions_inner(tgt, 0, depth)) return false;
    tgt = tm_shift(tgt, 0, -(int32_t)depth);
    /* Under --dk-matching, as in Dedukti: no match for a variable used twice under the pattern's
     * binders when the normal form of its instance mentions the redex's context. */
    if (pm->under_binders[idx] < 2) pm->under_binders[idx]++;
    if (pm->under_binders[idx] == 2 && !dk->g_complete_matching && nf_mentions_context(tgt, 0)) return false;
  }
  if (!pm->term[idx]) {
    pm->term[idx] = tgt;
    return true;
  }
  return dk_conv(pm->term[idx], tgt);
}

static bool match_spine(Term pat, Term tgt, PatMatch *pm, uint32_t depth);
static bool match_applied_pat_var(Term pat, uint32_t nargs, Term tgt, PatMatch *pm, uint32_t depth);

static bool match_pat(Term pat, Term tgt, PatMatch *pm, uint32_t depth) {
  dk_stack_room();
  uint8_t pk; uint32_t ph; int par; const Term *pa;
  tc_node(pat, &pk, &ph, &par, &pa);
  int phc = (int)ph;
  /* Matching modulo eta (see g_complete_matching). */
  bool eta_match = dk->g_eta && dk->g_complete_matching;
  /* A wildcard is a pattern variable used once: like one, it cannot stand for a term that
   * mentions the pattern's own bound variables. */
  if (phc == dk->C_TM_JOKER) return depth == 0 || !tm_mentions_inner(tgt, 0, depth);
  if (phc == dk->C_TM_PVAR) return bind_pat_var(int_val(pa[0]), tgt, depth, pm);
  if (phc == dk->C_TM_LAM) {
    Term pbody = pa[1];
    Term wt = dk_whnf(tgt);
    uint8_t tk; uint32_t th; int tar; const Term *ta;
    tc_node(wt, &tk, &th, &tar, &ta);
    uint8_t bk; uint32_t bh; int bar; const Term *ba;
    tc_node(pbody, &bk, &bh, &bar, &ba);
    if ((int)bh == dk->C_TM_AP) {
      Term pf = ba[0], px = ba[1];
      uint8_t fk, xk; uint32_t fh, xh; int far, xar; const Term *fa, *xa;
      tc_node(pf, &fk, &fh, &far, &fa);
      tc_node(px, &xk, &xh, &xar, &xa);
      if ((int)fh == dk->C_TM_PVAR && (int)xh == dk->C_TM_DB && int_val(xa[0]) == 0) {
        /* (x => F x) binds F to the abstraction itself.  A target that is not
         * an abstraction matches only when matching is modulo eta. */
        if ((int)th != dk->C_TM_LAM && !eta_match) return false;
        return bind_pat_var(int_val(fa[0]), tgt, depth, pm);
      }
    }
    if ((int)th == dk->C_TM_LAM) return match_pat(pbody, ta[1], pm, depth + 1u);
    /* Not an abstraction: modulo eta it stands for  y => tgt y. */
    if (!eta_match) return false;
    return match_pat(pbody, mk_tm_ap(tm_shift(wt, 0, 1), mk_tm_db(0)), pm, depth + 1u);
  }
  if (phc == dk->C_TM_DB) {
    /* A variable bound by the pattern stands for itself. */
    uint32_t want = int_val(pa[0]);
    Term wt = dk_whnf(tgt);
    uint8_t tk; uint32_t th; int tar; const Term *ta;
    tc_node(wt, &tk, &th, &tar, &ta);
    return (int)th == dk->C_TM_DB && int_val(ta[0]) == want;
  }
  if (phc != dk->C_TM_AP) {
    /* A constant without arguments. */
    if (phc != dk->C_TM_CONST) return false;
    return match_spine(pat, dk_whnf(tgt), pm, depth);
  }
  /* An application: what it means depends on the head of its spine. */
  Term head = pat;
  uint32_t nargs = 0;
  uint8_t hk; uint32_t hh; int har; const Term *ha;
  for (;;) {
    tc_node(head, &hk, &hh, &har, &ha);
    if ((int)hh != dk->C_TM_AP) break;
    nargs++;
    head = ha[0];
  }
  if ((int)hh == dk->C_TM_PVAR || (int)hh == dk->C_TM_JOKER)
    return match_applied_pat_var(pat, nargs, tgt, pm, depth);
  /* A constant or a pattern-bound variable applied to sub-patterns: the target, in weak
   * head normal form, must have the same head and as many arguments, each matching. */
  return match_spine(pat, dk_whnf(tgt), pm, depth);
}

/* pat is a constant or a pattern-bound variable applied to sub-patterns, tgt a term in weak
 * head normal form.  Succeeds if tgt has the same head applied to as many arguments and every
 * argument matches its sub-pattern, the first argument first.  The lengths and the heads are
 * compared before any argument is matched, so a failed spine binds nothing. */
static bool match_spine(Term pat, Term tgt, PatMatch *pm, uint32_t depth) {
  dk_stack_room();
  uint8_t pk, tk; uint32_t ph, th; int par, tar; const Term *pa, *ta;
  tc_node(pat, &pk, &ph, &par, &pa);
  tc_node(tgt, &tk, &th, &tar, &ta);
  if ((int)ph == dk->C_TM_CONST)
    return (int)th == dk->C_TM_CONST && meta_of(pat)->uval == meta_of(tgt)->uval;
  if ((int)ph == dk->C_TM_DB)
    return (int)th == dk->C_TM_DB && int_val(pa[0]) == int_val(ta[0]);
  if ((int)ph != dk->C_TM_AP || (int)th != dk->C_TM_AP) return false;
  Term pf = pa[0], px = pa[1], tf = ta[0], tx = ta[1];   /* copied: matching creates terms */
  return match_spine(pf, tf, pm, depth) && match_pat(px, tx, pm, depth);
}

/* The body of the abstraction that solves  F x_1 ... x_n = m  for F, where m sits under
 * `depth` binders of the pattern and the x_k are distinct variables among them (vars[k-1]
 * is the index of x_k).  In the result x_k is the k-th abstracted variable and the
 * variables of the redex's own context are lowered past the pattern's binders.  Returns 0
 * if m mentions a pattern-bound variable that is not one of the x_k.  lo counts the binders
 * of m itself that the walk has gone under. */
static Term tm_applied_pat_var_body(Term m, uint32_t lo, uint32_t depth, const uint32_t *vars, uint32_t n) {
  dk_stack_room();
  if (!m) return 0;
  if (meta_of(m)->fv <= lo) return m;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_DB) {
    uint32_t idx = int_val(a[0]);
    if (idx < lo) return m;
    uint32_t free_idx = idx - lo;
    if (free_idx >= depth) return mk_tm_db(lo + n + (free_idx - depth));
    for (uint32_t j = 0; j < n; j++)
      if (vars[j] == free_idx) return mk_tm_db(lo + (n - 1u - j));
    return 0;
  }
  if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term f2 = tm_applied_pat_var_body(f, lo, depth, vars, n);
    if (!f2) return 0;
    Term x2 = tm_applied_pat_var_body(x, lo, depth, vars, n);
    if (!x2) return 0;
    return (f2 != f || x2 != x) ? mk_tm_ap(f2, x2) : m;
  }
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], b = a[1];
    Term dom2 = dom;
    if (dom != dk->T_NONE) {
      dom2 = tm_applied_pat_var_body(dom, lo, depth, vars, n);
      if (!dom2) return 0;
    }
    Term b2 = tm_applied_pat_var_body(b, lo + 1u, depth, vars, n);
    if (!b2) return 0;
    if (dom2 == dom && b2 == b) return m;
    return hc == dk->C_TM_LAM ? mk_tm_lam(dom2, b2) : mk_tm_pi(dom2, b2);
  }
  return m;
}

/* pat is a pattern variable F (or a wildcard) applied to nargs arguments, under `depth`
 * binders of the pattern.  It matches when the arguments are distinct variables bound by
 * the pattern (a Miller pattern) and tgt mentions no other pattern-bound variable; F is
 * then the abstraction of tgt over those variables. */
static bool match_applied_pat_var(Term pat, uint32_t nargs, Term tgt, PatMatch *pm, uint32_t depth) {
  if (nargs == 0 || nargs > depth) return false;
  uint32_t vars[nargs];
  Term head = pat;
  for (uint32_t i = nargs; i-- > 0; ) {            /* the last argument is the outermost */
    uint8_t k, xk; uint32_t h, xh; int ar, xar; const Term *a, *xa;
    tc_node(head, &k, &h, &ar, &a);
    Term arg = a[1];
    head = a[0];
    tc_node(arg, &xk, &xh, &xar, &xa);
    if ((int)xh != dk->C_TM_DB) return false;
    vars[i] = int_val(xa[0]);
    if (vars[i] >= depth) return false;
  }
  for (uint32_t i = 0; i < nargs; i++)
    for (uint32_t j = i + 1u; j < nargs; j++)
      if (vars[i] == vars[j]) return false;
  uint8_t fk; uint32_t fh; int far; const Term *fa;
  tc_node(head, &fk, &fh, &far, &fa);
  bool wildcard = (int)fh == dk->C_TM_JOKER;
  uint32_t idx = int_val(fa[0]);
  Term body = tm_applied_pat_var_body(tgt, 0, depth, vars, nargs);
  if (!body) return false;
  if (wildcard) return true;                       /* an applied wildcard binds nothing */
  for (uint32_t i = 0; i < nargs; i++) body = mk_tm_lam(dk->T_NONE, body);
  if (!pm->term[idx]) {
    pm->term[idx] = body;
    return true;
  }
  return dk_conv(pm->term[idx], body);
}

static Term dk_whnf(Term m) {
  dk_stack_room();
  if (!m) return 0;
  NodeMeta *mm = meta_of(m);
  if (mm->fv == 0 && !mm->has_pvar && mm->whnf_gen == dk->g_whnf_gen && mm->whnf)
    return mm->whnf;

  Term stack_buf[256];
  Term *stack = stack_buf;
  uint32_t sp = 0, cap = 256;
  Term cur = m;

  for (;;) {
    if (!dk_tick()) break;
    uint8_t k; uint32_t h; int ar; const Term *a;
    tc_node(cur, &k, &h, &ar, &a);
    int hc = (int)h;
    if (hc == dk->C_TM_AP) {
      if (sp == cap) {
        uint32_t nc = cap * 2;
        Term *ns = dk_resize(NULL,(size_t)nc * sizeof(Term),"argument stack");
        memcpy(ns, stack, (size_t)sp * sizeof(Term));
        if (stack != stack_buf) dk_release(stack);
        stack = ns;
        cap = nc;
      }
      stack[sp++] = a[1];
      cur = a[0];
      continue;
    }
    if (hc == dk->C_TM_LAM && sp > 0) {
      Term body = a[1];
      Term arg = stack[--sp];
      cur = tm_instantiate(body, 0, arg);
      continue;
    }
    if (hc == dk->C_TM_CONST) {
      uint32_t sym = meta_of(cur)->uval;
      DkSym *e = &dk->syms[sym];
      bool fired = false;
      for (uint32_t r = 0; r < e->nrules; r++) {
        DkRule *rl = &e->rules[r];
        if (sp < rl->nargs) continue;
        PatMatch pm;
        memset(pm.term, 0, rl->npvars * sizeof(Term));
        memset(pm.under_binders, 0, rl->npvars);
        bool ok = true;
        for (uint32_t j = 0; j < rl->nargs; j++) {
          Term arg = stack[sp - 1u - j];
          if (!match_pat(rl->pats[j], arg, &pm, 0)) {
            ok = false;
            break;
          }
        }
        if (ok) {
          sp -= rl->nargs;
          cur = tm_subst_pvars(rl->rhs, pm.term, 0);
          fired = true;
          break;
        }
      }
      if (fired) continue;
      if (e->def) {
        cur = e->def;
        continue;
      }
    }
    break;
  }

  if (dk->g_exhausted) {
    if (stack != stack_buf) dk_release(stack);
    return m;
  }
  Term res = cur;
  while (sp > 0) {
    res = mk_tm_ap(res, stack[--sp]);
  }
  if (stack != stack_buf) dk_release(stack);

  mm = meta_of(m);
  if (mm->fv == 0 && !mm->has_pvar) {
    mm->whnf = res;
    mm->whnf_gen = dk->g_whnf_gen;
  }
  NodeMeta *mr = meta_of(res);
  if (mr->fv == 0 && !mr->has_pvar) {
    mr->whnf = res;
    mr->whnf_gen = dk->g_whnf_gen;
  }
  return res;
}

static bool dk_conv(Term a, Term b) {
  dk_stack_room();
  while (a != b) {
    if (!dk_tick()) return false;
    a = dk_whnf(a);
    b = dk_whnf(b);
    if (a == b) return true;
    uint8_t ak, bk; uint32_t ah, bh; int aar, bar; const Term *aa, *ba;
    tc_node(a, &ak, &ah, &aar, &aa);
    tc_node(b, &bk, &bh, &bar, &ba);
    int ahc = (int)ah, bhc = (int)bh;
    if (ahc == dk->C_TM_PI && bhc == dk->C_TM_PI) {
      Term ad = aa[0], ac = aa[1], bd = ba[0], bc = ba[1];
      if (!dk_conv(ad, bd)) return false;
      a = ac; b = bc;
      continue;
    }
    if (ahc == dk->C_TM_LAM && bhc == dk->C_TM_LAM) {
      Term ad = aa[0], ac = aa[1], bd = ba[0], bc = ba[1];
      if (ad != dk->T_NONE && bd != dk->T_NONE && !dk_conv(ad, bd)) return false;
      a = ac; b = bc;
      continue;
    }
    /* Eta conversion: (\x. body) ~ f  iff  body ~ (shift(f, 1) DB(0)) */
    if (dk->g_eta && ahc == dk->C_TM_LAM) {
      a = aa[1];
      b = mk_tm_ap(tm_shift(b, 0, 1), mk_tm_db(0));
      continue;
    }
    if (dk->g_eta && bhc == dk->C_TM_LAM) {
      b = ba[1];
      a = mk_tm_ap(tm_shift(a, 0, 1), mk_tm_db(0));
      continue;
    }
    if (ahc == dk->C_TM_AP && bhc == dk->C_TM_AP) {
      /* Compare spine heads first to fail fast on distinct constants/vars */
      Term astack[256], bstack[256];
      uint32_t an = 0, bn = 0;
      Term ahead = a, bhead = b;
      while ((int)ah == dk->C_TM_AP && an < 256) {
        astack[an++] = aa[1];
        ahead = aa[0];
        tc_node(ahead, &ak, &ah, &aar, &aa);
      }
      while ((int)bh == dk->C_TM_AP && bn < 256) {
        bstack[bn++] = ba[1];
        bhead = ba[0];
        tc_node(bhead, &bk, &bh, &bar, &ba);
      }
      if (an != bn || !dk_conv(ahead, bhead)) return false;
      for (uint32_t i = an; i > 1; i--) {
        if (!dk_conv(astack[i - 1], bstack[i - 1])) return false;
      }
      a = astack[0];
      b = bstack[0];
      continue;
    }
    return false;
  }
  return true;
}

/* ---- Firing the 8 Lambda-Pi-Modulo rules on tcalc ---- */
static Occ dk_infer(Term ctx, Term m, const Term *pvar_tps, Term *out_tp);
static Occ dk_check(Term ctx, Term m, Term expected_tp, const Term *pvar_tps);
static Occ dk_infer_fresh(Term ctx, Term m, const Term *pvar_tps, Term *out_tp);
static Occ dk_check_fresh(Term ctx, Term m, Term expected_tp, const Term *pvar_tps);

/* A cached answer is a protected occurrence in this very world. Rule
 * installation changes conversion, and the active module changes visibility.
 * Pattern elaboration has an additional local environment and bypasses this
 * cache. Public calls still issue distinct occurrences in the live history. */
static DkJudgmentMemo *dk_memo_slot(Term ctx, Term term, Term expected) {
  uint32_t h=ctx*UINT32_C(0x9e3779b1) + term*UINT32_C(0x85ebca77) + expected*UINT32_C(0xc2b2ae3d);
  h^=h>>16;
  size_t i=(size_t)h & (dk->typing_memo_cap-1);
  for (;;) {
    DkJudgmentMemo *e=&dk->typing_memo[i];
    if (!e->typing || e->revision!=dk->g_theory_revision || e->module!=dk->g_cur_module ||
        (e->ctx==ctx && e->term==term && e->expected==expected)) return e;
    i=(i+1)&(dk->typing_memo_cap-1);
  }
}

static void dk_memo_grow(void) {
  DkJudgmentMemo *old=dk->typing_memo;
  size_t cap=dk->typing_memo_cap;
  if (cap>SIZE_MAX/2/sizeof(*old)) stop_without_verdict("typing memo");
  dk->typing_memo_cap=cap ? 2*cap : 256;
  dk->typing_memo=dk_zero(dk->typing_memo_cap,sizeof(*old),"typing memo");
  for (size_t i=0;i<cap;++i) {
    DkJudgmentMemo e=old[i];
    if (e.typing && e.module==dk->g_cur_module && e.revision==dk->g_theory_revision)
      *dk_memo_slot(e.ctx,e.term,e.expected)=e;
  }
  dk_release(old);
}

static Occ dk_memoized_typing(Term ctx,Term m,Term expected,Term *out) {
  if (!dk->typing_memo_cap) dk_memo_grow();
  if (dk->typing_memo_revision!=dk->g_theory_revision || dk->typing_memo_module!=dk->g_cur_module) {
    if (dk->typing_memo_module!=dk->g_cur_module)
      memset(dk->typing_memo,0,dk->typing_memo_cap*sizeof(*dk->typing_memo));
    dk->typing_memo_used=0;
    dk->typing_memo_revision=dk->g_theory_revision;
    dk->typing_memo_module=dk->g_cur_module;
  }
  DkJudgmentMemo *e=dk_memo_slot(ctx,m,expected);
  if (e->typing && e->revision==dk->g_theory_revision && e->module==dk->g_cur_module) {
    if (out) *out=e->inferred;
    return e->typing;
  }
  Term inferred=0;
  Occ proof=expected ? dk_check_fresh(ctx,m,expected,NULL) : dk_infer_fresh(ctx,m,NULL,&inferred);
  if (out) *out=inferred;
  if (!proof || dk->g_exhausted || dk->g_no_verdict) return 0;
  if (dk->typing_memo_used>=dk->typing_memo_cap/2) dk_memo_grow();
  e=dk_memo_slot(ctx,m,expected);
  if (!e->typing || e->revision!=dk->g_theory_revision || e->module!=dk->g_cur_module) ++dk->typing_memo_used;
  *e=(DkJudgmentMemo){ctx,m,expected,inferred,proof,dk->g_cur_module,dk->g_theory_revision};
  return proof;
}

static Occ dk_infer(Term ctx, Term m, const Term *pvar_tps, Term *out_tp) {
  if (pvar_tps || !m) return dk_infer_fresh(ctx,m,pvar_tps,out_tp);
  return dk_memoized_typing(ctx,m,0,out_tp);
}

static Occ dk_check(Term ctx, Term m, Term expected, const Term *pvar_tps) {
  if (pvar_tps || !m || !expected) return dk_check_fresh(ctx,m,expected,pvar_tps);
  return dk_memoized_typing(ctx,m,expected,NULL);
}

/* Check that dom has sort Type or Kind, returning TYPED(ctx, dom, sort) */

#include "dk_rule_equality.inc"

static Occ dk_publish_conv(Term ctx, Term m, Occ occ, Term from_tp, Term to_tp) {
  if (!occ) return 0;
  if (!dk_conv(from_tp, to_tp) && !dk_conditional_conv(ctx,from_tp,to_tp)) return 0;
  Term ha[3] = { ctx, from_tp, to_tp };
  Occ hocc = dk_checked_input(tc_app(dk->C_HELPER_CONV, ha));
  Occ keep[2] = { occ, hocc };
  Term inst[4] = { ctx, m, from_tp, to_tp };
  Occ o = commit_dk_step(dk->R_CONV, keep, inst);
  if (o) dk->stat_rule_fires[7]++;
  return o;
}

static Occ dk_conv_step(Term ctx, Term m, Occ occ, Term from_tp, Term to_tp) {
  return from_tp == to_tp ? occ : dk_publish_conv(ctx,m,occ,from_tp,to_tp);
}

/* A sealed typing rule may allocate its result syntax while firing. Intern
 * the terms through the guest constructors so a later substitution sees all
 * free de Bruijn indices, including indices under a newly issued binder. */
static Occ dk_confirm(Occ occurrence, Term ctx, Term term, Term type) {
  if (!occurrence) return 0;
  uint8_t kind; uint32_t head; int arity; const Term *a;
  tc_node(tc_term(occurrence),&kind,&head,&arity,&a);
  if (kind != K_APP || (int)head != dk->C_TYPED || arity != 3 ||
      a[0] != ctx || a[1] != term || a[2] != type) {
    if (dk->boundary) { dk->poisoned=true; longjmp(*dk->boundary,1); }
    fputs("dk_tcalc: protected judgment differs from its constructed operands\n",stderr);
    exit(2);
  }
  return occurrence;
}

/* Both recursive checking and addressed calls publish through these same
 * rules. Each premise is an already protected typing occurrence. */
static Occ dk_publish_binder(int rule, Term ctx, Term domain, Term dom_sort, Occ dom_occ,
                             Term body, Term body_tp, Occ body_occ) {
  Occ dom_proof = dom_sort == dk->T_TYPE ? dk->OCC_DOM_TYPE : dom_sort == dk->T_KIND ? dk->OCC_DOM_KIND : 0;
  if (!dom_occ || !body_occ || !dom_proof) return 0;
  Occ keep[4] = {dom_occ,body_occ,dom_proof,0};
  if (rule == dk->R_PI) {
    keep[3] = body_tp == dk->T_TYPE ? dk->OCC_IS_SORT_TYPE : body_tp == dk->T_KIND ? dk->OCC_IS_SORT_KIND : 0;
    if (!keep[3]) return 0;
  } else if (body_tp == dk->T_KIND) return 0;
  Term inst[5] = {ctx,domain,dom_sort,body,body_tp};
  Term term = rule == dk->R_PI ? mk_tm_pi(domain,body) : mk_tm_lam(rule == dk->R_LAM ? domain : dk->T_NONE,body);
  Term type = rule == dk->R_PI ? body_tp : mk_tm_pi(domain,body_tp);
  Occ out = dk_confirm(commit_dk_step(rule,keep,inst),ctx,term,type);
  if (out) ++dk->stat_rule_fires[rule == dk->R_PI ? 4 : 5];
  return out;
}

static Occ dk_publish_app(Term ctx, Term f, Term x, Term domain, Term codomain,
                          Occ fn_occ, Occ arg_occ, Term *out_type) {
  if (!fn_occ || !arg_occ) return 0;
  Term result = tm_instantiate(codomain,0,x);
  Term ha[3] = {codomain,x,result};
  Occ substitution = dk_checked_input(tc_app(dk->C_HELPER_SUBST0,ha));
  Occ keep[3] = {fn_occ,arg_occ,substitution};
  Term inst[6] = {ctx,f,domain,codomain,x,result};
  Term term = mk_tm_ap(f,x);
  Occ out = dk_confirm(commit_dk_step(dk->R_APP,keep,inst),ctx,term,result);
  if (out) { *out_type = result; ++dk->stat_rule_fires[6]; }
  return out;
}

static Occ dk_check_sort(Term ctx, Term dom, const Term *pvar_tps, Term *out_sort) {
  *out_sort = 0;
  Term s = 0;
  Occ o = dk_infer(ctx, dom, pvar_tps, &s);
  if (!o) return 0;
  Term ws = dk_whnf(s);
  if (ws != dk->T_TYPE && ws != dk->T_KIND) return 0;
  if (s != ws) {
    o = dk_conv_step(ctx, dom, o, s, ws);
    if (!o) return 0;
  }
  *out_sort = ws;
  return o;
}

static Occ dk_infer_fresh(Term ctx, Term m, const Term *pvar_tps, Term *out_tp) {
  dk_stack_room();
  *out_tp = 0;
  if (!m) return 0;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;

  if (hc == dk->C_TM_TYPE) {
    Term inst[1] = { ctx };
    Occ o = commit_dk_step(dk->R_SORT, NULL, inst);
    if (o) { *out_tp = dk->T_KIND; dk->stat_rule_fires[1]++; }
    return o;
  }

  if (hc == dk->C_TM_CONST) {
    uint32_t sym = meta_of(m)->uval;
    if (!dk->syms[sym].declared || !dk->syms[sym].const_occ || !dk->syms[sym].tp ||
        (dk->syms[sym].is_private && dk->syms[sym].module!=dk->g_cur_module)) return 0;
    Term tp = dk->syms[sym].tp;
    Term nt = dk->syms[sym].nterm;
    Occ keep[1] = { dk->syms[sym].const_occ };
    Term inst[3] = { ctx, nt, tp };
    Occ o = commit_dk_step(dk->R_CONST, keep, inst);
    if (o) { *out_tp = tp; dk->stat_rule_fires[2]++; }
    return o;
  }

  if (hc == dk->C_TM_DB) {
    uint32_t idx = int_val(a[0]);
    Term tp = ctx_nth_shifted(ctx, idx);
    if (!tp) return 0;
    Term ha[3] = { ctx, m, tp };
    Occ hocc = dk_checked_input(tc_app(dk->C_HELPER_CTX_LOOKUP, ha));
    Occ keep[1] = { hocc };
    Term inst[3] = { ctx, m, tp };
    Occ o = commit_dk_step(dk->R_VAR, keep, inst);
    if (o) { *out_tp = tp; dk->stat_rule_fires[3]++; }
    return o;
  }

  if (hc == dk->C_TM_PVAR || hc == dk->C_TM_JOKER) {
    uint32_t idx = int_val(a[0]);
    uint32_t slot = (hc == dk->C_TM_JOKER) ? (MAX_RULE_PVARS + idx) : idx;
    if (!pvar_tps || !pvar_tps[slot]) return 0;
    Term tp = pvar_tps[slot];
    uint32_t depth = 0;
    for (Term c = ctx;;) {
      uint8_t ck; uint32_t ch; int car; const Term *ca;
      tc_node(c, &ck, &ch, &car, &ca);
      if ((int)ch != dk->C_CTX_CONS) break;
      depth++; c = ca[1];
    }
    tp = tm_shift(tp, 0, (int32_t)depth);
    Term ha[3] = { ctx, m, tp };
    Occ hocc = dk_checked_input(tc_app(dk->C_HELPER_CTX_LOOKUP, ha));
    Occ keep[1] = { hocc };
    Term inst[3] = { ctx, m, tp };
    Occ o = commit_dk_step(dk->R_VAR, keep, inst);
    if (o) { *out_tp = tp; dk->stat_rule_fires[3]++; }
    return o;
  }

  if (hc == dk->C_TM_PI) {
    Term dom = a[0], cod = a[1];
    Term dom_sort = 0;
    Occ dom_occ = dk_check_sort(ctx, dom, pvar_tps, &dom_sort);
    Occ dom_sort_occ = (dom_sort == dk->T_TYPE) ? dk->OCC_DOM_TYPE : (dom_sort == dk->T_KIND ? dk->OCC_DOM_KIND : 0);
    if (!dom_occ || !dom_sort_occ) return 0;
    Term inner = mk_ctx_cons(dom, ctx);
    Term cod_sort = 0;
    Occ cod_occ = dk_check_sort(inner, cod, pvar_tps, &cod_sort);
    Occ cod_sort_occ = (cod_sort == dk->T_TYPE) ? dk->OCC_IS_SORT_TYPE : (cod_sort == dk->T_KIND ? dk->OCC_IS_SORT_KIND : 0);
    if (!cod_occ || !cod_sort_occ) return 0;
    Occ o = dk_publish_binder(dk->R_PI,ctx,dom,dom_sort,dom_occ,cod,cod_sort,cod_occ);
    if (o) *out_tp = cod_sort;
    return o;
  }

  if (hc == dk->C_TM_LAM) {
    Term dom = a[0], body = a[1];
    if (dom == dk->T_NONE) return 0; /* Untyped lambda requires bidirectional check */
    Term dom_sort = 0;
    Occ dom_occ = dk_check_sort(ctx, dom, pvar_tps, &dom_sort);
    Occ dom_sort_occ = (dom_sort == dk->T_TYPE) ? dk->OCC_DOM_TYPE : (dom_sort == dk->T_KIND ? dk->OCC_DOM_KIND : 0);
    if (!dom_occ || !dom_sort_occ) return 0;
    Term inner = mk_ctx_cons(dom, ctx);
    Term body_tp = 0;
    Occ body_occ = dk_infer(inner, body, pvar_tps, &body_tp);
    if (!body_occ || body_tp == dk->T_KIND) return 0;
    Occ o = dk_publish_binder(dk->R_LAM,ctx,dom,dom_sort,dom_occ,body,body_tp,body_occ);
    if (o) *out_tp = mk_tm_pi(dom,body_tp);
    return o;
  }

  if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term tf = 0;
    Occ f_occ = dk_infer(ctx, f, pvar_tps, &tf);
    if (!f_occ) return 0;
    Term wtf = dk_whnf(tf);
    uint8_t fk; uint32_t fh; int far; const Term *fa;
    tc_node(wtf, &fk, &fh, &far, &fa);
    if ((int)fh != dk->C_TM_PI) return 0;
    Term dom = fa[0], cod = fa[1];
    if (tf != wtf) {
      f_occ = dk_conv_step(ctx, f, f_occ, tf, wtf);
      if (!f_occ) return 0;
    }
    Occ x_occ = dk_check(ctx, x, dom, pvar_tps);
    if (!x_occ) return 0;
    return dk_publish_app(ctx,f,x,dom,cod,f_occ,x_occ,out_tp);
  }

  return 0;
}

static Occ dk_check_fresh(Term ctx, Term m, Term expected_tp, const Term *pvar_tps) {
  dk_stack_room();
  if (!m || !expected_tp) return 0;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  if ((int)h == dk->C_TM_LAM) {
    Term opt_dom = a[0], body = a[1];
    Term wexp = dk_whnf(expected_tp);
    uint8_t ek; uint32_t eh; int ear; const Term *ea;
    tc_node(wexp, &ek, &eh, &ear, &ea);
    if ((int)eh != dk->C_TM_PI) return 0;
    Term exp_dom = ea[0], exp_cod = ea[1];
    Term use_dom = exp_dom;
    int lam_rule = dk->R_LAM_UNTYPED;
    if (opt_dom != dk->T_NONE) {
      if (!dk_conv(opt_dom, exp_dom)) return 0;
      use_dom = opt_dom;
      lam_rule = dk->R_LAM;
    }
    Term dom_sort = 0;
    Occ dom_occ = dk_check_sort(ctx, use_dom, pvar_tps, &dom_sort);
    Occ dom_sort_occ = (dom_sort == dk->T_TYPE) ? dk->OCC_DOM_TYPE : (dom_sort == dk->T_KIND ? dk->OCC_DOM_KIND : 0);
    if (!dom_occ || !dom_sort_occ) return 0;
    Term inner = mk_ctx_cons(use_dom, ctx);
    Occ body_occ = dk_check(inner, body, exp_cod, pvar_tps);
    if (!body_occ || exp_cod == dk->T_KIND) return 0;
    Term lam_pi = mk_tm_pi(use_dom, exp_cod);
    Occ lam_occ = dk_publish_binder(lam_rule,ctx,use_dom,dom_sort,dom_occ,body,exp_cod,body_occ);
    if (!lam_occ) return 0;
    return dk_conv_step(ctx, m, lam_occ, lam_pi, expected_tp);
  }

  Term inf_tp = 0;
  Occ inf_occ = dk_infer(ctx, m, pvar_tps, &inf_tp);
  if (!inf_occ) return 0;
  return dk_conv_step(ctx, m, inf_occ, inf_tp, expected_tp);
}

/* ---- Initialize tcalc sorts, constructors, and sealed rules ---- */
#include "dk_rule_obligations.inc"

static void init_dk_kernel(void) {
  uint32_t initial_size = dk->g_live ? (1u<<14) : (1u<<24);
  if (!tc_init(initial_size,initial_size)) stop_without_verdict("initial term and occurrence tables");
  memset(dk->op_cache, 0, sizeof(dk->op_cache));
  memset(dk->stat_rule_fires, 0, sizeof(dk->stat_rule_fires));
  dk->g_whnf_gen = 1;
  dk->g_theory_revision = 0;
  dk_release(dk->typing_memo); dk->typing_memo=NULL;
  dk->typing_memo_cap=dk->typing_memo_used=0;
  dk_release(dk->NMETA); dk->NMETA = NULL; dk->nmeta_cap = 0;
  dk_release(dk->int_terms); dk->int_terms = NULL; dk->int_terms_cap = dk->int_terms_count = 0;
  for (uint32_t i = 1; i <= dk->nsyms; i++) {
    dk_release(dk->syms[i].text);
    dk_release(dk->syms[i].rules);
  }
  dk_release(dk->syms); dk->syms = NULL; dk->nsyms = dk->capsyms = 0;
  dk_release(dk->sym_tab); dk->sym_tab = NULL; dk->sym_tab_cap = 0;
  for (uint32_t i = 0; i < dk->g_nmodules; i++) dk_release(dk->g_modules[i]);
  dk->g_nmodules = 0;
  dk->g_cur_module = 0;

  dk->S_INT    = tc_sort(SORT_PURE | SORT_FREE);
  dk->S_NAME   = tc_sort(SORT_PURE | SORT_FREE);
  dk->S_TM     = tc_sort(0);
  dk->S_CTX    = tc_sort(0);
  dk->S_SIG    = tc_sort(SORT_PROVABLE);
  dk->S_HELPER = tc_sort(SORT_PROVABLE);
  dk->S_TYPED  = tc_sort(SORT_PROVABLE);

  Binder b_int[1] = { { (uint16_t)dk->S_INT, 0, 0 } };
  Binder b_nam[1] = { { (uint16_t)dk->S_NAME, 0, 0 } };
  Binder b_tm1[1] = { { (uint16_t)dk->S_TM, 0, 0 } };
  Binder b_tm2[2] = { { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 } };
  Binder b_tm3[3] = {
    { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
  };
  Binder b_ctxc[2] = { { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_CTX, 0, 0 } };
  Binder b_typed[3] = {
    { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
  };
  Binder b_const_tp[2] = { { (uint16_t)dk->S_NAME, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 } };

  dk->C_TM_TYPE  = tc_con((uint16_t)dk->S_TM, 0, 0, NULL);
  dk->C_TM_KIND  = tc_con((uint16_t)dk->S_TM, 0, 0, NULL);
  dk->C_TM_NONE  = tc_con((uint16_t)dk->S_TM, 0, 0, NULL);
  dk->C_TM_DB    = tc_con((uint16_t)dk->S_TM, 0, 1, b_int);
  dk->C_TM_CONST = tc_con((uint16_t)dk->S_TM, 0, 1, b_nam);
  dk->C_TM_PVAR  = tc_con((uint16_t)dk->S_TM, 0, 1, b_int);
  dk->C_TM_JOKER = tc_con((uint16_t)dk->S_TM, 0, 1, b_int);
  dk->C_TM_AP    = tc_con((uint16_t)dk->S_TM, 0, 2, b_tm2);
  dk->C_TM_LAM   = tc_con((uint16_t)dk->S_TM, 0, 2, b_tm2);
  dk->C_TM_PI    = tc_con((uint16_t)dk->S_TM, 0, 2, b_tm2);

  dk->C_CTX_NIL  = tc_con((uint16_t)dk->S_CTX, 0, 0, NULL);
  dk->C_CTX_CONS = tc_con((uint16_t)dk->S_CTX, 0, 2, b_ctxc);
  dk->C_TYPED    = tc_con((uint16_t)dk->S_TYPED, 0, 3, b_typed);

  /* Protected sort & signature constructors (SPACE_SORT and SPACE_SIG, both tc_protect'ed) */
  dk->C_IS_SORT    = tc_con((uint16_t)dk->S_SIG, 0, 1, b_tm1);
  dk->C_DOM_SORT   = tc_con((uint16_t)dk->S_SIG, 0, 1, b_tm1);
  dk->C_DECLARED   = tc_con((uint16_t)dk->S_SIG, 0, 1, b_nam);
  dk->C_CONST_TYPE = tc_con((uint16_t)dk->S_SIG, 0, 2, b_const_tp);
  dk->C_DEFINABLE  = tc_con((uint16_t)dk->S_SIG, 0, 1, b_nam);

  /* Named, ledgered C helpers (SPACE_HELPER):
   * 1. C_HELPER_CTX_LOOKUP(ctx, var_tm, shifted_tp) -- de Bruijn lookup & shift
   * 2. C_HELPER_SUBST0(cod, arg, res_tp)            -- capture-avoiding cod[0 := arg]
   * 3. C_HELPER_CONV(ctx, tp1, tp2)                      -- beta-delta-eta-R conversion */
  dk->C_HELPER_CTX_LOOKUP = tc_con((uint16_t)dk->S_HELPER, 0, 3, b_typed);
  dk->C_HELPER_SUBST0     = tc_con((uint16_t)dk->S_HELPER, 0, 3, b_tm3);
  dk->C_HELPER_CONV       = tc_con((uint16_t)dk->S_HELPER, 0, 3, b_typed);

  dk->T_TYPE    = tc_app(dk->C_TM_TYPE, NULL);
  dk->T_KIND    = tc_app(dk->C_TM_KIND, NULL);
  dk->T_NONE    = tc_app(dk->C_TM_NONE, NULL);
  dk->T_CTX_NIL = tc_app(dk->C_CTX_NIL, NULL);
  meta_of(dk->T_TYPE)->init = 1;
  meta_of(dk->T_KIND)->init = 1;
  meta_of(dk->T_NONE)->init = 1;

  /* Populate protected SPACE_SORT before sealing */
  dk->OCC_IS_SORT_TYPE = tc_post(SPACE_SORT, tc_app(dk->C_IS_SORT, &dk->T_TYPE));
  dk->OCC_IS_SORT_KIND = tc_post(SPACE_SORT, tc_app(dk->C_IS_SORT, &dk->T_KIND));
  dk->OCC_DOM_TYPE     = tc_post(SPACE_SORT, tc_app(dk->C_DOM_SORT, &dk->T_TYPE));
  dk->OCC_DOM_KIND     = dk->g_strict_lf ? 0 : tc_post(SPACE_SORT, tc_app(dk->C_DOM_SORT, &dk->T_KIND));

  /* Declaration Rule A. R_DECL_STATIC:
   *   keep TYPED(CTX_NIL, tp, sort)@THM, IS_SORT(sort)@SORT
   *   absent DECLARED(sym)@SIG
   *   |- CONST_TYPE(sym, tp)@SIG, extra DECLARED(sym)@SIG */
  {
    Binder v[3] = {
      { (uint16_t)dk->S_NAME, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(3, v);
    Term j0[3] = { dk->T_CTX_NIL, tc_v(1), tc_v(2) };
    Term is[1] = { tc_v(2) };
    Term dc[1] = { tc_v(0) };
    Term ct[2] = { tc_v(0), tc_v(1) };
    Rule r = { .nkeep = 2, .nabsent = 1, .nmake_extra = 1, .fresh = -1, .inputs = 0x1,   /* sym */
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_IS_SORT, is), SPACE_SORT } },
               .absent = { { tc_app(dk->C_DECLARED, dc), SPACE_SIG } },
               .make = { tc_app(dk->C_CONST_TYPE, ct), SPACE_SIG },
               .make_extra = { { tc_app(dk->C_DECLARED, dc), SPACE_SIG } } };
    dk->R_DECL_STATIC = tc_rule(&r);
  }
  /* Declaration Rule B. R_DECL_DEF:
   *   keep TYPED(CTX_NIL, tp, sort)@THM, IS_SORT(sort)@SORT
   *   absent DECLARED(sym)@SIG
   *   |- CONST_TYPE(sym, tp)@SIG, extra DECLARED(sym)@SIG, DEFINABLE(sym)@SIG */
  {
    Binder v[3] = {
      { (uint16_t)dk->S_NAME, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(3, v);
    Term j0[3] = { dk->T_CTX_NIL, tc_v(1), tc_v(2) };
    Term is[1] = { tc_v(2) };
    Term dc[1] = { tc_v(0) };
    Term ct[2] = { tc_v(0), tc_v(1) };
    Rule r = { .nkeep = 2, .nabsent = 1, .nmake_extra = 2, .fresh = -1, .inputs = 0x1,   /* sym */
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_IS_SORT, is), SPACE_SORT } },
               .absent = { { tc_app(dk->C_DECLARED, dc), SPACE_SIG } },
               .make = { tc_app(dk->C_CONST_TYPE, ct), SPACE_SIG },
               .make_extra = { { tc_app(dk->C_DECLARED, dc), SPACE_SIG },
                               { tc_app(dk->C_DEFINABLE, dc), SPACE_SIG } } };
    dk->R_DECL_DEF = tc_rule(&r);
  }

  /* 1. R_SORT: |- TYPED(ctx, Type, Kind)@THM (zero premises) */
  {
    Binder v[1] = { { (uint16_t)dk->S_CTX, 0, 0 } };
    tc_ctx(1, v);
    Term ja[3] = { tc_v(0), dk->T_TYPE, dk->T_KIND };
    Rule r = { .nkeep = 0, .fresh = -1, .inputs = 0x1,   /* ctx */
               .make = { tc_app(dk->C_TYPED, ja), SPACE_THM } };
    dk->R_SORT = tc_rule(&r);
  }
  /* 2. R_CONST: keep CONST_TYPE(sym, tp)@SIG |- TYPED(ctx, CONST(sym), tp)@THM */
  {
    Binder v[3] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_NAME, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(3, v);
    Term ct[2] = { tc_v(1), tc_v(2) };
    Term na[1] = { tc_v(1) };
    Term ja[3] = { tc_v(0), tc_app(dk->C_TM_CONST, na), tc_v(2) };
    Rule r = { .nkeep = 1, .fresh = -1, .inputs = 0x1,   /* ctx */
               .keep = { { tc_app(dk->C_CONST_TYPE, ct), SPACE_SIG } },
               .make = { tc_app(dk->C_TYPED, ja), SPACE_THM } };
    dk->R_CONST = tc_rule(&r);
  }
  /* 3. R_VAR: keep HELPER_CTX_LOOKUP(ctx, v_term, tp)@HELPER |- TYPED(ctx, v_term, tp)@THM */
  {
    Binder v[3] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(3, v);
    Term ha[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Term ja[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Rule r = { .nkeep = 1, .fresh = -1,
               .keep = { { tc_app(dk->C_HELPER_CTX_LOOKUP, ha), SPACE_HELPER } },
               .make = { tc_app(dk->C_TYPED, ja), SPACE_THM } };
    dk->R_VAR = tc_rule(&r);
  }
  /* 4. R_PI: keep TYPED(ctx, dom, dom_sort)@THM,
              TYPED(CTX_CONS(dom, ctx), cod, cod_sort)@THM,
              DOM_SORT(dom_sort)@SORT, IS_SORT(cod_sort)@SORT
              |- TYPED(ctx, PI(dom, cod), cod_sort)@THM */
  {
    Binder v[5] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(5, v);
    Term j0[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Term cc[2] = { tc_v(1), tc_v(0) };
    Term j1[3] = { tc_app(dk->C_CTX_CONS, cc), tc_v(3), tc_v(4) };
    Term ds[1] = { tc_v(2) };
    Term cs[1] = { tc_v(4) };
    Term pa[2] = { tc_v(1), tc_v(3) };
    Term j2[3] = { tc_v(0), tc_app(dk->C_TM_PI, pa), tc_v(4) };
    Rule r = { .nkeep = 4, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_TYPED, j1), SPACE_THM },
                         { tc_app(dk->C_DOM_SORT, ds), SPACE_SORT },
                         { tc_app(dk->C_IS_SORT, cs), SPACE_SORT } },
               .make = { tc_app(dk->C_TYPED, j2), SPACE_THM } };
    dk->R_PI = tc_rule(&r);
  }
  /* 5a. R_LAM: keep TYPED(ctx, dom, dom_sort)@THM,
                TYPED(CTX_CONS(dom, ctx), body, cod)@THM,
                DOM_SORT(dom_sort)@SORT, neq cod != Kind
                |- TYPED(ctx, LAM(dom, body), PI(dom, cod))@THM */
  {
    Binder v[5] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(5, v);
    Term j0[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Term cc[2] = { tc_v(1), tc_v(0) };
    Term j1[3] = { tc_app(dk->C_CTX_CONS, cc), tc_v(3), tc_v(4) };
    Term ds[1] = { tc_v(2) };
    Term la[2] = { tc_v(1), tc_v(3) };
    Term pa[2] = { tc_v(1), tc_v(4) };
    Term j2[3] = { tc_v(0), tc_app(dk->C_TM_LAM, la), tc_app(dk->C_TM_PI, pa) };
    Rule r = { .nkeep = 3, .nneq = 1, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_TYPED, j1), SPACE_THM },
                         { tc_app(dk->C_DOM_SORT, ds), SPACE_SORT } },
               .neq = { { tc_v(4), dk->T_KIND } },
               .make = { tc_app(dk->C_TYPED, j2), SPACE_THM } };
    dk->R_LAM = tc_rule(&r);
  }
  /* 5b. R_LAM_UNTYPED: keep TYPED(ctx, dom, dom_sort)@THM,
                        TYPED(CTX_CONS(dom, ctx), body, cod)@THM,
                        DOM_SORT(dom_sort)@SORT, neq cod != Kind
                        |- TYPED(ctx, LAM(NONE, body), PI(dom, cod))@THM */
  {
    Binder v[5] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(5, v);
    Term j0[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Term cc[2] = { tc_v(1), tc_v(0) };
    Term j1[3] = { tc_app(dk->C_CTX_CONS, cc), tc_v(3), tc_v(4) };
    Term ds[1] = { tc_v(2) };
    Term la[2] = { dk->T_NONE, tc_v(3) };
    Term pa[2] = { tc_v(1), tc_v(4) };
    Term j2[3] = { tc_v(0), tc_app(dk->C_TM_LAM, la), tc_app(dk->C_TM_PI, pa) };
    Rule r = { .nkeep = 3, .nneq = 1, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_TYPED, j1), SPACE_THM },
                         { tc_app(dk->C_DOM_SORT, ds), SPACE_SORT } },
               .neq = { { tc_v(4), dk->T_KIND } },
               .make = { tc_app(dk->C_TYPED, j2), SPACE_THM } };
    dk->R_LAM_UNTYPED = tc_rule(&r);
  }
  /* 6. R_APP: keep TYPED(ctx, f, PI(dom, cod))@THM, TYPED(ctx, x, dom)@THM,
               HELPER_SUBST0(cod, x, res_tp)@HELPER
               |- TYPED(ctx, AP(f, x), res_tp)@THM */
  {
    Binder v[6] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(6, v);
    Term pa[2] = { tc_v(2), tc_v(3) };
    Term j0[3] = { tc_v(0), tc_v(1), tc_app(dk->C_TM_PI, pa) };
    Term j1[3] = { tc_v(0), tc_v(4), tc_v(2) };
    Term ha[3] = { tc_v(3), tc_v(4), tc_v(5) };
    Term aa[2] = { tc_v(1), tc_v(4) };
    Term j2[3] = { tc_v(0), tc_app(dk->C_TM_AP, aa), tc_v(5) };
    Rule r = { .nkeep = 3, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_TYPED, j1), SPACE_THM },
                         { tc_app(dk->C_HELPER_SUBST0, ha), SPACE_HELPER } },
               .make = { tc_app(dk->C_TYPED, j2), SPACE_THM } };
    dk->R_APP = tc_rule(&r);
  }
  /* 7. R_CONV: keep TYPED(ctx, m, tp1)@THM, HELPER_CONV(ctx, tp1, tp2)@HELPER
                |- TYPED(ctx, m, tp2)@THM */
  {
    Binder v[4] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(4, v);
    Term j0[3] = { tc_v(0), tc_v(1), tc_v(2) };
    Term ha[3] = { tc_v(0), tc_v(2), tc_v(3) };
    Term j1[3] = { tc_v(0), tc_v(1), tc_v(3) };
    Rule r = { .nkeep = 2, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_HELPER_CONV, ha), SPACE_HELPER } },
               .make = { tc_app(dk->C_TYPED, j1), SPACE_THM } };
    dk->R_CONV = tc_rule(&r);
  }
  /* 8. R_REWRITE_ADMIT: keep TYPED(nil, lhs, tp)@THM, TYPED(nil, rhs, tp)@THM,
                         DEFINABLE(head_name)@SIG
                         |- TYPED(nil, rhs, tp)@THM */
  {
    Binder v[5] = {
      { (uint16_t)dk->S_CTX, 0, 0 }, { (uint16_t)dk->S_NAME, 0, 0 },
      { (uint16_t)dk->S_TM, 0, 0 },  { (uint16_t)dk->S_TM, 0, 0 }, { (uint16_t)dk->S_TM, 0, 0 }
    };
    tc_ctx(5, v);
    Term j0[3] = { dk->T_CTX_NIL, tc_v(2), tc_v(4) };
    Term j1[3] = { dk->T_CTX_NIL, tc_v(3), tc_v(4) };
    Term df[1] = { tc_v(1) };
    Rule r = { .nkeep = 3, .fresh = -1,
               .keep = { { tc_app(dk->C_TYPED, j0), SPACE_THM },
                         { tc_app(dk->C_TYPED, j1), SPACE_THM },
                         { tc_app(dk->C_DEFINABLE, df), SPACE_SIG } },
               .make = { tc_app(dk->C_TYPED, j1), SPACE_THM } };
    dk->R_REWRITE_ADMIT = tc_rule(&r);
  }

  init_pattern_obligations();
  const int host_heads[] = {dk->C_HELPER_CTX_LOOKUP, dk->C_HELPER_SUBST0, dk->C_HELPER_CONV};
  tc_protect(SPACE_HELPER);
  if (!tc_import_channel(SPACE_HELPER, &dk->C_HELPER_CONV, host_heads,
                         sizeof host_heads / sizeof *host_heads))
    stop_without_verdict("native evidence input registration");
  tc_protect(SPACE_SORT);
  tc_protect(SPACE_SIG);
  tc_protect(SPACE_THM);
  tc_seal();
}

/* ---- Pattern Type Inference & Joker Elaboration for Rewrite Rules ---- */
/* Per rule: which pattern variables have received their type from a position in
 * the left-hand side (reset for each prepared rewrite). */

static Term tm_subst_jokers(Term m, const Term *joker_sub) {
  dk_stack_room();
  if (!m || !meta_of(m)->has_pvar) return m;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_JOKER) {
    uint32_t idx = int_val(a[0]);
    return (idx < MAX_RULE_PVARS && joker_sub[idx] && joker_sub[idx] != m)
             ? tm_subst_jokers(joker_sub[idx], joker_sub) : m;
  }
  if (hc == dk->C_TM_AP) {
    Term f = a[0], x = a[1];
    Term f2 = tm_subst_jokers(f, joker_sub);
    Term x2 = tm_subst_jokers(x, joker_sub);
    return (f2 == f && x2 == x) ? m : mk_tm_ap(f2, x2);
  }
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI) {
    Term dom = a[0], b = a[1];
    Term dom2 = (dom == dk->T_NONE) ? dk->T_NONE : tm_subst_jokers(dom, joker_sub);
    Term b2 = tm_subst_jokers(b, joker_sub);
    if (dom2 == dom && b2 == b) return m;
    return hc == dk->C_TM_LAM ? mk_tm_lam(dom2, b2) : mk_tm_pi(dom2, b2);
  }
  return m;
}

static void unify_jokers(Term actual, Term expected, Term *joker_sub, Term *pvar_tps) {
  dk_stack_room();
  if (!actual || !expected || actual == expected) return;
  actual = dk_whnf(tm_subst_jokers(actual, joker_sub));
  expected = dk_whnf(tm_subst_jokers(expected, joker_sub));
  if (actual == expected) return;
  uint8_t ak, ek; uint32_t ah, eh; int aar, ear; const Term *aa, *ea;
  tc_node(actual, &ak, &ah, &aar, &aa);
  tc_node(expected, &ek, &eh, &ear, &ea);
  if ((int)eh == dk->C_TM_JOKER) {
    uint32_t idx = int_val(ea[0]);
    if (idx < MAX_RULE_PVARS && !joker_sub[idx] && actual != expected) joker_sub[idx] = actual;
    return;
  }
  if ((int)ah == dk->C_TM_JOKER) {
    uint32_t idx = int_val(aa[0]);
    if (idx < MAX_RULE_PVARS && !joker_sub[idx] && actual != expected) joker_sub[idx] = expected;
    return;
  }
  if ((int)ah == dk->C_TM_AP && (int)eh == dk->C_TM_AP) {
    Term af = aa[0], ax = aa[1], ef = ea[0], ex = ea[1];
    /* Check 1-step narrowing of `f s_arg (JOKER jidx) == d u_arg` via `f _ (c s _) --> d s` */
    uint8_t afk, axk, efk; uint32_t afh, axh, efh; int afar, axar, efar;
    const Term *afa, *axa, *efa;
    tc_node(af, &afk, &afh, &afar, &afa);
    tc_node(ax, &axk, &axh, &axar, &axa);
    tc_node(ef, &efk, &efh, &efar, &efa);
    if ((int)afh == dk->C_TM_AP && (int)axh == dk->C_TM_JOKER && (int)efh == dk->C_TM_CONST) {
      uint32_t jidx = int_val(axa[0]);
      Term fhead = afa[0], s_arg = afa[1];
      uint8_t fhk; uint32_t fhh; int fhar; const Term *fha;
      tc_node(fhead, &fhk, &fhh, &fhar, &fha);
      if ((int)fhh == dk->C_TM_CONST && jidx < MAX_RULE_PVARS && !joker_sub[jidx]) {
        uint32_t fsym = meta_of(fhead)->uval;
        for (uint32_t r = 0; r < dk->syms[fsym].nrules; r++) {
          DkRule *rl = &dk->syms[fsym].rules[r];
          if (rl->nargs == 2 && rl->npvars == 1) {
            uint8_t rk; uint32_t rh; int rar; const Term *ra;
            tc_node(rl->rhs, &rk, &rh, &rar, &ra);
            if ((int)rh == dk->C_TM_AP && ra[0] == ef) {
              /* rl->pats[1] is `c (PVAR 0) (JOKER _)` */
              uint8_t pk; uint32_t ph; int par; const Term *pa;
              tc_node(rl->pats[1], &pk, &ph, &par, &pa);
              if ((int)ph == dk->C_TM_AP) {
                uint8_t p0k; uint32_t p0h; int p0ar; const Term *p0a;
                tc_node(pa[0], &p0k, &p0h, &p0ar, &p0a);
                if ((int)p0h == dk->C_TM_AP) {
                  joker_sub[jidx] = mk_tm_ap(mk_tm_ap(p0a[0], ex), s_arg);
                  return;
                }
              }
            }
          }
        }
      }
    }
    unify_jokers(af, ef, joker_sub, pvar_tps);
    unify_jokers(ax, ex, joker_sub, pvar_tps);
  } else if (((int)ah == dk->C_TM_PI && (int)eh == dk->C_TM_PI) ||
             ((int)ah == dk->C_TM_LAM && (int)eh == dk->C_TM_LAM)) {
    Term ad = aa[0], ac = aa[1], ed = ea[0], ec = ea[1];
    if (ad != dk->T_NONE && ed != dk->T_NONE) unify_jokers(ad, ed, joker_sub, pvar_tps);
    unify_jokers(ac, ec, joker_sub, pvar_tps);
  }
  (void)pvar_tps;
}

static Term infer_pat_term(Term ctx, Term m, Term exp_tp, Term *pvar_tps, Term *joker_sub) {
  dk_stack_room();
  if (!m) return 0;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_TYPE) return dk->T_KIND;
  if (hc == dk->C_TM_CONST) {
    uint32_t sym = meta_of(m)->uval;
    return dk->syms[sym].tp;
  }
  if (hc == dk->C_TM_DB) {
    return ctx_nth_shifted(ctx, int_val(a[0]));
  }
  if (hc == dk->C_TM_PVAR) {
    uint32_t idx = int_val(a[0]);
    /* A pattern variable has the type its first position in the left-hand side
     * gives it.  The type the rule's context states for it is used only where no
     * position gives one: taking the stated type instead would type the rule for
     * fewer instances than it matches. */
    if (exp_tp && !dk->g_pvar_tp_inferred[idx]) {
      pvar_tps[idx] = tm_subst_jokers(exp_tp, joker_sub);
      dk->g_pvar_tp_inferred[idx] = true;
    }
    return pvar_tps[idx];
  }
  if (hc == dk->C_TM_JOKER) {
    uint32_t idx = int_val(a[0]);
    uint32_t slot = MAX_RULE_PVARS + idx;
    if (!pvar_tps[slot] && exp_tp) pvar_tps[slot] = tm_subst_jokers(exp_tp, joker_sub);
    return pvar_tps[slot];
  }
  if (hc == dk->C_TM_LAM) {
    Term opt_dom = a[0], body = a[1];
    Term dom = opt_dom;
    Term cod_exp = 0;
    if (exp_tp) {
      Term wexp = dk_whnf(tm_subst_jokers(exp_tp, joker_sub));
      uint8_t ek; uint32_t eh; int ear; const Term *ea;
      tc_node(wexp, &ek, &eh, &ear, &ea);
      if ((int)eh == dk->C_TM_PI) {
        if (dom == dk->T_NONE) dom = ea[0];
        cod_exp = ea[1];
      }
    }
    if (dom == dk->T_NONE) return 0;
    /* Check Miller pattern (\x. p x) */
    uint8_t bk; uint32_t bh; int bar; const Term *ba;
    tc_node(body, &bk, &bh, &bar, &ba);
    if ((int)bh == dk->C_TM_AP) {
      Term pf = ba[0], px = ba[1];
      uint8_t fk, xk; uint32_t fh, xh; int far, xar; const Term *fa, *xa;
      tc_node(pf, &fk, &fh, &far, &fa);
      tc_node(px, &xk, &xh, &xar, &xa);
      if ((int)fh == dk->C_TM_PVAR && (int)xh == dk->C_TM_DB && int_val(xa[0]) == 0 && exp_tp) {
        uint32_t idx = int_val(fa[0]);
        if (!dk->g_pvar_tp_inferred[idx]) {
          pvar_tps[idx] = tm_subst_jokers(exp_tp, joker_sub);
          dk->g_pvar_tp_inferred[idx] = true;
        }
        return pvar_tps[idx];
      }
    }
    Term inner = mk_ctx_cons(dom, ctx);
    Term btp = infer_pat_term(inner, body, cod_exp, pvar_tps, joker_sub);
    return btp ? mk_tm_pi(dom, btp) : 0;
  }
  if (hc == dk->C_TM_AP) {
    Term stack[MAX_RULE_ARGS];
    uint32_t n = 0;
    Term head = m;
    while ((int)h == dk->C_TM_AP && n < MAX_RULE_ARGS) {
      stack[n++] = a[1];
      head = a[0];
      tc_node(head, &k, &h, &ar, &a);
    }
    Term tf = infer_pat_term(ctx, head, 0, pvar_tps, joker_sub);
    if (!tf) {
      uint8_t hk; uint32_t hh; int har; const Term *ha;
      tc_node(head, &hk, &hh, &har, &ha);
      if (((int)hh == dk->C_TM_PVAR || (int)hh == dk->C_TM_JOKER) && exp_tp) {
        uint32_t idx = int_val(ha[0]);
        uint32_t slot = ((int)hh == dk->C_TM_JOKER) ? (MAX_RULE_PVARS + idx) : idx;
        Term ptp = tm_subst_jokers(exp_tp, joker_sub);
        bool ok_ho = true;
        Term c = ctx;
        for (uint32_t j = 0; j < n; j++) {
          Term arg = stack[j];
          uint8_t ak; uint32_t ah; int aar; const Term *aa;
          tc_node(arg, &ak, &ah, &aar, &aa);
          Term dom_j = 0;
          if ((int)ah == dk->C_TM_DB && int_val(aa[0]) == j) {
            uint8_t ck; uint32_t ch; int car; const Term *ca;
            tc_node(c, &ck, &ch, &car, &ca);
            if ((int)ch == dk->C_CTX_CONS) {
              dom_j = ca[0];
              c = ca[1];
            }
          } else {
            dom_j = infer_pat_term(ctx, arg, 0, pvar_tps, joker_sub);
          }
          if (!dom_j) { ok_ho = false; break; }
          ptp = mk_tm_pi(tm_subst_jokers(dom_j, joker_sub), ptp);
        }
        if (ok_ho) {
          pvar_tps[slot] = ptp;
          uint32_t depth = 0;
          for (Term cc = ctx;;) {
            uint8_t ck; uint32_t ch; int car; const Term *ca;
            tc_node(cc, &ck, &ch, &car, &ca);
            if ((int)ch != dk->C_CTX_CONS) break;
            depth++; cc = ca[1];
          }
          tf = tm_shift(ptp, 0, (int32_t)depth);
        }
      }
    }
    if (!tf) return 0;
    for (uint32_t i = n; i > 0; i--) {
      Term arg = stack[i - 1];
      Term wtf = dk_whnf(tm_subst_jokers(tf, joker_sub));
      uint8_t fk; uint32_t fh; int far; const Term *fa;
      tc_node(wtf, &fk, &fh, &far, &fa);
      if ((int)fh != dk->C_TM_PI) return 0;
      Term dom = fa[0], cod = fa[1];
      Term atp = infer_pat_term(ctx, arg, dom, pvar_tps, joker_sub);
      if (atp) unify_jokers(atp, dom, joker_sub, pvar_tps);
      Term arg_sub = tm_subst_jokers(arg, joker_sub);
      tf = tm_instantiate(cod, 0, arg_sub);
    }
    if (exp_tp) unify_jokers(tf, exp_tp, joker_sub, pvar_tps);
    return tm_subst_jokers(tf, joker_sub);
  }
  return 0;
}

/* The set of pattern variables occurring in m, one bit per variable. */
static uint64_t tm_pvar_mask(Term m) {
  dk_stack_room();
  if (!m || !meta_of(m)->has_pvar) return 0;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_PVAR) return 1ULL << int_val(a[0]);
  if (hc == dk->C_TM_AP) return tm_pvar_mask(a[0]) | tm_pvar_mask(a[1]);
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI)
    return (a[0] != dk->T_NONE ? tm_pvar_mask(a[0]) : 0) | tm_pvar_mask(a[1]);
  return 0;
}

/* A lambda annotation is not a pattern position in the Dedukti grammar.
 * Traversing only real pattern ports also prevents an ignored annotation
 * from granting a variable to the right-hand side. */
static bool dk_lhs_shape(Term pattern) {
  dk_stack_room();
  uint8_t kind; uint32_t head; int arity; const Term *a;
  tc_node(pattern,&kind,&head,&arity,&a);
  if ((int)head==dk->C_TM_AP) return dk_lhs_shape(a[0]) && dk_lhs_shape(a[1]);
  if ((int)head==dk->C_TM_LAM) return a[0]==dk->T_NONE && dk_lhs_shape(a[1]);
  return (int)head==dk->C_TM_CONST || (int)head==dk->C_TM_DB ||
         (int)head==dk->C_TM_PVAR || (int)head==dk->C_TM_JOKER;
}

/* Every pattern variable or wildcard that the pattern m applies to arguments is applied to
 * distinct variables bound by the pattern itself (a Miller pattern).  depth counts the
 * binders of the pattern above m.  The matcher solves exactly these applications. */
static bool pat_is_miller(Term m, uint32_t depth, uint32_t *arities) {
  dk_stack_room();
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(m, &k, &h, &ar, &a);
  int hc = (int)h;
  if (hc == dk->C_TM_LAM || hc == dk->C_TM_PI)
    return (a[0] == dk->T_NONE || pat_is_miller(a[0],depth,arities)) && pat_is_miller(a[1],depth+1u,arities);
  Term head = m;
  uint32_t nargs = 0;
  uint8_t hk; uint32_t hh; int har; const Term *ha;
  for (;;) {
    tc_node(head, &hk, &hh, &har, &ha);
    if ((int)hh != dk->C_TM_AP) break;
    nargs++;
    head = ha[0];
  }
  bool applied_var = (int)hh == dk->C_TM_PVAR || (int)hh == dk->C_TM_JOKER;
  if (applied_var && nargs > depth) return false;
  if ((int)hh==dk->C_TM_PVAR) {
    uint32_t index=int_val(ha[0]);
    if (arities[index]!=UINT32_MAX && arities[index]!=nargs) return false;
    arities[index]=nargs;
  }
  if (!nargs) return true;
  uint32_t vars[applied_var ? nargs : 1u];
  Term at = m;
  for (uint32_t i = nargs; i-- > 0; ) {            /* the last argument is the outermost */
    uint8_t xk; uint32_t xh; int xar; const Term *xa;
    tc_node(at, &hk, &hh, &har, &ha);
    Term arg = ha[1];
    at = ha[0];
    if (!applied_var) {
      if (!pat_is_miller(arg,depth,arities)) return false;
      continue;
    }
    tc_node(arg, &xk, &xh, &xar, &xa);
    if ((int)xh != dk->C_TM_DB) return false;
    vars[i] = int_val(xa[0]);
    if (vars[i] >= depth) return false;
    for (uint32_t j = i + 1u; j < nargs; j++)
      if (vars[j] == vars[i]) return false;
  }
  return true;
}

static bool rhs_arities(Term term, const uint32_t *arities, uint32_t nargs) {
  dk_stack_room();
  if (!meta_of(term)->has_pvar) return true;
  uint8_t kind; uint32_t head; int arity; const Term *a;
  tc_node(term,&kind,&head,&arity,&a);
  if ((int)head==dk->C_TM_PVAR) return arities[int_val(a[0])]<=nargs;
  if ((int)head==dk->C_TM_AP)
    return rhs_arities(a[0],arities,nargs+1u) && rhs_arities(a[1],arities,0);
  if ((int)head==dk->C_TM_PI || (int)head==dk->C_TM_LAM)
    return (a[0]==dk->T_NONE || rhs_arities(a[0],arities,0)) && rhs_arities(a[1],arities,0);
  return true;
}

typedef struct {
  DkRule rule;
  Occ keep[4];  /* the fourth witnesses the conditional context, when one was needed */
  Term inst[5];
} PreparedRewrite;

static bool prepare_rewrite(uint32_t npvars, Term *pvar_tps, Term lhs, Term rhs, PreparedRewrite *out) {
  /* Decompose LHS spine */
  Term stack[MAX_RULE_ARGS];
  uint32_t n = 0;
  Term head = lhs;
  uint8_t k; uint32_t h; int ar; const Term *a;
  for (;;) {
    tc_node(head, &k, &h, &ar, &a);
    if ((int)h != dk->C_TM_AP) break;
    if (n >= MAX_RULE_ARGS) {
      dk->g_no_verdict = "a rewrite rule whose head is applied to more than " DK_STR(MAX_RULE_ARGS) " arguments";
      return false;
    }
    stack[n++] = a[1];
    head = a[0];
  }
  if ((int)h != dk->C_TM_CONST) return false;
  uint32_t head_sym = meta_of(head)->uval;
  if (!dk->syms[head_sym].declared) return false;
  if (!dk->syms[head_sym].def_occ) return false;
  uint32_t arities[MAX_RULE_PVARS];
  for (size_t i=0;i<MAX_RULE_PVARS;++i) arities[i]=UINT32_MAX;
  if (!dk_lhs_shape(lhs) || !pat_is_miller(lhs,0,arities) || (!dk->g_eta && !rhs_arities(rhs,arities,0))) return false;

  /* Every pattern variable on RHS must occur in LHS */
  if ((tm_pvar_mask(rhs) & ~tm_pvar_mask(lhs)) != 0) return false;

  /* Infer the types of pattern variables and jokers from the LHS.  A type the
   * rule's context states for a variable must agree with the inferred one. */
  Term stated[MAX_RULE_PVARS] = {0};
  for (uint32_t i = 0; i < npvars && i < MAX_RULE_PVARS; i++) stated[i] = pvar_tps[i];
  Term joker_sub[MAX_RULE_PVARS] = {0};
  memset(dk->g_pvar_tp_inferred, 0, sizeof(dk->g_pvar_tp_inferred));
  infer_pat_term(dk->T_CTX_NIL, lhs, 0, pvar_tps, joker_sub);
  for (uint32_t i = 0; i < npvars * 2 && i < MAX_RULE_PVARS * 2; i++) {
    if (pvar_tps[i]) pvar_tps[i] = tm_subst_jokers(pvar_tps[i], joker_sub);
  }
  for (uint32_t i = 0; i < npvars && i < MAX_RULE_PVARS; i++) {
    if (stated[i] && dk->g_pvar_tp_inferred[i] && !dk_conv(stated[i], pvar_tps[i])) return false;
  }
  Term lhs_elab = tm_subst_jokers(lhs, joker_sub);

  Term lhs_tp = 0, ctx=dk->T_CTX_NIL;
  Occ scope_proof=0;
  Occ lhs_occ = dk_infer(ctx,lhs_elab,pvar_tps,&lhs_tp);
  Occ rhs_occ = lhs_occ ? dk_check(ctx,rhs,lhs_tp,pvar_tps) : 0;
  if (!lhs_occ || !rhs_occ) {
    if (dk->g_exhausted || dk->g_no_verdict || lhs!=lhs_elab ||
        !meta_of(lhs)->has_pvar || !dk_named_pattern(lhs)) return false;
    /* The only new hypotheses come from applications in this exact left side.
     * They are kept in a different context even when their terms are ground. */
    ctx=tc_app(dk->C_CTX_PATTERN,(Term[]){lhs});
    scope_proof=commit_dk_step(dk->R_SCOPE_START,NULL,(Term[]){lhs});
    Occ sub=commit_dk_step(dk->R_SUB_START,NULL,(Term[]){lhs});
    if (!scope_proof || !sub || !dk_collect_obligations(lhs,lhs,sub,pvar_tps,&ctx,&scope_proof) ||
        ctx==tc_app(dk->C_CTX_PATTERN,(Term[]){lhs}) || !dk_pattern_has_instance(ctx,lhs,pvar_tps,npvars)) return false;
    lhs_occ=dk_infer(ctx,lhs,pvar_tps,&lhs_tp);
    rhs_occ=lhs_occ ? dk_check(ctx,rhs,lhs_tp,pvar_tps) : 0;
    if (!rhs_occ) return false;
  }
  *out = (PreparedRewrite){
    .rule = {.head_sym=head_sym,.nargs=n,.npvars=npvars,.rhs=rhs},
    .keep = {lhs_occ,rhs_occ,dk->syms[head_sym].def_occ,scope_proof},
    .inst = {ctx,dk->syms[head_sym].nterm,lhs_elab,rhs,lhs_tp}
  };
  for (uint32_t j = 0; j < n; ++j) out->rule.pats[j] = stack[n-1-j];
  return true;
}

static bool seal_rewrite(const PreparedRewrite *prepared) {
  Occ witness = commit_dk_step(prepared->keep[3] ? dk->R_SCOPED_ADMIT : dk->R_REWRITE_ADMIT,prepared->keep,prepared->inst);
  if (!witness) return false;
  ++dk->stat_rule_fires[8];
  return true;
}

/* Once every row of a source rule group is sealed, publish its ordered
 * definitions. A failed stage never changes the active reduction theory. */
static void activate_rewrite(const PreparedRewrite *prepared) {
  ++dk->g_theory_revision;
  DkSym *e = &dk->syms[prepared->rule.head_sym];
  if (e->nrules == e->caprules) {
    uint32_t nc = e->caprules ? e->caprules * 2 : 4;
    e->rules = dk_resize(e->rules,(size_t)nc * sizeof(DkRule),"rewrite rules");
    e->caprules = nc;
  }
  e->rules[e->nrules++] = prepared->rule;
  if (!++dk->g_whnf_gen) {
    for (size_t i=0; i<dk->nmeta_cap; ++i) {
      dk->NMETA[i].whnf_gen=0;
      dk->NMETA[i].normal_gen=0;
    }
    dk->g_whnf_gen = 1;
  }
}

/* ---- Lexer & Recursive-Descent Parser for .dk files ---- */
enum {
  TOK_EOF = 0,
  TOK_IDENT,
  TOK_LPAREN,   /* ( */
  TOK_RPAREN,   /* ) */
  TOK_LBRACK,   /* [ */
  TOK_RBRACK,   /* ] */
  TOK_LBRACE,   /* { */
  TOK_RBRACE,   /* } */
  TOK_COMMA,    /* , */
  TOK_DOT,      /* . */
  TOK_COLON,    /* : */
  TOK_DEFEQ,    /* := */
  TOK_ARROW,    /* -> */
  TOK_FATARROW, /* => */
  TOK_REWRITE,  /* --> */
  TOK_EQEQ,     /* == */
  TOK_BAD       /* the input ends inside a comment: no grammar rule accepts this token */
};

typedef struct {
  int kind;
  const char *text;
  size_t len;
  uint32_t line;
  bool escaped; /* written as {|...|} or "...": its dots are not module qualifiers */
} Token;

typedef struct {
  const char *src;
  size_t len;
  size_t pos;
  uint32_t line;
  Token cur, peek;
  bool has_peek;
  bool open_comment;   /* the end of the input was reached inside a comment */
} Lexer;

/* Dedukti refuses a file whose last comment is never closed; reading such a comment as
 * running to the end would hide whatever follows its opening.  The scanner below notes the
 * case itself; the generated scanner does not, so its skipped text is looked at again. */
#ifdef TC_USE_CESTA_EXPORT
/* Does the white space and comment text src[from, to) end inside a comment?  A comment
 * `(; ... ;)` may nest. */
static bool dk_ends_in_open_comment(const char *src, size_t from, size_t to) {
  int depth = 0;
  size_t i = from;
  while (i < to) {
    if (src[i] == '(' && i + 1 < to && src[i + 1] == ';') { depth++; i += 2; }
    else if (depth > 0 && src[i] == ';' && i + 1 < to && src[i + 1] == ')') { depth--; i += 2; }
    else i++;
  }
  return depth > 0;
}
#endif

static void lex_skip_ws_comments(Lexer *lx) {
#ifdef TC_USE_CESTA_EXPORT
  cesta_read_bytes rb = { (const uint8_t *)lx->src, lx->len };
  size_t next = tc_scanner_skip_dk_ws_comments(rb, lx->pos);
  lx->line += tc_scanner_count_newlines_range(rb, lx->pos, next);
  if (next >= lx->len && dk_ends_in_open_comment(lx->src, lx->pos, lx->len)) lx->open_comment = true;
  lx->pos = next;
#else
  for (;;) {
    while (lx->src[lx->pos] && isspace((unsigned char)lx->src[lx->pos])) {
      if (lx->src[lx->pos] == '\n') lx->line++;
      lx->pos++;
    }
    if (lx->src[lx->pos] == '(' && lx->src[lx->pos + 1] == ';') {
      lx->pos += 2;
      int depth = 1;
      while (lx->src[lx->pos] && depth > 0) {
        if (lx->src[lx->pos] == '\n') lx->line++;
        if (lx->src[lx->pos] == '(' && lx->src[lx->pos + 1] == ';') {
          depth++; lx->pos += 2;
        } else if (lx->src[lx->pos] == ';' && lx->src[lx->pos + 1] == ')') {
          depth--; lx->pos += 2;
        } else {
          lx->pos++;
        }
      }
      if (depth > 0) lx->open_comment = true;
      continue;
    }
    break;
  }
#endif
}

static Token lex_raw(Lexer *lx) {
  lex_skip_ws_comments(lx);
  uint32_t ln = lx->line;
  const char *s = lx->src + lx->pos;
  if (!*s) return (Token){ lx->open_comment ? TOK_BAD : TOK_EOF, s, 0, ln, false };

  if (*s == '(') { lx->pos++; return (Token){ TOK_LPAREN, s, 1, ln, false }; }
  if (*s == ')') { lx->pos++; return (Token){ TOK_RPAREN, s, 1, ln, false }; }
  if (*s == '[') { lx->pos++; return (Token){ TOK_LBRACK, s, 1, ln, false }; }
  if (*s == ']') { lx->pos++; return (Token){ TOK_RBRACK, s, 1, ln, false }; }
  if (*s == ',') { lx->pos++; return (Token){ TOK_COMMA, s, 1, ln, false }; }
  if (*s == '.') { lx->pos++; return (Token){ TOK_DOT, s, 1, ln, false }; }
  if (s[0] == '-' && s[1] == '-' && s[2] == '>') {
    lx->pos += 3; return (Token){ TOK_REWRITE, s, 3, ln, false };
  }
  if (s[0] == '-' && s[1] == '>') {
    lx->pos += 2; return (Token){ TOK_ARROW, s, 2, ln, false };
  }
  if (s[0] == ':' && s[1] == '=') {
    lx->pos += 2; return (Token){ TOK_DEFEQ, s, 2, ln, false };
  }
  if (s[0] == '=' && s[1] == '>') {
    lx->pos += 2; return (Token){ TOK_FATARROW, s, 2, ln, false };
  }
  if (s[0] == '=' && s[1] == '=') {
    lx->pos += 2; return (Token){ TOK_EQEQ, s, 2, ln, false };
  }
  if (*s == ':') { lx->pos++; return (Token){ TOK_COLON, s, 1, ln, false }; }

  /* Escaped identifier {| ... |} */
  if (s[0] == '{' && s[1] == '|') {
    lx->pos += 2;
    const char *start = lx->src + lx->pos;
    while (lx->src[lx->pos] &&
           !(lx->src[lx->pos] == '|' && lx->src[lx->pos + 1] == '}')) {
      if (lx->src[lx->pos] == '\n') lx->line++;
      lx->pos++;
    }
    size_t len = (size_t)((lx->src + lx->pos) - start);
    if (lx->src[lx->pos] != '|') return (Token){ TOK_BAD, start, len, ln, true };
    lx->pos += 2;
    return (Token){ TOK_IDENT, start, len, ln, true };
  }
  if (*s == '{') { lx->pos++; return (Token){ TOK_LBRACE, s, 1, ln, false }; }
  if (*s == '}') { lx->pos++; return (Token){ TOK_RBRACE, s, 1, ln, false }; }
  if (*s == '"') {
    lx->pos++;
    const char *start = lx->src + lx->pos;
    while (lx->src[lx->pos] && lx->src[lx->pos] != '"') {
      if (lx->src[lx->pos] == '\n') lx->line++;
      lx->pos++;
    }
    size_t len = (size_t)((lx->src + lx->pos) - start);
    if (lx->src[lx->pos] != '"') return (Token){ TOK_BAD, start, len, ln, true };
    lx->pos++;
    return (Token){ TOK_IDENT, start, len, ln, true };
  }

  const char *start = s;
  while (lx->src[lx->pos]) {
    char c = lx->src[lx->pos];
    char c1 = lx->src[lx->pos + 1];
    if (isspace((unsigned char)c) || c == '(' || c == ')' || c == '[' ||
        c == ']' || c == '{' || c == '}' || c == ',' || c == ':' ||
        (c == '-' && (c1 == '>' || c1 == '-')) ||
        (c == '=' && (c1 == '>' || c1 == '=')))
      break;
    if (c == '.') {
      /* Qualified identifier Mod.foo if followed by identifier char */
      if (isalnum((unsigned char)c1) || c1 == '_' || c1 == '{') {
        lx->pos++;
        continue;
      }
      break;
    }
    lx->pos++;
  }
  return (Token){ TOK_IDENT, start, (size_t)((lx->src + lx->pos) - start), ln, false };
}

static void lex_init(Lexer *lx, const char *src) {
  lx->src = src;
  lx->len = strlen(src);
  lx->pos = 0;
  lx->line = 1;
  lx->has_peek = false;
  lx->open_comment = false;
  lx->cur = lex_raw(lx);
}

static Token lex_next(Lexer *lx) {
  Token t = lx->cur;
  if (lx->has_peek) {
    lx->cur = lx->peek;
    lx->has_peek = false;
  } else {
    lx->cur = lex_raw(lx);
  }
  return t;
}

static Token lex_peek(Lexer *lx) {
  if (!lx->has_peek) {
    lx->peek = lex_raw(lx);
    lx->has_peek = true;
  }
  return lx->peek;
}

static inline bool tok_is_kw(const Token *t, const char *kw) {
  size_t n = strlen(kw);
  return t->kind == TOK_IDENT && !t->escaped && t->len == n && memcmp(t->text, kw, n) == 0;
}

/* Scope context during parsing */
typedef struct {
  const char *bvar_names[256];
  size_t      bvar_lens[256];
  uint32_t    nbvars;
  const char *pvar_names[MAX_RULE_PVARS];
  size_t      pvar_lens[MAX_RULE_PVARS];
  uint32_t    npvars;
  uint32_t    njokers, known_jokers;
  uint64_t    lhs_joker_names;
  uint8_t     joker_capture[MAX_RULE_PVARS];  /* named slot + 1 */
  bool        in_rule_lhs, discover_jokers;
} ParseScope;

/* The stock scoper allocates ?_1, ?_2, ... in LHS order. Only these
 * canonical spellings can refer to an anonymous rule binding. */
static int dk_joker_name(Token name) {
  if (name.escaped || name.len<3 || name.text[0]!='?' || name.text[1]!='_' || name.text[2]=='0') return -1;
  unsigned index=0;
  for (size_t i=2;i<name.len;++i) {
    unsigned digit=(unsigned)(unsigned char)name.text[i]-'0';
    if (digit>9 || (index=index*10+digit)>MAX_RULE_PVARS) return -1;
  }
  return (int)index-1;
}

static Term dk_capture_joker(ParseScope *sc, uint32_t index) {
  if (!sc->joker_capture[index]) {
    for (uint32_t j=0;j<sc->npvars;++j)
      if (sc->pvar_names[j] && dk_joker_name((Token){TOK_IDENT,sc->pvar_names[j],sc->pvar_lens[j],0,false})==(int)index) {
        dk->g_no_verdict="collision between declared and synthesized rewrite variable";
        return 0;
      }
    if (sc->npvars>=MAX_RULE_PVARS) {
      dk->g_no_verdict="captured rewrite variables exceed the pattern-variable slots";
      return 0;
    }
    sc->joker_capture[index]=(uint8_t)(++sc->npvars);
  }
  return mk_tm_pvar(sc->joker_capture[index]-1u);
}

static Term parse_term(Lexer *lx, ParseScope *sc);
static Term parse_app_term(Lexer *lx, ParseScope *sc);

static Term parse_atom_term(Lexer *lx, ParseScope *sc) {
  dk_stack_room();
  if (lx->cur.kind == TOK_LPAREN) {
    lex_next(lx);
    Term t = parse_term(lx, sc);
    if (!t || lx->cur.kind != TOK_RPAREN) return 0;
    lex_next(lx);
    return t;
  }
  if (sc->in_rule_lhs && lx->cur.kind == TOK_LBRACE) {
    lex_next(lx);
    Term t = parse_term(lx, sc);
    if (!t || lx->cur.kind != TOK_RBRACE) return 0;
    lex_next(lx);
    return t;
  }
  if (lx->cur.kind != TOK_IDENT) return 0;
  Token id = lex_next(lx);
  if (tok_is_kw(&id, "Type")) return dk->T_TYPE;
  /* Kind is internal. The source identifier Kind can be declared normally. */
  if (sc->in_rule_lhs && tok_is_kw(&id, "_")) {
    if (sc->njokers >= MAX_RULE_PVARS) {
      dk->g_no_verdict = "a rewrite rule with more than " DK_STR(MAX_RULE_PVARS) " wildcards";
      return 0;
    }
    uint32_t index=sc->njokers++;
    return sc->joker_capture[index] ? mk_tm_pvar(sc->joker_capture[index]-1u) : mk_tm_joker(index);
  }
  /* 1. Bound de Bruijn variables (innermost first) */
  for (uint32_t i = sc->nbvars; i > 0; i--) {
    uint32_t j = i - 1u;
    if (sc->bvar_lens[j] == id.len &&
        memcmp(sc->bvar_names[j], id.text, id.len) == 0) {
      return mk_tm_db(sc->nbvars - 1u - j);
    }
  }
  if (sc->discover_jokers || sc->known_jokers) {
    int index=dk_joker_name(id);
    if (index>=0) {
      if (sc->discover_jokers) {
        /* A later underscore in this same pattern can bind this spelling.
         * The discovery tree will be discarded and read in the final scope. */
        sc->lhs_joker_names |= UINT64_C(1)<<index;
        return mk_tm_joker((uint32_t)index);
      }
      if ((uint32_t)index<sc->known_jokers) return dk_capture_joker(sc,(uint32_t)index);
    }
  }
  /* 2. Rule pattern variables */
  for (uint32_t i = 0; i < sc->npvars; i++) {
    if (sc->pvar_names[i] && sc->pvar_lens[i] == id.len &&
        memcmp(sc->pvar_names[i], id.text, id.len) == 0) {
      return mk_tm_pvar(i);
    }
  }
  /* 3. Declared global symbol (must already be declared! Rejects forward refs) */
  uint32_t sym = sym_resolve(id.text, id.len, !id.escaped);
  if (!sym || !dk->syms[sym].declared) {
    fprintf(stderr, "dk_tcalc: undeclared symbol '%.*s' at line %u\n",
            (int)id.len, id.text, id.line);
    return 0;
  }
  return mk_tm_const(sym);
}

static bool is_atom_start(const Token *t) {
  if (t->kind == TOK_LPAREN || t->kind == TOK_LBRACE) return true;
  if (t->kind == TOK_IDENT) {
    if (tok_is_kw(t, "def") || tok_is_kw(t, "thm") || tok_is_kw(t, "injective"))
      return false;
    return true;
  }
  return false;
}

/* Check if current '(' starts a parenthesized binder `(x : aterm) ->` or `(x : aterm) =>` */
static bool looks_like_paren_binder(Lexer *lx) {
  if (lx->cur.kind != TOK_LPAREN) return false;
  Token t1 = lex_peek(lx);
  if (t1.kind != TOK_IDENT) return false;
  Lexer tmp = *lx;
  lex_next(&tmp); /* ( */
  lex_next(&tmp); /* ident */
  if (tmp.cur.kind != TOK_COLON) return false;
  lex_next(&tmp); /* : */
  int depth = 1;
  while (tmp.cur.kind != TOK_EOF && tmp.cur.kind != TOK_BAD && depth > 0) {
    if (depth == 1 &&
        (tmp.cur.kind == TOK_ARROW || tmp.cur.kind == TOK_FATARROW ||
         tmp.cur.kind == TOK_COLON)) {
      return false;
    }
    if (tmp.cur.kind == TOK_LPAREN) depth++;
    else if (tmp.cur.kind == TOK_RPAREN) depth--;
    lex_next(&tmp);
  }
  return tmp.cur.kind == TOK_ARROW || tmp.cur.kind == TOK_FATARROW;
}

static Term parse_app_term(Lexer *lx, ParseScope *sc) {
  Term head = parse_atom_term(lx, sc);
  if (!head) return 0;
  while (is_atom_start(&lx->cur)) {
    Term arg = parse_atom_term(lx, sc);
    if (!arg) return 0;
    head = mk_tm_ap(head, arg);
  }
  return head;
}

static Term parse_term(Lexer *lx, ParseScope *sc) {
  dk_stack_room();
  /* 1. Untyped lambda: `x => body` */
  if (lx->cur.kind == TOK_IDENT && lex_peek(lx).kind == TOK_FATARROW) {
    Token id = lex_next(lx);
    lex_next(lx); /* => */
    if (sc->nbvars >= 256) { dk->g_no_verdict = "a term with more than 256 nested binders"; return 0; }
    sc->bvar_names[sc->nbvars] = id.text;
    sc->bvar_lens[sc->nbvars] = id.len;
    sc->nbvars++;
    Term body = parse_term(lx, sc);
    sc->nbvars--;
    return body ? mk_tm_lam(dk->T_NONE, body) : 0;
  }
  /* 2. Typed binder: `x : A -> B` or `x : A => body` */
  if (lx->cur.kind == TOK_IDENT && lex_peek(lx).kind == TOK_COLON) {
    Token id = lex_next(lx);
    lex_next(lx); /* : */
    Term dom = parse_app_term(lx, sc);
    if (!dom) return 0;
    int arrow = lx->cur.kind;
    if (arrow != TOK_ARROW && arrow != TOK_FATARROW) return 0;
    lex_next(lx);
    if (sc->nbvars >= 256) { dk->g_no_verdict = "a term with more than 256 nested binders"; return 0; }
    sc->bvar_names[sc->nbvars] = tok_is_kw(&id, "_") ? "" : id.text;
    sc->bvar_lens[sc->nbvars] = tok_is_kw(&id, "_") ? 0 : id.len;
    sc->nbvars++;
    Term body = parse_term(lx, sc);
    sc->nbvars--;
    if (!body) return 0;
    return arrow == TOK_ARROW ? mk_tm_pi(dom, body) : mk_tm_lam(dom, body);
  }
  /* 3. Parenthesized binder: `(x : A) -> B` or `(x : A) => body` */
  if (looks_like_paren_binder(lx)) {
    lex_next(lx); /* ( */
    Token id = lex_next(lx);
    lex_next(lx); /* : */
    Term dom = parse_term(lx, sc);
    if (!dom || lx->cur.kind != TOK_RPAREN) return 0;
    lex_next(lx); /* ) */
    int arrow = lx->cur.kind;
    if (arrow != TOK_ARROW && arrow != TOK_FATARROW) return 0;
    lex_next(lx);
    if (sc->nbvars >= 256) { dk->g_no_verdict = "a term with more than 256 nested binders"; return 0; }
    sc->bvar_names[sc->nbvars] = tok_is_kw(&id, "_") ? "" : id.text;
    sc->bvar_lens[sc->nbvars] = tok_is_kw(&id, "_") ? 0 : id.len;
    sc->nbvars++;
    Term body = parse_term(lx, sc);
    sc->nbvars--;
    if (!body) return 0;
    return arrow == TOK_ARROW ? mk_tm_pi(dom, body) : mk_tm_lam(dom, body);
  }
  /* 4. Application term optionally followed by `-> B` */
  Term lhs = parse_app_term(lx, sc);
  if (!lhs) return 0;
  if (lx->cur.kind == TOK_ARROW) {
    lex_next(lx); /* -> */
    if (sc->nbvars >= 256) { dk->g_no_verdict = "a term with more than 256 nested binders"; return 0; }
    sc->bvar_names[sc->nbvars] = "";
    sc->bvar_lens[sc->nbvars] = 0;
    sc->nbvars++;
    Term rhs = parse_term(lx, sc);
    sc->nbvars--;
    return rhs ? mk_tm_pi(lhs, rhs) : 0;
  }
  return lhs;
}

typedef struct {
  uint32_t decls, defs, thms, rules, asserts;
} DkStats;

static bool dk_declare(uint32_t sid, Term type, Term sort, Occ type_occ,
                       DkDeclKind kind, Term definition) {
  if (!sid || !type_occ) return false;
  Occ sort_occ = sort == dk->T_TYPE ? dk->OCC_IS_SORT_TYPE : sort == dk->T_KIND ? dk->OCC_IS_SORT_KIND : 0;
  if (!sort_occ) return false;
  DkSym *sym = &dk->syms[sid];
  bool active = kind == DK_DEFINABLE || kind == DK_DEFINITION || kind == DK_INJECTIVE || dk->g_allow_static_rules;
  Occ keep[2] = {type_occ,sort_occ};
  Term inst[3] = {sym->nterm,type,sort};
  TcAdmissionReceipt receipt;
  if (!commit_dk_step_rec(active ? dk->R_DECL_DEF : dk->R_DECL_STATIC,keep,inst,&receipt)) return false;
  sym->declared = true;
  sym->kind = kind;
  sym->revision = ++dk->g_theory_revision;
  sym->const_occ = receipt.out;
  sym->def_occ = active ? receipt.extra[1] : 0;
  sym->tp = type;
  sym->def = kind == DK_DEFINITION ? definition : 0;
  return true;
}

static bool check_dk_buf(const char *buf, const char *path, DkStats *st) {
  if (!module_enter(path)) {
    fprintf(stderr, "dk_tcalc: too many modules in one chain at %s\n", path);
    return false;
  }
  Lexer lx;
  lex_init(&lx, buf);
  bool ok = true;

  while (ok && lx.cur.kind != TOK_EOF) {
    /* Top-level directive `#REQUIRE`, `#NAME`, `#ASSERT`, `#ASSERTNOT`, `#EVAL` */
    if (lx.cur.kind == TOK_IDENT && !lx.cur.escaped && lx.cur.len > 0 && lx.cur.text[0] == '#') {
      Token dir = lex_next(&lx);
      if (tok_is_kw(&dir,"#REQUIRE") || tok_is_kw(&dir,"#NAME") ||
          tok_is_kw(&dir,"#PRINT") || tok_is_kw(&dir,"#GDT")) {
        Token arg=lex_next(&lx);
        if (arg.kind!=TOK_IDENT || lx.cur.kind!=TOK_DOT) { ok=false; break; }
        if (tok_is_kw(&dir,"#REQUIRE")) {
          int mod=module_lookup(arg.text,arg.len);
          if (mod<0 || (uint32_t)mod==dk->g_cur_module) {
            fprintf(stderr,"dk_tcalc: missing checked dependency %.*s in %s\n",(int)arg.len,arg.text,path);
            ok=false; break;
          }
        }
        if (tok_is_kw(&dir,"#GDT") && !sym_resolve(arg.text,arg.len,!arg.escaped)) { ok=false; break; }
        if (tok_is_kw(&dir,"#PRINT") && (!arg.escaped || arg.text[-1]!='"')) { ok=false; break; }
        lex_next(&lx);
        continue;
      }
      if (tok_is_kw(&dir, "#EVAL")) {
        if (lx.cur.kind == TOK_LBRACK) {
          while (lx.cur.kind != TOK_EOF && lx.cur.kind != TOK_BAD && lx.cur.kind != TOK_RBRACK) lex_next(&lx);
          if (lx.cur.kind == TOK_RBRACK) lex_next(&lx);
        }
        ParseScope sc = {0};
        Term t = parse_term(&lx, &sc);
        if (!t || lx.cur.kind != TOK_DOT) { ok = false; break; }
        lex_next(&lx);
        /* Only a typed term is evaluated: reduction of an untyped one need not stop. */
        Term eval_tp = 0;
        if (!dk_infer(dk->T_CTX_NIL, t, NULL, &eval_tp)) {
          fprintf(stderr, "dk_tcalc: ill-typed term in #EVAL at line %u in %s\n", dir.line, path);
          ok = false; break;
        }
        (void)dk_whnf(t);
        continue;
      }
      bool assertion = tok_is_kw(&dir,"#ASSERT") || tok_is_kw(&dir,"#ASSERTNOT");
      if (assertion || tok_is_kw(&dir,"#CHECK") || tok_is_kw(&dir,"#CHECKNOT")) {
        bool negative=tok_is_kw(&dir,"#ASSERTNOT") || tok_is_kw(&dir,"#CHECKNOT");
        ParseScope sc={0};
        Term t1=parse_app_term(&lx,&sc);
        int relation=lx.cur.kind;
        if (!t1 || (relation!=TOK_COLON && relation!=TOK_EQEQ)) { ok=false; break; }
        lex_next(&lx);
        Term t2=parse_term(&lx,&sc);
        if (!t2 || lx.cur.kind!=TOK_DOT) { ok=false; break; }
        lex_next(&lx);
        bool holds;
        Term left_tp=0, right_tp=0;
        if (relation==TOK_COLON) {
          holds=dk_check_sort(dk->T_CTX_NIL,t2,NULL,&right_tp) && dk_check(dk->T_CTX_NIL,t1,t2,NULL);
        } else {
          if (!dk_infer(dk->T_CTX_NIL,t1,NULL,&left_tp) || !dk_infer(dk->T_CTX_NIL,t2,NULL,&right_tp)) {
            fprintf(stderr,"dk_tcalc: ill-typed conversion operands in %s\n",path);
            ok=false; break;
          }
          holds=dk_conv(left_tp,right_tp) && dk_conv(t1,t2);
        }
        if (holds==negative && assertion) {
          fprintf(stderr,"dk_tcalc: %.*s failed at line %u in %s\n",(int)dir.len,dir.text,dir.line,path);
          ok=false; break;
        }
        if (!assertion && !dk->g_live) puts(holds!=negative ? "YES" : "NO");
        ++st->asserts;
        continue;
      }

    }

    /* Rewrite rule(s): `[ ... ] lhs --> rhs` or `{name} [ ... ] lhs --> rhs` */
    if (lx.cur.kind == TOK_LBRACK || lx.cur.kind == TOK_LBRACE) {
      bool closed = false;
      PreparedRewrite *group=NULL;
      size_t nr=0, cap=0;
      while (lx.cur.kind == TOK_LBRACK || lx.cur.kind == TOK_LBRACE) {
        if (lx.cur.kind == TOK_LBRACE) {
          lex_next(&lx); /* { */
          if (lx.cur.kind == TOK_IDENT) lex_next(&lx);
          if (lx.cur.kind != TOK_RBRACE) { ok = false; break; }
          lex_next(&lx); /* } */
          if (lx.cur.kind != TOK_LBRACK) { ok = false; break; }
        }
        lex_next(&lx); /* [ */
        ParseScope sc = {0};
        Term pvar_tps[MAX_RULE_PVARS * 2] = {0};
        while (lx.cur.kind != TOK_EOF && lx.cur.kind != TOK_RBRACK) {
          if (lx.cur.kind == TOK_IDENT && sc.npvars >= MAX_RULE_PVARS)
            dk->g_no_verdict = "a rewrite rule with more than " DK_STR(MAX_RULE_PVARS) " pattern variables";
          if (lx.cur.kind != TOK_IDENT || sc.npvars >= MAX_RULE_PVARS) {
            ok = false; break;
          }
          Token vid = lex_next(&lx);
          uint32_t vidx = sc.npvars++;
          sc.pvar_names[vidx] = vid.text;
          sc.pvar_lens[vidx] = vid.len;
          if (lx.cur.kind == TOK_COLON) {
            lex_next(&lx);
            Term vtp = parse_term(&lx, &sc);
            if (!vtp) { ok = false; break; }
            pvar_tps[vidx] = vtp;
          }
          if (lx.cur.kind == TOK_COMMA) lex_next(&lx);
        }
        if (!ok || lx.cur.kind != TOK_RBRACK) { ok = false; break; }
        lex_next(&lx); /* ] */
        Lexer pattern_start=lx;
        sc.in_rule_lhs=true;
        sc.discover_jokers=true;
        Term lhs=parse_term(&lx,&sc);
        sc.in_rule_lhs=false;
        sc.discover_jokers=false;
        sc.known_jokers=sc.njokers;
        if (!lhs || lx.cur.kind != TOK_REWRITE) { ok = false; break; }
        lex_next(&lx); /* --> */
        uint32_t explicit_vars=sc.npvars;
        Term rhs=parse_term(&lx,&sc);
        if (!rhs) { ok=false; break; }
        if (sc.lhs_joker_names || sc.npvars!=explicit_vars) {
          for (uint32_t j=0;j<sc.known_jokers;++j)
            if ((sc.lhs_joker_names & (UINT64_C(1)<<j)) && !dk_capture_joker(&sc,j)) { ok=false; break; }
          if (!ok) break;
          sc.njokers=0;
          sc.in_rule_lhs=true;
          lhs=parse_term(&pattern_start,&sc);
          sc.in_rule_lhs=false;
          if (!lhs || pattern_start.cur.kind!=TOK_REWRITE || sc.njokers!=sc.known_jokers) { ok=false; break; }
        }
        if (nr==cap) {
          cap=cap ? cap*2 : 4;
          group=dk_resize(group,cap*sizeof(*group),"rewrite group");
        }
        if (!prepare_rewrite(sc.npvars,pvar_tps,lhs,rhs,&group[nr]) ||
            (nr && group[nr].rule.head_sym!=group[0].rule.head_sym)) {
          fprintf(stderr, "dk_tcalc: rewrite rule refused at line %u in %s\n", lx.cur.line, path);
          ok = false; break;
        }
        ++nr;
        if (lx.cur.kind == TOK_DOT) {
          lex_next(&lx);
          closed = true;
          break;
        }
      }
      if (ok && !closed) {
        fprintf(stderr, "dk_tcalc: rewrite rules at line %u in %s do not end with '.'\n", lx.cur.line, path);
        ok = false;
      }
      for (size_t i=0; ok && i<nr; ++i) ok=seal_rewrite(&group[i]);
      if (ok) {
        for (size_t i=0; i<nr; ++i) activate_rewrite(&group[i]);
        st->rules+=(uint32_t)nr;
      }
      dk_release(group);
      continue;
    }

    /* Declaration / Definition / Theorem */
    bool is_private=tok_is_kw(&lx.cur,"private");
    if (is_private) lex_next(&lx);
    bool is_def=tok_is_kw(&lx.cur,"def"), is_thm=tok_is_kw(&lx.cur,"thm"), is_inj=tok_is_kw(&lx.cur,"injective");
    if (is_private && (is_def || is_thm)) { ok=false; break; }
    if (is_def || is_thm || is_inj) lex_next(&lx);

    if (lx.cur.kind != TOK_IDENT) {
      fprintf(stderr, "dk_tcalc: expected identifier at line %u in %s\n", lx.cur.line, path);
      ok = false; break;
    }
    Token sym_tok = lex_next(&lx);
    ParseScope sc = {0};
    Term param_doms[64];
    uint32_t nparams = 0;

    /* Optional parameters `(x1 : A1) ... (xk : Ak)` before `:` or `:=` */
    while (lx.cur.kind == TOK_LPAREN) {
      lex_next(&lx); /* ( */
      if (lx.cur.kind != TOK_IDENT || nparams >= 64) { ok = false; break; }
      Token pid = lex_next(&lx);
      if (lx.cur.kind != TOK_COLON) { ok = false; break; }
      lex_next(&lx); /* : */
      Term pdom = parse_term(&lx, &sc);
      if (!pdom || lx.cur.kind != TOK_RPAREN) { ok = false; break; }
      lex_next(&lx); /* ) */
      param_doms[nparams++] = pdom;
      sc.bvar_names[sc.nbvars] = pid.text;
      sc.bvar_lens[sc.nbvars] = pid.len;
      sc.nbvars++;
    }
    if (!ok) break;

    Term decl_tp = 0, body_tm = 0;
    if (lx.cur.kind == TOK_COLON) {
      lex_next(&lx);
      decl_tp = parse_term(&lx, &sc);
      if (!decl_tp) { ok = false; break; }
    }
    if (lx.cur.kind == TOK_DEFEQ) {
      lex_next(&lx);
      body_tm = parse_term(&lx, &sc);
      if (!body_tm) { ok = false; break; }
    }
    if (lx.cur.kind != TOK_DOT || (!decl_tp && !body_tm) ||
        (is_thm && !body_tm) || (body_tm && !is_def && !is_thm)) {
      fprintf(stderr, "dk_tcalc: malformed declaration '%.*s' at line %u in %s\n",
              (int)sym_tok.len, sym_tok.text, sym_tok.line, path);
      ok = false; break;
    }
    lex_next(&lx); /* . */

    /* Wrap parameters around decl_tp (as Pi) and body_tm (as Lam) */
    for (uint32_t i = nparams; i > 0; i--) {
      Term pdom = param_doms[i - 1];
      if (decl_tp) decl_tp = mk_tm_pi(pdom, decl_tp);
      if (body_tm) body_tm = mk_tm_lam(pdom, body_tm);
    }

    Occ tp_sort_occ = 0;
    Term sort_tp = 0;
    if (decl_tp) {
      tp_sort_occ = dk_check_sort(dk->T_CTX_NIL, decl_tp, NULL, &sort_tp);
      if (!tp_sort_occ) {
        fprintf(stderr, "dk_tcalc: ill-sorted type for '%.*s' in %s\n",
                (int)sym_tok.len, sym_tok.text, path);
        ok = false; break;
      }
    }
    if (body_tm) {
      if (decl_tp) {
        if (!dk_check(dk->T_CTX_NIL, body_tm, decl_tp, NULL)) {
          fprintf(stderr, "dk_tcalc: type mismatch in '%.*s' in %s\n",
                  (int)sym_tok.len, sym_tok.text, path);
          ok = false; break;
        }
      } else {
        if (!dk_infer(dk->T_CTX_NIL, body_tm, NULL, &decl_tp) || !decl_tp) {
          fprintf(stderr, "dk_tcalc: cannot infer type of '%.*s' in %s\n",
                  (int)sym_tok.len, sym_tok.text, path);
          ok = false; break;
        }
        tp_sort_occ = dk_check_sort(dk->T_CTX_NIL, decl_tp, NULL, &sort_tp);
        if (!tp_sort_occ) {
          fprintf(stderr, "dk_tcalc: ill-sorted inferred type for '%.*s' in %s\n",
                  (int)sym_tok.len, sym_tok.text, path);
          ok = false; break;
        }
      }
    }

    uint32_t sid = sym_declare(sym_tok.text, sym_tok.len, !sym_tok.escaped);
    if (!sid) {
      fprintf(stderr, "dk_tcalc: a declaration cannot name another module: '%.*s' at line %u in %s\n",
              (int)sym_tok.len, sym_tok.text, sym_tok.line, path);
      ok = false; break;
    }
    DkDeclKind kind = is_thm ? DK_THEOREM : is_inj ? DK_INJECTIVE :
                      is_def ? (body_tm ? DK_DEFINITION : DK_DEFINABLE) : is_private ? DK_DEFINABLE : DK_STATIC;
    if (!dk_declare(sid,decl_tp,sort_tp,tp_sort_occ,kind,body_tm)) {
      fprintf(stderr, "dk_tcalc: redeclaration of '%.*s' in %s\n",
              (int)sym_tok.len, sym_tok.text, path);
      ok = false; break;
    }
    dk->syms[sid].is_private = is_private;
    if (is_thm) st->thms++;
    else if (body_tm) st->defs++;
    else st->decls++;
  }
  return ok;
}

static bool check_dk_file(const char *path, DkStats *st) {
  FILE *f = fopen(path, "rb");
  if (!f) { fprintf(stderr, "dk_tcalc: cannot open %s\n", path); return false; }
  if (fseek(f,0,SEEK_END)) { fclose(f); return false; }
  long sz=ftell(f);
  if (sz<0 || fseek(f,0,SEEK_SET)) { fclose(f); return false; }
  char *buf = dk_resize(NULL,(size_t)sz + 1,"source text");
  if ((long)fread(buf, 1, (size_t)sz, f) != sz) {
    fclose(f); dk_release(buf); return false;
  }
  fclose(f);
  buf[sz] = '\0';
  bool ok = !memchr(buf,0,(size_t)sz) && check_dk_buf(buf,path,st);
  dk_release(buf);
  return ok;
}

/* ---- Self-test: all 8 rules + 5 negative soundness controls ---- */
static bool run_self_test(void) {
  init_dk_kernel();
  DkStats st = {0};
  const char *pos_src =
    "Nat : Type.\n"
    "z : Nat.\n"
    "s : Nat -> Nat.\n"
    "def plus : Nat -> Nat -> Nat.\n"
    "[m : Nat] plus z m --> m\n"
    "[n : Nat, m : Nat] plus (s n) m --> s (plus n m).\n"
    "Vec : Nat -> Type.\n"
    "vnil : Vec z.\n"
    "vcons : (n : Nat) -> Vec n -> Vec (s n).\n"
    "def vapp : (n : Nat) -> (m : Nat) -> Vec n -> Vec m -> Vec (plus n m).\n"
    "[m : Nat, ys : Vec m] vapp z m vnil ys --> ys.\n"
    "def one : Nat := s z.\n"
    "thm v_one : (m : Nat) -> Vec m -> Vec (plus one m) := m : Nat => ys : Vec m => vcons m (vapp z m vnil ys).\n"
    "#ASSERT plus one one == s one.\n";

  if (!check_dk_buf(pos_src, "<self-test-pos>", &st)) return false;

  /* The marked occurrence selects the subject. Only the constant and
   * application rules justify a head; the same proof is reusable by ID. */
  Term nat=mk_tm_const(sym_visible(dk->g_cur_module,"Nat",3));
  Term left=mk_tm_ap(nat,dk->T_TYPE), spine=mk_tm_ap(left,dk->T_KIND);
  Occ marked=commit_dk_step(dk->R_SUB_START,NULL,&spine);
  Occ evidence=dk_head_evidence(spine,spine,marked);
  if (!evidence || tc_term(evidence)!=tc_app(dk->C_CONST_HEAD,&spine) ||
      tc_occ_space(evidence)!=tc_space_term(SPACE_HEAD)) return false;
  uint64_t before=tc_steps();
  if (dk_head_evidence(spine,spine,marked)!=evidence || tc_steps()!=before) return false;
  Term flex=mk_tm_ap(mk_tm_db(0),nat);
  Occ flex_mark=commit_dk_step(dk->R_SUB_START,NULL,&flex);
  if (dk_head_evidence(flex,flex,flex_mark) || dk_checked_input(tc_app(dk->C_CONST_HEAD,&spine)) ||
      tc_post(SPACE_HEAD,tc_app(dk->C_CONST_HEAD,&spine))) return false;

  /* Verify all 8 Lambda-Pi-Modulo rules fired at least once */
  for (int r = 1; r <= 8; r++) {
    if (dk->stat_rule_fires[r] == 0) return false;
  }

  /* Negative control 1: non-convertible dependent index must be refused */
  if (check_dk_buf("thm bad1 : Vec (s z) := vnil.\n", "<neg-1>", &st)) return false;

  /* Negative control 2: ill-typed rewrite rule RHS must be refused */
  if (check_dk_buf("[m : Nat] plus z m --> vnil.\n", "<neg-2>", &st)) return false;

  /* Negative control 3: forward reference to undeclared symbol must be refused */
  if (check_dk_buf("def bad3 : Nat := ghost.\nghost : Nat.\n", "<neg-3>", &st)) return false;

  /* Negative control 4: non-convertible #ASSERT must be refused */
  if (check_dk_buf("#ASSERT z == s z.\n", "<neg-4>", &st)) return false;

  /* Negative control 5: applying non-function must be refused */
  if (check_dk_buf("def bad5 : Nat := z z.\n", "<neg-5>", &st)) return false;

  return true;
}

#include "dk_live.inc"

int tc_dk_cli(int argc, char **argv) {
  tc_stack_guard(argv);
  static DkKernel standalone;
  dk = &standalone;
  dk->g_strict_lf = dk->g_complete_matching = true;
  dk->g_live_module="Interactive";
  bool did_self_test = false;
  bool chain_mode = false;
  bool inited = false;
  int files_run = 0;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i],"--live-module")==0 && i+1<argc) {
      dk->g_live_module=argv[++i];
      continue;
    }
    if (strcmp(argv[i], "--live") == 0) return dk_live(argc-i-1,argv+i+1);
    if (strcmp(argv[i], "--self-test") == 0) {
      double t0 = now_ms();
      if (!run_self_test()) {
        fprintf(stderr, "dk_tcalc: self-test FAILED\n");
        return 1;
      }
      printf("dk_tcalc self-test: 8 rules + 5 negative controls passed (%.2f ms)\n",
             now_ms() - t0);
      did_self_test = true;
      inited = false;
    } else if (strcmp(argv[i], "--chain") == 0) {
      chain_mode = true;
      inited = false;
    } else if (strcmp(argv[i], "--coc") == 0) {
      dk->g_strict_lf = false;
      inited = false;
    } else if (strcmp(argv[i], "--eta") == 0 || strcmp(argv[i], "--no-eta") == 0) {
      dk->g_eta = strcmp(argv[i], "--eta") == 0;
      /* A new conversion profile cannot inherit proofs checked under another one. */
      inited = false;
    } else if (strcmp(argv[i], "--complete-matching") == 0 || strcmp(argv[i], "--dk-matching") == 0) {
      dk->g_complete_matching = strcmp(argv[i], "--complete-matching") == 0;
      inited = false;
    } else if (strcmp(argv[i], "--allow-static-rules") == 0) {
      dk->g_allow_static_rules = true;
    } else if (strcmp(argv[i], "--pts") == 0 && i + 1 < argc) {
      i++;
      if (strcmp(argv[i], "lf") == 0) dk->g_strict_lf = true;
      else if (strcmp(argv[i], "cc") == 0) dk->g_strict_lf = false;
      else {
        fprintf(stderr, "dk_tcalc: unknown --pts mode '%s' (expected lf or cc)\n", argv[i]);
        return 1;
      }
      inited = false;
    } else {
      double t0 = now_ms();
      if (!chain_mode || !inited) {
        init_dk_kernel();
        inited = true;
      }
      uint64_t fires_before = 0;
      for (int r = 1; r <= 8; r++) fires_before += dk->stat_rule_fires[r];
      DkStats st = {0};
      dk->g_no_verdict = NULL;
      if (!check_dk_file(argv[i], &st)) {
        if (dk->g_no_verdict) {
          fprintf(stderr, "dk_tcalc: no verdict on %s: %s is beyond this checker's fixed widths\n",
                  argv[i], dk->g_no_verdict);
          return TC_STACK_GUARD_EXIT;
        }
        fprintf(stderr, "dk_tcalc: FAILED on %s\n", argv[i]);
        return 1;
      }
      uint64_t fires_after = 0;
      for (int r = 1; r <= 8; r++) fires_after += dk->stat_rule_fires[r];
      printf("dk_tcalc%s %s: %u decls, %u defs, %u thms, %u rules, %u asserts, %" PRIu64 " rule fires in %.2f ms\n",
             chain_mode ? " [chain]" : "", argv[i],
             st.decls, st.defs, st.thms, st.rules, st.asserts,
             fires_after - fires_before, now_ms() - t0);
      files_run++;
    }
  }

  if (!did_self_test && files_run == 0) {
    if (!run_self_test()) return 1;
    printf("dk_tcalc self-test: passed\n");
  }
  return 0;
}

#ifndef TC_DK_EMBEDDED
int main(int argc, char **argv) { return tc_dk_cli(argc,argv); }
#endif
