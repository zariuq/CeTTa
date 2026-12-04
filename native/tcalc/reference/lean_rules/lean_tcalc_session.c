/* lean_tcalc_session.c - Shared reusable Lean-on-tcalc checking session. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "lean_tcalc_session.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __linux__
#include <unistd.h>
#endif

#define SP_WORK 0u
#define SP_ENV  1u
#define SP_CTX  2u
#define SP_MEMO 3u
#define SP_OUT  4u

typedef struct {
  bool    used;
  tr_term key;
  size_t  idx;
} lts_map_slot;

typedef struct {
  lts_map_slot *slots;
  size_t        cap, count;
  bool          failed;
} lts_map;

struct lean_tcalc_session {
  tr_ctx            *ctx;
  lean_rule_program  rp;
  lean_tcalc_backend backend;
  lean_tcalc_profile profile;
  bool               allow_unsafe;
  bool               allow_partial;
  size_t             max_steps;
  char              *rules_path;
  bool               unfinished_decl;

  lean_tcalc_execution execution;
  tr_state          *st;
  tcalc_wam         *wam;

  lean_tcalc_decl_rec *decls;
  size_t               ndecls, cap_decls;
  lts_map              decl_by_name; /* name_term -> index in decls[] */

  uint64_t           total_steps;
  char               last_sha256[65];
  double             last_elapsed_ms;
  lean_tcalc_verdict last_verdict;
  char               last_reason[512];
};

static double lts_now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static uint64_t lts_h64(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdULL;
  x ^= x >> 33;
  return x;
}

static void lts_map_init(lts_map *m, size_t cap) {
  size_t c = 64u;
  while (c < cap * 2u) c *= 2u;
  m->cap = c; m->count = 0;
  m->slots = (lts_map_slot *)calloc(c, sizeof *m->slots);
  if (!m->slots) m->cap = 0;
}
static void lts_map_free(lts_map *m) { free(m->slots); m->slots = NULL; m->cap = m->count = 0; }
static bool lts_map_get(const lts_map *m, tr_term k, size_t *out) {
  if (!m->cap) return false;
  size_t mask = m->cap - 1u, i = (size_t)(lts_h64(k) & mask);
  for (;;) {
    if (!m->slots[i].used) return false;
    if (m->slots[i].key == k) { if (out) *out = m->slots[i].idx; return true; }
    i = (i + 1u) & mask;
  }
}
static bool lts_map_put(lts_map *m, tr_term k, size_t val) {
  if (m->count + 1u >= m->cap / 2u) {
    if (m->cap > SIZE_MAX / 2u / sizeof *m->slots) {
      m->failed = true;
      return false;
    }
    size_t nc = m->cap ? m->cap * 2u : 64u;
    lts_map_slot *ns = (lts_map_slot *)calloc(nc, sizeof *ns);
    if (!ns) {
      m->failed = true;
      return false;
    }
    size_t mask = nc - 1u;
    for (size_t i = 0; i < m->cap; i++) {
      if (!m->slots[i].used) continue;
      size_t j = (size_t)(lts_h64(m->slots[i].key) & mask);
      while (ns[j].used) j = (j + 1u) & mask;
      ns[j] = m->slots[i];
    }
    free(m->slots); m->slots = ns; m->cap = nc;
  }
  size_t mask = m->cap - 1u, i = (size_t)(lts_h64(k) & mask);
  while (m->slots[i].used) {
    if (m->slots[i].key == k) { m->slots[i].idx = val; return true; }
    i = (i + 1u) & mask;
  }
  m->slots[i] = (lts_map_slot){true, k, val};
  m->count++;
  return true;
}

static bool lts_tr_insert_occ(tr_state *st, uint32_t space, tr_term label, tr_occ *out_id) {
  tr_make mk = {label, 0u, 0u};
  tr_firing f = {0};
  f.makes = &mk;
  f.nmakes = 1u;
  tr_firing_ext ext = {0};
  ext.make_spaces = &space;
  ext.ask_cut = TR_ASK_AFTER_TELLS;
  tr_occ made_id = 0;
  tr_result res = {0};
  res.made = &made_id;
  if (tr_fire_ext(st, &f, &ext, &res) != TR_ADMITTED) return false;
  if (out_id) *out_id = made_id;
  return true;
}

static bool lts_tr_take_occ(tr_state *st, tr_occ id, tr_term label) {
  tr_use u = {label, id};
  tr_firing f = {0};
  f.takes = &u;
  f.ntakes = 1u;
  tr_result res = {0};
  return tr_fire(st, &f, &res) == TR_ADMITTED;
}

const char *lean_tcalc_backend_name(lean_tcalc_backend b) {
  switch (b) {
  case LEAN_TCALC_BACKEND_FAST:     return "tcalc-rules-fast-c11";
  case LEAN_TCALC_BACKEND_C:        return "tcalc-rules-c11";
  case LEAN_TCALC_BACKEND_VERICORE: return "tcalc-rules-vericore-x86";
  case LEAN_TCALC_BACKEND_CHECKED:  return "tcalc-rules-checked-x86";
  case LEAN_TCALC_BACKEND_COMPILED: return "tcalc-rules-compiled-c11";
  }
  return "tcalc-rules-unknown";
}

const char *lean_tcalc_verdict_name(lean_tcalc_verdict v) {
  switch (v) {
  case LEAN_TCALC_ACCEPTED: return "accepted";
  case LEAN_TCALC_REJECTED: return "rejected";
  case LEAN_TCALC_DECLINED: return "declined";
  case LEAN_TCALC_FAULT:    return "fault";
  }
  return "fault";
}

static bool file_exists(const char *p) {
  if (!p || !*p) return false;
  FILE *f = fopen(p, "rb");
  if (!f) return false;
  fclose(f);
  return true;
}

bool lean_tcalc_resolve_rules_path(const char *argv0_or_null, char *out, size_t out_cap) {
  if (!out || !out_cap) return false;
  const char *env = getenv("CETTA_LEAN_RULES");
  if (env && *env) {
    if (!file_exists(env) || strlen(env) >= out_cap) return false;
    snprintf(out, out_cap, "%s", env);
    return true;
  }
#ifdef CETTA_LEAN_RULES_REL_PATH
  if (file_exists(CETTA_LEAN_RULES_REL_PATH)) {
    snprintf(out, out_cap, "%s", CETTA_LEAN_RULES_REL_PATH);
    return true;
  }
#endif
  const char *rel_cands[] = {
    "lean_kernel.tcalc",
    "tcalc/reference/lean_rules/lean_kernel.tcalc",
    "../../tcalc/reference/lean_rules/lean_kernel.tcalc",
    "../../../tcalc/reference/lean_rules/lean_kernel.tcalc",
    NULL
  };
  for (size_t i = 0; rel_cands[i]; i++) {
    if (file_exists(rel_cands[i])) {
      snprintf(out, out_cap, "%s", rel_cands[i]);
      return true;
    }
  }
#ifdef __linux__
  char exe[4096];
  if (!argv0_or_null || !strchr(argv0_or_null, '/')) {
    ssize_t count = readlink("/proc/self/exe", exe, sizeof exe - 1);
    if (count > 0 && (size_t)count < sizeof exe - 1) {
      exe[count] = '\0';
      argv0_or_null = exe;
    }
  }
#endif
  if (argv0_or_null && *argv0_or_null) {
    const char *slash = strrchr(argv0_or_null, '/');
    if (slash) {
      size_t dlen = (size_t)(slash - argv0_or_null);
      const char *suffixes[] = {
#ifdef CETTA_LEAN_RULES_REL_PATH
        "/" CETTA_LEAN_RULES_REL_PATH,
#endif
        "/lean_kernel.tcalc",
        "/../../tcalc/reference/lean_rules/lean_kernel.tcalc",
        "/../../../tcalc/reference/lean_rules/lean_kernel.tcalc",
        NULL
      };
      for (size_t i = 0; suffixes[i]; i++) {
        if (dlen + strlen(suffixes[i]) + 1u < out_cap) {
          snprintf(out, out_cap, "%.*s%s", (int)dlen, argv0_or_null, suffixes[i]);
          if (file_exists(out)) return true;
        }
      }
    }
  }
  return false;
}

bool lean_tcalc_parse_profile_spec(const char *spec, lean_tcalc_backend *out_b,
                                   lean_tcalc_profile *out_p, bool *out_unsafe,
                                   bool *out_partial) {
  if (!spec || !*spec) return false;
  lean_tcalc_backend b = LEAN_TCALC_BACKEND_FAST;
  lean_tcalc_profile p = LEAN_TCALC_PROFILE_STANDARD;
  bool u = false, pa = false;
  if (strcmp(spec, "standard") == 0 || strcmp(spec, "native") == 0 || strcmp(spec, "fast") == 0) {
    b = LEAN_TCALC_BACKEND_FAST; p = LEAN_TCALC_PROFILE_STANDARD;
  } else if (strcmp(spec, "open") == 0 || strcmp(spec, "fast-open") == 0) {
    b = LEAN_TCALC_BACKEND_FAST; p = LEAN_TCALC_PROFILE_OPEN;
  } else if (strcmp(spec, "sealed") == 0) {
    b = LEAN_TCALC_BACKEND_FAST; p = LEAN_TCALC_PROFILE_SEALED;
  } else if (strcmp(spec, "c") == 0 || strcmp(spec, "c11") == 0) {
    b = LEAN_TCALC_BACKEND_C; p = LEAN_TCALC_PROFILE_STANDARD;
  } else if (strcmp(spec, "c-open") == 0 || strcmp(spec, "c11-open") == 0) {
    b = LEAN_TCALC_BACKEND_C; p = LEAN_TCALC_PROFILE_OPEN;
  } else if (strcmp(spec, "vericore") == 0) {
    b = LEAN_TCALC_BACKEND_VERICORE; p = LEAN_TCALC_PROFILE_STANDARD;
  } else if (strcmp(spec, "vericore-open") == 0) {
    b = LEAN_TCALC_BACKEND_VERICORE; p = LEAN_TCALC_PROFILE_OPEN;
  } else if (strcmp(spec, "vericore-sealed") == 0) {
    b = LEAN_TCALC_BACKEND_VERICORE; p = LEAN_TCALC_PROFILE_SEALED;
  } else if (strcmp(spec, "checked") == 0 || strcmp(spec, "differential") == 0) {
    b = LEAN_TCALC_BACKEND_CHECKED; p = LEAN_TCALC_PROFILE_STANDARD;
  } else if (strcmp(spec, "checked-open") == 0) {
    b = LEAN_TCALC_BACKEND_CHECKED; p = LEAN_TCALC_PROFILE_OPEN;
  } else {
    return false;
  }
  if (out_b) *out_b = b;
  if (out_p) *out_p = p;
  if (out_unsafe) *out_unsafe = u;
  if (out_partial) *out_partial = pa;
  return true;
}

static bool lts_insert_env(lean_tcalc_session *s, tr_term fact) {
  if (s->execution.state) return s->execution.put(s->execution.state, SP_ENV, fact);
  tr_occ id = 0;
  if (!lts_tr_insert_occ(s->st, SP_ENV, fact, &id)) return false;
  if (s->wam) tcalc_wam_notify_add(s->wam, id);
  return true;
}

static lean_tcalc_session *open_session(const char *argv0, const char *rules_path,
                                           lean_tcalc_backend backend,
                                           lean_tcalc_profile profile,
                                           bool allow_unsafe,
                                           bool allow_partial,
                                           size_t max_steps,
                                           const lean_tcalc_driver *driver,
                                           char *err_buf, size_t err_cap) {
  char resolved[4096];
  bool use_driver = backend == LEAN_TCALC_BACKEND_FAST || backend == LEAN_TCALC_BACKEND_COMPILED;
  bool compiled = use_driver && driver->backend == LEAN_TCALC_BACKEND_COMPILED;
  if (backend == LEAN_TCALC_BACKEND_COMPILED && !compiled) {
    snprintf(err_buf, err_cap, "the selected executor does not implement the compiled catalogue");
    return NULL;
  }
  if (compiled && (!rules_path || !*rules_path)) {
    rules_path = getenv("CETTA_LEAN_RULES");
    if (rules_path && !*rules_path) rules_path = NULL;
  } else if (!rules_path || !*rules_path) {
    if (!lean_tcalc_resolve_rules_path(argv0, resolved, sizeof resolved)) {
      snprintf(err_buf, err_cap, "cannot locate single-source lean_kernel.tcalc (set CETTA_LEAN_RULES)");
      return NULL;
    }
    rules_path = resolved;
  }

  lean_tcalc_session *s = (lean_tcalc_session *)calloc(1, sizeof *s);
  if (!s) {
    snprintf(err_buf, err_cap, "cannot allocate the Lean checking session");
    return NULL;
  }
  s->ctx = tr_ctx_new();
  s->backend = backend;
  s->profile = profile;
  s->allow_unsafe = allow_unsafe;
  s->allow_partial = allow_partial;
  s->max_steps = max_steps ? max_steps : 50000000u;
  s->rules_path = strdup(rules_path ? rules_path : "");
  if (!s->rules_path) {
    snprintf(err_buf, err_cap, "cannot record the Lean rule source");
    lean_tcalc_session_free(s);
    return NULL;
  }
  s->last_verdict = LEAN_TCALC_ACCEPTED;
  lts_map_init(&s->decl_by_name, 128u);

  if (use_driver && driver->create(s->ctx, rules_path, &s->execution, err_buf, err_cap)) {
    s->backend = driver->backend;
  } else {
    if (compiled || !lean_rule_program_load_file(s->ctx, rules_path, NULL, -1,
                                                 &s->rp, err_buf, err_cap)) {
      lean_tcalc_session_free(s);
      return NULL;
    }
    if (use_driver) s->backend = LEAN_TCALC_BACKEND_C;
    s->st = tr_state_new(s->ctx);
    tr_backend tb = TR_BACKEND_C;
    if (s->backend == LEAN_TCALC_BACKEND_VERICORE) tb = TR_BACKEND_VERICORE;
    else if (s->backend == LEAN_TCALC_BACKEND_CHECKED) tb = TR_BACKEND_CHECKED;
    if (s->st) {
      tr_state_set_backend(s->st, tb);
      s->wam = tcalc_wam_new(s->st, &s->rp.prog);
    }
    if (!s->wam) {
      snprintf(err_buf, err_cap, "cannot create the reference rule scheduler");
      lean_tcalc_session_free(s);
      return NULL;
    }
  }

  /* Install pure policy facts into SP_ENV (checked by tcalc rules, zero C policy logic) */
  bool check_wl = (profile == LEAN_TCALC_PROFILE_STANDARD || profile == LEAN_TCALC_PROFILE_SEALED);
  tr_term t_true  = tr_const(s->ctx, "b_true");
  tr_term t_false = tr_const(s->ctx, "b_false");
  tr_term pol_args[3] = { allow_unsafe ? t_true : t_false,
                          allow_partial ? t_true : t_false,
                          check_wl ? t_true : t_false };
  if (!lts_insert_env(s, tr_app(s->ctx, tr_symbol(s->ctx, "cfg_policy", 3), pol_args)))
    goto policy_error;

  if (profile == LEAN_TCALC_PROFILE_STANDARD) {
    uint32_t s_aa = tr_symbol(s->ctx, "cfg_allowed_axiom", 1);
    const char *std_axs[3] = {"propext", "Classical.choice", "Quot.sound"};
    for (int k = 0; k < 3; k++) {
      tr_term nm = nd_encode_dotted_name(s->ctx, std_axs[k]);
      if (!lts_insert_env(s, tr_app(s->ctx, s_aa, &nm))) goto policy_error;
    }
  }
  return s;

policy_error:
  snprintf(err_buf, err_cap, "cannot install the Lean axiom policy");
  lean_tcalc_session_free(s);
  return NULL;
}

lean_tcalc_session *lean_tcalc_session_open(const char *argv0, const char *rules_path,
                                           lean_tcalc_backend backend, lean_tcalc_profile profile,
                                           bool allow_unsafe, bool allow_partial, size_t max_steps,
                                           char *err_buf, size_t err_cap) {
  return open_session(argv0, rules_path, backend, profile, allow_unsafe, allow_partial,
                      max_steps, &lean_tcalc_default_driver, err_buf, err_cap);
}

lean_tcalc_session *lean_tcalc_session_new_with_execution(const char *rules_path,
                                           lean_tcalc_backend backend, lean_tcalc_profile profile,
                                           bool allow_unsafe, bool allow_partial, size_t max_steps,
                                           lean_tcalc_execution_factory factory,
                                           char *err_buf, size_t err_cap) {
  const lean_tcalc_driver custom = {LEAN_TCALC_BACKEND_COMPILED, factory};
  return open_session(NULL, rules_path, backend, profile, allow_unsafe, allow_partial,
                      max_steps, factory ? &custom : &lean_tcalc_default_driver, err_buf, err_cap);
}

lean_tcalc_session *lean_tcalc_session_new(const char *rules_path,
                                           lean_tcalc_backend backend,
                                           lean_tcalc_profile profile,
                                           bool allow_unsafe,
                                           bool allow_partial,
                                           size_t max_steps,
                                           char *err_buf, size_t err_cap) {
  return lean_tcalc_session_new_with_execution(rules_path, backend, profile, allow_unsafe,
                                               allow_partial, max_steps, NULL, err_buf, err_cap);
}

void lean_tcalc_session_free(lean_tcalc_session *s) {
  if (!s) return;
  for (size_t i = 0; i < s->ndecls; i++) free(s->decls[i].name);
  free(s->decls);
  lts_map_free(&s->decl_by_name);
  free(s->rules_path);
  if (s->execution.state) s->execution.destroy(s->execution.state);
  if (s->wam) tcalc_wam_free(s->wam);
  if (s->st) tr_state_free(s->st);
  lean_rule_program_free(&s->rp);
  if (s->ctx) tr_ctx_free(s->ctx);
  free(s);
}

void lean_tcalc_session_set_budget(lean_tcalc_session *s, size_t max_steps) {
  if (s) s->max_steps = max_steps ? max_steps : 50000000u;
}
size_t lean_tcalc_session_get_budget(const lean_tcalc_session *s) { return s ? s->max_steps : 0u; }
lean_tcalc_backend lean_tcalc_session_backend(const lean_tcalc_session *s) {
  return s ? s->backend : LEAN_TCALC_BACKEND_FAST;
}
size_t lean_tcalc_session_rule_count(const lean_tcalc_session *s) {
  return !s ? 0 : s->execution.state ? s->execution.rules : s->rp.prog.nrules;
}
size_t lean_tcalc_session_decl_count(const lean_tcalc_session *s) { return s ? s->ndecls : 0u; }
uint64_t lean_tcalc_session_total_steps(const lean_tcalc_session *s) { return s ? s->total_steps : 0u; }
const char *lean_tcalc_session_rules_path(const lean_tcalc_session *s) { return s ? s->rules_path : ""; }

void lean_tcalc_batch_result_free(lean_tcalc_batch_result *r) {
  if (!r) return;
  free(r->root_name);
  for (size_t i = 0; i < r->naxioms; i++) free(r->axioms[i]);
  free(r->axioms);
  for (size_t i = 0; i < r->nper_decl; i++) free(r->per_decl[i].name);
  free(r->per_decl);
  memset(r, 0, sizeof *r);
}

void lean_tcalc_decl_rec_free(lean_tcalc_decl_rec *r) {
  if (!r) return;
  free(r->name);
  memset(r, 0, sizeof *r);
}

typedef struct { tr_term *items; size_t n, cap; } lts_tvec;

static bool lts_indexed(const lean_tcalc_session *s) {
  return s->execution.state != NULL;
}

static bool lts_find(lean_tcalc_session *s, uint32_t head, tr_term key, tr_term *atom, bool *ok) {
  tr_term found = TR_NONE;
  if (!s->execution.find(s->execution.state, SP_ENV, head, key, &found)) {
    if (ok) *ok = false;
    return false;
  }
  if (atom) *atom = found;
  return found != TR_NONE;
}

static void lts_tv_push(lts_tvec *v, tr_term t) {
  if (v->n >= v->cap) { v->cap = v->cap ? v->cap * 2u : 32u; v->items = (tr_term *)realloc(v->items, v->cap * sizeof *v->items); }
  v->items[v->n++] = t;
}

static void lts_collect_expr_consts(const tr_ctx *ctx, tr_term root, uint32_t s_e_const,
                                    uint32_t s_e_proj, lts_map *visited, lts_tvec *out) {
  if (root == TR_NONE || visited->failed) return;
  size_t cap = 64u, sp = 0;
  tr_term *stk = (tr_term *)malloc(cap * sizeof *stk);
  if (!stk) { visited->failed = true; return; }
  stk[sp++] = root;
  while (sp > 0) {
    tr_term t = stk[--sp];
    if (t == TR_NONE || lts_map_get(visited, t, NULL)) continue;
    if (!lts_map_put(visited, t, 1u)) break;
    tr_kind k = tr_term_kind(ctx, t);
    if (k == TR_LAM) {
      if (sp >= cap) { cap *= 2u; stk = (tr_term *)realloc(stk, cap * sizeof *stk); }
      stk[sp++] = tr_term_arg(ctx, t, 0);
    } else if (k == TR_APP) {
      uint32_t sym = tr_term_symbol(ctx, t);
      uint32_t na = tr_term_arity(ctx, t);
      if (sym == s_e_const && na == 2u) { lts_tv_push(out, tr_term_arg(ctx, t, 0)); continue; }
      if (sym == s_e_proj && na == 3u) {
        lts_tv_push(out, tr_term_arg(ctx, t, 0));
        if (sp >= cap) { cap *= 2u; stk = (tr_term *)realloc(stk, cap * sizeof *stk); }
        stk[sp++] = tr_term_arg(ctx, t, 2);
        continue;
      }
      if (sp + na > cap) {
        while (sp + na > cap) cap *= 2u;
        stk = (tr_term *)realloc(stk, cap * sizeof *stk);
      }
      for (uint32_t i = na; i-- > 0;)
        stk[sp++] = tr_term_arg(ctx, t, i);
    }
  }
  free(stk);
}

bool lean_tcalc_session_lookup_decl(lean_tcalc_session *s, const char *name,
                                    lean_tcalc_decl_rec *out_copy) {
  if (!s || s->unfinished_decl || !name || !*name) return false;
  tr_term want = nd_encode_dotted_name(s->ctx, name);
  uint32_t s_env_name = tr_symbol(s->ctx, "env_name", 1);
  bool present = false;
  if (lts_indexed(s)) {
    present = lts_find(s, s_env_name, want, NULL, NULL);
  } else {
    tr_term lbl = TR_NONE;
    for (tr_occ id = tr_next_present(s->st, 0, &lbl); id; id = tr_next_present(s->st, id, &lbl)) {
      uint32_t sp = 0;
      if (tr_occ_space(s->st, id, &sp) && sp == SP_ENV &&
          tr_term_kind(s->ctx, lbl) == TR_APP && tr_term_symbol(s->ctx, lbl) == s_env_name &&
          tr_term_arg(s->ctx, lbl, 0) == want) { present = true; break; }
    }
  }
  if (!present) return false;
  if (!out_copy) return true;
  memset(out_copy, 0, sizeof *out_copy);
  size_t idx = 0;
  if (lts_map_get(&s->decl_by_name, want, &idx)) {
    const lean_tcalc_decl_rec *src = &s->decls[idx];
    *out_copy = *src;
    out_copy->name = strdup(src->name);
    return true;
  }
  /* Non-lead member of an inductive block (ctor / rec / secondary ind) */
  out_copy->name = strdup(name);
  out_copy->name_term = want;
  snprintf(out_copy->kind, sizeof out_copy->kind, "const");
  uint32_t s_env_sig = tr_symbol(s->ctx, "env_sig", 4);
  tr_term sig_lbl = TR_NONE;
  if (lts_indexed(s)) {
    if (lts_find(s, s_env_sig, want, &sig_lbl, NULL))
      out_copy->type_hash = nd_expr_alpha_hash(s->ctx, tr_term_arg(s->ctx, sig_lbl, 2));
  } else {
    tr_term lbl = TR_NONE;
    for (tr_occ id = tr_next_present(s->st, 0, &lbl); id; id = tr_next_present(s->st, id, &lbl)) {
      uint32_t sp = 0;
      if (tr_occ_space(s->st, id, &sp) && sp == SP_ENV &&
          tr_term_kind(s->ctx, lbl) == TR_APP && tr_term_symbol(s->ctx, lbl) == s_env_sig &&
          tr_term_arg(s->ctx, lbl, 0) == want) {
        out_copy->type_hash = nd_expr_alpha_hash(s->ctx, tr_term_arg(s->ctx, lbl, 2));
        break;
      }
    }
  }
  return true;
}

static bool lts_axioms_for_term(lean_tcalc_session *s, bool has_root, tr_term root_nm,
                                char ***out_axioms, size_t *out_n,
                                bool *out_has_sorry, bool *out_has_trust) {
  if (out_axioms) *out_axioms = NULL;
  if (out_n) *out_n = 0;
  if (out_has_sorry) *out_has_sorry = false;
  if (out_has_trust) *out_has_trust = false;
  if (!s) return false;

  uint32_t s_env_axiom = tr_symbol(s->ctx, "env_axiom", 1);
  uint32_t s_env_sig   = tr_symbol(s->ctx, "env_sig", 4);
  uint32_t s_env_def   = tr_symbol(s->ctx, "env_def", 6);
  uint32_t s_env_ind   = tr_symbol(s->ctx, "env_ind", 9);
  uint32_t s_env_rec   = tr_symbol(s->ctx, "env_rec", 11);
  uint32_t s_decl_thm  = tr_symbol(s->ctx, "decl_thm", 4);
  uint32_t s_decl_opq  = tr_symbol(s->ctx, "decl_opaque", 5);
  uint32_t s_decl_def  = tr_symbol(s->ctx, "decl_def", 6);
  uint32_t s_e_const   = tr_symbol(s->ctx, "e_const", 2);
  uint32_t s_e_proj    = tr_symbol(s->ctx, "e_proj", 3);

  lts_map ax_set = {0};
  lts_map_init(&ax_set, 64u);
  lts_tvec all_ax = {0};
  bool readable = true;

  if (lts_indexed(s)) {
    tr_term *lbls = NULL;
    size_t n = 0;
    if (!s->execution.list(s->execution.state, SP_ENV, s_env_axiom, &lbls, &n)) {
      lts_map_free(&ax_set);
      return false;
    }
    for (size_t i = 0; i < n; i++) {
      tr_term nm = tr_term_arg(s->ctx, lbls[i], 0);
      if (!lts_map_get(&ax_set, nm, NULL)) { lts_map_put(&ax_set, nm, 1u); lts_tv_push(&all_ax, nm); }
    }
    free(lbls);
  } else {
    tr_term lbl = TR_NONE;
    for (tr_occ id = tr_next_present(s->st, 0, &lbl); id; id = tr_next_present(s->st, id, &lbl)) {
      uint32_t sp = 0;
      if (!tr_occ_space(s->st, id, &sp) || sp != SP_ENV) continue;
      if (tr_term_kind(s->ctx, lbl) == TR_APP && tr_term_symbol(s->ctx, lbl) == s_env_axiom) {
        tr_term nm = tr_term_arg(s->ctx, lbl, 0);
        if (!lts_map_get(&ax_set, nm, NULL)) { lts_map_put(&ax_set, nm, 1u); lts_tv_push(&all_ax, nm); }
      }
    }
  }

  lts_tvec found_ax = {0};
  lts_map found_ax_set = {0};
  lts_map_init(&found_ax_set, 32u);

  if (!has_root) {
    for (size_t i = 0; i < all_ax.n; i++) lts_tv_push(&found_ax, all_ax.items[i]);
  } else {
    typedef struct { tr_term nm; uint32_t sym; tr_term lbl; } ee;
    ee *earr = NULL; size_t ne = 0, cape = 0;
    if (!lts_indexed(s)) {
      tr_term lbl = TR_NONE;
      for (tr_occ id = tr_next_present(s->st, 0, &lbl); id; id = tr_next_present(s->st, id, &lbl)) {
        uint32_t sp = 0;
        if (!tr_occ_space(s->st, id, &sp) || sp != SP_ENV) continue;
        if (tr_term_kind(s->ctx, lbl) != TR_APP || tr_term_arity(s->ctx, lbl) < 1u) continue;
        uint32_t sym = tr_term_symbol(s->ctx, lbl);
        if (sym == s_env_sig || sym == s_env_def || sym == s_env_ind || sym == s_env_rec) {
          if (ne >= cape) { cape = cape ? cape * 2u : 128u; earr = (ee *)realloc(earr, cape * sizeof *earr); }
          earr[ne++] = (ee){tr_term_arg(s->ctx, lbl, 0), sym, lbl};
        }
      }
    }
    lts_map seen = {0}, evis = {0};
    lts_map_init(&seen, 256u);
    lts_map_init(&evis, 1024u);
    lts_tvec queue = {0};
    lts_map_put(&seen, root_nm, 1u);
    lts_tv_push(&queue, root_nm);

    for (size_t qi = 0; readable && !seen.failed && !evis.failed && qi < queue.n; qi++) {
      tr_term cur = queue.items[qi];
      if (lts_map_get(&ax_set, cur, NULL) && !lts_map_get(&found_ax_set, cur, NULL)) {
        lts_map_put(&found_ax_set, cur, 1u);
        lts_tv_push(&found_ax, cur);
      }
      lts_tvec refs = {0};
      if (lts_indexed(s)) {
        tr_term l = TR_NONE;
        if (lts_find(s, s_env_sig, cur, &l, &readable))
          lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, l, 2), s_e_const, s_e_proj, &evis, &refs);
        if (lts_find(s, s_env_def, cur, &l, &readable))
          lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, l, 3), s_e_const, s_e_proj, &evis, &refs);
        if (lts_find(s, s_env_ind, cur, &l, &readable)) {
          tr_term cs = tr_term_arg(s->ctx, l, 7);
          while (tr_term_kind(s->ctx, cs) == TR_APP && tr_term_arity(s->ctx, cs) == 2u) {
            lts_tv_push(&refs, tr_term_arg(s->ctx, cs, 0));
            cs = tr_term_arg(s->ctx, cs, 1);
          }
        }
        if (lts_find(s, s_env_rec, cur, &l, &readable)) {
          tr_term rs = tr_term_arg(s->ctx, l, 8);
          while (tr_term_kind(s->ctx, rs) == TR_APP && tr_term_arity(s->ctx, rs) == 2u) {
            tr_term rl = tr_term_arg(s->ctx, rs, 0);
            if (tr_term_kind(s->ctx, rl) == TR_APP && tr_term_arity(s->ctx, rl) == 3u) {
              lts_tv_push(&refs, tr_term_arg(s->ctx, rl, 0));
              lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, rl, 2), s_e_const, s_e_proj, &evis, &refs);
            }
            rs = tr_term_arg(s->ctx, rs, 1);
          }
        }
      } else {
        for (size_t i = 0; i < ne; i++) {
          if (earr[i].nm != cur) continue;
          tr_term l = earr[i].lbl;
          if (earr[i].sym == s_env_sig)
            lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, l, 2), s_e_const, s_e_proj, &evis, &refs);
          else if (earr[i].sym == s_env_def)
            lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, l, 3), s_e_const, s_e_proj, &evis, &refs);
          else if (earr[i].sym == s_env_ind) {
            tr_term cs = tr_term_arg(s->ctx, l, 7);
            while (tr_term_kind(s->ctx, cs) == TR_APP && tr_term_arity(s->ctx, cs) == 2u) {
              lts_tv_push(&refs, tr_term_arg(s->ctx, cs, 0));
              cs = tr_term_arg(s->ctx, cs, 1);
            }
          } else if (earr[i].sym == s_env_rec) {
            tr_term rs = tr_term_arg(s->ctx, l, 8);
            while (tr_term_kind(s->ctx, rs) == TR_APP && tr_term_arity(s->ctx, rs) == 2u) {
              tr_term rl = tr_term_arg(s->ctx, rs, 0);
              if (tr_term_kind(s->ctx, rl) == TR_APP && tr_term_arity(s->ctx, rl) == 3u) {
                lts_tv_push(&refs, tr_term_arg(s->ctx, rl, 0));
                lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, rl, 2), s_e_const, s_e_proj, &evis, &refs);
              }
              rs = tr_term_arg(s->ctx, rs, 1);
            }
          }
        }
      }
      size_t didx = 0;
      if (lts_map_get(&s->decl_by_name, cur, &didx)) {
        tr_term f = s->decls[didx].decl_fact;
        if (tr_term_kind(s->ctx, f) == TR_APP) {
          uint32_t fsym = tr_term_symbol(s->ctx, f);
          if (fsym == s_decl_thm || fsym == s_decl_opq || fsym == s_decl_def)
            lts_collect_expr_consts(s->ctx, tr_term_arg(s->ctx, f, 3), s_e_const, s_e_proj, &evis, &refs);
        }
      }
      for (size_t k = 0; k < refs.n; k++) {
        if (!lts_map_get(&seen, refs.items[k], NULL)) {
          lts_map_put(&seen, refs.items[k], 1u);
          lts_tv_push(&queue, refs.items[k]);
        }
      }
      free(refs.items);
    }
    free(earr);
    free(queue.items);
    readable = readable && !seen.failed && !evis.failed;
    lts_map_free(&evis);
    lts_map_free(&seen);
  }

  readable = readable && !ax_set.failed && !found_ax_set.failed;
  char **names = readable && found_ax.n ? calloc(found_ax.n, sizeof *names) : NULL;
  if (found_ax.n && !names) readable = false;
  bool hs = false, ht = false;
  size_t written = 0;
  for (; readable && written < found_ax.n; ++written) {
    names[written] = nd_format_name_term(s->ctx, found_ax.items[written]);
    if (!names[written]) { readable = false; break; }
    if (strcmp(names[written], "sorryAx") == 0) hs = true;
    if (strcmp(names[written], "Lean.trustCompiler") == 0) ht = true;
  }
  if (readable) {
    if (out_axioms) *out_axioms = names;
    if (out_n) *out_n = found_ax.n;
    if (out_has_sorry) *out_has_sorry = hs;
    if (out_has_trust) *out_has_trust = ht;
  }
  if (!readable || !out_axioms) {
    for (size_t i = 0; i < written; ++i) free(names[i]);
    free(names);
  }

  free(found_ax.items);
  lts_map_free(&found_ax_set);
  free(all_ax.items);
  lts_map_free(&ax_set);
  return readable;
}

bool lean_tcalc_session_axioms(lean_tcalc_session *s, const char *name,
                               char ***out_axioms, size_t *out_n,
                               bool *out_has_sorry, bool *out_has_trust) {
  if (!s || s->unfinished_decl) return false;
  if (!name || !*name)
    return lts_axioms_for_term(s, false, TR_NONE, out_axioms, out_n, out_has_sorry, out_has_trust);
  return lts_axioms_for_term(s, true, nd_encode_dotted_name(s->ctx, name),
                             out_axioms, out_n, out_has_sorry, out_has_trust);
}

static bool lts_record_decl(lean_tcalc_session *s, const nd_decl_fact *decl) {
  if (s->ndecls == s->cap_decls) {
    if (s->cap_decls > SIZE_MAX / 2u / sizeof *s->decls) return false;
    size_t cap = s->cap_decls ? s->cap_decls * 2u : 64u;
    lean_tcalc_decl_rec *records = realloc(s->decls, cap * sizeof *records);
    if (!records) return false;
    s->decls = records;
    s->cap_decls = cap;
  }
  char *name = strdup(decl->lead_str);
  if (!name || !lts_map_put(&s->decl_by_name, decl->lead_name, s->ndecls)) {
    free(name);
    return false;
  }
  lean_tcalc_decl_rec *rec = &s->decls[s->ndecls++];
  *rec = (lean_tcalc_decl_rec){
    .name = name, .name_term = decl->lead_name, .decl_fact = decl->fact,
    .type_hash = decl->type_hash, .val_hash = decl->val_hash, .has_val = decl->has_val,
  };
  snprintf(rec->kind, sizeof rec->kind, "%s", decl->kind);
  return true;
}

static lean_tcalc_verdict lts_run_stream(lean_tcalc_session *s, const nd_decoded_stream *ds,
                                         double t0, lean_tcalc_batch_result *out) {
  memset(out, 0, sizeof *out);
  snprintf(out->input_sha256, sizeof out->input_sha256, "%s", ds->input_sha256);
  snprintf(s->last_sha256, sizeof s->last_sha256, "%s", ds->input_sha256);

  if (ds->count > 0)
    out->per_decl = (lean_tcalc_decl_verdict *)calloc(ds->count, sizeof *out->per_decl);

  uint32_t s_check_decl = tr_symbol(s->ctx, "check_decl", 1);
  uint32_t s_verdict    = tr_symbol(s->ctx, "verdict", 2);
  tr_term  t_vacc       = tr_const(s->ctx, "v_accepted");
  tr_term  t_vrej       = tr_const(s->ctx, "v_rejected");
  tr_term  t_vdec       = tr_const(s->ctx, "v_declined");

  out->verdict = LEAN_TCALC_ACCEPTED;
  if (ds->count && !out->per_decl) {
    out->verdict = LEAN_TCALC_FAULT;
    snprintf(out->reason, sizeof out->reason, "cannot allocate declaration results");
    goto finished;
  }
  for (size_t i = 0; i < ds->count; i++) {
    lean_tcalc_decl_verdict *dv = &out->per_decl[out->nper_decl];
    dv->name = strdup(ds->items[i].lead_str);
    if (!dv->name) {
      out->verdict = LEAN_TCALC_FAULT;
      snprintf(out->reason, sizeof out->reason, "cannot record the declaration name");
      break;
    }
    out->nper_decl++;
    tr_term goal = tr_app(s->ctx, s_check_decl, &ds->items[i].fact);
    size_t steps = 0;
    tr_term out_lbl = TR_NONE;
    bool has_out = false;
    bool engine_failed = false;
    lean_tcalc_execution *exec = &s->execution;

    if (exec->state) {
      engine_failed = !exec->evaluate(exec->state, goal, s->max_steps, &steps, &out_lbl);
      has_out = out_lbl != TR_NONE && !engine_failed;
    } else {
      tr_occ gid = 0;
      if (!lts_tr_insert_occ(s->st, SP_WORK, goal, &gid)) {
        out->verdict = LEAN_TCALC_FAULT;
        dv->verdict = out->verdict;
        snprintf(out->reason, sizeof out->reason, "failed inserting check_decl for '%s'", ds->items[i].lead_str);
        snprintf(dv->reason, sizeof dv->reason, "%s", out->reason);
        break;
      }
      tcalc_wam_notify_add(s->wam, gid);
      steps = tcalc_wam_run(s->wam, s->max_steps);
      tr_occ oid = 0;
      tr_term lbl = TR_NONE;
      for (tr_occ id = tr_next_present(s->st, 0, &lbl); id; id = tr_next_present(s->st, id, &lbl)) {
        uint32_t sp = 0;
        if (tr_occ_space(s->st, id, &sp) && sp == SP_OUT) { oid = id; out_lbl = lbl; has_out = true; break; }
      }
      if (has_out) {
        has_out = lts_tr_take_occ(s->st, oid, out_lbl);
        if (has_out) tcalc_wam_notify_remove(s->wam, oid);
      }
    }

    out->steps += steps;
    s->total_steps += steps;
    if (!has_out || tr_term_kind(s->ctx, out_lbl) != TR_APP || tr_term_symbol(s->ctx, out_lbl) != s_verdict) {
      if (exec->finish) exec->finish(exec->state, false);
      else s->unfinished_decl = true;
      if (engine_failed) {
        out->verdict = LEAN_TCALC_FAULT;
        snprintf(out->reason, sizeof out->reason, "firing failed on '%s'", ds->items[i].lead_str);
      } else if (steps >= s->max_steps) {
        out->verdict = LEAN_TCALC_DECLINED;
        snprintf(out->reason, sizeof out->reason, "step limit (%zu) reached on '%s'", s->max_steps, ds->items[i].lead_str);
      } else {
        out->verdict = s->backend == LEAN_TCALC_BACKEND_VERICORE ? LEAN_TCALC_DECLINED : LEAN_TCALC_FAULT;
        snprintf(out->reason, sizeof out->reason, "no verdict emitted in SP_OUT on decl '%s' after %zu steps",
                 ds->items[i].lead_str, steps);
      }
      dv->verdict = out->verdict;
      snprintf(dv->reason, sizeof dv->reason, "%s", out->reason);
      break;
    }

    tr_term kind_t = tr_term_arg(s->ctx, out_lbl, 0);
    tr_term payload_t = tr_term_arg(s->ctx, out_lbl, 1);
    if (kind_t == t_vacc) {
      if (payload_t != ds->items[i].lead_name) {
        if (exec->finish) exec->finish(exec->state, false);
        else s->unfinished_decl = true;
        out->verdict = dv->verdict = LEAN_TCALC_FAULT;
        snprintf(out->reason, sizeof out->reason, "verdict names a different declaration than '%s'",
                 ds->items[i].lead_str);
        snprintf(dv->reason, sizeof dv->reason, "%s", out->reason);
        break;
      }
      if (!lts_record_decl(s, &ds->items[i])) {
        if (exec->finish) exec->finish(exec->state, false);
        else s->unfinished_decl = true;
        out->verdict = dv->verdict = LEAN_TCALC_FAULT;
        snprintf(out->reason, sizeof out->reason, "cannot record declaration '%s'", ds->items[i].lead_str);
        snprintf(dv->reason, sizeof dv->reason, "%s", out->reason);
        break;
      }
      if (exec->finish) exec->finish(exec->state, true);
      dv->verdict = LEAN_TCALC_ACCEPTED;
      out->decl_count++;
      continue;
    }

    if (exec->finish) exec->finish(exec->state, false);
    const char *msg = "";
    size_t mlen = 0;
    if (tr_term_kind(s->ctx, payload_t) == TR_STRING) msg = tr_term_string(s->ctx, payload_t, &mlen);
    if (kind_t == t_vrej) {
      out->verdict = LEAN_TCALC_REJECTED;
      snprintf(out->reason, sizeof out->reason, "%s '%s': %.*s",
               ds->items[i].kind, ds->items[i].lead_str, (int)mlen, msg);
    } else if (kind_t == t_vdec) {
      out->verdict = LEAN_TCALC_DECLINED;
      snprintf(out->reason, sizeof out->reason, "%s '%s': %.*s",
               ds->items[i].kind, ds->items[i].lead_str, (int)mlen, msg);
    } else {
      if (!exec->finish) s->unfinished_decl = true;
      out->verdict = LEAN_TCALC_FAULT;
      snprintf(out->reason, sizeof out->reason, "unknown verdict payload on '%s'", ds->items[i].lead_str);
    }
    dv->verdict = out->verdict;
    snprintf(dv->reason, sizeof dv->reason, "%s", out->reason);
    break;
  }

  if (out->verdict == LEAN_TCALC_ACCEPTED && ds->count > 0) {
    const nd_decl_fact *last = &ds->items[ds->count - 1u];
    out->root_name = strdup(last->lead_str);
    out->has_type_hash = true;
    out->type_hash = last->type_hash;
    out->has_proof_hash = last->has_val;
    out->proof_hash = last->val_hash;
    if (!out->root_name ||
        !lts_axioms_for_term(s, true, last->lead_name, &out->axioms, &out->naxioms,
                            &out->has_sorry_ax, &out->has_trust_compiler)) {
      out->verdict = LEAN_TCALC_FAULT;
      snprintf(out->reason, sizeof out->reason, "cannot read the metadata for '%s'", last->lead_str);
    }
  }

finished:
  out->elapsed_ms = lts_now_ms() - t0;
  s->last_elapsed_ms = out->elapsed_ms;
  s->last_verdict = out->verdict;
  snprintf(s->last_reason, sizeof s->last_reason, "%s", out->reason);
  return out->verdict;
}

/* Firings before the terminal verdict can write both the work store and the
 * environment. Another check or declaration query must use a complete one. */
static bool lts_load_ready(const lean_tcalc_session *s, lean_tcalc_batch_result *out) {
  memset(out, 0, sizeof *out);
  if (!s->unfinished_decl) return true;
  out->verdict = LEAN_TCALC_FAULT;
  snprintf(out->reason, sizeof out->reason, "theory has an unfinished declaration");
  return false;
}

lean_tcalc_verdict lean_tcalc_session_load_file(lean_tcalc_session *s, const char *path,
                                                lean_tcalc_batch_result *out) {
  double t0 = lts_now_ms();
  if (!lts_load_ready(s, out)) return out->verdict;
  nd_decoded_stream ds = {0};
  char err[512] = {0};
  nd_status st = nd_decode_file(s->ctx, path, &ds, err, sizeof err);
  if (st != ND_OK) {
    out->verdict = (st == ND_REJECTED) ? LEAN_TCALC_REJECTED
                 : (st == ND_DECLINED) ? LEAN_TCALC_DECLINED : LEAN_TCALC_FAULT;
    snprintf(out->reason, sizeof out->reason, "%s", err);
    out->elapsed_ms = lts_now_ms() - t0;
    s->last_verdict = out->verdict;
    snprintf(s->last_reason, sizeof s->last_reason, "%s", out->reason);
    s->last_elapsed_ms = out->elapsed_ms;
    return out->verdict;
  }
  lean_tcalc_verdict v = lts_run_stream(s, &ds, t0, out);
  nd_decoded_stream_free(&ds);
  return v;
}

lean_tcalc_verdict lean_tcalc_session_load_buffer(lean_tcalc_session *s,
                                                  const char *data, size_t len,
                                                  lean_tcalc_batch_result *out) {
  double t0 = lts_now_ms();
  if (!lts_load_ready(s, out)) return out->verdict;
  nd_decoded_stream ds = {0};
  char err[512] = {0};
  nd_status st = nd_decode_buffer(s->ctx, data, len, &ds, err, sizeof err);
  if (st != ND_OK) {
    out->verdict = (st == ND_REJECTED) ? LEAN_TCALC_REJECTED
                 : (st == ND_DECLINED) ? LEAN_TCALC_DECLINED : LEAN_TCALC_FAULT;
    snprintf(out->reason, sizeof out->reason, "%s", err);
    out->elapsed_ms = lts_now_ms() - t0;
    s->last_verdict = out->verdict;
    snprintf(s->last_reason, sizeof s->last_reason, "%s", out->reason);
    s->last_elapsed_ms = out->elapsed_ms;
    return out->verdict;
  }
  lean_tcalc_verdict v = lts_run_stream(s, &ds, t0, out);
  nd_decoded_stream_free(&ds);
  return v;
}

/* Dynamic JSON string builder */
typedef struct { char *buf; size_t len, cap; } jbuf;
static void jb_append(jbuf *b, const char *s, size_t n) {
  if (b->len + n + 1u > b->cap) {
    size_t nc = b->cap ? b->cap * 2u : 512u;
    while (nc < b->len + n + 1u) nc *= 2u;
    b->buf = (char *)realloc(b->buf, nc);
    b->cap = nc;
  }
  memcpy(b->buf + b->len, s, n);
  b->len += n;
  b->buf[b->len] = '\0';
}
static void jb_puts(jbuf *b, const char *s) { jb_append(b, s, strlen(s)); }
static void jb_esc(jbuf *b, const char *s) {
  jb_puts(b, "\"");
  for (; s && *s; s++) {
    unsigned char ch = (unsigned char)*s;
    char tmp[8];
    if (ch == '"') jb_puts(b, "\\\"");
    else if (ch == '\\') jb_puts(b, "\\\\");
    else if (ch == '\n') jb_puts(b, "\\n");
    else if (ch == '\r') jb_puts(b, "\\r");
    else if (ch == '\t') jb_puts(b, "\\t");
    else if (ch < 0x20u) { snprintf(tmp, sizeof tmp, "\\u%04x", ch); jb_puts(b, tmp); }
    else { tmp[0] = (char)ch; jb_append(b, tmp, 1); }
  }
  jb_puts(b, "\"");
}

char *lean_tcalc_session_explain_json(lean_tcalc_session *s, const char *root_opt,
                                      const lean_tcalc_batch_result *last_opt,
                                      lean_tcalc_verdict *out_verdict) {
  lean_tcalc_verdict v = last_opt ? last_opt->verdict : s->last_verdict;
  char reason[512];
  snprintf(reason, sizeof reason, "%s", last_opt ? last_opt->reason : s->last_reason);
  if (v == LEAN_TCALC_ACCEPTED && s->unfinished_decl) {
    v = LEAN_TCALC_FAULT;
    snprintf(reason, sizeof reason, "theory has an unfinished declaration");
  }
  const char *sha = (last_opt && last_opt->input_sha256[0]) ? last_opt->input_sha256 : s->last_sha256;
  const char *root_str = NULL;
  bool has_ty = false, has_pf = false;
  uint64_t ty_h = 0, pf_h = 0;
  char **axs = NULL;
  size_t naxs = 0;
  bool hs = false, ht = false;
  bool readable = true, owns_axioms = true;
  lean_tcalc_decl_rec rec = {0};
  bool have_rec = false;

  if (v == LEAN_TCALC_ACCEPTED) {
    if (root_opt && *root_opt) {
      if (!lean_tcalc_session_lookup_decl(s, root_opt, &rec)) {
        v = LEAN_TCALC_FAULT;
        snprintf(reason, sizeof reason, "requested --root '%s' not found in checked environment", root_opt);
      } else {
        have_rec = true;
        root_str = rec.name;
        has_ty = true; ty_h = rec.type_hash;
        has_pf = rec.has_val; pf_h = rec.val_hash;
        readable = lts_axioms_for_term(s, true, rec.name_term, &axs, &naxs, &hs, &ht);
      }
    } else if (last_opt && last_opt->root_name && s->ndecls > 0) {
      root_str = last_opt->root_name;
      has_ty = last_opt->has_type_hash; ty_h = last_opt->type_hash;
      has_pf = last_opt->has_proof_hash; pf_h = last_opt->proof_hash;
      axs = last_opt->axioms;
      naxs = last_opt->naxioms;
      hs = last_opt->has_sorry_ax;
      ht = last_opt->has_trust_compiler;
      owns_axioms = false;
    } else if (s->ndecls > 0) {
      const lean_tcalc_decl_rec *lr = &s->decls[s->ndecls - 1u];
      root_str = lr->name;
      has_ty = true; ty_h = lr->type_hash;
      has_pf = lr->has_val; pf_h = lr->val_hash;
      readable = lts_axioms_for_term(s, true, lr->name_term, &axs, &naxs, &hs, &ht);
    }
  }
  if (!readable) {
    v = LEAN_TCALC_FAULT;
    snprintf(reason, sizeof reason, "cannot read the axiom dependencies");
  }

  jbuf jb = {0};
  char num[128];
  jb_puts(&jb, "{\"verdict\":"); jb_esc(&jb, lean_tcalc_verdict_name(v));
  if (reason[0]) { jb_puts(&jb, ",\"reason\":"); jb_esc(&jb, reason); }
  if (sha && sha[0]) { jb_puts(&jb, ",\"input_sha256\":"); jb_esc(&jb, sha); }
  jb_puts(&jb, ",\"checker_backend\":"); jb_esc(&jb, lean_tcalc_backend_name(s->backend));
  if (root_str) { jb_puts(&jb, ",\"root\":"); jb_esc(&jb, root_str); }
  else jb_puts(&jb, ",\"root\":null");
  if (has_ty) { snprintf(num, sizeof num, ",\"root_type_hash\":\"%016" PRIx64 "\"", ty_h); jb_puts(&jb, num); }
  else jb_puts(&jb, ",\"root_type_hash\":null");
  if (has_pf) { snprintf(num, sizeof num, ",\"root_proof_hash\":\"%016" PRIx64 "\"", pf_h); jb_puts(&jb, num); }
  else jb_puts(&jb, ",\"root_proof_hash\":null");
  size_t dc = last_opt ? last_opt->decl_count : s->ndecls;
  uint64_t stp = last_opt ? (uint64_t)last_opt->steps : s->total_steps;
  double ms = last_opt ? last_opt->elapsed_ms : s->last_elapsed_ms;
  snprintf(num, sizeof num, ",\"decl_count\":%zu,\"tcalc_steps\":%" PRIu64 ",\"elapsed_ms\":%.2f,\"axioms\":[",
           dc, stp, ms);
  jb_puts(&jb, num);
  for (size_t i = 0; i < naxs; i++) {
    if (i > 0) jb_puts(&jb, ",");
    jb_esc(&jb, axs[i]);
    if (owns_axioms) free(axs[i]);
  }
  if (owns_axioms) free(axs);
  jb_puts(&jb, "],\"has_sorryAx\":"); jb_puts(&jb, hs ? "true" : "false");
  jb_puts(&jb, ",\"has_trustCompiler\":"); jb_puts(&jb, ht ? "true" : "false");
  jb_puts(&jb, "}");

  if (have_rec) lean_tcalc_decl_rec_free(&rec);
  if (out_verdict) *out_verdict = v;
  return jb.buf;
}
