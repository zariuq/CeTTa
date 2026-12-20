/* lean_rules_format.c - Canonical .tcalc rule-set parser for tcalc_engine. */
#include "lean_rules_format.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) { fputs("lean_rules_format: out of memory\n", stderr); abort(); }
  return q;
}

typedef struct {
  const char *p;
  const char *end;
  size_t      line;
  tr_ctx     *ctx;
  char       *err;
  size_t      ecap;
  bool        bad;
} rparse;

static void rfail(rparse *r, const char *msg) {
  if (r->bad) return;
  r->bad = true;
  if (r->err && r->ecap) snprintf(r->err, r->ecap, "line %zu: %s", r->line, msg);
}

static void skip_ws(rparse *r) {
  while (r->p < r->end) {
    unsigned char ch = (unsigned char)*r->p;
    if (ch == ';') {
      while (r->p < r->end && *r->p != '\n') r->p++;
    } else if (isspace(ch)) {
      if (ch == '\n') r->line++;
      r->p++;
    } else {
      break;
    }
  }
}

static bool is_atom_ch(char ch) {
  return ch != '\0' && !isspace((unsigned char)ch) && ch != '(' && ch != ')' && ch != ';';
}

static char *read_atom(rparse *r, size_t *out_len) {
  skip_ws(r);
  const char *s = r->p;
  while (r->p < r->end && is_atom_ch(*r->p)) r->p++;
  size_t len = (size_t)(r->p - s);
  if (!len) { rfail(r, "expected atom"); return NULL; }
  char *buf = (char *)xrealloc(NULL, len + 1);
  memcpy(buf, s, len);
  buf[len] = '\0';
  if (out_len) *out_len = len;
  return buf;
}

static bool parse_u64_atom(rparse *r, uint64_t *out) {
  char *tok = read_atom(r, NULL);
  if (!tok) return false;
  if (!isdigit((unsigned char)tok[0])) { free(tok); rfail(r, "expected unsigned integer"); return false; }
  char *end = NULL;
  unsigned long long v = strtoull(tok, &end, 10);
  bool ok = (*end == '\0');
  free(tok);
  if (!ok) { rfail(r, "malformed integer"); return false; }
  *out = (uint64_t)v;
  return true;
}

static bool parse_i64_str(const char *s, int64_t *out) {
  const char *p = s;
  if (*p == '-') p++;
  if (!*p || !isdigit((unsigned char)*p)) return false;
  char *end = NULL;
  long long v = strtoll(s, &end, 10);
  if (*end != '\0') return false;
  *out = (int64_t)v;
  return true;
}

static bool parse_u32_str(const char *s, uint32_t *out) {
  if (!*s || !isdigit((unsigned char)*s)) return false;
  char *end = NULL;
  unsigned long long v = strtoull(s, &end, 10);
  if (*end != '\0' || v > UINT32_MAX) return false;
  *out = (uint32_t)v;
  return true;
}

/* RuleFormat 1 inserts the text of a local under a binder. The scoped
 * solver otherwise lifts a supplied term through the intervening lambdas.
 * Make the authored substitution explicit while reading the old notation. */
static tr_term parse_scoped_term(rparse *r, bool under_lam) {
  skip_ws(r);
  if (r->p >= r->end) { rfail(r, "unexpected EOF in term"); return TR_NONE; }
  if (*r->p == '"') {
    r->p++;
    char *buf = NULL;
    size_t len = 0, cap = 0;
    while (r->p < r->end && *r->p != '"') {
      char ch = *r->p++;
      if (ch == '\\' && r->p < r->end) {
        char e = *r->p++;
        if (e == 'n') ch = '\n';
        else if (e == 'r') ch = '\r';
        else if (e == 't') ch = '\t';
        else ch = e;
      }
      if (len >= cap) { cap = cap ? cap * 2 : 32; buf = (char *)xrealloc(buf, cap); }
      buf[len++] = ch;
    }
    if (r->p >= r->end || *r->p != '"') { free(buf); rfail(r, "unterminated string"); return TR_NONE; }
    r->p++;
    tr_term t = tr_string(r->ctx, buf ? buf : "", len);
    free(buf);
    return t;
  }
  if (*r->p == '(') {
    r->p++;
    char *head = read_atom(r, NULL);
    if (!head) return TR_NONE;
    bool body = strcmp(head, "lam") == 0;
    bool copy = body || (under_lam && strcmp(head, "@text") != 0);
    tr_term *args = NULL;
    uint32_t n = 0, cap = 0;
    for (;;) {
      skip_ws(r);
      if (r->p >= r->end) { free(args); free(head); rfail(r, "unterminated '('"); return TR_NONE; }
      if (*r->p == ')') { r->p++; break; }
      tr_term a = parse_scoped_term(r, copy);
      if (r->bad) { free(args); free(head); return TR_NONE; }
      if (n >= cap) { cap = cap ? cap * 2 : 8; args = (tr_term *)xrealloc(args, cap * sizeof *args); }
      args[n++] = a;
    }
    tr_term t = TR_NONE;
    if (body && n == 1) t = tr_lam(r->ctx, args[0]);
    else t = tr_app(r->ctx, tr_symbol(r->ctx, head, n), args);
    free(args);
    free(head);
    return t;
  }
  size_t len = 0;
  char *tok = read_atom(r, &len);
  if (!tok) return TR_NONE;
  tr_term out = TR_NONE;
  uint32_t idx = 0;
  int64_t num = 0;
  if (len >= 2 && tok[0] == '?' && parse_u32_str(tok + 1, &idx)) out = tr_var(r->ctx, idx);
  else if (len >= 2 && tok[0] == '$' && parse_u32_str(tok + 1, &idx)) out = tr_local(r->ctx, idx);
  else if (len >= 2 && tok[0] == '@' && parse_u32_str(tok + 1, &idx)) out = tr_name(r->ctx, idx);
  else if (len >= 2 && tok[0] == '#' && parse_u32_str(tok + 1, &idx)) out = tr_fresh(r->ctx, idx);
  else if (len >= 2 && tok[0] == '^' && parse_u32_str(tok + 1, &idx)) out = tr_bvar(r->ctx, idx);
  else if (parse_i64_str(tok, &num)) out = tr_code(r->ctx, num);
  else out = tr_const(r->ctx, tok);
  free(tok);
  if (under_lam && out && (tr_term_kind(r->ctx, out) == TR_LOCAL || tr_term_kind(r->ctx, out) == TR_VAR))
    return tr_text(r->ctx, out);
  return out;
}

static tr_term parse_term(rparse *r) {
  return parse_scoped_term(r, false);
}

static bool expect_ch(rparse *r, char ch) {
  skip_ws(r);
  if (r->p >= r->end || *r->p != ch) {
    char msg[64];
    snprintf(msg, sizeof msg, "expected '%c'", ch);
    rfail(r, msg);
    return false;
  }
  r->p++;
  return true;
}

void lean_rule_program_free(lean_rule_program *rp) {
  if (!rp) return;
  for (size_t i = 0; i < rp->nrules; i++) {
    free(rp->names[i]);
    free(rp->takes[i]);
    free(rp->reads[i]);
    free(rp->makes[i]);
    free(rp->tells[i]);
    free(rp->apart[i]);
    free(rp->guards[i]);
    free(rp->guard_exts[i]);
  }
  free(rp->names);
  free(rp->takes);
  free(rp->reads);
  free(rp->makes);
  free(rp->tells);
  free(rp->apart);
  free(rp->guards);
  free(rp->guard_exts);
  free(rp->rules);
  memset(rp, 0, sizeof *rp);
}

bool lean_rule_program_parse(tr_ctx *ctx, const char *text, size_t len,
                             const char *drop_rule, int drop_idx,
                             lean_rule_program *out,
                             char *err_buf, size_t err_cap) {
  memset(out, 0, sizeof *out);
  if (err_buf && err_cap) err_buf[0] = '\0';
  if (!ctx || !text) {
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "null argument");
    return false;
  }

  rparse r = {text, text + len, 1, ctx, err_buf, err_cap, false};
  size_t cap = 0;
  bool dropped_any = false;

  for (;;) {
    skip_ws(&r);
    if (r.p >= r.end) break;
    if (!expect_ch(&r, '(')) goto fail;
    char *kw = read_atom(&r, NULL);
    if (!kw) goto fail;

    if (strcmp(kw, "tcalc-rules") == 0) {
      free(kw);
      uint64_t ver = 0, cnt = 0;
      if (!parse_u64_atom(&r, &ver) || !parse_u64_atom(&r, &cnt)) goto fail;
      if (ver != 1u) { rfail(&r, "unsupported tcalc-rules format version"); goto fail; }
      if (!expect_ch(&r, ')')) goto fail;
      continue;
    }

    if (strcmp(kw, "rule") != 0) {
      free(kw);
      rfail(&r, "expected 'rule' or 'tcalc-rules' form");
      goto fail;
    }
    free(kw);

    char *rname = read_atom(&r, NULL);
    if (!rname) goto fail;

    uint32_t locals = 0, fresh = 0;
    tc_pat *takes = NULL; size_t ntakes = 0, ctakes = 0;
    tc_pat *reads = NULL; size_t nreads = 0, creads = 0;
    tc_make_pat *makes = NULL; size_t nmakes = 0, cmakes = 0;
    tr_eq *tells = NULL; size_t ntells = 0, ctells = 0;
    tr_eq *apart = NULL; size_t napart = 0, capart = 0;
    tr_guard *guards = NULL; tr_guard_ext *gexts = NULL; size_t nguards = 0, cguards = 0;

    for (;;) {
      skip_ws(&r);
      if (r.p >= r.end) { rfail(&r, "unterminated rule"); break; }
      if (*r.p == ')') { r.p++; break; }
      if (!expect_ch(&r, '(')) break;
      char *ck = read_atom(&r, NULL);
      if (!ck) break;

      if (strcmp(ck, "locals") == 0) {
        uint64_t n = 0;
        if (parse_u64_atom(&r, &n)) locals = (uint32_t)n;
      } else if (strcmp(ck, "fresh") == 0) {
        uint64_t n = 0;
        if (parse_u64_atom(&r, &n)) fresh = (uint32_t)n;
      } else if (strcmp(ck, "take") == 0) {
        uint64_t sp = 0;
        if (parse_u64_atom(&r, &sp)) {
          tr_term pat = parse_term(&r);
          if (!r.bad) {
            if (ntakes >= ctakes) { ctakes = ctakes ? ctakes * 2 : 4; takes = (tc_pat *)xrealloc(takes, ctakes * sizeof *takes); }
            takes[ntakes++] = (tc_pat){(uint32_t)sp, pat};
          }
        }
      } else if (strcmp(ck, "read") == 0) {
        uint64_t sp = 0;
        if (parse_u64_atom(&r, &sp)) {
          tr_term pat = parse_term(&r);
          if (!r.bad) {
            if (nreads >= creads) { creads = creads ? creads * 2 : 4; reads = (tc_pat *)xrealloc(reads, creads * sizeof *reads); }
            reads[nreads++] = (tc_pat){(uint32_t)sp, pat};
          }
        }
      } else if (strcmp(ck, "make") == 0) {
        uint64_t sp = 0;
        if (parse_u64_atom(&r, &sp)) {
          tr_term lbl = parse_term(&r);
          if (!r.bad) {
            if (nmakes >= cmakes) { cmakes = cmakes ? cmakes * 2 : 4; makes = (tc_make_pat *)xrealloc(makes, cmakes * sizeof *makes); }
            makes[nmakes++] = (tc_make_pat){(uint32_t)sp, lbl, 0};
          }
        }
      } else if (strcmp(ck, "tell") == 0) {
        tr_term a = parse_term(&r), b = parse_term(&r);
        if (!r.bad) {
          if (ntells >= ctells) { ctells = ctells ? ctells * 2 : 4; tells = (tr_eq *)xrealloc(tells, ctells * sizeof *tells); }
          tells[ntells++] = (tr_eq){a, b};
        }
      } else if (strcmp(ck, "apart") == 0) {
        tr_term a = parse_term(&r), b = parse_term(&r);
        if (!r.bad) {
          if (napart >= capart) { capart = capart ? capart * 2 : 4; apart = (tr_eq *)xrealloc(apart, capart * sizeof *apart); }
          apart[napart++] = (tr_eq){a, b};
        }
      } else if (strcmp(ck, "check") == 0) {
        char *gk = read_atom(&r, NULL);
        if (gk) {
          tr_guard g = {0};
          tr_guard_ext gx = {0};
          if (strcmp(gk, "eq") == 0) {
            g.kind = TR_G_EQUAL; g.a = parse_term(&r); g.b = parse_term(&r);
          } else if (strcmp(gk, "diff") == 0) {
            g.kind = TR_G_DIFFERENT; g.a = parse_term(&r); g.b = parse_term(&r);
          } else if (strcmp(gk, "lt") == 0) {
            g.kind = TR_G_LESS; g.a = parse_term(&r); g.b = parse_term(&r);
          } else if (strcmp(gk, "le") == 0) {
            g.kind = TR_G_LE; g.a = parse_term(&r); g.b = parse_term(&r);
          } else if (strcmp(gk, "any") == 0) {
            uint64_t sp = 0;
            g.kind = TR_G_ANY;
            if (parse_u64_atom(&r, &sp)) { gx.space = (uint32_t)sp; g.a = parse_term(&r); }
          } else if (strcmp(gk, "none") == 0) {
            uint64_t sp = 0;
            g.kind = TR_G_NONE;
            if (parse_u64_atom(&r, &sp)) { gx.space = (uint32_t)sp; g.a = parse_term(&r); }
          } else if (strcmp(gk, "count") == 0) {
            uint64_t sp = 0, cnt = 0;
            g.kind = TR_G_COUNT;
            if (parse_u64_atom(&r, &sp) && parse_u64_atom(&r, &cnt)) {
              gx.space = (uint32_t)sp; g.number = (size_t)cnt; g.a = parse_term(&r);
            }
          } else {
            rfail(&r, "unknown check kind");
          }
          free(gk);
          if (!r.bad) {
            if (nguards >= cguards) {
              cguards = cguards ? cguards * 2 : 4;
              guards = (tr_guard *)xrealloc(guards, cguards * sizeof *guards);
              gexts = (tr_guard_ext *)xrealloc(gexts, cguards * sizeof *gexts);
            }
            guards[nguards] = g;
            gexts[nguards] = gx;
            nguards++;
          }
        }
      } else {
        rfail(&r, "unknown rule clause");
      }
      free(ck);
      if (r.bad || !expect_ch(&r, ')')) break;
    }

    if (r.bad) {
      free(rname); free(takes); free(reads); free(makes);
      free(tells); free(apart); free(guards); free(gexts);
      goto fail;
    }

    /* Optional rule-mutant drop for Step 6 adversarial controls */
    if (drop_rule && strcmp(rname, drop_rule) == 0 && drop_idx >= 0) {
      size_t di = (size_t)drop_idx;
      if (di < nguards) {
        for (size_t k = di + 1; k < nguards; k++) {
          guards[k - 1] = guards[k];
          gexts[k - 1] = gexts[k];
        }
        nguards--;
        dropped_any = true;
      } else if (di - nguards < nreads) {
        size_t ri = di - nguards;
        for (size_t k = ri + 1; k < nreads; k++) reads[k - 1] = reads[k];
        nreads--;
        dropped_any = true;
      }
    }

    if (out->nrules >= cap) {
      cap = cap ? cap * 2 : 64;
      out->rules      = (tc_rule *)xrealloc(out->rules, cap * sizeof *out->rules);
      out->names      = (char **)xrealloc(out->names, cap * sizeof *out->names);
      out->takes      = (tc_pat **)xrealloc(out->takes, cap * sizeof *out->takes);
      out->reads      = (tc_pat **)xrealloc(out->reads, cap * sizeof *out->reads);
      out->makes      = (tc_make_pat **)xrealloc(out->makes, cap * sizeof *out->makes);
      out->tells      = (tr_eq **)xrealloc(out->tells, cap * sizeof *out->tells);
      out->apart      = (tr_eq **)xrealloc(out->apart, cap * sizeof *out->apart);
      out->guards     = (tr_guard **)xrealloc(out->guards, cap * sizeof *out->guards);
      out->guard_exts = (tr_guard_ext **)xrealloc(out->guard_exts, cap * sizeof *out->guard_exts);
    }

    size_t idx = out->nrules++;
    out->names[idx] = rname;
    out->takes[idx] = takes;
    out->reads[idx] = reads;
    out->makes[idx] = makes;
    out->tells[idx] = tells;
    out->apart[idx] = apart;
    out->guards[idx] = guards;
    out->guard_exts[idx] = gexts;

    tc_rule rule = {0};
    rule.name = rname;
    rule.locals = locals;
    rule.fresh = fresh;
    rule.takes = takes;   rule.ntakes = ntakes;
    rule.reads = reads;   rule.nreads = nreads;
    rule.makes = makes;   rule.nmakes = nmakes;
    rule.tells = tells;   rule.ntells = ntells;
    rule.apart = apart;   rule.napart = napart;
    rule.guards = guards; rule.guard_exts = gexts; rule.nguards = nguards;
    rule.ask_cut = TR_ASK_AFTER_TELLS;
    out->rules[idx] = rule;
  }

  if (drop_rule && !dropped_any) {
    if (err_buf && err_cap)
      snprintf(err_buf, err_cap, "drop target '%s:%d' not found", drop_rule, drop_idx);
    lean_rule_program_free(out);
    return false;
  }

  out->prog.rules = out->rules;
  out->prog.nrules = out->nrules;
  return true;

fail:
  lean_rule_program_free(out);
  return false;
}

bool lean_rule_program_load_file(tr_ctx *ctx, const char *path,
                                 const char *drop_rule, int drop_idx,
                                 lean_rule_program *out,
                                 char *err_buf, size_t err_cap) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "cannot open rule file '%s'", path);
    return false;
  }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  if (sz < 0) {
    fclose(f);
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "cannot stat rule file '%s'", path);
    return false;
  }
  char *buf = (char *)xrealloc(NULL, (size_t)sz + 1);
  size_t got = fread(buf, 1, (size_t)sz, f);
  fclose(f);
  buf[got] = '\0';
  bool ok = lean_rule_program_parse(ctx, buf, got, drop_rule, drop_idx, out, err_buf, err_cap);
  free(buf);
  return ok;
}
