/* Addressed Dedukti requests over a single live signature. Syntax/context
 * handles are interned. Every issued proof retains its own public occurrence
 * and the exact, ordered public premises used to construct it. */
typedef enum { DK_TERM, DK_CONTEXT, DK_JUDGMENT, DK_PROPOSAL, DK_RULE } DkLiveSort;

typedef struct {
  uint32_t object;
  uint64_t revision;
  DkLiveSort sort;
  const char *operation;
  uint32_t parent[2];
  unsigned nparents;
} DkHandle;

typedef struct {
  Term lhs, rhs, stated[MAX_RULE_PVARS];
  uint32_t variables;
  uint64_t revision;
  bool installed;
  PreparedRewrite checked;
} DkProposal;

typedef struct {
  DkHandle *handles;
  size_t used, capacity;
  uint32_t *syntax;
  size_t nsyntax;
  DkProposal *proposals;
  size_t nproposals, proposal_cap;
  uint32_t judgments;
  uint64_t budget;
  TcGuestValue *fields;
  size_t field_cap, field_count;
  char *reply_name;
  size_t name_cap;
} DkSession;

typedef struct { Term ctx, term, type; Occ occurrence; } DkTyping;

static void *dk_live_grow(void *old, size_t *capacity, size_t required, size_t width) {
  if (required <= *capacity) return old;
  size_t next = *capacity ? *capacity : 16;
  while (next < required) {
    if (next > SIZE_MAX / 2) stop_without_verdict("live table capacity");
    next *= 2;
  }
  if (next > SIZE_MAX / width) stop_without_verdict("live table size");
  void *p = dk_resize(old,next*width,"live table");
  memset((char *)p + *capacity*width,0,(next-*capacity)*width);
  *capacity = next;
  return p;
}

static uint32_t dk_handle(DkSession *s, DkLiveSort sort, uint32_t object,
                          const char *op, unsigned np, uint32_t first, uint32_t second) {
  if (!object || dk->g_exhausted) return 0;
  bool syntax = sort == DK_TERM || sort == DK_CONTEXT;
  if (syntax) {
    s->syntax = dk_live_grow(s->syntax,&s->nsyntax,(size_t)object+1,sizeof(*s->syntax));
    if (s->syntax[object]) return s->syntax[object];
  }
  if (s->used == UINT32_MAX) stop_without_verdict("live handles");
  s->handles = dk_live_grow(s->handles,&s->capacity,s->used+2,sizeof(*s->handles));
  uint32_t id = (uint32_t)++s->used;
  s->handles[id] = (DkHandle){object,dk->g_theory_revision,sort,op,{first,second},np};
  if (syntax) s->syntax[object] = id;
  if (sort == DK_JUDGMENT) ++s->judgments;
  return id;
}

static uint32_t dk_object(const DkSession *s, uint32_t id, DkLiveSort sort) {
  return id && id <= s->used && s->handles[id].sort == sort ? s->handles[id].object : 0;
}

static uint32_t dk_syntax(DkSession *s, DkLiveSort sort, Term value) {
  return dk_handle(s,sort,value,NULL,0,0,0);
}

static bool dk_typing(Occ occ, DkTyping *out) {
  if (!occ || !tc_alive(occ)) return false;
  uint8_t kind; uint32_t head; int arity; const Term *fields;
  tc_node(tc_term(occ),&kind,&head,&arity,&fields);
  if (kind != K_APP || (int)head != dk->C_TYPED || arity != 3) return false;
  *out = (DkTyping){fields[0],fields[1],fields[2],occ};
  return true;
}

/* Signedness, truncation and the numeral zero are checked before a handle is
 * resolved. A zero numeric operand may still be a valid de Bruijn index. */
static bool dk_uint(const char *p, uint32_t *result) {
  uint32_t n=0;
  if (!*p) return false;
  for (; *p; ++p) {
    unsigned digit = (unsigned char)*p - (unsigned)'0';
    if (digit > 9 || n > (UINT32_MAX - digit)/10) return false;
    n = 10*n + digit;
  }
  *result = n;
  return true;
}

static int dk_nibble(char c) {
  if (c >= '0' && c <= '9') return c-'0';
  if (c >= 'a' && c <= 'f') return c-'a'+10;
  if (c >= 'A' && c <= 'F') return c-'A'+10;
  return -1;
}

static bool dk_name(char *name) {
  size_t len = strlen(name);
  if (!len || (len & 1) || len/2 >= UINT32_MAX) return false;
  for (size_t i=0;i<len/2;++i) {
    int a=dk_nibble(name[2*i]), b=dk_nibble(name[2*i+1]);
    if (a<0 || b<0 || (!a && !b)) return false;
    name[i]=(char)(a*16+b);
  }
  name[len/2]=0;
  return true;
}

static Occ dk_live_apply(const DkTyping *fn, const DkTyping *arg) {
  if (fn->ctx != arg->ctx) return 0;
  Term pi = dk_whnf(fn->type);
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(pi,&k,&h,&ar,&a);
  if ((int)h != dk->C_TM_PI) return 0;
  Term dom=a[0], cod=a[1], result=0;
  Occ f = dk_conv_step(fn->ctx,fn->term,fn->occurrence,fn->type,pi);
  Occ x = dk_conv_step(arg->ctx,arg->term,arg->occurrence,arg->type,dom);
  return dk_publish_app(fn->ctx,fn->term,arg->term,dom,cod,f,x,&result);
}

static Occ dk_live_binder(const DkTyping *domain, const DkTyping *body, bool product) {
  if (body->ctx != mk_ctx_cons(domain->term,domain->ctx)) return 0;
  Term ds = dk_whnf(domain->type);
  Occ dom = dk_conv_step(domain->ctx,domain->term,domain->occurrence,domain->type,ds);
  if (product) {
    Term bs = dk_whnf(body->type);
    Occ cod = dk_conv_step(body->ctx,body->term,body->occurrence,body->type,bs);
    return dk_publish_binder(dk->R_PI,domain->ctx,domain->term,ds,dom,body->term,bs,cod);
  }
  Term codsort;
  if (!dk_check_sort(body->ctx,body->type,NULL,&codsort)) return 0;
  return dk_publish_binder(dk->R_LAM,domain->ctx,domain->term,ds,dom,body->term,body->type,body->occurrence);
}

static uint32_t dk_live_declare(DkSession *s, TcGuestOpcode op, const TcGuestValue *name,
                                const DkTyping *tp, const DkTyping *body) {
  if (tp->ctx != dk->T_CTX_NIL || (body && body->ctx != dk->T_CTX_NIL)) return 0;
  Term sort = dk_whnf(tp->type);
  if (sort != dk->T_TYPE && sort != dk->T_KIND) return 0;
  if (body && !dk_conv_step(dk->T_CTX_NIL,body->term,body->occurrence,body->type,tp->term)) return 0;
  Occ sorted = dk_conv_step(dk->T_CTX_NIL,tp->term,tp->occurrence,tp->type,sort);
  uint32_t sid = sym_declare(name->text,name->length,false);
  DkDeclKind kind = op==TCG_DEFINE ? DK_DEFINITION : op==TCG_THEOREM ? DK_THEOREM :
                    (op==TCG_INJECTIVE || op==TCG_PRIVATE_INJECTIVE) ? DK_INJECTIVE :
                    (op==TCG_DEFINABLE || op==TCG_PRIVATE) ? DK_DEFINABLE : DK_STATIC;
  if (!dk_declare(sid,tp->term,sort,sorted,kind,body ? body->term : 0)) return 0;
  dk->syms[sid].is_private=op==TCG_PRIVATE || op==TCG_PRIVATE_INJECTIVE;
  return dk_syntax(s,DK_TERM,mk_tm_const(sid));
}

static bool dk_stage_check(DkProposal *p) {
  Term types[2*MAX_RULE_PVARS] = {0};
  memcpy(types,p->stated,p->variables*sizeof(*types));
  return prepare_rewrite(p->variables,types,p->lhs,p->rhs,&p->checked) && !dk->g_exhausted;
}

static uint32_t dk_live_stage(DkSession *s, const TcGuestValue *args, size_t n) {
  uint32_t vars=(uint32_t)args[0].value;
  if (vars > MAX_RULE_PVARS) { dk->g_no_verdict="rewrite variable count"; return 0; }
  if (n != 3 && n != 3 + vars) return 0;
  DkProposal p = {.variables=vars,.revision=dk->g_theory_revision};
  p.lhs=dk_object(s,(uint32_t)args[1].value,DK_TERM);
  p.rhs=dk_object(s,(uint32_t)args[2].value,DK_TERM);
  if (!p.lhs || !p.rhs || meta_of(p.lhs)->fv || meta_of(p.rhs)->fv) return 0;
  uint64_t allowed = (UINT64_C(1)<<vars)-1;
  if ((tm_pvar_mask(p.lhs) | tm_pvar_mask(p.rhs)) & ~allowed) return 0;
  for (size_t i=3; i<n; ++i) {
    if (args[i].sort==TCG_TAG) continue;
    Term t=dk_object(s,(uint32_t)args[i].value,DK_TERM);
    if (!t || meta_of(t)->fv || (tm_pvar_mask(t) & ~allowed)) return 0;
    p.stated[i-3]=t;
  }
  if (!dk_stage_check(&p)) return 0;
  if (s->nproposals == UINT32_MAX) stop_without_verdict("proposals");
  s->proposals=dk_live_grow(s->proposals,&s->proposal_cap,s->nproposals+2,sizeof(*s->proposals));
  uint32_t slot=(uint32_t)++s->nproposals;
  s->proposals[slot]=p;
  return dk_handle(s,DK_PROPOSAL,slot,NULL,0,0,0);
}

static void dk_field(DkSession *s, TcGuestSort sort, uint64_t value) {
  s->fields=dk_live_grow(s->fields,&s->field_cap,s->field_count+1,sizeof *s->fields);
  s->fields[s->field_count++]=(TcGuestValue){.sort=sort,.value=value};
}

static void dk_text(DkSession *s, TcGuestSort sort, const char *text, size_t length) {
  dk_field(s,sort,0);
  s->fields[s->field_count-1].text=text;
  s->fields[s->field_count-1].length=length;
}

static void dk_tag(DkSession *s, const char *tag) { dk_text(s,TCG_TAG,tag,strlen(tag)); }

static bool dk_install_group(DkSession *s, const TcGuestValue *args, size_t count) {
  if (!count) return false;
  uint32_t *slots=dk_zero(count,sizeof *slots,"rule group slots");
  bool ok=true;
  uint32_t head=0;
  for (size_t i=0; i<count && ok; ++i) {
    slots[i]=dk_object(s,(uint32_t)args[i].value,DK_PROPOSAL);
    if (!slots[i]) { ok=false; break; }
    DkProposal *p=&s->proposals[slots[i]];
    for (size_t earlier=0; earlier<i; ++earlier) if (slots[earlier]==slots[i]) { ok=false; break; }
    if (!ok || p->installed || (p->revision!=dk->g_theory_revision && !dk_stage_check(p))) { ok=false; break; }
    if (!i) head=p->checked.rule.head_sym;
    if (p->checked.rule.head_sym!=head) ok=false;
  }
  for (size_t i=0; i<count && ok; ++i) ok=seal_rewrite(&s->proposals[slots[i]].checked);
  if (ok) {
    for (size_t i=0; i<count; ++i) {
      DkProposal *p=&s->proposals[slots[i]];
      activate_rewrite(&p->checked);
      p->installed=true;
      slots[i]=dk_handle(s,DK_RULE,slots[i],NULL,0,0,0);
    }
    for (size_t i=0; i<count; ++i) dk_field(s,TCG_RULE,slots[i]);
  }
  dk_release(slots);
  return ok;
}

/* Shape queries refer back to the same interned children. Hold scalar copies
 * before exposing a child, since the public handle table can grow. */
#include "dk_provider.inc"

static int dk_live(int files, char **paths) {
  dk->g_live=true;
  init_dk_kernel();
  if (!*dk->g_live_module || strchr(dk->g_live_module,'/')) return 1;
  for (int i=0;i<files;++i) {
    uint32_t before=dk->g_nmodules;
    DkStats stats={0};
    dk->g_no_verdict=NULL;
    if (!check_dk_file(paths[i],&stats)) return dk->g_no_verdict ? 2 : 1;
    if (before==dk->g_nmodules) { fputs("dk_tcalc: duplicate module in live imports\n",stderr); return 1; }
  }
  char *path=dk_resize(NULL,strlen(dk->g_live_module)+4,"module name");
  sprintf(path,"%s.dk",dk->g_live_module);
  if (module_lookup(dk->g_live_module,strlen(dk->g_live_module))>=0) {
    fputs("dk_tcalc: live module conflicts with a preloaded module\n",stderr); dk_release(path); return 1;
  }
  if (!module_enter(path)) { dk_release(path); return 2; }
  dk_release(path);
  DkSession session={0};
  char *line=NULL, **words=NULL;
  size_t bytes=0, word_capacity=0;
  puts("READY 1"); fflush(stdout);
  bool running=true;
  while (running) {
    ssize_t n=getline(&line,&bytes,stdin);
    if (n<0) break;
    if (line[n-1]!='\n' || memchr(line,0,(size_t)n)) { puts("REFUSED"); fflush(stdout); continue; }
    size_t count=0; char *save=NULL;
    for (char *word=strtok_r(line," \t\r\n",&save); word; word=strtok_r(NULL," \t\r\n",&save)) {
      words=dk_live_grow(words,&word_capacity,count+1,sizeof *words);
      words[count++]=word;
    }
    dk->g_no_verdict=NULL; dk->g_exhausted=false;
    dk->g_bounded=session.budget!=0; dk->g_remaining=session.budget;
    if (!count) puts("REFUSED");
    else running=dk_live_line(&session,words,count);
    fflush(stdout);
  }
  dk_release(session.handles); dk_release(session.syntax); dk_release(session.proposals); dk_release(words); free(line);
  return ferror(stdin) ? 2 : 0;
}
