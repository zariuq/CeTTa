/* One typed dispatch for embedded CeTTa, the OCaml Dedukti reader and the
 * optional line diagnostic. The descriptor validates operand kinds before
 * the native step can inspect or publish a row. */
typedef struct {
  const char *name;
  TcGuestAction action;
  TcGuestOpcode code;
  const char *inputs;
} DkOperation;

static const DkOperation dk_operations[] = {
  {"EMPTY",TCG_BUILD,TCG_EMPTY,""}, {"TYPE",TCG_BUILD,TCG_TYPE_TERM,""}, {"KIND",TCG_BUILD,TCG_KIND,""},
  {"DB",TCG_BUILD,TCG_DB,"n"}, {"PVAR",TCG_BUILD,TCG_PVAR,"n"}, {"CONST",TCG_BUILD,TCG_CONST,"s"},
  {"GCONST",TCG_BUILD,TCG_GCONST,"ss"}, {"AP",TCG_BUILD,TCG_AP,"tt"}, {"LAM",TCG_BUILD,TCG_LAM,"tt"},
  {"ULAM",TCG_BUILD,TCG_ULAM,"t"}, {"PI",TCG_BUILD,TCG_PI,"tt"}, {"EXTEND",TCG_BUILD,TCG_EXTEND,"p"},
  {"INFER",TCG_INFER,TCG_INFER_TERM,"ct"}, {"CHECK",TCG_INFER,TCG_CHECK,"ctt"},
  {"APPLY",TCG_INFER,TCG_APPLY,"pp"}, {"ABS",TCG_INFER,TCG_ABS,"pp"},
  {"PRODUCT",TCG_INFER,TCG_PRODUCT,"pp"}, {"CONV",TCG_INFER,TCG_CONV,"pp"},
  {"DECLARE",TCG_DECLARE,TCG_DECL_CONSTANT,"sp"}, {"DEFINABLE",TCG_DECLARE,TCG_DEFINABLE,"sp"},
  {"INJECTIVE",TCG_DECLARE,TCG_INJECTIVE,"sp"}, {"PRIVATE",TCG_DECLARE,TCG_PRIVATE,"sp"},
  {"PRIVATE_INJECTIVE",TCG_DECLARE,TCG_PRIVATE_INJECTIVE,"sp"},
  {"DEFINE",TCG_DECLARE,TCG_DEFINE,"spp"}, {"THEOREM",TCG_DECLARE,TCG_THEOREM,"spp"},
  {"BUDGET",TCG_DECLARE,TCG_BUDGET,"n"}, {"STAGE",TCG_DECLARE,TCG_STAGE,"ntth*"},
  {"INSTALL",TCG_DECLARE,TCG_INSTALL,"r"}, {"INSTALL_GROUP",TCG_DECLARE,TCG_INSTALL_GROUP,"rr*"},
  {"REQUIRE",TCG_INSPECT,TCG_REQUIRE,"s"}, {"TERM",TCG_INSPECT,TCG_TERM_OF,"p"},
  {"TYPEOF",TCG_INSPECT,TCG_TYPEOF,"p"}, {"CONTEXT",TCG_INSPECT,TCG_CONTEXT_OF,"p"},
  {"EQUAL",TCG_INSPECT,TCG_EQUAL,"pp"}, {"WHNF",TCG_INSPECT,TCG_WHNF,"p"}, {"NF",TCG_INSPECT,TCG_NF,"p"},
  {"PARENTS",TCG_INSPECT,TCG_PARENTS,"p"}, {"RULE",TCG_INSPECT,TCG_RULE_NAME,"p"},
  {"STATS",TCG_INSPECT,TCG_STATS,""}, {"REVISION",TCG_INSPECT,TCG_REVISION,"p?"},
  {"NODE",TCG_INSPECT,TCG_NODE,"t"}, {"CTX_NODE",TCG_INSPECT,TCG_CTX_NODE,"c"},
  {"SYMBOL",TCG_INSPECT,TCG_SYMBOL,"t"},
  {"DECL",TCG_INSPECT,TCG_DECL,"t"}, {"RULE_INFO",TCG_INSPECT,TCG_RULE_INFO,"i"},
  {"MODULE_NAME",TCG_DECLARE,TCG_MODULE_NAME,"s"}
};

static bool dk_arity(const char *sig, size_t count) {
  size_t n=strlen(sig);
  if (n && sig[n-1]=='*') return count>=n-2;
  if (n && sig[n-1]=='?') return count==n-2 || count==n-1;
  return count==n;
}

static char dk_arg_kind(const char *sig, size_t i) {
  size_t n=strlen(sig);
  return n>=2 && sig[n-1]=='*' && i>=n-2 ? sig[n-2] : sig[i];
}

static TcGuestSort dk_sort(char kind) {
  switch (kind) {
    case 't': case 'h': return TCG_TERM;
    case 'p': return TCG_PROOF;
    case 'c': return TCG_CONTEXT;
    case 'r': return TCG_PROPOSAL;
    case 'i': return TCG_RULE;
    case 'n': return TCG_NUMBER;
    default: return TCG_TEXT;
  }
}

static const DkOperation *dk_op(TcGuestAction action, TcGuestOpcode opcode) {
  for (size_t i=0;i<sizeof dk_operations/sizeof *dk_operations;++i)
    if (dk_operations[i].code==opcode && dk_operations[i].action==action) return &dk_operations[i];
  return NULL;
}

bool tcg_dk_operation(const char *label,size_t len,TcGuestAction *action,TcGuestOpcode *opcode) {
  if (!label || !action || !opcode) return false;
  for (size_t i=0;i<sizeof dk_operations/sizeof *dk_operations;++i) {
    const DkOperation *op=&dk_operations[i];
    if (strlen(op->name)==len && !memcmp(op->name,label,len)) {
      *action=op->action; *opcode=op->code; return true;
    }
  }
  return false;
}

static bool dk_args_valid(const DkSession *s, const DkOperation *op, const TcGuestValue *args, size_t n) {
  if (!dk_arity(op->inputs,n) || (n && !args)) return false;
  static const TcGuestSort kinds[]={TCG_TERM,TCG_CONTEXT,TCG_PROOF,TCG_PROPOSAL,TCG_RULE};
  for (size_t i=0;i<n;++i) {
    char k=dk_arg_kind(op->inputs,i);
    TcGuestValue a=args[i];
    if (k=='h' && a.sort==TCG_TAG && a.length==1 && a.text && a.text[0]=='-') continue;
    if (a.sort!=dk_sort(k)) return false;
    if (k=='s') {
      if (!a.text || !a.length || a.length>=UINT32_MAX || memchr(a.text,0,a.length)) return false;
    } else if (k=='n') {
      if (a.value>UINT32_MAX) return false;
    } else if (!a.value || a.value>s->used || kinds[s->handles[a.value].sort]!=a.sort) return false;
  }
  return true;
}

static void dk_qual_name(DkSession *s, const DkSym *sym) {
  const char *module=dk->g_modules[sym->module];
  size_t n=strlen(module), length=n+1+sym->len;
  s->reply_name=dk_live_grow(s->reply_name,&s->name_cap,length+1,sizeof(char));
  memcpy(s->reply_name,module,n); s->reply_name[n]='.';
  memcpy(s->reply_name+n+1,sym->text,sym->len); s->reply_name[length]=0;
  dk_text(s,TCG_TEXT,s->reply_name,length);
}

static bool dk_node_reply(DkSession *s, Term t) {
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(t,&k,&h,&ar,&a);
  if (t==dk->T_TYPE || t==dk->T_KIND) dk_tag(s,t==dk->T_TYPE ? "TYPE" : "KIND");
  else if ((int)h==dk->C_TM_DB || (int)h==dk->C_TM_PVAR) {
    dk_tag(s,(int)h==dk->C_TM_DB ? "DB" : "PVAR"); dk_field(s,TCG_NUMBER,int_val(a[0]));
  } else if ((int)h==dk->C_TM_CONST) {
    dk_tag(s,"CONST"); dk_qual_name(s,&dk->syms[meta_of(t)->uval]);
  } else if ((int)h==dk->C_TM_LAM && a[0]==dk->T_NONE) {
    dk_tag(s,"ULAM"); dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,a[1]));
  } else if ((int)h==dk->C_TM_AP || (int)h==dk->C_TM_PI || (int)h==dk->C_TM_LAM) {
    Term left=a[0],right=a[1];
    dk_tag(s,(int)h==dk->C_TM_AP ? "AP" : (int)h==dk->C_TM_PI ? "PI" : "LAM");
    dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,left)); dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,right));
  } else return false;
  return true;
}

static bool dk_context_reply(DkSession *s, Term ctx) {
  if (ctx==dk->T_CTX_NIL) { dk_tag(s,"EMPTY"); return true; }
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(ctx,&k,&h,&ar,&a);
  if ((int)h!=dk->C_CTX_CONS || ar!=2) return false;
  Term domain=a[0], tail=a[1];
  dk_tag(s,"EXTEND"); dk_field(s,TCG_CONTEXT,dk_syntax(s,DK_CONTEXT,tail));
  dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,domain));
  return true;
}

static bool dk_decl_reply(DkSession *s, Term t) {
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(t,&k,&h,&ar,&a);
  if ((int)h!=dk->C_TM_CONST) return false;
  const DkSym *d=&dk->syms[meta_of(t)->uval];
  static const char *const names[]={"STATIC","DEFINABLE","DEFINE","THEOREM","INJECTIVE"};
  dk_qual_name(s,d); dk_tag(s,names[d->kind]); dk_field(s,TCG_NUMBER,d->revision);
  dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,d->tp));
  if (d->def) dk_field(s,TCG_TERM,dk_syntax(s,DK_TERM,d->def));
  return true;
}

static Term dk_nf(Term t);

static Term dk_nf_children(Term t) {
  dk_stack_room();
  if (!t || dk->g_exhausted) return 0;
  Term head=dk_whnf(t);
  if (dk->g_exhausted) return 0;
  uint8_t k; uint32_t h; int ar; const Term *a;
  tc_node(head,&k,&h,&ar,&a);
  if ((int)h!=dk->C_TM_AP && (int)h!=dk->C_TM_LAM && (int)h!=dk->C_TM_PI) return head;
  Term left=a[0],right=a[1];
  Term nfleft=left==dk->T_NONE ? left : dk_nf(left);
  Term nfright=dk_nf(right);
  if (!nfleft || !nfright) return 0;
  if (nfleft==left && nfright==right) return head;
  if ((int)h==dk->C_TM_PI) return mk_tm_pi(nfleft,nfright);
  if ((int)h==dk->C_TM_LAM) return mk_tm_lam(nfleft,nfright);
  return dk_nf(mk_tm_ap(nfleft,nfright));
}

static Term dk_nf(Term t) {
  if (!t || dk->g_exhausted) return 0;
  NodeMeta *meta=meta_of(t);
  if (meta->normal_gen==dk->g_whnf_gen && meta->normal) return meta->normal;
  Term normal=dk_nf_children(t);
  if (!normal || dk->g_exhausted) return 0;
  meta=meta_of(t);
  meta->normal_gen=dk->g_whnf_gen;
  meta->normal=normal;
  return normal;
}

/* Operands are validated graph addresses. Only caller-supplied typing
 * premises appear in PARENTS; conversion reads the receiving signature. */
static bool dk_issue_typed(DkSession *s, const DkOperation *op, const TcGuestValue *v, size_t n) {
  uint32_t a=n ? (uint32_t)v[0].value : 0, b=n>1 ? (uint32_t)v[1].value : 0;
  Term x=a && a<=s->used ? s->handles[a].object : 0;
  Term y=b && b<=s->used ? s->handles[b].object : 0;
  Term t=0,u=0;
  DkTyping p,q;
  Occ proof=0;
  unsigned parents=0;
  TcGuestSort output=TCG_TERM;
  uint32_t id=0;
  switch (op->code) {
    case TCG_EMPTY: output=TCG_CONTEXT; t=dk->T_CTX_NIL; break;
    case TCG_TYPE_TERM: t=dk->T_TYPE; break;
    case TCG_KIND: t=dk->T_KIND; break;
    case TCG_DB:
      if (a==UINT32_MAX) { dk->g_no_verdict="de Bruijn index"; return false; }
      t=mk_tm_db(a); break;
    case TCG_PVAR:
      if (a>=MAX_RULE_PVARS) { dk->g_no_verdict="rewrite variable count"; return false; }
      t=mk_tm_pvar(a); break;
    case TCG_CONST: {
      uint32_t sid=sym_resolve(v[0].text,v[0].length,true);
      if (sid) t=mk_tm_const(sid);
      break;
    }
    case TCG_GCONST: {
      int mod=module_lookup(v[0].text,v[0].length);
      uint32_t sid=mod<0 ? 0 : sym_visible((uint32_t)mod,v[1].text,v[1].length);
      if (sid) t=mk_tm_const(sid);
      break;
    }
    case TCG_AP: t=mk_tm_ap(x,y); break;
    case TCG_LAM: t=mk_tm_lam(x,y); break;
    case TCG_ULAM: t=mk_tm_lam(dk->T_NONE,x); break;
    case TCG_PI: t=mk_tm_pi(x,y); break;
    case TCG_EXTEND:
      if (!dk_typing(x,&p)) return false;
      t=dk_whnf(p.type);
      if (t!=dk->T_TYPE && t!=dk->T_KIND) return false;
      t=mk_ctx_cons(p.term,p.ctx); output=TCG_CONTEXT; break;
    case TCG_INFER_TERM:
      if (!meta_of(y)->has_pvar) proof=dk_infer(x,y,NULL,&u);
      break;
    case TCG_CHECK: {
      Term expected=s->handles[v[2].value].object;
      if (meta_of(y)->has_pvar || meta_of(expected)->has_pvar) return false;
      if (expected==dk->T_KIND) {
        proof=dk_infer(x,y,NULL,&u);
        if (proof) proof=dk_conv_step(x,y,proof,u,dk->T_KIND);
      } else if (dk_check_sort(x,expected,NULL,&u)) proof=dk_check(x,y,expected,NULL);
      break;
    }
    case TCG_APPLY: case TCG_ABS: case TCG_PRODUCT: case TCG_CONV:
      if (!dk_typing(x,&p) || !dk_typing(y,&q)) return false;
      parents=2;
      if (op->code==TCG_APPLY) proof=dk_live_apply(&p,&q);
      else if (op->code==TCG_ABS || op->code==TCG_PRODUCT) proof=dk_live_binder(&p,&q,op->code==TCG_PRODUCT);
      else if (p.ctx==q.ctx) {
        Term sort=dk_whnf(q.type);
        if (sort==dk->T_TYPE || sort==dk->T_KIND) proof=dk_publish_conv(p.ctx,p.term,p.occurrence,p.type,q.term);
      }
      break;
    case TCG_DECL_CONSTANT: case TCG_DEFINE: case TCG_THEOREM: case TCG_DEFINABLE:
    case TCG_INJECTIVE: case TCG_PRIVATE: case TCG_PRIVATE_INJECTIVE:
      if (!dk_typing(y,&p) || (n==3 && !dk_typing(s->handles[v[2].value].object,&q))) return false;
      id=dk_live_declare(s,op->code,v,&p,n==3 ? &q : NULL); break;
    case TCG_STAGE: output=TCG_PROPOSAL; id=dk_live_stage(s,v,n); break;
    case TCG_INSTALL: case TCG_INSTALL_GROUP: return dk_install_group(s,v,n);
    case TCG_BUDGET: s->budget=a; return true;
    case TCG_MODULE_NAME: {
      if (s->used || memchr(v[0].text,'/',v[0].length)) return false;
      int found=module_lookup(v[0].text,v[0].length);
      if (found>=0) return (uint32_t)found==dk->g_cur_module;
      char *name=dk_resize(NULL,v[0].length+1,"module name");
      memcpy(name,v[0].text,v[0].length); name[v[0].length]=0;
      dk_release(dk->g_modules[dk->g_cur_module]); dk->g_modules[dk->g_cur_module]=name;
      return true;
    }
    case TCG_REQUIRE: {
      int index=module_lookup(v[0].text,v[0].length);
      return index>=0 && (uint32_t)index!=dk->g_cur_module;
    }
    case TCG_NODE: return dk_node_reply(s,x);
    case TCG_SYMBOL: {
      uint8_t kind; uint32_t head; int arity; const Term *args;
      tc_node(x,&kind,&head,&arity,&args);
      if ((int)head!=dk->C_TM_CONST) return false;
      const DkSym *sym=&dk->syms[meta_of(x)->uval];
      const char *module=dk->g_modules[sym->module];
      dk_text(s,TCG_TEXT,module,strlen(module)); dk_text(s,TCG_TEXT,sym->text,sym->len);
      return true;
    }
    case TCG_CTX_NODE: return dk_context_reply(s,x);
    case TCG_DECL: return dk_decl_reply(s,x);
    case TCG_REVISION: dk_field(s,TCG_NUMBER,n ? s->handles[a].revision : dk->g_theory_revision); return true;
    case TCG_RULE_INFO: {
      const DkProposal *p1=&s->proposals[x];
      uint32_t lhs=dk_syntax(s,DK_TERM,p1->lhs),rhs=dk_syntax(s,DK_TERM,p1->rhs);
      dk_field(s,TCG_NUMBER,s->handles[a].revision); dk_field(s,TCG_NUMBER,p1->variables);
      dk_field(s,TCG_TERM,lhs); dk_field(s,TCG_TERM,rhs); return true;
    }
    case TCG_STATS:
      dk_field(s,TCG_NUMBER,s->judgments); dk_field(s,TCG_NUMBER,tc_steps());
      dk_field(s,TCG_NUMBER,s->used); dk_field(s,TCG_NUMBER,dk->g_theory_revision); return true;
    case TCG_EQUAL:
      if (!dk_typing(x,&p) || !dk_typing(y,&q) || p.ctx!=q.ctx) return false;
      dk_field(s,TCG_NUMBER,dk_conv(p.type,q.type) && dk_conv(p.term,q.term)); return true;
    case TCG_PARENTS:
      for (unsigned j=0;j<s->handles[a].nparents;++j) dk_field(s,TCG_PROOF,s->handles[a].parent[j]);
      return true;
    case TCG_RULE_NAME: dk_tag(s,s->handles[a].operation); return true;
    case TCG_TERM_OF: case TCG_TYPEOF: case TCG_CONTEXT_OF: case TCG_WHNF: case TCG_NF:
      if (!dk_typing(x,&p)) return false;
      if (op->code==TCG_TERM_OF) t=p.term;
      else if (op->code==TCG_TYPEOF) t=p.type;
      else if (op->code==TCG_CONTEXT_OF) { t=p.ctx; output=TCG_CONTEXT; }
      else t=op->code==TCG_NF ? dk_nf(p.term) : dk_whnf(p.term);
      break;
    default: return false;
  }
  if (proof) {
    if (!dk_typing(proof,&p)) stop_without_verdict("invalid protected typing");
    output=TCG_PROOF;
    id=dk_handle(s,DK_JUDGMENT,proof,op->name,parents,a,b);
  } else if (t) id=dk_syntax(s,output==TCG_CONTEXT ? DK_CONTEXT : DK_TERM,t);
  if (!id) return false;
  dk_field(s,output,id);
  return true;
}

static TcGuestStatus dk_dispatch(DkSession *s, TcGuestAction action, TcGuestOpcode opcode,
                                 const TcGuestValue *v, size_t n, TcGuestReply *reply) {
  *reply=(TcGuestReply){0}; s->field_count=0;
  dk->g_no_verdict=NULL; dk->g_exhausted=false;
  dk->g_bounded=s->budget!=0; dk->g_remaining=s->budget;
  const DkOperation *op=dk_op(action,opcode);
  if (!op || !dk_args_valid(s,op,v,n)) return TCG_REFUSED;
  bool ok=dk_issue_typed(s,op,v,n);
  if (dk->g_no_verdict || dk->g_exhausted) return TCG_INCOMPLETE;
  if (!ok) return TCG_REFUSED;
  *reply=(TcGuestReply){s->fields,s->field_count};
  return TCG_OK;
}

static bool dk_live_line(DkSession *s, char **words, size_t n) {
  if (!strcmp(words[0],"QUIT") && n==1) { puts("OK"); return false; }
  const DkOperation *op=NULL;
  for (size_t i=0;i<sizeof dk_operations/sizeof *dk_operations;++i)
    if (!strcmp(words[0],dk_operations[i].name)) { op=&dk_operations[i]; break; }
  --n; ++words;
  if (!op || !dk_arity(op->inputs,n)) { puts("REFUSED"); return true; }
  TcGuestValue *v=dk_zero(n,sizeof *v,"diagnostic arguments");
  bool valid=true;
  for (size_t i=0;i<n;++i) {
    char k=dk_arg_kind(op->inputs,i);
    v[i].sort=dk_sort(k);
    if (k=='s') {
      if (!dk_name(words[i])) { valid=false; break; }
      v[i].text=words[i]; v[i].length=strlen(words[i]);
    } else if (k=='h' && !strcmp(words[i],"-")) {
      v[i]=(TcGuestValue){.sort=TCG_TAG,.text="-",.length=1};
    } else {
      uint32_t u;
      if (!dk_uint(words[i],&u)) { valid=false; break; }
      v[i].value=u;
    }
  }
  TcGuestReply r={0};
  TcGuestStatus status=valid ? dk_dispatch(s,op->action,op->code,v,n,&r) : TCG_REFUSED;
  dk_release(v);
  if (status!=TCG_OK) { puts(status==TCG_INCOMPLETE ? "LIMIT" : "REFUSED"); return true; }
  fputs("OK",stdout);
  for (size_t i=0;i<r.count;++i) {
    const TcGuestValue *field=&r.fields[i];
    putchar(' ');
    if (field->sort==TCG_TEXT) {
      for (size_t j=0;j<field->length;++j) printf("%02x",(unsigned char)field->text[j]);
    } else if (field->sort==TCG_TAG) fwrite(field->text,1,field->length,stdout);
    else printf("%" PRIu64,field->value);
  }
  putchar('\n'); return true;
}

typedef struct {
  TcWorld *world;
  DkKernel state;
  DkSession session;
} DkEmbedded;

static bool dk_stack_bounds(void) {
#ifdef __linux__
  static _Thread_local uintptr_t low,high;
  char marker;
  if (low && low<=(uintptr_t)&marker && (uintptr_t)&marker<high) {
    dk->stack_low=low; dk->stack_high=high;
    return true;
  }
  pthread_attr_t attr;
  if (pthread_getattr_np(pthread_self(),&attr)) return false;
  void *base; size_t bytes;
  bool have=pthread_attr_getstack(&attr,&base,&bytes)==0;
  pthread_attr_destroy(&attr);
  if (!have) return false;
  dk->stack_low=low=(uintptr_t)base;
  dk->stack_high=high=low+bytes;
#else
  /* The standalone checker already handles its platform's process stack;
   * an embedded call requires known thread stack bounds. */
  return false;
#endif
  return true;
}

static void dk_embedded_close(void *opaque) {
  DkEmbedded *e=opaque;
  if (!e) return;
  DkAllocation *list=e->state.allocations;
  while (list) {
    DkAllocation *next=list->links.next;
    free(list);
    list=next;
  }
  tc_world_free(e->world);
  free(e);
}

static TcGuestStatus dk_open_documents(const TcGuestOptions *o) {
  const char *profile=o && o->profile && *o->profile ? o->profile : "lf";
  if (strcmp(profile,"lf") && strcmp(profile,"cc") && strcmp(profile,"cc-eta") && strcmp(profile,"lf-eta"))
    return TCG_REFUSED;
  dk->g_strict_lf=!strncmp(profile,"lf",2);
  dk->g_eta=strstr(profile,"-eta")!=NULL;
  dk->g_complete_matching=true; dk->g_live=true;
  init_dk_kernel();
  if (o && o->count && !o->documents) return TCG_REFUSED;
  for (size_t i=0; o && i<o->count; ++i) {
    const TcGuestDocument *d=&o->documents[i];
    if (!d->name || !*d->name || d->name[0]=='<' || strchr(d->name,'/') ||
        (d->length && (!d->data || memchr(d->data,0,d->length)))) return TCG_REFUSED;
    if (d->length==SIZE_MAX) return TCG_INCOMPLETE;
    char *source=dk_resize(NULL,d->length+1,"source document");
    if (d->length) memcpy(source,d->data,d->length);
    source[d->length]=0;
    uint32_t previous=dk->g_nmodules;
    dk->g_no_verdict=NULL;
    DkStats stats={0};
    bool ok=check_dk_buf(source,d->name,&stats);
    dk_release(source);
    if (!ok) return dk->g_no_verdict ? TCG_INCOMPLETE : TCG_REFUSED;
    if (previous==dk->g_nmodules) return TCG_REFUSED;
  }
  char name[64]="Interactive";
  for (uint32_t i=1;module_lookup(name,strlen(name))>=0;++i)
    snprintf(name,sizeof name,"Interactive%" PRIu32,i);
  return module_enter(name) ? TCG_OK : TCG_INCOMPLETE;
}

static TcGuestStatus dk_embedded_open(const TcGuestOptions *o, void **session) {
  if (!session) return TCG_REFUSED;
  *session=NULL;
  DkEmbedded *e=calloc(1,sizeof *e);
  if (!e) return TCG_INCOMPLETE;
  e->world=tc_world_new();
  if (!e->world) { free(e); return TCG_INCOMPLETE; }
  DkKernel *saved=dk;
  TcWorld *previous=tc_world_enter(e->world);
  dk=&e->state;
  jmp_buf bailout;
  dk->boundary=&bailout;
  TcGuestStatus status;
  if (setjmp(bailout)!=0) status=TCG_INCOMPLETE;
  else status=dk_stack_bounds() ? dk_open_documents(o) : TCG_INCOMPLETE;
  dk->boundary=NULL;
  dk=saved;
  tc_world_leave(previous);
  if (status==TCG_OK) *session=e;
  else dk_embedded_close(e);
  return status;
}

static TcGuestStatus dk_embedded_call(void *opaque, TcGuestAction action, TcGuestOpcode op,
                                      const TcGuestValue *v, size_t count, TcGuestReply *reply) {
  if (!reply) return TCG_REFUSED;
  *reply=(TcGuestReply){0};
  DkEmbedded *e=opaque;
  if (!e) return TCG_UNAVAILABLE;
  if (e->state.poisoned) return TCG_INCOMPLETE;
  DkKernel *saved=dk;
  TcWorld *previous=tc_world_enter(e->world);
  dk=&e->state;
  jmp_buf bailout;
  dk->boundary=&bailout;
  TcGuestStatus status;
  if (setjmp(bailout)!=0) status=TCG_INCOMPLETE;
  else status=dk_stack_bounds() ? dk_dispatch(&e->session,action,op,v,count,reply) : TCG_INCOMPLETE;
  dk->boundary=NULL;
  dk=saved;
  tc_world_leave(previous);
  return status;
}

const TcGuestProvider *tcg_dk_provider_v1(void) {
  static const TcGuestProvider provider={
    TC_GUEST_ABI_VERSION,sizeof(TcGuestProvider),dk_embedded_open,dk_embedded_call,dk_embedded_close
  };
  return &provider;
}
