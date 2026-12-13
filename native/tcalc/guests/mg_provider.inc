/* Typed entry points for the session's protected occurrence store. The CLI
   decodes textual operands before entering the same dispatcher. */
typedef struct {
  const char *name;
  TcGuestAction action;
  TcGuestOpcode code;
  const char *inputs;
} MgOperation;

static const MgOperation ml_operations[] = {
  {"PROP",TCG_BUILD,TCG_PROP,""}, {"SET",TCG_BUILD,TCG_SET,""},
  {"TVAR",TCG_BUILD,TCG_TVAR,"n"}, {"ARR",TCG_BUILD,TCG_ARR,"yy"},
  {"TPALL",TCG_BUILD,TCG_TPALL,"y"}, {"DB",TCG_BUILD,TCG_DB,"n"},
  {"PRIM",TCG_BUILD,TCG_PRIM,"n"}, {"APP",TCG_BUILD,TCG_APP,"tt"},
  {"LAM",TCG_BUILD,TCG_LAM,"yt"}, {"ALL",TCG_BUILD,TCG_ALL,"yt"},
  {"IMP",TCG_BUILD,TCG_IMP,"tt"}, {"TAP",TCG_BUILD,TCG_TAP,"ty"},
  {"TLAM",TCG_BUILD,TCG_TLAM,"t"}, {"TALL",TCG_BUILD,TCG_TALL,"t"},
  {"EMPTY",TCG_BUILD,TCG_EMPTY,""}, {"BIND",TCG_BUILD,TCG_BIND,"cy"},
  {"ASSUME",TCG_BUILD,TCG_ASSUME,"ct"}, {"TYPEBIND",TCG_BUILD,TCG_TYPEBIND,"c"},
  {"HYP",TCG_INFER,TCG_HYP,"cn"}, {"KNOWN",TCG_INFER,TCG_KNOWN,"cp"},
  {"PTMAP",TCG_INFER,TCG_PTMAP,"cpt"}, {"PPFAP",TCG_INFER,TCG_PPFAP,"cpp"},
  {"PLAM",TCG_INFER,TCG_PLAM,"ctp"}, {"TLAM",TCG_INFER,TCG_TLAM,"cyp"},
  {"PTPAP",TCG_INFER,TCG_PTPAP,"cpy"}, {"TPLAM",TCG_INFER,TCG_TPLAM,"cp"},
  {"PUBLISH",TCG_DECLARE,TCG_PUBLISH,"stp"}, {"DEFINE",TCG_DECLARE,TCG_DEFINE,"st"},
  {"CHECK",TCG_INSPECT,TCG_CHECK,"pct"}, {"NAMED",TCG_INSPECT,TCG_NAMED,"s"},
  {"NAME",TCG_INSPECT,TCG_NAME,"s"}, {"CONCL",TCG_INSPECT,TCG_CONCL,"p"},
  {"CTX",TCG_INSPECT,TCG_CTX,"p"}, {"TYPEOF",TCG_INSPECT,TCG_TYPEOF,"ct"},
  {"NODE",TCG_INSPECT,TCG_NODE,"e"}, {"SYMBOL",TCG_INSPECT,TCG_SYMBOL,"p"},
  {"ARG",TCG_INSPECT,TCG_ARG,"p"}, {"SUPPORT",TCG_INSPECT,TCG_SUPPORT,"p"},
  {"STATS",TCG_INSPECT,TCG_STATS,""}, {"PARENTS",TCG_INSPECT,TCG_PARENTS,"p"},
  {"RULE",TCG_INSPECT,TCG_RULE_NAME,"p"}
};

static TcGuestSort ml_sort(enum MgLiveSort sort) {
  switch (sort) {
  case ML_TYPE: return TCG_TYPE;
  case ML_TERM: return TCG_TERM;
  case ML_CTX: return TCG_CONTEXT;
  case ML_PROOF: return TCG_PROOF;
  }
  abort();
}

static bool ml_args(const MgOperation *op, const TcGuestValue *v, size_t n) {
  if (strlen(op->inputs)!=n || (n && !v)) return false;
  for (size_t i=0;i<n;++i) {
    char k=op->inputs[i];
    if (k=='s') {
      if (v[i].sort!=TCG_TEXT || !v[i].text || !v[i].length || v[i].length>=UINT32_MAX ||
          memchr(v[i].text,0,v[i].length)) return false;
    } else if (k=='n') {
      if (v[i].sort!=TCG_NUMBER) return false;
    } else {
      if (!v[i].value || v[i].value>mg->ml_size) return false;
      enum MgLiveSort sort=mg->ml_rows[v[i].value].sort;
      if (v[i].sort!=ml_sort(sort)) return false;
      if (k=='e' ? (sort!=ML_TERM && sort!=ML_TYPE) :
          k=='t' ? sort!=ML_TERM : k=='y' ? sort!=ML_TYPE :
          k=='c' ? sort!=ML_CTX : sort!=ML_PROOF) return false;
    }
  }
  return true;
}

static void ml_field(TcGuestValue value) {
  mg->reply=ml_reserve(mg->reply,&mg->reply_cap,mg->reply_count,sizeof(*mg->reply));
  mg->reply[mg->reply_count++]=value;
}
static void ml_uint(TcGuestSort sort, uint64_t value) {
  ml_field((TcGuestValue){.sort=sort,.value=value});
}
static void ml_text(TcGuestSort sort, const char *text, size_t length) {
  ml_field((TcGuestValue){.sort=sort,.text=text,.length=length});
}
static void ml_tag(const char *text) { ml_text(TCG_TAG,text,strlen(text)); }

static bool ml_node_fields(Term object) {
  uint8_t kind; uint32_t head; int arity; const Term *args;
  tc_node(object,&kind,&head,&arity,&args);
  if (kind!=K_APP) return false;
  Term a=arity ? args[0] : 0, b=arity==2 ? args[1] : 0;
  if ((int)head==mg->C_TP_PROP) { ml_tag("PROP"); return true; }
  if ((int)head==mg->C_TP_BASE && int_val(a)==0) { ml_tag("SET"); return true; }
  if ((int)head==mg->C_TP_VAR || (int)head==mg->C_TM_DB || (int)head==mg->C_TM_PRIM) {
    ml_tag((int)head==mg->C_TP_VAR ? "TVAR" : (int)head==mg->C_TM_DB ? "DB" : "PRIM");
    ml_uint(TCG_NUMBER,int_val(a)); return true;
  }
  if ((int)head==mg->C_TM_NAME) {
    const MgSym *s=&mg->syms[meta_of(a)->uval];
    ml_tag("NAME"); ml_text(TCG_TEXT,s->text,s->len); return true;
  }
  const char *tag;
  enum MgLiveSort left=ML_TERM,right=ML_TERM;
  if ((int)head==mg->C_TP_ARR) { tag="ARR"; left=right=ML_TYPE; }
  else if ((int)head==mg->C_TP_ALL) { tag="TPALL"; left=ML_TYPE; }
  else if ((int)head==mg->C_TM_AP) tag="APP";
  else if ((int)head==mg->C_TM_IMP) tag="IMP";
  else if ((int)head==mg->C_TM_LAM) { tag="LAM"; left=ML_TYPE; }
  else if ((int)head==mg->C_TM_ALL) { tag="ALL"; left=ML_TYPE; }
  else if ((int)head==mg->C_TM_TAP) { tag="TAP"; right=ML_TYPE; }
  else if ((int)head==mg->C_TM_TLAM) tag="TLAM";
  else if ((int)head==mg->C_TM_TALL) tag="TALL";
  else return false;
  ml_tag(tag); ml_uint(ml_sort(left),ml_syntax_id(left,a));
  if (arity==2) ml_uint(ml_sort(right),ml_syntax_id(right,b));
  return true;
}

static void ml_support(uint32_t id) {
  bool *seen=mg_calloc((size_t)id+1,sizeof(*seen));
  seen[id]=true;
  for (uint32_t i=id;i>0;i--) if (seen[i]) {
    const MgLiveRow *r=&mg->ml_rows[i];
    for (unsigned j=0;j<r->nparents;j++) seen[r->parents[j]]=true;
  }
  for (size_t i=1;i<=id;++i)
    if (seen[i] && mg->ml_rows[i].rule==ML_GRANT) ml_uint(TCG_PROOF,i);
  mg_free(seen);
}

static bool ml_operate(const MgOperation *op, const TcGuestValue *v, size_t n) {
  uint32_t a=n ? (uint32_t)v[0].value : 0, b=n>1 ? (uint32_t)v[1].value : 0;
  Term x=a && a<=mg->ml_size ? mg->ml_rows[a].object : 0;
  Term y=b && b<=mg->ml_size ? mg->ml_rows[b].object : 0;
  Term t=0,tpl,tml; uint32_t d,id=0;
  enum MgLiveSort sort=ML_TERM;
  switch (op->code) {
  case TCG_EMPTY: sort=ML_CTX; t=mg->T_CTX_EMPTY; break;
  case TCG_PROP: sort=ML_TYPE; t=mg->T_TP_PROP; break;
  case TCG_SET: sort=ML_TYPE; t=mg->T_TP_SET; break;
  case TCG_TVAR: sort=ML_TYPE; t=mk_tp_var(a); break;
  case TCG_DB: t=mk_tm_db(a); break;
  case TCG_PRIM: if (a<mg->nprims && mg->prim_types[a]) t=mk_tm_prim(a); break;
  case TCG_ARR: sort=ML_TYPE; t=mk_tp_arr(x,y); break;
  case TCG_TPALL: sort=ML_TYPE; t=mk_tp_all(x); break;
  case TCG_APP: t=mk_tm_ap(x,y); break;
  case TCG_IMP: t=mk_tm_imp(x,y); break;
  case TCG_LAM: t=mk_tm_lam(x,y); break;
  case TCG_ALL: t=mk_tm_all(x,y); break;
  case TCG_TAP: t=mk_tm_tap(x,y); break;
  case TCG_TALL: t=mk_tm_tall(x); break;
  case TCG_TYPEBIND:
    unpack_ctx(x,&d,&tpl,&tml);
    if (tpl!=mg->T_TPLN || tml!=mg->T_TMLN || d>=INT32_MAX) return false;
    sort=ML_CTX; t=mk_ctx(d+1,tpl,tml); break;
  case TCG_BIND:
    unpack_ctx(x,&d,&tpl,&tml);
    if (!prove_plain_wf(d,y)) return false;
    sort=ML_CTX; t=mk_ctx(d,mk_tplc(y,tpl),tml_shift1(tml)); break;
  case TCG_ASSUME: case TCG_TYPEOF: {
    Term tp=0;
    unpack_ctx(x,&d,&tpl,&tml);
    if (!prove_has_type(d,tpl,y,&tp)) return false;
    if (op->code==TCG_TYPEOF) { sort=ML_TYPE; t=tp; }
    else if (tp==mg->T_TP_PROP) { sort=ML_CTX; t=mk_ctx(d,tpl,mk_tmlc(y,tml)); }
    break;
  }
  case TCG_TLAM:
    if (op->action==TCG_BUILD) { t=mk_tm_tlam(x); break; }
    sort=ML_PROOF; id=ml_issue(PF_TLAM,v); break;
  case TCG_HYP: case TCG_KNOWN: case TCG_PTMAP: case TCG_PPFAP:
  case TCG_PLAM: case TCG_PTPAP: case TCG_TPLAM: {
    uint32_t tag=PF_HYP;
    while (tag<=PF_TPLAM && strcmp(op->name,ml_rules[tag])) ++tag;
    sort=ML_PROOF; id=ml_issue(tag,v); break;
  }
  case TCG_NAME: case TCG_NAMED: case TCG_DEFINE: case TCG_PUBLISH: {
    size_t len=v[0].length;
    uint32_t sym=sym_lookup(v[0].text,len,hash_bytes(v[0].text,len));
    if (op->code==TCG_NAMED) { sort=ML_PROOF; if (sym) id=mg->syms[sym].live_proof; }
    else if (op->code==TCG_NAME) { if (sym && mg->syms[sym].has_term) t=mk_tm_name(sym); }
    else {
      char *name=mg_malloc(len+1); memcpy(name,v[0].text,len); name[len]=0;
      if (op->code==TCG_DEFINE) id=ml_define(name,sym,y);
      else { sort=ML_PROOF; id=ml_publish_named(name,sym,y,(uint32_t)v[2].value); }
      mg_free(name);
    }
    break;
  }
  case TCG_CHECK: {
    Term claim=mg->ml_rows[v[2].value].object;
    if (mg->ml_rows[a].ctx!=y) return false;
    unpack_ctx(y,&d,&tpl,&tml);
    return prove_is_prop(d,tpl,claim) && mg_conv(x,claim);
  }
  case TCG_CONCL: t=x; break;
  case TCG_CTX: sort=ML_CTX; t=mg->ml_rows[a].ctx; break;
  case TCG_NODE: return ml_node_fields(x);
  case TCG_RULE_NAME: ml_tag(ml_rules[mg->ml_rows[a].rule]); return true;
  case TCG_PARENTS:
    for (unsigned j=0;j<mg->ml_rows[a].nparents;++j) ml_uint(TCG_PROOF,mg->ml_rows[a].parents[j]);
    return true;
  case TCG_ARG: {
    MgLiveRow r=mg->ml_rows[a];
    if (r.rule==PF_HYP) { ml_tag("NUMBER"); ml_uint(TCG_NUMBER,r.argument); }
    else if (r.rule==PF_PLAM || r.rule==PF_TMAP) { ml_tag("TERM"); ml_uint(TCG_TERM,r.argument); }
    else if (r.rule==PF_TLAM || r.rule==PF_TPAP) { ml_tag("TYPE"); ml_uint(TCG_TYPE,r.argument); }
    else return false;
    return true;
  }
  case TCG_SYMBOL: {
    const MgLiveRow *r=&mg->ml_rows[a];
    if (!r->name) return false;
    const MgSym *s=&mg->syms[r->name];
    ml_text(TCG_TEXT,s->text,s->len); return true;
  }
  case TCG_SUPPORT: ml_support(a); return true;
  case TCG_STATS:
    ml_uint(TCG_NUMBER,mg->ml_proofs); ml_uint(TCG_NUMBER,mg->ml_size);
    ml_uint(TCG_NUMBER,mg->stat_total_tc_fires); return true;
  default: return false;
  }
  if (t) id=ml_syntax_id(sort,t);
  if (!id) return false;
  ml_uint(ml_sort(sort),id); return true;
}

static TcGuestStatus ml_typed(const MgOperation *op, const TcGuestValue *v, size_t n, TcGuestReply *reply) {
  mg->reply_count=0; *reply=(TcGuestReply){0};
  if (!op || !ml_args(op,v,n)) return TCG_REFUSED;
  /* PRIM and HYP perform lookups in an actual finite table/context. Open
     term and type variables have a bounded index representation. */
  for (size_t i=0;i<n;++i) if (v[i].sort==TCG_NUMBER) {
    if (op->code==TCG_PRIM && v[i].value>=mg->nprims) return TCG_REFUSED;
    if (op->code==TCG_HYP && v[i].value>UINT32_MAX) return TCG_REFUSED;
    if ((op->code==TCG_DB || op->code==TCG_TVAR) && v[i].value>=INT32_MAX) return TCG_INCOMPLETE;
  }
  if (!ml_operate(op,v,n)) return TCG_REFUSED;
  *reply=(TcGuestReply){mg->reply,mg->reply_count};
  return TCG_OK;
}

static bool ml_dispatch(char **w, size_t n) {
  if (!n) return false;
  bool infer=!strcmp(w[0],"INFER"), ports=!strcmp(w[0],"PORTS");
  bool raw_arg=!strcmp(w[0],"ARG");
  const char *label=w[0];
  if (!strcmp(label,"QUIT") && n==1) { puts("OK"); return true; }
  if (infer) { if (n<2) return false; ++w; --n; label=w[0]; }
  if (ports) label="PARENTS";
  if (!strcmp(label,"TYPED_ARG")) label="ARG";
  const MgOperation *op=NULL;
  for (size_t j=0;j<sizeof ml_operations/sizeof *ml_operations;++j)
    if ((ml_operations[j].action==TCG_INFER)==infer && !strcmp(ml_operations[j].name,label)) { op=&ml_operations[j]; break; }
  --n; ++w;
  TcGuestValue v[3]={0};
  if (!op || n!=strlen(op->inputs) || n>3) return false;
  for (size_t i=0;i<n;++i) {
    if (op->inputs[i]=='s') {
      if (!ml_name(w[i])) return false;
      v[i]=(TcGuestValue){.sort=TCG_TEXT,.text=w[i],.length=strlen(w[i])};
    } else {
      uint32_t u;
      if (!ml_number(w[i],&u)) return false;
      v[i].value=u;
      if (op->inputs[i]=='n') v[i].sort=TCG_NUMBER;
      else {
        if (!u || u>mg->ml_size) return false;
        v[i].sort=ml_sort(mg->ml_rows[u].sort);
      }
    }
  }
  TcGuestReply r;
  TcGuestStatus status=ml_typed(op,v,n,&r);
  if (status==TCG_INCOMPLETE) { puts("LIMIT"); return true; }
  if (status!=TCG_OK) return false;
  fputs("OK",stdout);
  if (ports) printf(" %s",ml_rules[mg->ml_rows[v[0].value].rule]);
  for (size_t i=raw_arg ? 1 : 0;i<r.count;++i) {
    TcGuestValue f=r.fields[i];
    putchar(' ');
    if (f.sort==TCG_TAG) fwrite(f.text,1,f.length,stdout);
    else if (f.sort==TCG_TEXT) for (size_t j=0;j<f.length;++j) printf("%02x",(unsigned char)f.text[j]);
    else printf("%" PRIu64,f.value);
  }
  putchar('\n'); return true;
}

static bool ml_stack_bounds(void) {
#ifdef __linux__
  static _Thread_local uintptr_t low,high;
  uintptr_t here=(uintptr_t)__builtin_frame_address(0);
  if (!low || here<low || here>=high) {
    pthread_attr_t attr;
    void *base; size_t size;
    if (pthread_getattr_np(pthread_self(),&attr)) return false;
    int err=pthread_attr_getstack(&attr,&base,&size);
    pthread_attr_destroy(&attr);
    if (err) return false;
    low=(uintptr_t)base; high=low+size;
  }
  mg->stack_low=low; mg->stack_high=high;
  return true;
#else
  return false;
#endif
}

static void mg_embedded_close(void *opaque) {
  MgSession *s=opaque;
  if (!s) return;
  MgAllocation *p=s->allocations;
  while (p) { MgAllocation *next=p->links.after; free(p); p=next; }
  tc_world_free(s->world); free(s);
}

static TcGuestStatus ml_open_documents(const TcGuestOptions *o) {
  int profile=PROF_EGAL;
  if (o && o->profile && *o->profile) {
    for (;profile<=PROF_SETMM;++profile) if (!strcmp(o->profile,profile_label(profile))) break;
    if (profile>PROF_SETMM) return TCG_REFUSED;
  }
  if (o && o->count && !o->documents) return TCG_REFUSED;
  mg->g_live=true; mg->g_allow_axioms=mg->g_allow_imports=true;
  mg->g_sx_int_max=INT32_MAX;
  init_mg_kernel(profile);
  for (size_t i=0;o && i<o->count;++i) {
    const TcGuestDocument *d=&o->documents[i];
    if (d->length>=UINT32_MAX) return TCG_INCOMPLETE;
    if (!d->name || !*d->name || (d->length && (!d->data || memchr(d->data,0,d->length)))) return TCG_REFUSED;
    char *buf=mg_malloc(d->length+1);
    if (d->length) memcpy(buf,d->data,d->length);
    buf[d->length]=0;
    ReplayStats stats={0};
    if (!replay_sexpr_owned(d->name,buf,d->length,&stats)) return TCG_REFUSED;
  }
  mg->g_allow_axioms=mg->g_allow_imports=false;
  return TCG_OK;
}

static TcGuestStatus mg_embedded_open(const TcGuestOptions *o, void **owner) {
  if (!owner) return TCG_REFUSED;
  *owner=NULL;
  MgSession *s=calloc(1,sizeof *s);
  if (!s) return TCG_INCOMPLETE;
  s->world=tc_world_new();
  if (!s->world) { free(s); return TCG_INCOMPLETE; }
  TcWorld *prior=tc_world_enter(s->world);
  MgSession *saved=mg; mg=s;
  jmp_buf bailout;
  mg->handler=&bailout;
  TcGuestStatus status;
  if (setjmp(bailout)!=0) status=TCG_INCOMPLETE;
  else status=ml_stack_bounds() ? ml_open_documents(o) : TCG_INCOMPLETE;
  mg->handler=NULL; mg=saved; tc_world_leave(prior);
  if (status==TCG_OK) *owner=s;
  else mg_embedded_close(s);
  return status;
}

static const MgOperation *ml_operation(TcGuestAction action, TcGuestOpcode code) {
  for (size_t i=0;i<sizeof ml_operations/sizeof *ml_operations;++i)
    if (ml_operations[i].code==code && ml_operations[i].action==action) return &ml_operations[i];
  return NULL;
}

static TcGuestStatus mg_embedded_call(void *opaque, TcGuestAction action, TcGuestOpcode code,
                                      const TcGuestValue *args, size_t count, TcGuestReply *reply) {
  MgSession *s=opaque;
  if (!reply) return TCG_REFUSED;
  *reply=(TcGuestReply){0};
  if (!s) return TCG_UNAVAILABLE;
  if (s->poisoned) return TCG_INCOMPLETE;
  TcWorld *prior=tc_world_enter(s->world);
  MgSession *saved=mg; mg=s;
  jmp_buf bailout;
  mg->handler=&bailout;
  TcGuestStatus status;
  if (setjmp(bailout)!=0) status=TCG_INCOMPLETE;
  else status=ml_stack_bounds() ? ml_typed(ml_operation(action,code),args,count,reply) : TCG_INCOMPLETE;
  mg->handler=NULL; mg=saved; tc_world_leave(prior);
  return status;
}

const TcGuestProvider *tcg_mg_provider_v1(void) {
  static const TcGuestProvider provider={
    TC_GUEST_ABI_VERSION,sizeof(TcGuestProvider),mg_embedded_open,mg_embedded_call,mg_embedded_close
  };
  return &provider;
}
