/* One process owns the selected Megalodon theory, its protected Transform
   occurrences and every public address. Syntax is interned; proof occurrences
   keep distinct IDs and their exact ordered proof inputs. */
enum MgLiveSort { ML_TYPE=1, ML_TERM, ML_CTX, ML_PROOF };
enum { ML_GRANT=PF_TPLAM+1, ML_PUBLISH };

typedef struct MgLiveRow {
  uint8_t sort, rule, nparents;
  Term object, ctx;
  Occ occ;
  uint32_t parents[2];
  uint32_t argument, name;
} MgLiveRow;

static const char *const ml_rules[] = {
  [PF_HYP]="HYP", [PF_KNOWN]="KNOWN", [PF_TMAP]="PTMAP", [PF_PFAP]="PPFAP",
  [PF_PLAM]="PLAM", [PF_TLAM]="TLAM", [PF_TPAP]="PTPAP", [PF_TPLAM]="TPLAM",
  [ML_GRANT]="GRANT", [ML_PUBLISH]="PUBLISH"
};

static void *ml_reserve(void *old, size_t *cap, size_t index, size_t width) {
  if (index < *cap) return old;
  size_t next = *cap ? *cap : 32;
  while (next <= index) {
    if (next > SIZE_MAX / 2) mg_resource_error();
    next *= 2;
  }
  if (next > SIZE_MAX / width) mg_resource_error();
  void *p = got(mg_realloc(old,next*width),"live store");
  memset((char *)p + *cap*width,0,(next-*cap)*width);
  *cap = next;
  return p;
}

static uint32_t ml_put(MgLiveRow row) {
  if (mg->ml_size == UINT32_MAX) mg_resource_error();
  mg->ml_rows = ml_reserve(mg->ml_rows,&mg->ml_cap,mg->ml_size+1,sizeof(*mg->ml_rows));
  mg->ml_rows[++mg->ml_size] = row;
  return (uint32_t)mg->ml_size;
}

static uint32_t ml_syntax_id(enum MgLiveSort sort, Term t) {
  if (!t) return 0;
  mg->ml_syntax = ml_reserve(mg->ml_syntax,&mg->ml_syn_cap,t,sizeof(*mg->ml_syntax));
  uint32_t old = mg->ml_syntax[t];
  if (old) {
    if (mg->ml_rows[old].sort != sort) abort();
    return old;
  }
  return mg->ml_syntax[t] = ml_put((MgLiveRow){.sort=sort,.object=t});
}

static uint32_t live_occ_handle(Occ occ) {
  if (!occ || occ >= mg->ml_occ_cap || !mg->ml_occs[occ]) abort();
  return mg->ml_occs[occ];
}

static uint32_t ml_publish(MgLiveRow row) {
  Term pair[] = {row.ctx,row.object};
  if (!tc_alive(row.occ) || tc_occ_space(row.occ) != tc_space_term(SPACE_THM) ||
      tc_term(row.occ) != tc_app(mg->C_THM,pair) || row.nparents > 2)
    abort();
  for (unsigned i=0;i<row.nparents;i++) {
    uint32_t p = row.parents[i];
    if (!p || p > mg->ml_size || mg->ml_rows[p].sort != ML_PROOF) abort();
  }
  mg->ml_occs = ml_reserve(mg->ml_occs,&mg->ml_occ_cap,row.occ,sizeof(*mg->ml_occs));
  uint32_t id = ml_put(row);
  mg->ml_occs[row.occ] = id;
  ++mg->ml_proofs;
  return id;
}

static uint32_t live_record_checked(const MgPf *pf, Term ctx, Term prop, Occ occ,
                                    const uint32_t *parents, unsigned count) {
  MgLiveRow row = {.sort=ML_PROOF,.rule=pf->tag,.object=prop,.ctx=ctx,.occ=occ,.nparents=count};
  for (unsigned i=0;i<count;i++) row.parents[i]=parents[i];
  switch (pf->tag) {
  case PF_HYP: row.argument=pf->n; break;
  case PF_KNOWN: row.parents[0]=count ? parents[0] : mg->syms[pf->n].live_proof; row.nparents=1; row.name=pf->n; break;
  case PF_PLAM: case PF_TMAP: row.argument=ml_syntax_id(ML_TERM,pf->t); break;
  case PF_TLAM: case PF_TPAP: row.argument=ml_syntax_id(ML_TYPE,pf->tp); break;
  default: break;
  }
  return ml_publish(row);
}

static uint32_t live_record_name(uint32_t name, uint32_t proof, Occ occ) {
  const MgSym *s = &mg->syms[name];
  MgLiveRow row = {.sort=ML_PROOF,.rule=proof ? ML_PUBLISH : ML_GRANT,
    .object=s->prop,.ctx=mg->T_CTX_EMPTY,.occ=occ,.parents={proof},.nparents=proof ? 1 : 0,.name=name};
  return ml_publish(row);
}

static bool ml_number(const char *s, uint32_t *n) {
  if (!s || !*s) return false;
  uint32_t x=0;
  for (; *s; ++s) {
    unsigned d=(unsigned char)*s - (unsigned)'0';
    if (d>9 || x>(UINT32_MAX-d)/10) return false;
    x=10*x+d;
  }
  *n=x;
  return true;
}

static int ml_nibble(char c) {
  if (c>='0' && c<='9') return c-'0';
  if (c>='a' && c<='f') return c-'a'+10;
  if (c>='A' && c<='F') return c-'A'+10;
  return -1;
}

static char *ml_name(char *s) {
  size_t n=strlen(s);
  if (!n || n%2 || n/2 >= UINT32_MAX) return NULL;
  for (size_t i=0;i<n;i+=2) {
    int a=ml_nibble(s[i]), b=ml_nibble(s[i+1]);
    if (a<0 || b<0 || !(a||b)) return NULL;
    s[i/2]=(char)(16*a+b);
  }
  s[n/2]=0;
  return s;
}

/* An issued proof is a leaf operand. Its original proof tree is never replayed. */
static Occ ml_premise(void *owner, Term expected, const MgPf *ref, Term *out) {
  (void)owner;
  if (!ref || !ref->n || ref->n>mg->ml_size) return 0;
  const MgLiveRow *p=&mg->ml_rows[ref->n];
  if (p->sort!=ML_PROOF || p->ctx!=expected) return 0;
  *out=p->object;
  return p->occ;
}

/* Each operand has been checked against the public operation signature. */
static uint32_t ml_issue(uint32_t tag, const TcGuestValue *args) {
  Term ctx=mg->ml_rows[args[0].value].object;
  MgPf op={.tag=(uint8_t)tag}, ref[2]={{0},{0}};
  unsigned count=0;
  Occ named=0;
  uint32_t second=(uint32_t)args[1].value;
  switch (tag) {
  case PF_HYP: op.n=second; break;
  case PF_KNOWN: {
    MgLiveRow r=mg->ml_rows[second];
    if (!r.name || (r.rule!=ML_GRANT && r.rule!=ML_PUBLISH)) return 0;
    op.n=r.name; named=r.occ; ref[0].n=second; count=1; break;
  }
  case PF_TMAP: case PF_TPAP:
    ref[0].n=second; count=1;
    if (tag==PF_TMAP) op.t=mg->ml_rows[args[2].value].object;
    else op.tp=mg->ml_rows[args[2].value].object;
    break;
  case PF_PFAP: ref[0].n=second; ref[1].n=(uint32_t)args[2].value; count=2; break;
  case PF_PLAM: case PF_TLAM:
    ref[0].n=(uint32_t)args[2].value; count=1;
    if (tag==PF_PLAM) op.t=mg->ml_rows[second].object;
    else op.tp=mg->ml_rows[second].object;
    break;
  case PF_TPLAM: ref[0].n=second; count=1; break;
  default: return 0;
  }
  op.p = count ? &ref[0] : NULL;
  op.q = count==2 ? &ref[1] : NULL;
  Term prop=0;
  Occ issued=mg_issue_rule(ml_premise,NULL,ctx,&op,named,&prop);
  if (!issued) return false;
  uint32_t parents[]={ref[0].n,ref[1].n};
  return live_record_checked(&op,ctx,prop,issued,parents,count);
}

#include "mg_content.inc"

/* A stock content name licenses exactly the identity of the source body.
   A local label may name a body even when its free constants have no stock
   identity. Store a computed identity only after successful installation. */
static bool check_stock_id(const char *name, Term source, bool definition, MgContentId *out) {
    MgContent actual,claimed;
    bool content_name=ml_digest_parse(name,&claimed);
    if (!content_name && !out) return true;
    bool available=ml_content_id(source,definition,&actual);
    if (out) {
      out->available=available;
      if (available) memcpy(out->bytes,actual.bytes,sizeof out->bytes);
    }
    return !content_name || (available && !memcmp(actual.bytes,claimed.bytes,sizeof actual.bytes));
}

static void remember_term_id(uint32_t sym, bool completed_param, const MgContentId *id) {
    if (!id->available) return;
    if (completed_param) {
      MgContent old;
      if (!ml_symbol_digest(sym,&old) || memcmp(old.bytes,id->bytes,sizeof id->bytes)) {
        /* A local parameter may acquire an identity only at completion.
           Its previous applications were expanded with the old signature. */
        for (size_t i=0;i<OP_CACHE_SIZE;++i)
          if (mg->op_cache[i].op==OP_CONTENT_EXPAND) mg->op_cache[i].op=0;
        mg_free(mg->ml_hashes); mg->ml_hashes=NULL; mg->ml_hash_len=mg->ml_hash_cap=0;
      }
    }
    mg->syms[sym].live_content=true;
    memcpy(mg->syms[sym].live_digest,id->bytes,sizeof id->bytes);
}

static uint32_t ml_define(const char *name, uint32_t sym, Term src) {
    Term tp=0;
    if (sym && mg->syms[sym].has_term) return 0;
    Occ checked=prove_has_type(0,mg->T_TPLN,src,&tp);
    if (!checked) return false;
    Term norm=tm_nf(src);
    if (norm!=src) {
      Term normalized_type=0;
      checked=prove_has_type(0,mg->T_TPLN,norm,&normalized_type);
      if (!checked || normalized_type!=tp) return false;
    }
    MgContentId id;
    if (!check_stock_id(name,src,true,&id)) return false;
    sym=sym_intern(name);
    if (!install_definition(sym,norm,tp,checked)) return false;
    remember_term_id(sym,false,&id);
    return ml_syntax_id(ML_TERM,mk_tm_name(sym));
}

static uint32_t ml_publish_named(const char *name, uint32_t sym, Term claim, uint32_t p) {
    if (mg->ml_rows[p].ctx!=mg->T_CTX_EMPTY) return 0;
    MgContent requested;
    if (sym && mg->syms[sym].has_known && !ml_digest_parse(name,&requested)) return false;
    Occ prop=prove_is_prop(0,mg->T_TPLN,claim);
    if (!prop || !mg_conv(mg->ml_rows[p].object,claim)) return false;
    if (!check_stock_id(name,claim,false,NULL)) return false;
    sym=sym_intern(name);
    Occ out=install_theorem(sym,claim,prop,mg->ml_rows[p].object,mg->ml_rows[p].occ,name);
    return out ? live_occ_handle(out) : 0;
}

#include "mg_provider.inc"

static int mg_live_loop(void) {
  char *line=NULL; size_t cap=0;
  puts("READY 1"); fflush(stdout);
  ssize_t len;
  while ((len=getline(&line,&cap,stdin))>0) {
    char *words[8], *cursor=NULL;
    size_t n=0;
    bool valid=line[len-1]=='\n' && !memchr(line,0,(size_t)len);
    if (valid) for (char *w=strtok_r(line," \t\r\n",&cursor); w; w=strtok_r(NULL," \t\r\n",&cursor)) {
      if (n==sizeof(words)/sizeof(words[0])) { valid=false; break; }
      words[n++]=w;
    }
    if (!valid || !ml_dispatch(words,n)) puts("REFUSED");
    fflush(stdout);
    if (valid && n==1 && !strcmp(words[0],"QUIT")) break;
  }
  free(line);
  return ferror(stdin) ? 1 : 0;
}
