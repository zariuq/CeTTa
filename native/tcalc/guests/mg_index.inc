/* Range-restricted Transform rules for indexing. An untrusted caller can
   offer a list cell in SPACE_QUERY. To publish an answer, the
   rule must match its structure and any prior evidence in SPACE_INDEX. */
static Term index_pair(int con,Term a,Term b) { return tc_app(con,(Term[]){a,b}); }
static Term index_nth(int con,Term list,Term i,Term value) {
  return tc_app(con,(Term[]){list,i,value});
}
static Term index_digit(int d,Term n) { return tc_app(mg->C_INT_DIGIT[d],&n); }

static int index_rule(Term query,Term premise,Term second,Term conclusion) {
  if (!conclusion) mg_resource_error();
  Rule r={.fresh=-1,.make={conclusion,SPACE_INDEX}};
  if (query) r.take[r.ntake++]=(Pat){query,SPACE_QUERY};
  if (premise) r.keep[r.nkeep++]=(Pat){premise,SPACE_INDEX};
  if (second) r.keep[r.nkeep++]=(Pat){second,SPACE_INDEX};
  int id=tc_rule(&r);
  if (id<0 || !tc_publishers(SPACE_INDEX,&id,1)) mg_resource_error();
  return id;
}

static void install_index_rules(void) {
  tc_protect(SPACE_INDEX);
  int succ=mg->C_SUCCESSOR, lt=mg->C_HELPER_LT;
  Term z=mk_int(0);
  if (!tc_ctx(0,NULL)) mg_resource_error();
  mg->R_SUCC[0]=index_rule(0,0,0,index_pair(succ,z,index_digit(0,z)));

  Binder nums[]={{(uint16_t)mg->S_INT,0,0},{(uint16_t)mg->S_INT,0,0}};
  if (!tc_ctx(1,nums)) mg_resource_error();
  Term a=tc_v(0), oa=index_digit(0,a), ea=index_digit(1,a);
  mg->R_LT_ADJ=index_rule(0,index_pair(succ,oa,ea),0,index_pair(lt,oa,ea));

  /* A successor premise also certifies that its first argument is a
     numeral. The zero seed and these two lifts generate only digit terms. */
  if (!tc_ctx(2,nums)) mg_resource_error();
  a=tc_v(0);
  Term b=tc_v(1), pred=index_pair(succ,a,b);
  oa=index_digit(0,a); ea=index_digit(1,a);
  mg->R_SUCC[1]=index_rule(0,pred,0,index_pair(succ,oa,ea));
  mg->R_SUCC[2]=index_rule(0,pred,0,index_pair(succ,ea,index_digit(0,b)));
  mg->R_LT_ZERO[0]=index_rule(0,pred,0,index_pair(lt,z,oa));
  mg->R_LT_ZERO[1]=index_rule(0,pred,0,index_pair(lt,z,ea));
  for (int l=0;l<2;++l) for (int r=0;r<2;++r)
    mg->R_LT_LIFT[l][r]=index_rule(0,index_pair(lt,a,b),0,
                                  index_pair(lt,index_digit(l,a),index_digit(r,b)));

  for (int k=0;k<2;++k) {
    uint16_t element=(uint16_t)(k ? mg->S_TM : mg->S_TP);
    uint16_t list=(uint16_t)(k ? mg->S_TML : mg->S_TPL);
    int cons=k ? mg->C_TMLC : mg->C_TPLC;
    int nth=k ? mg->C_HELPER_TML_LOOKUP : mg->C_HELPER_TPL_LOOKUP;
    Binder vars[]={{element,0,0},{list,0,0},{(uint16_t)mg->S_INT,0,0},
                   {(uint16_t)mg->S_INT,0,0},{element,0,0}};
    if (!tc_ctx(2,vars)) mg_resource_error();
    Term cell=index_pair(cons,tc_v(0),tc_v(1));
    mg->R_NTH_ZERO[k]=index_rule(cell,0,0,index_nth(nth,cell,z,tc_v(0)));
    if (!tc_ctx(5,vars)) mg_resource_error();
    cell=index_pair(cons,tc_v(0),tc_v(1));
    Term i=tc_v(2), next=tc_v(3), v=tc_v(4);
    mg->R_NTH_NEXT[k]=index_rule(cell,index_nth(nth,tc_v(1),i,v),index_pair(succ,i,next),
                                index_nth(nth,cell,next,v));
  }
}

static Occ index_fire(int rule,Term query,const Occ *keep) {
  Occ input=query ? tc_post(SPACE_QUERY,query) : 0;
  if (query && !input) mg_resource_error();
  TcPreparedStep step={.rule=rule,.take=query ? &input : NULL,.keep=keep};
  TcAdmissionReceipt receipt;
  if (!tc_commit_prepared(&step,&receipt)) return 0;
  ++mg->stat_total_tc_fires;
  return receipt.out;
}

static Occ prove_successor(uint32_t n) {
  Term num=mk_int(n);
  Occ prior=op_cache_get_occ(OP_INDEX_SUCC,num,0,0,NULL);
  if (prior) return prior;
  Occ out;
  if (!n) out=index_fire(mg->R_SUCC[0],0,NULL);
  else {
    prior=prove_successor((n-1)/2);
    out=prior ? index_fire(mg->R_SUCC[(n&1) ? 1 : 2],0,&prior) : 0;
  }
  if (out) op_cache_put_occ(OP_INDEX_SUCC,num,0,0,num,out);
  return out;
}

static Occ prove_lt(uint32_t a,uint32_t b) {
  if (!b) return 0;
  Term left=mk_int(a), right=mk_int(b);
  Occ prior=op_cache_get_occ(OP_INDEX_LT,left,right,0,NULL);
  if (prior) return prior;
  int r=(b-1)%2;
  Occ out=0;
  if (!a) {
    prior=prove_successor((b-1)/2);
    if (prior) out=index_fire(mg->R_LT_ZERO[r],0,&prior);
  } else {
    int l=(a-1)%2;
    uint32_t x=(a-1)/2,y=(b-1)/2;
    if (x==y) {
      if (!l && r) {
        prior=prove_successor(a);
        if (prior) out=index_fire(mg->R_LT_ADJ,0,&prior);
      }
    } else {
      prior=prove_lt(x,y);
      if (prior) out=index_fire(mg->R_LT_LIFT[l][r],0,&prior);
    }
  }
  if (out) op_cache_put_occ(OP_INDEX_LT,left,right,0,left,out);
  return out;
}

static Occ prove_nth(bool hypotheses,Term list,uint32_t index,Term *value) {
  int k=hypotheses ? 1 : 0;
  uint8_t op=hypotheses ? OP_INDEX_TML : OP_INDEX_TPL;
  int cons=hypotheses ? mg->C_TMLC : mg->C_TPLC;
  Term *path=NULL;
  size_t depth=0,cap=0;
  uint32_t i=index;
  Occ out=0;
  *value=0;
  for (;;) {
    out=op_cache_get_occ(op,list,0,i,value);
    if (out) break;
    uint8_t kind; uint32_t head; int arity; const Term *a;
    tc_node(list,&kind,&head,&arity,&a);
    if (kind!=K_APP || (int)head!=cons || arity!=2) break;
    if (!i) {
      out=index_fire(mg->R_NTH_ZERO[k],list,NULL);
      if (out) {
        tc_node(tc_term(out),&kind,&head,&arity,&a);
        *value=a[2];
        op_cache_put_occ(op,list,0,0,*value,out);
      }
      break;
    }
    if (depth==cap) {
      if (cap>SIZE_MAX/(2*sizeof *path)) mg_resource_error();
      cap=cap ? cap*2 : 16;
      path=mg_realloc(path,cap*sizeof *path);
    }
    path[depth++]=list; list=a[1]; --i;
  }
  while (out && depth) {
    Occ next=prove_successor(i);
    list=path[--depth]; ++i;
    Occ keep[]={out,next};
    out=next ? index_fire(mg->R_NTH_NEXT[k],list,keep) : 0;
    if (out) op_cache_put_occ(op,list,0,i,*value,out);
  }
  mg_free(path);
  if (!out) *value=0;
  return out;
}

static bool check_index_rules(void) {
  int ids[14], registered=-1;
  if (tc_space_publishers(SPACE_INDEX,ids,14)!=14 ||
      tc_space_publishers(SPACE_HANDLES,&registered,1)!=1 || registered!=mg->R_SUB_BIRTH ||
      tc_space_import_heads(SPACE_HELPER,NULL,0)!=7 || tc_space_import_heads(SPACE_INDEX,NULL,0)!=-1)
    return false;
  for (unsigned i=0;i<14;++i) if (tc_rule_barred(ids[i])) return false;

  /* A true statement remains unavailable from a direct post, a wrong owner,
     or a constructor outside that owner's declared input vocabulary. */
  Term truth=index_pair(mg->C_HELPER_LT,mk_int(0),mk_int(1));
  Term refl=index_pair(mg->C_HELPER_CONV,mk_tm_db(0),mk_tm_db(0));
  if (tc_post(SPACE_INDEX,truth) || tc_post(SPACE_HELPER,refl) ||
      tc_import_fact(SPACE_HELPER,&mg->C_TM_TAP,refl) ||
      tc_import_fact(SPACE_HELPER,&mg->C_SUB_AUTH,truth) ||
      tc_import_fact(SPACE_INDEX,&mg->C_SUB_AUTH,truth)) return false;
  for (uint32_t x=0;x<32;++x) for (uint32_t y=0;y<32;++y) {
    Occ row=prove_lt(x,y);
    if ((row!=0)!=(x<y)) return false;
    if (row && (tc_occ_space(row)!=tc_space_term(SPACE_INDEX) ||
                tc_term(row)!=index_pair(mg->C_HELPER_LT,mk_int(x),mk_int(y)))) return false;
  }
  const uint32_t sparse[]={UINT32_C(1)<<30,UINT32_MAX-1,UINT32_MAX};
  for (unsigned i=0;i<3;++i) for (unsigned j=0;j<3;++j) {
    if ((prove_lt(sparse[i],sparse[j])!=0)!=(sparse[i]<sparse[j])) return false;
    if (int_val(mk_int(sparse[i]))!=sparse[i]) return false;
  }
  const uint32_t carry[]={0,1,2,6,14,30,62,126,UINT32_MAX-1};
  for (unsigned i=0;i<sizeof carry/sizeof *carry;++i) {
    Occ row=prove_successor(carry[i]);
    if (!row || tc_term(row)!=index_pair(mg->C_SUCCESSOR,mk_int(carry[i]),mk_int(carry[i]+1))) return false;
  }
  for (int k=0;k<2;++k) {
    Term list=k ? mg->T_TMLN : mg->T_TPLN;
    Term elems[9];
    for (unsigned j=9;j>0;--j) {
      elems[j-1]=k ? mk_tm_db((j-1)%5) : mk_tp_var((j-1)%5);
      list=k ? mk_tmlc(elems[j-1],list) : mk_tplc(elems[j-1],list);
    }
    int nth=k ? mg->C_HELPER_TML_LOOKUP : mg->C_HELPER_TPL_LOOKUP;
    Term value;
    for (uint32_t i=0;i<9;++i) {
      Occ row=prove_nth(k!=0,list,i,&value);
      if (!row || value!=elems[i] || tc_occ_space(row)!=tc_space_term(SPACE_INDEX) ||
          tc_term(row)!=index_nth(nth,list,mk_int(i),elems[i])) return false;
    }
    if (prove_nth(k!=0,list,9,&value) || prove_nth(k!=0,list,UINT32_MAX,&value)) return false;
  }
  return true;
}
