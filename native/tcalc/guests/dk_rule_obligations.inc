/* Reference rule R_oblig: if F U is a subterm of a typable pattern and
 * both spines are constant-headed, U's independently inferred type must be
 * convertible to the domain of F. The original LHS and the obligation stay
 * in every scoped admission receipt. */
static void init_pattern_obligations(void) {
  Binder t={(uint16_t)dk->S_TM,0,0}, c={(uint16_t)dk->S_CTX,0,0}, name={(uint16_t)dk->S_NAME,0,0};
  dk->C_CTX_PATTERN=tc_con(dk->S_CTX,0,1,&t);
  dk->C_CTX_EQUAL=tc_con(dk->S_CTX,0,3,(Binder[]){c,t,t});
  dk->C_PATTERN_SCOPE=tc_con(dk->S_SIG,0,2,(Binder[]){c,t});
  dk->C_SUBPATTERN=tc_con(dk->S_SIG,0,2,(Binder[]){t,t});
  dk->C_CONST_HEAD=tc_con(dk->S_HELPER,0,1,&t);
  tc_ctx(1,&t);
  Term lhs=tc_v(0);
  Term scope=tc_app(dk->C_CTX_PATTERN,&lhs);
  Rule start={.fresh=-1,.inputs=1,.make={tc_app(dk->C_PATTERN_SCOPE,(Term[]){scope,lhs}),SPACE_SIG}};
  dk->R_SCOPE_START=tc_rule(&start);
  start.make.t=tc_app(dk->C_SUBPATTERN,(Term[]){lhs,lhs});
  dk->R_SUB_START=tc_rule(&start);

  tc_ctx(3,(Binder[]){t,t,t});
  lhs=tc_v(0);
  Term f=tc_v(1),u=tc_v(2);
  Term app=tc_app(dk->C_TM_AP,(Term[]){f,u});
  Rule sub={.fresh=-1,.nkeep=1,
    .keep={{tc_app(dk->C_SUBPATTERN,(Term[]){lhs,app}),SPACE_SIG}},
    .make={tc_app(dk->C_SUBPATTERN,(Term[]){lhs,f}),SPACE_SIG}};
  dk->R_SUB_FUN=tc_rule(&sub);
  sub.make.t=tc_app(dk->C_SUBPATTERN,(Term[]){lhs,u});
  dk->R_SUB_ARG=tc_rule(&sub);

  /* A marked subterm supplies the operands. Only these two rules can establish
   * that its left spine reaches a constant. The conclusion depends on the
   * term alone and can be cited from another pattern. */
  tc_ctx(2,(Binder[]){t,name});
  lhs=tc_v(0);
  Term const_name=tc_v(1);
  Term constant=tc_app(dk->C_TM_CONST,&const_name);
  Rule head_const={.fresh=-1,.nkeep=1,
    .keep={{tc_app(dk->C_SUBPATTERN,(Term[]){lhs,constant}),SPACE_SIG}},
    .make={tc_app(dk->C_CONST_HEAD,&constant),SPACE_HEAD}};
  dk->R_HEAD_CONST=tc_rule(&head_const);
  tc_ctx(3,(Binder[]){t,t,t});
  lhs=tc_v(0); f=tc_v(1); u=tc_v(2);
  app=tc_app(dk->C_TM_AP,(Term[]){f,u});
  Rule head_app={.fresh=-1,.nkeep=2,
    .keep={{tc_app(dk->C_SUBPATTERN,(Term[]){lhs,app}),SPACE_SIG},
           {tc_app(dk->C_CONST_HEAD,&f),SPACE_HEAD}},
    .make={tc_app(dk->C_CONST_HEAD,&app),SPACE_HEAD}};
  dk->R_HEAD_APP=tc_rule(&head_app);
  tc_protect(SPACE_HEAD);
  if (!tc_publishers(SPACE_HEAD,(int[]){dk->R_HEAD_CONST,dk->R_HEAD_APP},2))
    stop_without_verdict("constant-head producer registration");

  tc_ctx(7,(Binder[]){c,t,t,t,t,t,t});
  Term ctx=tc_v(0); lhs=tc_v(1); f=tc_v(2); u=tc_v(3);
  Term want=tc_v(4),cod=tc_v(5),have=tc_v(6);
  app=tc_app(dk->C_TM_AP,(Term[]){f,u});
  Term pi=tc_app(dk->C_TM_PI,(Term[]){want,cod});
  scope=tc_app(dk->C_CTX_EQUAL,(Term[]){ctx,have,want});
  Rule obligation={.fresh=-1,.nkeep=6,
    .keep={{tc_app(dk->C_PATTERN_SCOPE,(Term[]){ctx,lhs}),SPACE_SIG},
           {tc_app(dk->C_SUBPATTERN,(Term[]){lhs,app}),SPACE_SIG},
           {tc_app(dk->C_TYPED,(Term[]){ctx,f,pi}),SPACE_THM},
           {tc_app(dk->C_TYPED,(Term[]){ctx,u,have}),SPACE_THM},
           {tc_app(dk->C_CONST_HEAD,&f),SPACE_HEAD},{tc_app(dk->C_CONST_HEAD,&u),SPACE_HEAD}},
    .make={tc_app(dk->C_PATTERN_SCOPE,(Term[]){scope,lhs}),SPACE_SIG}};
  dk->R_SCOPE_OBLIGATION=tc_rule(&obligation);

  tc_ctx(5,(Binder[]){c,name,t,t,t});
  ctx=tc_v(0); Term symbol=tc_v(1); lhs=tc_v(2); Term rhs=tc_v(3),tp=tc_v(4);
  Term right=tc_app(dk->C_TYPED,(Term[]){ctx,rhs,tp});
  Rule admit={.fresh=-1,.nkeep=4,
    .keep={{tc_app(dk->C_TYPED,(Term[]){ctx,lhs,tp}),SPACE_THM},{right,SPACE_THM},
           {tc_app(dk->C_DEFINABLE,&symbol),SPACE_SIG},
           {tc_app(dk->C_PATTERN_SCOPE,(Term[]){ctx,lhs}),SPACE_SIG}},
    .make={right,SPACE_THM}};
  dk->R_SCOPED_ADMIT=tc_rule(&admit);
}

static Occ dk_head_evidence(Term lhs, Term term, Occ sub) {
  dk_stack_room();
  Occ known=meta_of(term)->head_evidence;
  if (known) return known;
  uint8_t kind; uint32_t head; int n; const Term *a;
  tc_node(term,&kind,&head,&n,&a);
  Occ issued=0;
  if (kind==K_APP && (int)head==dk->C_TM_CONST) {
    issued=commit_dk_step(dk->R_HEAD_CONST,&sub,(Term[]){lhs,a[0]});
  } else if (kind==K_APP && (int)head==dk->C_TM_AP) {
    Term f=a[0], u=a[1], inst[]={lhs,f,u};
    Occ child=commit_dk_step(dk->R_SUB_FUN,&sub,inst);
    if (!child) return 0;
    Occ premise=dk_head_evidence(lhs,f,child);
    if (premise) issued=commit_dk_step(dk->R_HEAD_APP,(Occ[]){sub,premise},inst);
  }
  if (issued) meta_of(term)->head_evidence=issued;
  return issued;
}

static bool dk_named_pattern(Term term) {
  dk_stack_room();
  if (!meta_of(term)->has_pvar) return true;
  uint8_t kind; uint32_t head; int n; const Term *a;
  tc_node(term,&kind,&head,&n,&a);
  if ((int)head==dk->C_TM_JOKER) return false;
  if ((int)head==dk->C_TM_AP || (int)head==dk->C_TM_LAM || (int)head==dk->C_TM_PI) {
    Term left=a[0],right=a[1];
    return dk_named_pattern(left) && dk_named_pattern(right);
  }
  return true;
}

static bool dk_collect_obligations(Term lhs, Term term, Occ sub, Term *types, Term *ctx, Occ *scope) {
  dk_stack_room();
  if (!dk_tick()) return false;
  uint8_t kind; uint32_t head; int n; const Term *a;
  tc_node(term,&kind,&head,&n,&a);
  if ((int)head!=dk->C_TM_AP) return true;
  Term f=a[0], u=a[1];
  Term args[]={lhs,f,u};
  Occ left=commit_dk_step(dk->R_SUB_FUN,&sub,args);
  Occ right=commit_dk_step(dk->R_SUB_ARG,&sub,args);
  if (!left || !right || !dk_collect_obligations(lhs,f,left,types,ctx,scope) ||
      !dk_collect_obligations(lhs,u,right,types,ctx,scope)) return false;
  uint32_t arity;
  if (!dk_constant_head(f,&arity) || !dk_constant_head(u,&arity)) return true;
  Term function_type=0, have=0;
  Occ fn=dk_infer(*ctx,f,types,&function_type);
  if (!fn) return !dk->g_exhausted;
  Term normal=dk_whnf(function_type);
  tc_node(normal,&kind,&head,&n,&a);
  if ((int)head!=dk->C_TM_PI) return !dk->g_exhausted;
  Term want=a[0], cod=a[1];
  Occ arg=dk_infer(*ctx,u,types,&have);
  if (!arg) return !dk->g_exhausted;
  if (meta_of(have)->fv || meta_of(want)->fv || dk_conv(have,want) || dk_conditional_conv(*ctx,have,want))
    return !dk->g_exhausted;
  fn=dk_conv_step(*ctx,f,fn,function_type,normal);
  if (!fn || dk->g_exhausted) return false;
  Occ cf=dk_head_evidence(lhs,f,left);
  Occ cu=dk_head_evidence(lhs,u,right);
  if (!cf || !cu) return false;
  Occ justified=commit_dk_step(dk->R_SCOPE_OBLIGATION,(Occ[]){*scope,sub,fn,arg,cf,cu},
                               (Term[]){*ctx,lhs,f,u,want,cod,have});
  if (!justified) return false;
  *ctx=tc_app(dk->C_CTX_EQUAL,(Term[]){*ctx,have,want});
  *scope=justified;
  return true;
}

/* The ordinary checker also requires a typable left side. Construct one
 * simultaneous solution to its obligations for that check. The solution is
 * never used to prove an equation, type the RHS, or specialize the matcher. */
static bool dk_witness_unify(Term a, Term b, Term *solution) {
  dk_stack_room();
  if (!dk_tick()) return false;
  a=dk_whnf(tm_subst_pvars(a,solution,0));
  b=dk_whnf(tm_subst_pvars(b,solution,0));
  if (dk_conv(a,b)) return !dk->g_exhausted;
  uint8_t kind; uint32_t ah,bh; int n; const Term *aa,*ba;
  tc_node(a,&kind,&ah,&n,&aa);
  tc_node(b,&kind,&bh,&n,&ba);
  if ((int)ah==dk->C_TM_PVAR || (int)bh==dk->C_TM_PVAR) {
    Term variable=(int)ah==dk->C_TM_PVAR ? a : b;
    Term value=variable==a ? b : a;
    uint32_t id=meta_of(variable)->uval;
    return dk_bind_pattern(solution,id,value);
  }
  if ((int)ah!=dk->C_TM_AP || (int)bh!=dk->C_TM_AP) return false;
  Term f=aa[0],x=aa[1],g=ba[0],y=ba[1];
  return dk_witness_unify(f,g,solution) && dk_witness_unify(x,y,solution);
}

static bool dk_pattern_has_instance(Term ctx, Term lhs, const Term *types, uint32_t count) {
  Term solution[MAX_RULE_PVARS]={0};
  uint8_t kind; uint32_t head; int n; const Term *a;
  for (;;) {
    tc_node(ctx,&kind,&head,&n,&a);
    if ((int)head!=dk->C_CTX_EQUAL) break;
    Term outer=a[0],have=a[1],want=a[2];
    if (!dk_witness_unify(have,want,solution)) return false;
    ctx=outer;
  }
  Term specialized[2*MAX_RULE_PVARS]={0};
  for (uint32_t i=0;i<count;++i) specialized[i]=tm_subst_pvars(types[i],solution,0);
  Term instance=tm_subst_pvars(lhs,solution,0),type=0;
  return !dk->g_exhausted && dk_infer(dk->T_CTX_NIL,instance,specialized,&type)!=0;
}
