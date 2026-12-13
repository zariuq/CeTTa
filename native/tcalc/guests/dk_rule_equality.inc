/* Finite congruence closure for a rewrite rule's own typing obligations.
 * Equality of two applications implies equality of their arguments only
 * when their heads denote the same static or declared injective symbol. */
typedef struct {
  Term term;
  size_t parent, fun, arg;
  uint32_t head, arity;
} DkEquationNode;

typedef struct {
  DkEquationNode *nodes;
  size_t count, capacity;
} DkEquationGraph;

static uint32_t dk_constant_head(Term term, uint32_t *arity) {
  uint8_t kind; uint32_t head; int n; const Term *a;
  *arity=0;
  while (term) {
    tc_node(term,&kind,&head,&n,&a);
    if ((int)head==dk->C_TM_CONST) return meta_of(term)->uval;
    if ((int)head!=dk->C_TM_AP) break;
    ++*arity;
    term=a[0];
  }
  return 0;
}

static size_t dk_equation_term(DkEquationGraph *g, Term t) {
  dk_stack_room();
  t=dk_whnf(t);
  for (size_t i=0;i<g->count;++i) if (g->nodes[i].term==t) return i;
  if (g->count==g->capacity) {
    if (g->capacity>SIZE_MAX/2/sizeof *g->nodes) stop_without_verdict("equation graph");
    g->capacity=g->capacity ? 2*g->capacity : 16;
    g->nodes=dk_resize(g->nodes,g->capacity*sizeof *g->nodes,"equation graph");
  }
  /* A rewrite can unfold to a constructor containing the original redex.
   * Register the head before its children, retaining a finite term graph. */
  size_t i=g->count++;
  g->nodes[i]=(DkEquationNode){.term=t,.fun=SIZE_MAX,.arg=SIZE_MAX,.parent=i};
  if (!dk_tick()) return i;
  uint8_t kind; uint32_t head; int n; const Term *a;
  tc_node(t,&kind,&head,&n,&a);
  if ((int)head==dk->C_TM_AP) {
    Term left=a[0],right=a[1];
    size_t f=dk_equation_term(g,left), u=dk_equation_term(g,right);
    uint32_t arity;
    uint32_t symbol=dk_constant_head(t,&arity);
    g->nodes[i].fun=f; g->nodes[i].arg=u;
    g->nodes[i].head=symbol; g->nodes[i].arity=arity;
  }
  return i;
}

static size_t dk_equation_class(DkEquationGraph *g, size_t i) {
  while (g->nodes[i].parent!=i) {
    g->nodes[i].parent=g->nodes[g->nodes[i].parent].parent;
    i=g->nodes[i].parent;
  }
  return i;
}

static bool dk_equate(DkEquationGraph *g, size_t i, size_t j) {
  i=dk_equation_class(g,i); j=dk_equation_class(g,j);
  if (i==j) return false;
  g->nodes[j].parent=i;
  return true;
}

static uint64_t tm_pvar_mask(Term term);

static bool dk_bind_pattern(Term *bindings, uint32_t var, Term value) {
  value=tm_subst_pvars(value,bindings,0);
  if (meta_of(value)->fv || (tm_pvar_mask(value) & (UINT64_C(1)<<var))) return false;
  Term bind[MAX_RULE_PVARS]={0};
  bind[var]=value;
  for (size_t i=0;i<MAX_RULE_PVARS;++i)
    if (bindings[i]) bindings[i]=tm_subst_pvars(bindings[i],bind,0);
  bindings[var]=value;
  return true;
}

/* Substituting an equation already derived for a variable can expose a
 * reduction absent from the finite graph, e.g. plus n m when n = zero.
 * These bindings come only from the scoped equality classes. */
static bool dk_conv_after_forced_bindings(DkEquationGraph *g, Term left, Term right) {
  Term forced[MAX_RULE_PVARS]={0};
  bool any=false;
  for (size_t i=0;i<g->count && !dk->g_exhausted;++i) {
    uint8_t kind; uint32_t head; int arity; const Term *args;
    tc_node(g->nodes[i].term,&kind,&head,&arity,&args);
    if ((int)head!=dk->C_TM_PVAR) continue;
    uint32_t v=meta_of(g->nodes[i].term)->uval;
    for (size_t j=0;j<g->count && dk_tick();++j) {
      if (i==j || dk_equation_class(g,i)!=dk_equation_class(g,j)) continue;
      Term candidate=g->nodes[j].term;
      tc_node(candidate,&kind,&head,&arity,&args);
      if ((int)head==dk->C_TM_PVAR && meta_of(candidate)->uval>=v) continue;
      if (dk_bind_pattern(forced,v,candidate)) { any=true; break; }
    }
  }
  return !dk->g_exhausted && any && dk_conv(tm_subst_pvars(left,forced,0),tm_subst_pvars(right,forced,0));
}

static bool dk_conditional_conv(Term ctx, Term left, Term right) {
  if (ctx==dk->T_CTX_NIL || dk->g_exhausted) return false;
  uint8_t kind; uint32_t head; int n; const Term *a;
  /* Only closed obligations are introduced. They lift unchanged across
   * intervening ordinary binders; no equation containing a loose index is
   * extracted out of a binder. */
  for (;;) {
    tc_node(ctx,&kind,&head,&n,&a);
    if ((int)head!=dk->C_CTX_CONS) break;
    ctx=a[1];
  }
  if ((int)head!=dk->C_CTX_EQUAL) return false;
  Term chain=ctx;
  do {
    if ((left==a[1] && right==a[2]) || (left==a[2] && right==a[1])) return true;
    chain=a[0];
    tc_node(chain,&kind,&head,&n,&a);
  } while ((int)head==dk->C_CTX_EQUAL);
  DkEquationGraph g={0};
  size_t l=dk_equation_term(&g,left), r=dk_equation_term(&g,right);
  tc_node(ctx,&kind,&head,&n,&a);
  while ((int)head==dk->C_CTX_EQUAL && !dk->g_exhausted) {
    Term outer=a[0],x=a[1],y=a[2];
    size_t i=dk_equation_term(&g,x), j=dk_equation_term(&g,y);
    dk_equate(&g,i,j);
    tc_node(outer,&kind,&head,&n,&a);
  }
  for (size_t i=0;i<g.count && !dk->g_exhausted;++i)
    for (size_t j=0;j<i && !dk->g_exhausted;++j)
      if (dk_conv(g.nodes[i].term,g.nodes[j].term)) dk_equate(&g,i,j);

  bool changed=true;
  while (changed && !dk->g_exhausted && dk_equation_class(&g,l)!=dk_equation_class(&g,r)) {
    changed=false;
    for (size_t i=0;i<g.count && !dk->g_exhausted;++i) {
      DkEquationNode p=g.nodes[i];
      if (p.fun==SIZE_MAX) continue;
      for (size_t j=0;j<i && dk_tick();++j) {
        DkEquationNode q=g.nodes[j];
        if (q.fun==SIZE_MAX) continue;
        if (dk_equation_class(&g,i)!=dk_equation_class(&g,j)) {
          if (dk_equation_class(&g,p.fun)==dk_equation_class(&g,q.fun) &&
              dk_equation_class(&g,p.arg)==dk_equation_class(&g,q.arg)) changed |= dk_equate(&g,i,j);
        } else if (p.head && p.head==q.head && p.arity==q.arity) {
          DkDeclKind role=dk->syms[p.head].kind;
          if ((role==DK_STATIC && !dk->g_allow_static_rules) || role==DK_INJECTIVE) {
            changed |= dk_equate(&g,p.fun,q.fun);
            changed |= dk_equate(&g,p.arg,q.arg);
          }
        }
      }
    }
  }
  bool result=!dk->g_exhausted && (dk_equation_class(&g,l)==dk_equation_class(&g,r) ||
                                   dk_conv_after_forced_bindings(&g,left,right));
  dk_release(g.nodes);
  return result;
}
