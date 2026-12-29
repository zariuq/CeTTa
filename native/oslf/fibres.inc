/* Read the requested closed index backwards through the constructor
 * result. For example, Cons(A,n,x,xs) can inhabit Vec(A,Succ n) only
 * with the A and n already fixed. A repeated port must denote one value.
 * Conversions can destroy injectivity. In that case the same calculation
 * may find a member, but cannot certify that it found every member. */
static Truth match_index(Graph *g, const IndexType *p, Node *value, Node **chosen) {
    if (!g->remaining) return OPEN;
    --g->remaining;
    if (p->form==INDEX_PORT) {
        if (chosen[p->position]) return term_equality(g,chosen[p->position],value);
        chosen[p->position]=value;
        return YES;
    }
    if (p->form!=INDEX_HEAD) return OPEN;
    if (!value->head || !same(p->name,value->head->name) || p->count!=value->n) return NO;
    Truth v=YES;
    for (size_t j=0;j<p->count && v!=NO;++j)
        v=both(v,match_index(g,p->args[j],value->parts[j],chosen));
    return v;
}

static Node *index_witness(Graph *g, const IndexType *type, Node **actual) {
    if (!g->remaining) return NULL;
    --g->remaining;
    if (type->form==INDEX_PORT) return actual[type->position];
    if (type->form!=INDEX_HEAD) return NULL;
    Constructor *head=constructor(&g->o->guest,type->name);
    if (!head || head->arity!=type->count || head->element) return NULL;
    Node **args=ce_alloc(&g->arena,type->count*sizeof(*args));
    for (size_t i=0;i<type->count;++i)
        if (!(args[i]=index_witness(g,type->args[i],actual))) return NULL;
    return application(g,head,args,type->count);
}

typedef struct {
    Constructor *head;
    Node **chosen, **actual;
    const char **values;
    Scope *scope;
} Fibre;

static bool fibre_product(Graph *g, Fibre *f, size_t i) {
    if (!g->remaining || i>1024) return false;
    --g->remaining;
    Constructor *head=f->head;
    if (i==head->arity) {
        Node **args=ce_alloc(&g->arena,i*sizeof(*args));
        if (i) memcpy(args,f->actual,i*sizeof(*args));
        Node *value=application(g,head,args,i);
        return same(f->scope->sort,value->sort);
    }
    Slot slot=gslt_instance_slot(&g->arena,&g->o->guest,head->args[i],f->values,NULL);
    slot.sort=object_sort(g,slot.sort);
    if (slot.levels) return false;
    if (f->chosen[i]) {
        Node *x=f->chosen[i];
        if (!same(x->sort,slot.sort)) return false;
        f->actual[i]=x;
        f->values[i]=x->text;
        return fibre_product(g,f,i+1);
    }
    /* Ensure that an inner family has its own typed code, including
     * those reached only after substituting an outer index. */
    if (slot.sort[0]=='(' && !index_witness(g,slot.type,f->actual)) return false;
    bool complete=enumerate(g,slot.sort,f->scope);
    for (Node *x=g->nodes;x && g->remaining;x=x->next) {
        if (x->open || !same(x->sort,slot.sort)) continue;
        f->actual[i]=x;
        f->values[i]=x->text;
        if (!fibre_product(g,f,i+1)) complete=false;
    }
    return complete && g->remaining;
}

static Node *sort_code(Graph *g, const char *sort) {
    if (sort[0]!='(') {
        Constructor *c=constructor(&g->o->guest,sort);
        if (!gslt_sort_head(c) || c->arity) return NULL;
        return application(g,c,NULL,0);
    }
    for (Node *n=g->nodes;n;n=n->next)
        if (gslt_sort_head(n->head) && same(n->text,sort)) return n;
    return NULL;
}

/* Closed constant functions and the identity have immediate formation
 * witnesses. Other open bodies may exist, so finding these candidates
 * never turns a universal over function space into a finite test. */
static void arrow_witnesses(Graph *g, const char *sort, Slot slot, Scope *scope) {
    if (slot.levels!=1 || slot.variadic || !g->remaining) return;
    const char *domain=slot.domains[0], *result=slot.sort;
    if (same(domain,result)) {
        --g->remaining;
        Node *variable=intern(g,(Node){.text="^0",.bound=true,.open=1,.sort=domain});
        abstraction(g,sort,variable);
    }
    enumerate(g,result,scope);
    for (Node *x=g->nodes;x && g->remaining;x=x->next) {
        if (x->open || !same(x->sort,result)) continue;
        --g->remaining;
        abstraction(g,sort,x);
    }
}

static bool fibre_members(Graph *g, Constructor *c, Scope *scope) {
    const char *sort=scope->sort;
    const IndexType *result=c->telescope->result;
    bool nominal=result->form==INDEX_HEAD && !result->count;
    if (nominal && !same(result->name,sort)) return true;
    if (!nominal && result->form==INDEX_HEAD && *sort!='(') return true;
    Theory *t=&g->o->guest;
    Fibre f={.head=c,.scope=scope,.chosen=ce_alloc(&g->arena,c->arity*sizeof(Node *)),
             .actual=ce_alloc(&g->arena,c->arity*sizeof(Node *)),
             .values=ce_alloc(&g->arena,c->arity*sizeof(const char *))};
    bool exact=true;
    if (!nominal) {
        Node *code=sort_code(g,sort);
        if (!code) return false;
        exact=!t->nequations && !t->laws && !t->collections;
        Truth matched=match_index(g,result,code,f.chosen);
        if (matched!=YES) return exact && matched==NO;
    }
    return fibre_product(g,&f,0) && exact;
}
