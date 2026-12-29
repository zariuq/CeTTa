/* Structural projection licensed by the individual equations found in
 * the guest. The operands of a restriction remain native binders. */
static Node *application(Graph *, Constructor *, Node **, size_t);

static Node *abstraction(Graph *g, const char *type, Node *body) {
    Node **parts=ce_alloc(&g->arena,sizeof(*parts));
    parts[0]=body;
    if (body->parameter) {
        Node *n=ce_alloc(&g->arena,sizeof(*n));
        *n=(Node){.lambda=true,.parameter=body->parameter,.n=1,.parts=parts,
                  .open=body->open?body->open-1:0,.sort=type};
        return n;
    }
    return intern(g,(Node){.text=ce_format(&g->arena,"(lam %s)",body->text),.lambda=true,.n=1,
        .parts=parts,.open=body->open ? body->open-1 : 0,.sort=type});
}

/* The block stores the number of lambdas in this argument group. It
 * introduces no extra variable of its own. In particular a zero-width
 * block is still present and distinct from its body. */
static Node *binder_block(Graph *g, const char *type, size_t width, Node *body) {
    Node **parts=ce_alloc(&g->arena,sizeof(*parts));
    parts[0]=body;
    Node value={.group=true,.lambda=true,.parameter=body->parameter,.index=width,
                .parts=parts,.n=1,.open=body->open,.sort=type};
    if (body->parameter) {
        Node *term=ce_alloc(&g->arena,sizeof(*term));
        *term=value;
        return term;
    }
    value.text=ce_format(&g->arena,"(@bind %zu %s)",width,body->text);
    return intern(g,value);
}

static Node *reclose(Graph *g, Node *shell, Node *body) {
    return shell->group?binder_block(g,shell->sort,shell->index,body):abstraction(g,shell->sort,body);
}

static bool uses_index(Node *n, size_t level) {
    if (n->open<=level) return false;
    if (n->bound) return n->index==level;
    for (size_t i=0;i<n->n;++i) if (uses_index(n->parts[i],level+(n->lambda && !n->group))) return true;
    return false;
}

/* Insert a fresh name, or remove a name known absent. */
static Node *shift(Graph *g, Node *n, size_t level, bool up) {
    if (n->open<=level) return n;
    if (n->bound) {
        size_t k=up?n->index+1:n->index-1;
        return intern(g,(Node){.text=ce_format(&g->arena,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=n->sort});
    }
    if (n->lambda) return reclose(g,n,shift(g,n->parts[0],level+!n->group,up));
    Node **pieces=ce_alloc(&g->arena,n->n*sizeof(*pieces));
    for (size_t i=0;i<n->n;++i) pieces[i]=shift(g,n->parts[i],level,up);
    return application(g,n->head,pieces,n->n);
}

static Node *scope_node(Graph *g, const char *type, Node *body) {
    Node **parts=ce_alloc(&g->arena,sizeof(*parts));
    parts[0]=abstraction(g,type,body);
    return raw_application(g,g->o->guest.restriction,parts,1);
}

/* Exchange acts on a block of adjacent restrictions. The cutoff follows
 * every abstraction, including ones whose domain differs from the block. */
static Node *permute_block(Graph *g, Node *n, const size_t *perm, size_t count, size_t cutoff) {
    if (n->open<=cutoff || g->incomplete) return n;
    if (!g->canonical) { g->incomplete=true; return n; }
    --g->canonical;
    if (n->bound) {
        size_t rel=n->index-cutoff;
        if (rel>=count || perm[rel]==rel) return n;
        size_t k=cutoff+perm[rel];
        return intern(g,(Node){.text=ce_format(&g->arena,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=n->sort});
    }
    if (n->lambda) {
        Node *p=permute_block(g,n->parts[0],perm,count,cutoff+!n->group);
        return g->incomplete ? n : reclose(g,n,p);
    }
    Node **xs=ce_alloc(&g->arena,n->n*sizeof(*xs));
    for (size_t i=0;i<n->n;++i) xs[i]=permute_block(g,n->parts[i],perm,count,cutoff);
    return g->incomplete ? n : application(g,n->head,xs,n->n);
}

static bool next_order(size_t *v, size_t n) {
    size_t i=n-1;
    while (i && v[i-1]>v[i]) --i;
    if (!i) return false;
    size_t j=n-1;
    while (v[i-1]>v[j]) --j;
    size_t tmp=v[i-1]; v[i-1]=v[j]; v[j]=tmp;
    for (j=n-1;i<j;++i,--j) {
        tmp=v[i]; v[i]=v[j]; v[j]=tmp;
    }
    return true;
}

static int spelling_order(const void *p, const void *q) {
    return strcmp(*(const char *const *)p,*(const char *const *)q);
}

/* Mark the occurrences of one private name and hide the identities of
 * all other indices. Re-sort each bag after marking. This invariant
 * partitions a block before the permutation search. Equality of marks
 * never identifies two names. */
static const char *pointed(Graph *g, CeArena *a, Node *n, size_t index) {
    if (!n->open || g->incomplete) return n->text;
    if (!g->canonical) { g->incomplete=true; return n->text; }
    --g->canonical;
    if (n->bound) return n->index==index ? "^+" : "^_";
    const char *head=n->group?ce_format(a,"@bind %zu",n->index):n->lambda?"lam":quote(a,n->head->name);
    const char **parts=ce_alloc(a,n->n*sizeof(*parts));
    size_t bytes=strlen(head)+3;
    for (size_t j=0;j<n->n;++j) {
        parts[j]=pointed(g,a,n->parts[j],index+(n->lambda && !n->group));
        bytes+=strlen(parts[j])+1;
    }
    if (n->head && n->head->element && n->head->kind!=VECTOR) qsort(parts,n->n,sizeof(*parts),spelling_order);
    char *text=ce_alloc(a,bytes);
    *text='(';
    char *end=stpcpy(text+1,head);
    for (size_t j=0;j<n->n;++j) {
        *end++=' ';
        end=stpcpy(end,parts[j]);
    }
    *end++=')';
    *end=0;
    return text;
}

typedef struct { const char *mark; size_t index; } Mark;

static int mark_order(const void *x, const void *y) {
    const Mark *a=x, *b=y;
    int c=strcmp(a->mark,b->mark);
    return c ? c : (a->index>b->index)-(a->index<b->index);
}

/* Swapping one fixed member of a class with each of its peers generates
 * the whole symmetric group. Skip this class only after checking those
 * swaps against the actual term. */
static bool symmetric(Graph *g, Node *body, size_t *perm, size_t k, Mark *group, size_t width) {
    size_t i=group[0].index;
    for (size_t j=1;j<width;++j) {
        size_t other=group[j].index;
        perm[i]=other; perm[other]=i;
        Node *swapped=permute_block(g,body,perm,k,0);
        perm[i]=i; perm[other]=other;
        if (swapped!=body || g->incomplete) return false;
    }
    return true;
}

static Node *canonical_block(Graph *g, Node *body, size_t k) {
    CeArena tmp={0};
    Mark *marks=ce_alloc(&tmp,k*sizeof(*marks));
    size_t *perm=ce_alloc(&tmp,k*sizeof(*perm)), *sequence=ce_alloc(&tmp,k*sizeof(*sequence));
    size_t *width=ce_alloc(&tmp,k*sizeof(*width));
    for (size_t i=0;i<k;++i) {
        perm[i]=i;
        marks[i]=(Mark){pointed(g,&tmp,body,i),i};
    }
    qsort(marks,k,sizeof(*marks),mark_order);
    for (size_t i=0;i<k;++i) sequence[i]=marks[i].index;
    for (size_t i=0;i<k && !g->incomplete;) {
        size_t end=i+1;
        while (end<k && same(marks[i].mark,marks[end].mark)) ++end;
        if (end>i+1 && !symmetric(g,body,perm,k,marks+i,end-i)) width[i]=end-i;
        i=end;
    }
    Node *best=NULL;
    while (!g->incomplete) {
        if (!g->canonical) { g->incomplete=true; break; }
        --g->canonical;
        bool identity=true;
        for (size_t i=0;i<k;++i) {
            perm[sequence[i]]=i;
            if (sequence[i]!=i) identity=false;
        }
        Node *candidate=identity ? body : permute_block(g,body,perm,k,0);
        if (!best || strcmp(candidate->text,best->text)<0) best=candidate;
        size_t j=0;
        for (;j<k;++j) if (width[j]) {
            if (next_order(sequence+j,width[j])) break;
            for (size_t p=j;p<j+width[j];++p) sequence[p]=marks[p].index;
        }
        if (j==k) break;
    }
    ce_arena_free(&tmp);
    return g->incomplete ? body : best;
}

static Node *restrict_name(Graph *g, const char *type, Node *body) {
    Theory *t=&g->o->guest;
    if (has_laws(t,RESTRICT_ZERO) && body->head && same(body->head->name,t->bag->unit)) return body;
    if (has_laws(t,RESTRICT_ZERO|EXTRUDE) && !uses_index(body,0)) return shift(g,body,0,false);
    if (body->head!=t->restriction || g->incomplete) return scope_node(g,type,body);
    if (!has_laws(t,EXCHANGE)) {
        /* Pulling two independent scopes across a bag may introduce
         * either order. Avoid inferring inequality from that spelling. */
        if (has_laws(t,EXTRUDE)) g->incomplete=true;
        return scope_node(g,type,body);
    }
    size_t k=1;
    while (body->head==t->restriction) { ++k; body=body->parts[0]->parts[0]; }
    Node *best=canonical_block(g,body,k);
    for (size_t i=0;i<k;++i) best=scope_node(g,type,best);
    return best;
}

static Node *unary(Graph *g, Constructor *c, Node *n) {
    Node **parts=ce_alloc(&g->arena,sizeof(*parts));
    parts[0]=n;
    return application(g,c,parts,1);
}

static Node *binary(Graph *g, Constructor *c, Node *x, Node *y) {
    Node **parts=ce_alloc(&g->arena,2*sizeof(*parts));
    parts[0]=x; parts[1]=y;
    return application(g,c,parts,2);
}

static Node *process_form(Graph *g, Node *n) {
    Theory *t=&g->o->guest;
    Constructor *c=n->head;
    if (!c) return n;
    Node **xs=n->parts;
    if (c==t->restriction) return restrict_name(g,xs[0]->sort,xs[0]->parts[0]);
    if (c->boundary && xs[1]->head==t->restriction) {
        Node *scope=xs[1]->parts[0];
        return restrict_name(g,scope->sort,binary(g,c,shift(g,xs[0],0,true),scope->parts[0]));
    }
    if (c==t->choice && has_laws(t,CHOICE_ZERO) && !xs[0]->n) {
        Slot slot=t->restriction->args[0];
        const char *type=slot_type(&g->arena,slot,0,NULL);
        return restrict_name(g,type,application(g,constructor(t,t->bag->unit),NULL,0));
    }
    if (c==t->action && xs[0]->head) {
        Constructor *cap=xs[0]->head;
        if (cap==t->identity) return xs[1];
        if (cap==t->compose)
            return binary(g,c,xs[0]->parts[0],binary(g,c,xs[0]->parts[1],xs[1]));
        if (cap->prefix) return binary(g,cap->prefix,xs[0]->parts[0],xs[1]);
    }
    if (c==t->replicate) {
        Node *p=xs[0];
        if (p->head==c && has_laws(t,REPEAT_TWICE)) return p;
        if (p->head && same(p->head->name,t->bag->unit) && has_laws(t,REPEAT_ZERO)) return p;
        if (p->head==t->bag && has_laws(t,DISTRIBUTE)) {
            Node **copies=ce_alloc(&g->arena,p->n*sizeof(*copies));
            for (size_t i=0;i<p->n;++i) copies[i]=unary(g,c,p->parts[i]);
            return application(g,t->bag,copies,p->n);
        }
        if (has_laws(t,UNFOLD) && (!has_laws(t,REPEAT_LAWS) || !p->head || !p->head->guarded))
            g->incomplete=true;
        return n;
    }
    if (c!=t->bag) return n;
    for (size_t i=0;i<n->n;++i) if (has_laws(t,EXTRUDE) && xs[i]->head==t->restriction) {
        Node *scope=xs[i]->parts[0];
        Node **pieces=ce_alloc(&g->arena,n->n*sizeof(*pieces));
        for (size_t j=0;j<n->n;++j)
            pieces[j]=i==j?scope->parts[0]:shift(g,xs[j],0,true);
        return restrict_name(g,scope->sort,application(g,c,pieces,n->n));
    }
    if (!t->replicate) return n;
    Node **kept=ce_alloc(&g->arena,n->n*sizeof(*kept));
    size_t count=0;
    for (size_t i=0;i<n->n;++i) {
        bool absorbed=false;
        for (size_t j=0;j<n->n;++j) if (xs[j]->head==t->replicate &&
                ((has_laws(t,UNFOLD) && xs[j]->parts[0]==xs[i]) ||
                 (has_laws(t,CONTRACT) && j<i && xs[i]==xs[j]))) absorbed=true;
        if (!absorbed) kept[count++]=xs[i];
    }
    return count==n->n ? n : raw_application(g,c,kept,count);
}

static Node *application(Graph *g, Constructor *c, Node **parts, size_t n) {
    for (size_t i=0;i<n;++i) if (parts[i]->parameter) {
        Node *term=ce_alloc(&g->arena,sizeof(*term));
        *term=(Node){.parameter=parts[i]->parameter,.sort=application_sort(g,c,parts),.head=c,.parts=parts,.n=n};
        for (size_t j=0;j<n;++j)
            if (parts[j]->open>term->open) term->open=parts[j]->open;
        return term;
    }
    Node *raw=raw_application(g,c,parts,n);
    if (!g->o->guest.laws || g->incomplete) return raw;
    if (raw->normal) return raw->normal;
    Node *result=process_form(g,raw);
    if (!g->incomplete) raw->normal=result;
    return result;
}

/* A guarded prefix can only be consumed by selecting it. Supply the
 * maximum demand of any rule in the reactive region. Unused copies
 * disappear under the same unfold equation that exposed them. */
static Node *expose(Graph *g, Node *n) {
    Theory *t=&g->o->guest;
    if (!has_laws(t,REPEAT_LAWS) || !n->head || !t->demand || !t->structural_steps) return n;
    if (n->head!=t->bag && n->head!=t->replicate) {
        Constructor *c=n->head;
        if (c->element) return n;
        Node **args=NULL;
        for (size_t j=0;j<c->arity;++j) if (c->reactive[j]) {
            Node *x=n->parts[j], *sub=x->lambda?x->parts[0]:x;
            Node *presented=expose(g,sub);
            if (presented==sub) continue;
            if (!args) {
                args=ce_alloc(&g->arena,n->n*sizeof(*args));
                memcpy(args,n->parts,n->n*sizeof(*args));
            }
            args[j]=x->lambda?reclose(g,x,presented):presented;
        }
        return args ? raw_application(g,c,args,n->n) : n;
    }
    size_t len=n->head==t->bag?n->n:1, capacity=len;
    for (size_t i=0;i<len;++i) {
        Node *item=n->head==t->bag?n->parts[i]:n;
        if (item->head==t->replicate) {
            if (t->demand>g->work || capacity>g->work-t->demand) { g->incomplete=true; return n; }
            capacity+=t->demand;
        }
    }
    Node **items=ce_alloc(&g->arena,capacity*sizeof(*items));
    size_t k=0;
    for (size_t i=0;i<len;++i) {
        Node *item=n->head==t->bag?n->parts[i]:n;
        if (item->head==t->replicate) {
            items[k++]=item;
            for (size_t j=0;j<t->demand;++j) items[k++]=item->parts[0];
        } else items[k++]=expose(g,item);
    }
    return raw_application(g,t->bag,items,k);
}
