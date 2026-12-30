/* A level is determined by the thresholds below it. A chain can omit
 * the least threshold, which is always true. For a general finite order
 * every level is a threshold, including any minimal ones. A consistent
 * answer must describe a principal lower set. */
typedef struct Lower {
    size_t index;
    struct Lower *next;
} Lower;

typedef struct Valuation {
    CeAtom *levels;
    Lower **below;
    Truth *cuts;
    size_t index;
    Truth coherent;
} Valuation;

static size_t level_index(CeAtom *levels, CeAtom *name) {
    for (size_t i=0;i<levels->len;++i)
        if (same(atom_text(levels->items[i]),atom_text(name))) return i;
    return levels->len;
}

/* Relations are given from smaller to larger. Redundant edges and
 * reflexive pairs do not affect the order. A nontrivial cycle would
 * identify two different names and is a malformed order. */
static bool read_order(CeArena *a, Valuation *v, CeAtom *order) {
    size_t count=v->levels->len;
    v->below=ce_alloc(a,count*sizeof(*v->below));
    size_t *above=ce_alloc(a,count*sizeof(*above)), *queue=ce_alloc(a,count*sizeof(*queue));
    for (size_t i=2;i<order->len;++i) {
        CeAtom *edge=order->items[i];
        if (edge->len!=2) return false;
        size_t lo=level_index(v->levels,edge->items[0]), hi=level_index(v->levels,edge->items[1]);
        if (lo==count || hi==count) return false;
        if (lo==hi) continue;
        Lower *p=ce_alloc(a,sizeof(*p));
        *p=(Lower){lo,v->below[hi]};
        v->below[hi]=p;
        ++above[lo];
    }
    size_t used=0;
    for (size_t i=0;i<count;++i) if (!above[i]) queue[used++]=i;
    for (size_t i=0;i<used;++i)
        for (Lower *p=v->below[queue[i]];p;p=p->next) if (!--above[p->index]) queue[used++]=p->index;
    return used==count;
}

static Formula *value_formula(Graph *g, Formula *f, CeAtom **v, size_t n) {
    if (f->parent || n<2 || v[0]->len<2 || g->valuation) return NULL;
    bool ordered=same(atom_text(v[0]->items[0]),"order") && v[0]->items[1]->len;
    CeAtom *levels=ordered?v[0]->items[1]:v[0];
    for (size_t i=0;i<levels->len;++i) {
        const char *name=atom_text(levels->items[i]);
        if (!name || !*name) return NULL;
        for (size_t j=0;j<i;++j) if (same(name,atom_text(levels->items[j]))) return NULL;
    }
    f->n=levels->len-!ordered;
    f->args=ce_alloc(&g->arena,f->n*sizeof(*f->args));
    Valuation *reading=g->valuation=ce_alloc(&g->arena,sizeof(*reading));
    reading->levels=levels;
    if (ordered && !read_order(&g->arena,reading,v[0])) return NULL;
    reading->cuts=ce_alloc(&g->arena,f->n*sizeof(*reading->cuts));
    const char *op=v[1]->len?atom_text(v[1]->items[0]):NULL;
    bool system=n==2 && (same(op,"mu") || same(op,"nu")) && v[1]->len==f->n+1 &&
                v[1]->items[1]->len==2;
    if (!system) {
        if (n!=f->n+1) return NULL;
        for (size_t i=0;i<f->n;++i)
            if (!(f->args[i]=formula(g,v[i+1],f,false))) return NULL;
        return f;
    }
    /* Every coordinate is in scope in every body. Recursion closes at
     * the same coordinate, state and object depth, never merely at the
     * same state. Sign checks are those of scalar fixed points. */
    for (size_t i=0;i<f->n;++i) {
        CeAtom *equation=v[1]->items[i+1];
        if (equation->len!=2) return NULL;
        const char *name=atom_text(equation->items[0]);
        if (!name || !*name || same(name,"top") || same(name,"bot")) return NULL;
        for (size_t j=0;j<i;++j) if (same(name,f->args[j]->name)) return NULL;
        Formula *coordinate=f->args[i]=former(g,op,f,1);
        coordinate->block=f;
        coordinate->name=name;
    }
    for (size_t i=0;i<f->n;++i) {
        Formula *c=f->args[i];
        if (!(c->args[0]=formula(g,v[1]->items[i+1]->items[1],c,false))) return NULL;
    }
    return f;
}

static Truth principal_value(Graph *g, Valuation *v, bool missing) {
    size_t count=v->levels->len;
    size_t *visited=ce_alloc(&g->arena,count*sizeof(*visited));
    size_t *queue=ce_alloc(&g->arena,count*sizeof(*queue));
    for (size_t i=0;i<count;++i) {
        if (v->cuts[i]==NO) continue;
        size_t used=1;
        queue[0]=i;
        visited[i]=i+1;
        for (size_t j=0;j<used;++j) {
            for (Lower *p=v->below[queue[j]];p;p=p->next) {
                if (!g->remaining) return suspended(g,LIMIT_WORK);
                --g->remaining;
                if (visited[p->index]==i+1) continue;
                visited[p->index]=i+1;
                queue[used++]=p->index;
            }
        }
        size_t k=0;
        for (;k<count;++k) {
            if (!g->remaining) return suspended(g,LIMIT_WORK);
            --g->remaining;
            if (v->cuts[k]!=OPEN && v->cuts[k]!=truth(visited[k]==i+1)) break;
        }
        if (k==count) {
            if (missing) return OPEN;
            v->index=i;
            return YES;
        }
    }
    return NO;
}

static Truth read_value(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Valuation *v=g->valuation;
    bool missing=false, gap=false, conflict=false;
    for (size_t i=0;i<f->n;++i) {
        Truth bit=v->cuts[i]=evaluate(g,f->args[i],n,env,depth,stack+1);
        if (!v->below && bit==YES) {
            v->index=i+1;
            conflict|=gap;
        }
        missing|=bit==OPEN;
        gap|=bit==NO;
    }
    v->coherent=v->below?principal_value(g,v,missing):conflict?NO:missing?OPEN:YES;
    return v->coherent;
}

static void value_evidence(Graph *g, FILE *out) {
    Valuation *v=g->valuation;
    if (!v) return;
    if (v->coherent==YES && !g->incomplete) {
        fputs(",\"value\":",out);
        oslf_json(out,atom_text(v->levels->items[v->index]));
        fprintf(out,",\"value_index\":%zu",v->index);
    }
    fputs(",\"thresholds\":[",out);
    size_t start=v->below?0:1;
    for (size_t i=start;i<v->levels->len;++i) {
        if (i>start) fputc(',',out);
        fputs("{\"level\":",out);
        oslf_json(out,atom_text(v->levels->items[i]));
        Truth bit=v->cuts[i-start];
        fprintf(out,",\"answer\":\"%s\"}",g->incomplete || bit==OPEN?"suspended":
                bit==YES?"established":"refuted");
    }
    fputc(']',out);
}
