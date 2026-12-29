/* A guarded body is a typed relation step. Formal i is de Bruijn
 * index i outside the summand's own binders. Calls under restrictions
 * use the same declaration as calls whose actuals are closed. */
struct Definition { size_t arity, count; Node **guards; };

static char *trim(char *s) {
    s+=strspn(s," \t\r");
    size_t i=strlen(s);
    while (i && strchr(" \t\r",s[i-1])) s[--i]=0;
    return s;
}

static bool load_definitions(Graph *g) {
    Oslf *o=g->o;
    Theory *t=&o->guest;
    if (!o->definitions.data) return true;
    if (!t->bodies.call) return fail(g,"definitions require an indexed guarded body relation");
    CeText text=ce_text(&g->arena,o->definitions.data,o->definitions.len);
    size_t capacity=1;
    for (size_t i=0;i<text.len;++i) capacity+=text.data[i]=='\n';
    g->defs=ce_alloc(&g->arena,capacity*sizeof(*g->defs));
    char *save=NULL;
    for (char *s=strtok_r((char *)text.data,"\n",&save);s;s=strtok_r(NULL,"\n",&save)) {
        s=trim(s);
        if (!*s || *s=='#') continue;
        struct Definition *d=&g->defs[g->ndefs++];
        char *bar=strchr(s,'|');
        if (bar) *bar++=0;
        if (!natural(trim(s),&d->arity) || d->arity>g->work) return fail(g,"invalid definition arity or work limit");
        Scope *scope=NULL;
        for (size_t i=0;i<d->arity;++i) {
            Scope *x=ce_alloc(&g->arena,sizeof(*x));
            *x=(Scope){t->bodies.cons->args[0].sort,scope,NULL};
            scope=x;
        }
        size_t fields=bar?1:0;
        if (bar) for (char *p=bar;*p;++p) fields+=*p=='|';
        d->guards=ce_alloc(&g->arena,fields*sizeof(*d->guards));
        while (bar) {
            char *part=bar;
            bar=strchr(part,'|');
            if (bar) *bar++=0;
            CeAtom *x;
            if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,trim(part)),&x,&o->error)) return false;
            Node *guard=read_term(g,x,t->choice->wrapped->element,scope,NULL,false);
            if (!guard || !guard->head) return fail(g,"a summand must be a guard over the declared parameters");
            d->guards[d->count++]=guard;
        }
    }
    return true;
}

static bool contains_node(Node *tree, Node *node) {
    if (tree==node) return true;
    for (size_t i=0;i<tree->n;++i) if (contains_node(tree->parts[i],node)) return true;
    return false;
}

/* Reabstract the locally bound indices. Captured actuals instead refer
 * to the corresponding argument pattern of this definition. Transform
 * performs the substitution in the ambient scope of each call. */
static void template_term(Graph *g, FILE *out, Node *p, size_t depth) {
    if (p->bound) {
        if (p->index<depth) fprintf(out,"x%zu",depth-1-p->index);
        else fprintf(out,"$a%zu",p->index-depth);
    } else if (p->group) {
        fprintf(out,"(@bind %zu ",p->index);
        template_term(g,out,p->parts[0],depth);
        fputc(')',out);
    } else if (p->lambda) {
        fprintf(out,"(x%zu. ",depth);
        template_term(g,out,p->parts[0],depth+1);
        fputc(')',out);
    } else if (!p->head || !p->n) fputs(p->text,out);
    else {
        const char *head=p->head->structural ? p->head->name : quote(&g->arena,p->head->representative);
        fprintf(out,"(%s",head);
        for (size_t j=0;j<p->n;++j) {
            fputc(' ',out);
            template_term(g,out,p->parts[j],depth);
        }
        fputc(')',out);
    }
}

static const char *request_symbol(Graph *g, const char *base) {
    Theory *t=&g->o->guest;
    const char *symbol=base;
    for (;;) {
        bool taken=constructor(t,symbol) || known_sort(t,symbol) || same(symbol,t->received);
        for (size_t j=0;j<t->nrules;++j) taken |= same(symbol,t->rules[j].name);
        if (!taken) return quote(&g->arena,symbol);
        symbol=ce_format(&g->arena,"@%s",symbol);
    }
}

static bool compile_definitions(Graph *g) {
    if (!load_definitions(g)) return false;
    if (!g->defs) return true;
    Theory *t=&g->o->guest;
    BodyProvider p=t->bodies;
    CeArena *a=&g->arena;
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return fail(g,"cannot open definition stream");
    const char *sort=request_symbol(g,"@BodyRequest"), *req=request_symbol(g,"@Offer");
    const char *idx=quote(a,p.call->args[0].sort), *args=quote(a,p.call->args[1].sort);
    const char *result=quote(a,t->choice->sort), *choice=quote(a,t->choice->name);
    const char *zero=quote(a,p.zero->name), *succ=quote(a,p.successor->name);
    const char *nil=quote(a,p.nil->name), *cons=quote(a,p.cons->name);
    fprintf(out,"(result-sort %s %s)\n(congruence %s 0 %s)\n(congruence %s 1 %s)\n",req,sort,req,idx,req,args);
    for (size_t k=0;k<g->ndefs;++k) {
        struct Definition *d=g->defs+k;
        const char *label=request_symbol(g,ce_format(a,"@offer:%zu",k));
        fprintf(out,"(rewrite %s (at (sorts %s %s) (%s ",label,sort,result,req);
        for (size_t j=0;j<k;++j) fprintf(out,"(%s ",succ);
        fprintf(out,"(%s)",zero);
        for (size_t j=0;j<k;++j) fputc(')',out);
        fputc(' ',out);
        for (size_t j=0;j<d->arity;++j) fprintf(out,"(%s $a%zu ",cons,j);
        fprintf(out,"(%s)",nil);
        for (size_t j=0;j<d->arity;++j) fputc(')',out);
        fprintf(out,") ~> (%s (%s",choice,t->choice->wrapped->name);
        for (size_t j=0;j<d->count;++j) {
            fputc(' ',out);
            template_term(g,out,d->guards[j],0);
        }
        fputs("))))\n",out);
    }
    fprintf(out,"(relation-step %s (sorts %s %s %s) (from %s %s 0 1) (to %s 2))\n",
            quote(a,p.relation),idx,args,result,sort,req,result);
    if (fclose(out)) { free(data); return fail(g,"cannot finish definition stream"); }
    g->body_program=(char *)ce_text(a,data,bytes).data;
    free(data);
    return true;
}
