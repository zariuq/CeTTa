/* Evaluation words can revisit a field, enter another strategy or
 * resume after failure at the root. The remaining instructions are
 * states of a finite control graph. A pending child is a typed term,
 * under the very same binders as the field it replaces. */

typedef struct WordMode WordMode;
typedef struct {
    size_t field, test;
    Constructor *head;
    WordMode *mode;
    bool unless;
} Visit;

typedef struct {
    Visit *items;
    size_t length;
} Instructions;

struct WordMode {
    CeTree *source;
    bool normal;
    EvaluationHead *heads;
    Instructions *program;
    ControlPort *ports;
};

typedef struct {
    GsltReader *o;
    Theory *theory, *base;
    CeTree *root;
    LocalControl *ctl;
    WordMode *modes;
    size_t count;
    bool *tests;
} WordMachine;

static WordMode *word_mode(WordMachine *w, CeTree *source) {
    for (size_t i=0;i<w->count;++i)
        if (w->modes[i].source==source) return w->modes+i;
    WordMode *m=w->modes+w->count;
    CeArena *a=w->o->arena;
    m->source=source;
    m->normal=tag(w->o,source,"NormalWords");
    m->ports=w->ctl->ports;
    if (w->count) {
        m->ports=ce_alloc(a,w->ctl->count*sizeof(*m->ports));
        for (size_t i=0;i<w->ctl->count;++i) {
            ControlPort p=w->ctl->ports[i];
            p.run=ce_format(a,"%sControlRun%zu_%zu",w->ctl->prefix,w->count,i);
            p.ready=ce_format(a,"%sControlValue%zu_%zu",w->ctl->prefix,w->count,i);
            m->ports[i]=p;
        }
    }
    ++w->count;
    return m;
}

static const ControlPort *word_port(WordMachine *w, WordMode *mode, const char *sort) {
    const ControlPort *p=control_port(w->ctl,sort);
    return p?mode->ports+(p-w->ctl->ports):NULL;
}

static bool word_field(GsltReader *o, Constructor *c, CeTree *at, size_t *field) {
    const char *name=control_name(o,at);
    size_t i=0;
    while (i<c->arity && !same(name,c->args[i].name)) ++i;
    if (i==c->arity || c->args[i].collection || c->element || c->wrapped || c->args[i].variadic)
        return ce_error(o->error,at->offset,"no individual Strategy field %s in %s",name,c->name);
    for (size_t j=i+1;j<c->arity;++j) if (same(name,c->args[j].name))
        return ce_error(o->error,at->offset,"ambiguous Strategy field %s in %s",name,c->name);
    *field=i;
    return true;
}

static bool word_item(WordMachine *w, WordMode *m, Constructor *c, CeTree *item, Visit *v) {
    GsltReader *o=w->o;
    if (!tag(o,item,"WordVisit") && !tag(o,item,"WordGuard"))
        return ce_error(o->error,item->offset,"expected an evaluation instruction for %s",c->name);
    CeTree *visit=child(item,0);
    v->mode=m;
    if (tag(o,item,"WordVisit") && tag(o,visit,"PlainVisit") && tag(o,child(visit,0),"Identifier") &&
        same(control_name(o,child(visit,0)),"root")) v->field=SIZE_MAX;
    else if (!word_field(o,c,child(visit,0),&v->field)) return false;
    if (tag(o,visit,"UsingVisit")) {
        const char *key=control_name(o,child(visit,1));
        CeTree *sub=control_block(o,w->theory,w->root,key);
        if (!sub) return false;
        v->mode=word_mode(w,sub);
    }
    if (!tag(o,item,"WordGuard")) return true;
    if (!word_field(o,c,child(item,2),&v->test)) return false;
    EvaluationHead *h=control_head(o,w->base,m->heads,child(item,4));
    if (!h) return false;
    Slot arg=c->args[v->test];
    if (arg.levels || !same(arg.sort,h->head->sort))
        return ce_error(o->error,item->offset,"Strategy guard needs a head of the field sort in %s",c->name);
    v->head=constructor(w->base,h->head->representative);
    if (!v->head) return false;
    w->tests[v->head-w->base->terms]=true;
    v->unless=ce_is(child(item,1)->spelling,"unless");
    return true;
}

/* A star fills only missing words. demanded(root) retries after
 * each inspected ordinary field, including the first one. */
static bool fallback_plan(WordMachine *w, WordMode *m, Constructor *c, CeTree *items, Instructions *p) {
    GsltReader *o=w->o;
    size_t *fields=ce_alloc(o->arena,c->arity*sizeof(*fields)), count=0;
    for (size_t j=0;j<c->arity;++j)
        if (!c->args[j].levels && c->tested && c->tested[j]) fields[count++]=j;
    size_t length=0;
    for (size_t i=0;i<items->len;++i) {
        CeTree *item=child(items,i);
        size_t width=ce_is(child(item,0)->spelling,"root")?1:count*(tag(o,item,"FallbackRetry")?2:1);
        if (width>SIZE_MAX/sizeof(Visit)-length) return ce_error(o->error,item->offset,"Strategy word too large");
        length+=width;
    }
    p->items=ce_alloc(o->arena,length*sizeof(*p->items));
    for (size_t i=0;i<items->len;++i) {
        CeTree *item=child(items,i);
        if (ce_is(child(item,0)->spelling,"root")) p->items[p->length++]=(Visit){.field=SIZE_MAX,.mode=m};
        else for (size_t j=0;j<count;++j) {
            p->items[p->length++]=(Visit){.field=fields[j],.mode=m};
            if (tag(o,item,"FallbackRetry")) p->items[p->length++]=(Visit){.field=SIZE_MAX,.mode=m};
        }
    }
    return true;
}

static bool word_plan(WordMachine *w, WordMode *m) {
    GsltReader *o=w->o;
    CeTree *s=m->source;
    Theory *t=w->base;
    m->heads=ce_alloc(o->arena,t->nterms*sizeof(*m->heads));
    m->program=ce_alloc(o->arena,t->nterms*sizeof(*m->program));
    bool local=tag(o,s,"LocalStrategy");
    CeTree *fallback=NULL;
    for (size_t i=0;i<t->nterms;++i) {
        m->heads[i].head=t->terms+i;
        m->heads[i].order=ce_alloc(o->arena,t->terms[i].arity*sizeof(size_t));
    }
    if (local) {
        if (!local_order(o,t,s,m->heads)) return false;
    } else {
        if (!m->normal && !control_values(o,t,m->heads,child(s,5))) return false;
        CeTree *rows=child(s,m->normal?4:6);
        for (size_t i=0;i<rows->len;++i) {
            CeTree *row=child(rows,i);
            if (tag(o,row,"FallbackWord")) { fallback=child(row,0); continue; }
            EvaluationHead *h=control_head(o,t,m->heads,child(row,0));
            if (!h) return false;
            if (h->directed) return ce_error(o->error,row->offset,"two plans for %s",h->head->name);
            h->directed=true;
            CeTree *items=child(row,1);
            Instructions *p=m->program+(h-m->heads);
            p->items=ce_alloc(o->arena,items->len*sizeof(Visit));
            p->length=items->len;
            for (size_t j=0;j<items->len;++j)
                if (!word_item(w,m,h->head,child(items,j),p->items+j)) return false;
        }
    }
    if (!control_actions(o,t,m->heads,s)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        EvaluationHead *h=m->heads+i;
        Constructor *c=h->head;
        Instructions *p=m->program+i;
        if (fallback && !h->directed) {
            if (!fallback_plan(w,m,c,fallback,p)) return false;
        } else if (local || !h->directed) {
            p->items=ce_alloc(o->arena,(c->arity+1)*sizeof(Visit));
            for (size_t j=0;j<(local?h->count:c->arity);++j) {
                bool needed=local || (h->value && h->required[j]);
                if (!local && !h->value) needed=c->tested && c->tested[j];
                if (needed) p->items[p->length++]=(Visit){.field=local?h->order[j]:j,.mode=m};
            }
            if (!local || !h->value) p->items[p->length++]=(Visit){.field=SIZE_MAX,.mode=m};
        }
        /* A root inspection without a rule always continues. */
        size_t used=0;
        for (size_t j=0;j<p->length;++j)
            if (h->ntargets || p->items[j].field!=SIZE_MAX) p->items[used++]=p->items[j];
        p->length=used;
    }
    /* Alias classes consist solely of nullary heads. There can be
     * no field visit or guard in either plan, only root attempts. */
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (same(c->name,c->representative)) continue;
        Constructor *rep=constructor(t,c->representative);
        if (!rep || m->program[i].length!=m->program[rep-t->terms].length)
            return ce_error(o->error,s->offset,"Strategy instructions differ on equal constructors %s and %s",
                            c->name,c->representative);
    }
    return true;
}

static bool word_miss(EvaluationHead *h, WordMode *m, size_t remaining) {
    return h->ntargets && !h->head->covered && (remaining || h->value || m->normal);
}

static bool word_graph(WordMachine *w, FILE *decl, FILE *rows) {
    LocalControl *ctl=w->ctl;
    Theory *t=w->base;
    GsltReader *o=w->o;
    bool needed=false;
    for (size_t i=0;i<w->count && !needed;++i) {
        WordMode *m=w->modes+i;
        for (size_t j=0;j<t->nterms && !needed;++j) {
            Instructions *p=m->program+j;
            for (size_t k=0;k<p->length && !needed;++k)
                needed=p->items[k].field==SIZE_MAX && word_miss(m->heads+j,m,p->length-k-1);
        }
    }
    if (!needed) return true;
    size_t number=0;
    for (External *r=t->relations;r;r=r->next) {
        ControlTable *test=ce_alloc(o->arena,sizeof(*test));
        *test=(ControlTable){r->name,ce_format(o->arena,"%sControlFact%zu",ctl->prefix,number++),ctl->tables};
        ctl->tables=test;
        fprintf(decl," %s(",test->test);
        for (size_t i=0;i<r->arity;++i) {
            if (!known_sort(t,r->sorts[i]))
                return ce_error(o->error,w->root->offset,"a root test needs a term sort for %s",r->name);
            fprintf(decl,"%s%s",i?",":"",r->sorts[i]);
        }
        fputs(");\n",decl);
    }
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (r->equation) continue;
        if (step_graph(ctl,r->from,r->to)) continue;
        StepGraph *p=ce_alloc(o->arena,sizeof(*p));
        *p=(StepGraph){r->from,r->to,ce_format(o->arena,"%sControlGraph%zu",ctl->prefix,i),ctl->graph};
        ctl->graph=p;
        fprintf(decl," %s(%s) -> (%s);\n",p->name,p->from,p->to);
    }
    /* A declared context can also contribute a step. Reuse its
     * resolved field, including the direction of the child step. */
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (!r->context) continue;
        Constructor *c=r->owner;
        if (!control_field(o,c,r->declaration,r->slot)) return false;
        Slot arg=c->args[r->slot];
        StepGraph *inner=step_graph(ctl,arg.sort,arg.sort), *outer=step_graph(ctl,r->from,r->to);
        if (!inner) continue;
        const char *params, **fields;
        if (!control_parameters(o,t,r->declaration,c,&params,&fields)) return false;
        fprintf(rows," %sControlContext%zu . %s, nextValue:%s | %s(%s,nextValue) |- %s(%s,%s);\n",
                ctl->prefix,i,params,arg.sort,inner->name,fields[r->slot],outer->name,
                control_pattern(o->arena,c,fields,SIZE_MAX),control_pattern(o->arena,c,fields,r->slot));
    }
    return true;
}

/* Names at an open position are returned by normalisation. A constructed
 * term is returned only after its instructions. Value tests do not search
 * for a reduction, even for a head with an explicit root instruction. */
static bool word_values(WordMachine *w, FILE *terms, FILE *decl, FILE *rows, FILE *rules) {
    const char *prefix=w->ctl->prefix;
    Theory *t=w->base;
    CeArena *a=w->o->arena;
    for (size_t i=0;i<w->ctl->count;++i) {
        const ControlPort *port=w->ctl->ports+i;
        fprintf(terms," \"%s\" . item:%s |- : %s;\n",port->result,port->sort,w->ctl->state);
        fprintf(decl," %sControlHead%zu(%s);\n",prefix,i,port->sort);
        for (size_t k=0;k<w->count;++k) {
            WordMode *m=w->modes+k;
            const ControlPort *p=m->ports+i;
            fprintf(terms," \"%s\" . item:%s |- : %s;\n",p->run,p->sort,w->ctl->state);
            fprintf(decl," %s(%s);\n",p->ready,p->sort);
            if (m->normal) {
                fprintf(rows," %sControlAny%zu_%zu . x:%s |- %s(x);\n",prefix,k,i,p->sort,p->ready);
                fprintf(rules," %sControlName%zu_%zu . x:%s | not %sControlHead%zu(x) |- "
                    "\"%s\"(x) ~> \"%s\"(x);\n",prefix,k,i,p->sort,prefix,i,p->run,p->result);
            }
        }
    }
    for (size_t j=0;j<t->nterms;++j) {
        Constructor *c=t->terms+j;
        if (!same(c->name,c->representative)) continue;
        const char *params, **fields;
        if (!control_parameters(w->o,t,w->modes->source,c,&params,&fields)) return false;
        const char *term=control_pattern(a,c,fields,SIZE_MAX);
        const ControlPort *p=control_port(w->ctl,c->sort);
        if (!p) return false;
        fprintf(rows," %sControlWritten%zu . %s |- %sControlHead%zu(%s);\n",
                prefix,j,params,prefix,(size_t)(p-w->ctl->ports),term);
        if (w->tests[j]) {
            fprintf(decl," %sControlIs%zu(%s);\n",prefix,j,c->sort);
            fprintf(rows," %sControlBegins%zu . %s |- %sControlIs%zu(%s);\n",prefix,j,params,prefix,j,term);
        }
        for (size_t k=0;k<w->count;++k) {
            WordMode *m=w->modes+k;
            EvaluationHead *h=m->heads+j;
            if (m->normal || !h->value) continue;
            fprintf(rows," %sAccept%zu_%zu . %s",prefix,k,j,params);
            bool first=true;
            for (size_t i=0;i<c->arity;++i) if (h->required[i]) {
                const ControlPort *arg=word_port(w,m,c->args[i].sort);
                if (!arg) return false;
                fprintf(rows,"%s%s(%s)",first?" | ":", ",arg->ready,fields[i]);
                first=false;
            }
            fprintf(rows," |- %s(%s);\n",word_port(w,m,c->sort)->ready,term);
        }
    }
    return true;
}

static bool word_child(WordMachine *w, FILE *terms, FILE *rules, Constructor *c,
                       const char *params, const char **fields, const char *term,
                       const char *key, Visit v, const char *condition, const char *source,
                       const char *next) {
    CeArena *a=w->o->arena;
    Slot arg=c->args[v.field];
    const ControlPort *sub=word_port(w,v.mode,arg.sort);
    if (!sub || arg.variadic || arg.collection || c->element || c->wrapped)
        return ce_error(w->o->error,v.mode->source->offset,"a Strategy visit needs an individual term in %s",c->name);
    const char *state=w->ctl->state, *p=w->ctl->prefix, *wait=ce_format(a,"%sControlWait%s",p,key);
    const char *binding="", *scope="", *arguments="", *inside=fields[v.field];
    const char *step="prev ~> after", *type=state, *result=arg.sort;
    if (arg.levels) {
        const char *names="", *sorts="", *indices="";
        for (size_t i=0;i<arg.levels;++i) {
            names=ce_format(a,"%s%sb%zu",names,i?",":"",i);
            sorts=ce_format(a,"%s%s%s",sorts,i?",":"",arg.domains[i]);
            indices=ce_format(a,"%s%s#%zu",indices,i?",":"",i);
        }
        for (size_t i=arg.levels;i--;) {
            type=ce_format(a,"%s -> %s",arg.domains[i],type);
            result=ce_format(a,"%s -> %s",arg.domains[i],result);
        }
        binding=ce_format(a,"^[%s].part:[%s]",names,type);
        scope=ce_format(a,"^[%s].",names);
        arguments=ce_format(a,"[%s]",names);
        inside=ce_format(a,"?field%zu%s",v.field,arguments);
        step=ce_format(a,"scopedStep([%s],%s,?prev[%s],?after[%s])",sorts,state,indices,indices);
    } else binding=ce_format(a,"part:%s",state);
    fprintf(terms," \"%s\" . saved:%s, %s |- : %s;\n",wait,c->sort,binding,state);
    fprintf(rules," %sVisit%s . %s%s |- %s ~> \"%s\"(%s,%s\"%s\"(%s));\n",
            p,key,params,condition,source,wait,term,scope,sub->run,inside);
    const char *question=arg.levels?"?":"";
    fprintf(rules," %sControlInside%s . saved:%s, prev:%s, after:%s | %s |- "
            "\"%s\"(saved,%s%sprev%s) ~> \"%s\"(saved,%s%safter%s);\n",
            p,key,c->sort,type,type,step,wait,scope,question,arguments,wait,scope,question,arguments);
    const char *value=ce_format(a,"%snextValue%s",question,arguments);
    const char *previous=fields[v.field];
    fields[v.field]=ce_format(a,"%s%s",scope,value);
    const char *updated=control_pattern(a,c,fields,SIZE_MAX);
    fields[v.field]=previous;
    fprintf(rules," %sControlResume%s . %s, nextValue:%s |- \"%s\"(%s,%s\"%s\"(%s)) ~> \"%s\"(%s);\n",
            p,key,params,result,wait,term,scope,sub->result,value,next,updated);
    return true;
}

static bool word_cases(WordMachine *w, FILE *terms, FILE *rules, size_t k, size_t j) {
    CeArena *a=w->o->arena;
    WordMode *m=w->modes+k;
    EvaluationHead *h=m->heads+j;
    Constructor *c=h->head;
    if (!same(c->name,c->representative)) return true;
    Instructions *plan=m->program+j;
    const char *prefix=w->ctl->prefix, *params, **fields;
    if (!control_parameters(w->o,w->base,m->source,c,&params,&fields)) return false;
    const ControlPort *port=word_port(w,m,c->sort);
    if (!port) return false;
    const char *term=control_pattern(a,c,fields,SIZE_MAX), *at=port->run;
    for (size_t i=0;i<plan->length;++i) {
        Visit v=plan->items[i];
        const char *key=ce_format(a,"%zu_%zu_%zu",k,j,i);
        const char *next=ce_format(a,"%sControlAfter%s",prefix,key);
        const char *source=ce_format(a,"\"%s\"(%s)",at,term);
        fprintf(terms," \"%s\" . item:%s |- : %s;\n",next,c->sort,w->ctl->state);
        const char *test="";
        if (v.head) {
            const char *check=ce_format(a,"%sControlIs%zu(%s)",prefix,(size_t)(v.head-w->base->terms),fields[v.test]);
            test=ce_format(a," | %s%s",v.unless?"not ":"",check);
            fprintf(rules," %sControlSkip%s . %s | %s%s |- %s ~> \"%s\"(%s);\n",
                    prefix,key,params,v.unless?"":"not ",check,source,next,term);
        }
        if (v.field!=SIZE_MAX) {
            if (!word_child(w,terms,rules,c,params,fields,term,key,v,test,source,next)) return false;
        } else {
            bool miss=word_miss(h,m,plan->length-i-1);
            const char *absent=test;
            for (size_t r=0;r<h->ntargets;++r) {
                const ControlPort *target=word_port(w,m,h->targets[r]);
                if (!target) return false;
                fprintf(rules," %sAct%s_%zu . %s%snextValue:%s%s%s%s ~> nextValue |- %s ~> \"%s\"(nextValue);\n",
                        prefix,key,r,params,*params?", ":"",target->sort,test,*test?", ":" | ",term,source,target->run);
                if (miss) {
                    StepGraph *graph=step_graph(w->ctl,c->sort,target->sort);
                    if (!graph) return false;
                    absent=ce_format(a,"%s%snot %s(%s)",absent,*absent?", ":" | ",graph->name,term);
                }
            }
            if (miss) fprintf(rules," %sControlMiss%s . %s%s |- %s ~> \"%s\"(%s);\n",
                              prefix,key,params,absent,source,next,term);
        }
        at=next;
    }
    if (m->normal || h->value) {
        const char *test=m->normal?"":ce_format(a," | %s(%s)",port->ready,term);
        fprintf(rules," %sReturn%zu_%zu . %s%s |- \"%s\"(%s) ~> \"%s\"(%s);\n",
                prefix,k,j,params,test,at,term,port->result,term);
    }
    return true;
}

static ModuleValue *control_words(GsltReader *o, Theory *t, CeTree *root, ModuleValue *body,
                                  Theory *base, CeTree *s) {
    LocalControl *ctl=t->control;
    ctl->words=true;
    WordMachine w={.o=o,.theory=t,.base=base,.root=root,.ctl=ctl,
        .modes=ce_alloc(o->arena,t->strategies*sizeof(WordMode)),
        .tests=ce_alloc(o->arena,base->nterms*sizeof(bool))};
    word_mode(&w,s);
    for (size_t k=0;k<w.count;++k) if (!word_plan(&w,w.modes+k)) return NULL;
    char *parts[4]={0};
    size_t sizes[4]={0};
    FILE *out[4]={0};
    bool ok=true;
    for (size_t i=0;i<4;++i) if (!(out[i]=open_memstream(parts+i,sizes+i))) ok=false;
    if (ok) fprintf(out[0],"Module Controller { Theory Machine() { Types { %s; } Terms {\n",ctl->state);
    if (ok) ok=word_graph(&w,out[1],out[2]) && word_values(&w,out[0],out[1],out[2],out[3]);
    for (size_t k=0;ok && k<w.count;++k)
        for (size_t j=0;ok && j<base->nterms;++j) ok=word_cases(&w,out[0],out[3],k,j);
    for (size_t i=1;i<4;++i) if (out[i]) {
        if (ferror(out[i])) ok=false;
        if (fclose(out[i])) ok=false;
    }
    if (ok) fprintf(out[0],"} Judgments {\n%s} Inferences {\n%s} Rewrites {\n%s} } theory Machine() }",
                    parts[1],parts[2],parts[3]);
    if (out[0]) {
        if (ferror(out[0])) ok=false;
        if (fclose(out[0])) ok=false;
    }
    for (size_t i=1;i<4;++i) free(parts[i]);
    if (!ok) { free(parts[0]); return NULL; }
    return control_join(o,body,s,parts[0],sizes[0]);
}
