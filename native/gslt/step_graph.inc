/* The graph of the guest steps, before a controller is joined.
 * A controller can ask for the absence of an answer in this graph.
 * Asking instead about steps in the combined program would let the
 * negative premise depend on the very rule that asks it.
 *
 * The clauses use the actual compiled telescope and matching terms.
 * The positive transition still calls the original rewrite and keeps
 * its name and witnesses. Unrepresented premises cannot license a miss. */
typedef struct StepGraph {
    const char *from, *to, *name;
    struct StepGraph *next;
} StepGraph;

static StepGraph *step_graph(const LocalControl *ctl, const char *from, const char *to) {
    for (StepGraph *p=ctl->graph;p;p=p->next)
        if (same(p->from,from) && same(p->to,to)) return p;
    return NULL;
}

/* A relation on a step is an input to its graph too. At entry the
 * relation is open. An installed table can supply witnesses. Only an
 * explicitly closed table can remove the unmatched alternative. */
void gslt_control_tables(Theory *t, FILE *out) {
    for (ControlTable *p=t->control->tables;p;p=p->next) {
        External *r=relation_named(t,p->relation);
        size_t ordinal=0;
        for (Tuple *row=r->first;row;row=row->next)
            fprintf(out,"(infer %s_%zu --- (%s%s))\n",p->test,ordinal++,p->test,row->values);
        if (r->closed || r->negative) continue;
        fprintf(out,"(infer %s_open",p->test);
        if (r->arity) {
            fputs(" (",out);
            for (size_t i=0;i<r->arity;++i) fprintf(out,"%s$x%zu",i?" ":"",i);
            fputc(')',out);
        }
        fprintf(out," ... --- (%s",p->test);
        for (size_t i=0;i<r->arity;++i) fprintf(out," $x%zu",i);
        fputs("))\n",out);
    }
}

static bool open_control_tables(GsltReader *o, Theory *t) {
    for (ControlTable *p=t->control->tables;p;p=p->next)
        if (!relation_named(t,p->relation)) return ce_error(o->error,0,"missing relation %s",p->relation);
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return false;
    t->control->before_tables=t->program;
    fputs(t->program,out);
    gslt_control_tables(t,out);
    bool ok=!ferror(out);
    if (fclose(out)) ok=false;
    if (ok) t->program=(const char *)ce_text(o->arena,(unsigned char *)data,bytes).data;
    free(data);
    return ok;
}

static bool step_graph_row(Frame *f, Term left, Term right, Guard *guards, size_t count,
                           const char *domains) {
    Theory *t=f->theory;
    Rule *r=f->row;
    const LocalControl *ctl=t->control;
    StepGraph *arc=step_graph(ctl,r->from,r->to);
    if (!arc) return true;
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Judgment *j=judgment(t,arc->name);
    if (!j || *domains || f->sorts.count || r->nforms || f->issued || f->exclusions) goto unsupported;
    const char *parameters="", *calls="";
    for (Var *v=f->vars;v;v=v->next) {
        if (v->pending_sort || !v->sort || v->local || v->support_only ||
            v->input_rests || v->output_rests || v->offered) goto unsupported;
        parameters=ce_format(a,"($%s %s)%s",v->token?v->token:v->name,variable_domain(f,v),parameters);
    }
    for (size_t i=0;i<count;++i) {
        Guard *g=guards+i;
        if (g->offers || g->values || tag(o,g->source,"PrForAll") ||
            ((*g->open || *g->close) && (!g->opened || !same(g->verb,"step")))) goto unsupported;
        Judgment *target;
        const char *arguments;
        const char *open="", *close="";
        if (g->relation) {
            target=g->relation;
            arguments=g->arguments;
        } else if (same(g->verb,"step")) {
            if (undecided(g->left.variable) || undecided(g->right.variable)) goto unsupported;
            const char *from=endpoint_sort(g->left), *to=endpoint_sort(g->right);
            StepGraph *p=step_graph(ctl,from,to);
            if (!p) {
                /* No guest rule has this pair of endpoint sorts. */
                if (!from || !to) goto unsupported;
                return true;
            }
            target=judgment(t,p->name);
            /* A scoped step uses bound object names. A judgment opens
             * fresh parameters instead. Abstract before instantiating
             * so that spelling, shadowing and argument order survive. */
            const char *x=g->left.text, *y=g->right.text;
            for (RuleBinder *b=g->opened;b;b=b->outer) {
                const char *name=ce_format(a,"port%zu",b->depth);
                while (lookup(f,name)) name=ce_format(a,"%s_",name);
                open=ce_format(a,"(fresh ($%s %s) %s",name,wire_sort(a,t,b->sort),open);
                x=ce_format(a,"(@apply (%s. %s) $%s)",b->token,x,name);
                y=ce_format(a,"(@apply (%s. %s) $%s)",b->token,y,name);
                close=ce_format(a,")%s",close);
            }
            arguments=ce_format(a," %s %s",x,y);
        } else goto unsupported;
        if (!target || !arguments) goto unsupported;
        calls=ce_format(a,"%s %s(%s%s)%s",calls,open,premise_name(a,target->name),arguments,close);
        asks(o,t,j,target,g->source,r->name,false);
    }
    const char *name=ce_format(a,"%sControlGraphRow%zu",ctl->prefix,(size_t)(r-t->rules));
    const char *line=ce_format(a,"(infer %s%s%s%s%s --- (%s %s %s))\n",
        name,*parameters?" (":"",parameters,*parameters?")":"",calls,j->name,left.text,right.text);
    DerivedLaw *law=ce_alloc(a,sizeof(*law));
    law->reading=(Inference){.name=name,.text=line,.conclusion=j,.premises=count,.origin=r->declaration};
    if (t->last_conversion) t->last_conversion->next=law;
    else t->conversions=law;
    t->last_conversion=law;
    return true;
unsupported:
    return ce_error(o->error,r->declaration->offset,
                    "cannot establish root absence for the premises of %s",r->name);
}
