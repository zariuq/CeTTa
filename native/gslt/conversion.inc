/* A formation associates an equation at a sort with a typed judgment.
 * It cannot identify the endpoints by itself. Each guard must hold and
 * the two diagonal facts must have the very same tuple of indices. */
static const char *conversion_guard(Frame *f, CeTree *p) {
    GsltReader *o=f->o;
    if (tag(o,p,"PrNamedQuery") || tag(o,p,"PrQuery"))
        return inference_call(f,p,NULL,false);
    bool path=tag(o,p,"PrPath");
    if (path || tag(o,p,"PrStep")) {
        Term x,y;
        if (!pattern(f,child(p,0),NULL,false,&x) || !pattern(f,child(p,1),NULL,false,&y) ||
            undecided(x.variable) || undecided(y.variable)) return NULL;
        const char *type=at_sorts(o->arena,f->theory,x.sort,y.sort);
        return ce_format(o->arena,"(prove %s %s %s %s)",type,x.text,path?"~>*":"~>",y.text);
    }
    ce_error(o->error,p->offset,"a typed conversion needs an inference for this kind of premise");
    return NULL;
}

static bool conversion_equation(Frame *f, Judgment *j, Term left, CeTree *target) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    CeArena *a=o->arena;
    Rule *r=f->row;
    if (j->observation || j->telescope || f->sorts.count)
        return ce_error(o->error,r->declaration->offset,"the conversion must have ordinary index ports");
    Term right;
    if (!pattern(f,target,left.members?NULL:left.sort,false,&right) || !same(left.sort,right.sort)) return false;
    if (left.members && right.members) {
        if (f->conditions || !left.view || !right.view || !left.view->head ||
            left.view->head!=right.view->head || !left.view->head->element) return false;
        if (!fixed_element(f,collection_pattern(o,r->source)) &&
            !fixed_element(f,collection_pattern(o,target))) return false;
        Constructor *head=left.view->head;
        const char *type=structural_collection(o,t,head->kind,head->element,false)->sort;
        Rule *structural=&f->readings->structural;
        if (!structural->text) {
            *structural=*r;
            structural->from=structural->to=type;
            structural->text=ce_format(a,"(equation %s (at %s (%s%s) = (%s%s)))\n",
                quote(a,f->rule),type,type,left.members,type,right.members);
        }
    }
    /* All declared parameters are quantified, including any that a
     * premise alone uses. New body captures have already acquired their
     * dependencies from the two endpoints. */
    for (Var *v=f->vars;v;v=v->next) v->bound=true;
    const char *conditions="";
    size_t count=f->conditions?f->conditions->len:0;
    for (size_t i=0;i<count;++i) {
        const char *guard=conversion_guard(f,child(f->conditions,i));
        if (!guard) return false;
        conditions=ce_format(a,"%s %s",conditions,guard);
    }
    const char *parameters="", *args="";
    for (Var *v=f->vars;v;v=v->next) {
        if (v->pending_sort || !v->sort || v->local || v->support_only ||
            v->input_rests || v->output_rests) return false;
        parameters=ce_format(a,"($%s %s) %s",v->token?v->token:v->name,variable_domain(f,v),parameters);
    }
    for (size_t i=2;i<j->arity;++i) {
        const char *name=ce_format(a,"index%zu",i-2);
        while (lookup(f,name)) name=ce_format(a,"%s_",name);
        parameters=ce_format(a,"%s%s($%s %s)",parameters,i>2?" ":"",name,slot_type(a,j->ports[i],0,t));
        args=ce_format(a,"%s $%s",args,name);
    }
    const char *label=quote(a,f->rule), *test=premise_name(a,j->name);
    const char *line=ce_format(a,
        "(infer %s (%s)%s (%s %s %s%s) (%s %s %s%s) --- (%s %s %s%s))\n",
        label,parameters,conditions,test,left.text,left.text,args,test,right.text,right.text,args,
        j->name,left.text,right.text,args);
    DerivedLaw *law=ce_alloc(a,sizeof(*law));
    law->reading=(Inference){.name=f->rule,.text=line,.conclusion=j,.premises=count+2,
                             .origin=r->declaration,.from_equation=true};
    if (t->last_conversion) t->last_conversion->next=law;
    else t->conversions=law;
    t->last_conversion=law;
    /* The source survives in the inference. No conversion-judgment rule
     * enters structural equality, including a constant alias. */
    if (!t->nrules || !t->nequations) return false;
    --t->nrules;
    f->readings->converted=true;
    *r=(Rule){0};
    t->simple_effects=false;
    return true;
}
