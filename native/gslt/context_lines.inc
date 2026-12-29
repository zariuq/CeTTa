/* Compact context declarations elaborate through the same step
 * premise and ordinary scoped rule compiler as a written congruence.
 * In particular, a surrounding higher-order field can require a full
 * guarded rewrite even when the sole moving field is unbound. */
static CeTree *context_parameter(GsltReader *o, Theory *t, CeTree *at, const char *name) {
    while (constructor(t,name)) name=ce_format(o->arena,"%s_",name);
    CeTree *arg=clause_form(o,at,"PVar",1);
    if (!arg) return NULL;
    child(arg,0)=clause_token(o,at,name);
    return arg;
}

static CeTree *context_term(GsltReader *o, Theory *t, Constructor *c, size_t index, CeTree *value) {
    CeTree *at=c->context_line;
    if (c->kind) {
        const char *form=c->kind==BAG?"PBagRest":c->kind==SET?"PSetRest":"PVecRest";
        CeTree *literal=clause_form(o,at,form,2);
        CeTree *item=clause_form(o,at,"EElem",1);
        CeTree *tail=context_parameter(o,t,at,"rest");
        if (!literal || !item || !tail) return NULL;
        child(item,0)=value;
        child(literal,0)=list_of(o,at,1);
        child(child(literal,0),0)=item;
        child(literal,1)=child(tail,0);
        return literal;
    }
    CeTree *args=list_of(o,at,c->arity), *term=clause_form(o,at,"PCall",2);
    if (!term) return NULL;
    child(term,0)=clause_token(o,at,gslt_quoted_label(o->arena,c->name));
    child(term,1)=args;
    for (size_t j=0;j<c->arity;++j) {
        CeTree *arg=j==index?value:context_parameter(o,t,at,ce_format(o->arena,"x%zu",j+1));
        if (!arg) return NULL;
        if (j==index && !c->args[j].variadic) for (size_t k=0;k<c->args[j].levels;++k) {
            CeTree *body=clause_form(o,at,"PBinderAnon",1);
            if (!body) return NULL;
            child(body,0)=arg;
            arg=body;
        }
        CeTree *field=child(args,j)=clause_form(o,at,"CArg",1);
        if (!field) return NULL;
        child(field,0)=arg;
    }
    return term;
}

static bool line_contexts(GsltReader *o, Theory *t, LawBook *book, Constructor *c) {
    CeTree *at=c->context_line;
    for (size_t k=0;k<c->ncontexts;++k) {
        size_t index=c->contexts[k];
        const char *name=ce_format(o->arena,"%s:%zu",c->name,index+1);
        CeTree *s=context_parameter(o,t,at,"s"), *u=context_parameter(o,t,at,"t");
        CeTree *step=clause_form(o,at,"PrStep",2), *head=clause_form(o,at,"CName",1);
        CeTree *row=clause_form(o,at,"RwIf",4);
        if (!s || !u || !step || !head || !row || c->wrapped || c->args[index].collection) return false;
        child(step,0)=s;
        child(step,1)=u;
        child(head,0)=clause_token(o,at,name);
        child(row,0)=list_of(o,at,1);
        child(row,1)=list_of(o,at,1);
        child(child(row,0),0)=head;
        child(child(row,1),0)=step;
        child(row,2)=context_term(o,t,c,index,s);
        child(row,3)=context_term(o,t,c,index,u);
        if (!child(row,2) || !child(row,3)) return false;
        size_t before=t->nrules;
        if (c->args[index].variadic) {
            for (size_t i=0;i<before;++i) if (same(t->rules[i].name,name)) return false;
            Rule *rule=&t->rules[t->nrules++];
            *rule=(Rule){.name=name,.declaration=row,.source=child(row,2),.from=c->sort,.step_premise=true};
            reactive_slot(o,t,rule,c,index);
        } else {
            ClauseName label={.name=name};
            if (!compile_row(o,t,book,row,head,t->nblocks,false,&label)) return false;
        }
        Rule *emitted=t->rules+before;
        if (t->nrules!=before+1 || (c->kind && emitted->owner!=c)) return false;
        emitted->block=c->introduced;
    }
    return true;
}
