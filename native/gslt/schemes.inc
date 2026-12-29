/* Sort parameters introduce a kind of codes in the very same language.
 * The generated code for a sort has its own identity when a term also
 * uses the sort's spelling. The reverse map is kept in the Theory. */
static bool sort_scheme(GsltReader *o, CeTree *x) {
    if (!x->len) return false;
    if (tag(o,x,"SFamily") || tag(o,x,"TApplied") || tag(o,x,"TAppliedCore") ||
        tag(o,x,"CSorts") || tag(o,x,"CBoth") || strstr(label(o,x),"Poly")) return true;
    for (size_t i=0;i<x->len;++i) if (sort_scheme(o,child(x,i))) return true;
    return false;
}

static bool coded_constructor(GsltReader *o, CeTree *x) {
    return tag(o,x,"TApplied") || tag(o,x,"TAppliedCore") || tag(o,x,"TPoly") ||
        tag(o,x,"TPolyCore") || tag(o,x,"TRulePoly") || tag(o,x,"TRulePolyCore") ||
        tag(o,x,"TRulePolyParts");
}

static bool code_in_use(GsltReader *o, const ModuleValue *body, const char *name) {
    for (size_t i=0;i<body->count;++i) {
        CeTree *block=body->blocks[i];
        bool operations=tag(o,block,"BOperations"), inductive=tag(o,block,"BInductives");
        if (!operations && !inductive && !tag(o,block,"BTerms")) continue;
        CeTree *rows=child(block,operations?1:0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (tag(o,row,"TConstants")) {
                CeTree *heads=child(row,1);
                for (size_t k=0;k<heads->len;++k)
                    if (same(name,name_of(o,child(child(heads,k),0)))) return true;
            } else if (inductive) {
                if (ce_is(child(row,0)->spelling,name)) return true;
                CeTree *heads=child(row,4);
                for (size_t k=0;k<heads->len;++k)
                    if (ce_is(child(child(heads,k),0)->spelling,name)) return true;
            } else if (operations || long_constructor(o,row) || line_constructor(o,row) || coded_constructor(o,row)) {
                if (same(name,name_of(o,child(row,0)))) return true;
            }
        }
    }
    return false;
}

static const char *available_code(GsltReader *o, Theory *t, const ModuleValue *body, const char *name) {
    while (known_sort(t,name) || same(name,t->universe) || code_in_use(o,body,name) || constructor(t,name))
        name=ce_format(o->arena,"%s_",name);
    return name;
}

static bool declare_codes(GsltReader *o, Theory *t, const ModuleValue *body) {
    t->universe=available_code(o,t,body,"Sort");
    static const char *const names[]={"Arrow","Multi","HashBag","HashSet","Vec"};
    t->noperators=sizeof(names)/sizeof(*names);
    t->sort_operators=ce_alloc(o->arena,t->noperators*sizeof(*t->sort_operators));
    for (size_t i=0;i<t->noperators;++i) {
        Constructor *op=t->sort_operators+i;
        size_t n=i?1:2;
        *op=(Constructor){.name=names[i],.representative=names[i],.sort=t->universe,.arity=n,
                          .sort_code=true,.structural=true,.args=ce_alloc(o->arena,n*sizeof(Slot)),
                          .reactive=ce_alloc(o->arena,n*sizeof(bool))};
        for (size_t k=0;k<n;++k) op->args[k]=(Slot){.sort=t->universe};
    }
    t->nkinds=t->nsorts;
    t->kinds=ce_alloc(o->arena,t->nkinds*sizeof(*t->kinds));
    t->sorts[t->nsorts++]=t->universe;
    for (size_t k=0;k<t->nkinds;++k) {
        SortEntry *entry=t->kinds+k;
        entry->source=t->sorts[k];
        entry->code=code_in_use(o,body,entry->source)?
            available_code(o,t,body,entry->source):entry->source;
        for (size_t i=0;i<body->count;++i) {
            CeTree *b=body->blocks[i];
            bool inductive=tag(o,b,"BInductives");
            if (!inductive && !tag(o,b,"BTypes")) continue;
            CeTree *rows=child(b,0);
            for (size_t j=0;j<rows->len;++j) {
                CeTree *row=child(rows,j);
                if (!ce_is(child(row,0)->spelling,entry->source)) continue;
                if (inductive) {
                    entry->indexed=true;
                    entry->arity=child(row,1)->len+child(row,2)->len;
                } else if (tag(o,row,"SFamily")) {
                    CeTree *parameters=child(row,1);
                    entry->arity=parameters->len;
                    if (!entry->arity) return ce_error(o->error,row->offset,"a sort family needs a parameter");
                    for (size_t p=0;p<parameters->len;++p) for (size_t q=0;q<p;++q)
                        if (ce_equal(child(parameters,p)->spelling,child(parameters,q)->spelling))
                            return ce_error(o->error,row->offset,"duplicate parameter of sort family %s",entry->source);
                }
            }
        }
        Constructor *c=begin_constructor(o,t,body->where,entry->code,t->universe,entry->arity);
        if (!c) return false;
        c->sort_code=true;
        for (size_t j=0;j<c->arity;++j)
            c->args[j]=(Slot){.name=ce_format(o->arena,"a%zu",c->arity-j),.sort=t->universe};
    }
    for (size_t k=0;k<t->nkinds;++k) t->sorts[k]=t->kinds[k].code;
    t->string_sort=sort_code_name(t,t->string_sort);
    t->integer_sort=sort_code_name(t,t->integer_sort);
    t->boolean_sort=sort_code_name(t,t->boolean_sort);
    t->decimal_sort=sort_code_name(t,t->decimal_sort);
    for (size_t i=0;i<t->nexports;++i) t->exports[i]=sort_code_name(t,t->exports[i]);
    return true;
}

/* Structural sort expressions are native operations, so their heads
 * use the unquoted spelling even if a constructor shares the name. */
static void code_operators(CeArena *a, const Theory *t, FILE *out) {
    const char *kind=quote(a,t->universe);
    for (size_t i=0;i<t->noperators;++i) {
        Constructor *op=t->sort_operators+i;
        fprintf(out,"(result-sort %s %s)\n",op->name,kind);
        for (size_t k=0;k<op->arity;++k)
            fprintf(out,"(congruence %s %zu %s)\n",op->name,k,kind);
    }
}

typedef struct {
    GsltReader *o;
    Theory *t;
    const char **parameters;
    size_t count;
} SortScope;

static bool sort_fields(SortScope *s, CeTree *names, Slot *ports) {
    if (!names) return true;
    CeArena *a=s->o->arena;
    s->count=names->len;
    s->parameters=ce_alloc(a,s->count*sizeof(*s->parameters));
    for (size_t i=0;i<s->count;++i) {
        const char *key=name_of(s->o,child(names,i));
        if (!key) return false;
        for (size_t j=0;j<i;++j) if (same(key,s->parameters[j]))
            return ce_error(s->o->error,names->offset,"duplicate sort parameter %s",key);
        s->parameters[i]=key;
        if (ports) {
            ports[i]=(Slot){.name=key,.type=index_type(a,INDEX_HEAD,s->t->universe,0),.position=i};
            ports[i]=gslt_instance_slot(a,s->t,ports[i],NULL,NULL);
        }
    }
    return true;
}

/* A TyColl node is the grammar's unary application. Structural
 * collection heads and ordinary one-parameter families have distinct
 * meanings. */
static IndexType *scheme_type(SortScope *s, CeTree *type, bool as_term);

static IndexType *scheme_head(SortScope *s, CeTree *key, CeTree *first, CeTree *more, bool as_term) {
    GsltReader *o=s->o;
    const char *name=name_of(o,key);
    if (!name) return NULL;
    size_t n=(first?1:0)+(more?more->len:0);
    for (size_t i=0;!exported_name(o,key) && i<s->count;++i) if (same(name,s->parameters[i])) {
        if (n) return NULL;
        IndexType *x=index_type(o->arena,INDEX_PORT,name,0);
        x->position=i;
        return x;
    }
    const SortEntry *k=original_sort(s->t,name);
    if (!n && !s->t->universe && known_sort(s->t,name)) return index_type(o->arena,INDEX_HEAD,name,0);
    bool builtin=n==1 && collection_kind(name,false);
    if (!builtin && (!k || k->arity!=n || (k->indexed && n))) return NULL;
    IndexType *x=index_type(o->arena,builtin?INDEX_BUILTIN:INDEX_HEAD,builtin?name:k->code,n);
    if (first && !(x->args[0]=scheme_type(s,first,as_term))) return NULL;
    for (size_t i=0;more && i<more->len;++i)
        if (!(x->args[i+(first?1:0)]=scheme_type(s,child(child(more,i),0),as_term))) return NULL;
    return x;
}

static IndexType *scheme_type(SortScope *s, CeTree *type, bool as_term) {
    GsltReader *o=s->o;
    if (tag(o,type,"TyBase")) return scheme_head(s,child(type,0),NULL,NULL,as_term);
    if (tag(o,type,"TyColl") || tag(o,type,"TyApp"))
        return scheme_head(s,child(type,0),child(type,1),type->len==3?child(type,2):NULL,as_term);
    if (tag(o,type,"TyMultiArrow")) {
        IndexType *x=index_type(o->arena,INDEX_FUNCTION,NULL,2);
        x->quoted_operands=as_term;
        x->args[0]=index_type(o->arena,INDEX_BUILTIN,"Multi",1);
        x->args[0]->args[0]=scheme_head(s,child(type,0),NULL,NULL,as_term);
        x->args[1]=scheme_type(s,child(type,1),as_term);
        return x->args[0]->args[0] && x->args[1]?x:NULL;
    }
    if (tag(o,type,"TyArrow")) {
        IndexType *x=index_type(o->arena,INDEX_FUNCTION,NULL,2);
        x->quoted_operands=as_term;
        for (size_t i=0;i<2;++i)
            if (!(x->args[i]=scheme_type(s,child(type,i),as_term))) return NULL;
        return x;
    }
    return NULL;
}

static bool variable_block(GsltReader *o, Theory *t, CeTree *domain, CeTree *body, Slot *slot) {
    SortScope scope={.o=o,.t=t};
    IndexType *x=index_type(o->arena,INDEX_FUNCTION,NULL,2);
    x->args[1]=scheme_type(&scope,body,false);
    x->args[0]=index_type(o->arena,INDEX_BUILTIN,"Multi",1);
    x->args[0]->args[0]=domain?scheme_head(&scope,domain,NULL,NULL,false):x->args[1];
    if (!x->args[0]->args[0] || !x->args[1] || (!domain && !tag(o,body,"TyBase")))
        return ce_error(o->error,body->offset,"ill-sorted block of binders");
    for (IndexType *y=x->args[1];index_arrow(y);y=y->args[1])
        if (y->args[0]->form==INDEX_BUILTIN && same(y->args[0]->name,"Multi"))
            return ce_error(o->error,body->offset,"nested variable blocks need separate fields");
    slot->type=x;
    *slot=gslt_instance_slot(o->arena,t,*slot,NULL,NULL);
    return true;
}

static bool fixed_scheme_slot(GsltReader *o, Theory *t, CeTree *type, Slot *slot) {
    SortScope scope={.o=o,.t=t};
    slot->type=scheme_type(&scope,type,false);
    if (!slot->type) return ce_error(o->error,type->offset,"ill-sorted family application");
    *slot=gslt_instance_slot(o->arena,t,*slot,NULL,NULL);
    return true;
}

static bool scheme_port(SortScope *s, Slot *slot, size_t i, const char *name, CeTree *type, bool as_term) {
    GsltReader *o=s->o;
    if (!name || !(slot->type=scheme_type(s,type,as_term)))
        return ce_error(o->error,type->offset,"ill-sorted parameter of a scheme");
    slot->name=name;
    slot->position=i;
    *slot=gslt_instance_slot(o->arena,s->t,*slot,NULL,NULL);
    if (slot->type->form==INDEX_BUILTIN) {
        const char **args=ce_alloc(o->arena,s->count*sizeof(*args));
        for (size_t j=0;j<s->count;++j) args[j]=ce_format(o->arena,"$%s",s->parameters[j]);
        const char *element=index_sort(o->arena,s->t,slot->type->args[0],args,NULL);
        slot->collection=structural_collection(o,s->t,collection_kind(slot->type->name,false),element,true);
    }
    if (as_term && slot->type->form==INDEX_HEAD && !slot->type->count)
        slot->wire=index_text(o->arena,s->t,slot->type,NULL,NULL,true);
    return true;
}

static void parameter_spelling(IndexType *type, Slot *parameters) {
    if (type->form==INDEX_PORT) type->name=parameters[type->position].name;
    for (size_t i=0;i<type->count;++i) parameter_spelling(type->args[i],parameters);
}

/* A sort parameter and an object field may have the same source name.
 * The target telescope has one namespace. Rename the hidden parameter
 * and only its positionally resolved references. */
static void distinct_parameters(GsltReader *o, Theory *t, Slot *ports, size_t hidden, size_t n,
                                IndexType *result) {
    bool changed=false;
    for (size_t i=0;i<hidden;++i) {
        for (size_t j=0;j<n;) {
            if ((j>=i && j<hidden) || !same(ports[i].name,ports[j].name)) { ++j; continue; }
            ports[i].name=ce_format(o->arena,"%s_",ports[i].name);
            changed=true;
            j=0;
        }
    }
    if (!changed) return;
    for (size_t i=hidden;i<n;++i) {
        Slot *p=ports+i;
        parameter_spelling(p->type,ports);
        const char *binder=p->binder;
        *p=gslt_instance_slot(o->arena,t,*p,NULL,NULL);
        if (p->type->form==INDEX_HEAD && !p->type->count)
            p->wire=index_text(o->arena,t,p->type,NULL,NULL,true);
        if (binder && p->levels) p->binder=p->names[0]=binder;
    }
    parameter_spelling(result,ports);
}

static bool scheme_constructor(GsltReader *o, Theory *t, CeTree *row) {
    bool applied=tag(o,row,"TApplied") || tag(o,row,"TAppliedCore");
    bool line=tag(o,row,"TRulePoly") || tag(o,row,"TRulePolyCore") || tag(o,row,"TRulePolyParts");
    CeTree *params=applied?NULL:child(row,1);
    CeTree *body=child(row,row->len-1);
    if (line && !tag(o,body,"RBody")) return ce_error(o->error,row->offset,"a sort scheme cannot erase collection laws");
    CeTree *fields=line?child(body,1):child(row,applied?1:2);
    size_t hidden=params?params->len:0;
    Slot *ports=ce_alloc(o->arena,(hidden+fields->len)*sizeof(*ports));
    SortScope scope={.o=o,.t=t};
    if (!sort_fields(&scope,params,ports)) return false;
    size_t count=hidden;
    for (size_t i=0;i<fields->len;++i) {
        CeTree *p=child(fields,i);
        if (line && tag(o,p,"RITerminal")) continue;
        if (line && !tag(o,p,"RIName") && !tag(o,p,"RICategory"))
            return ce_error(o->error,p->offset,"expected a sort parameter or named field");
        bool named=!tag(o,p,"RICategory");
        const char *key=named?name_of(o,child(p,p->len-2)):ce_format(o->arena,"x%zu",count);
        if (!scheme_port(&scope,ports+count,count,key,child(p,p->len-1),true)) return false;
        for (size_t j=hidden;j<count;++j) if (same(ports[j].name,key))
            return ce_error(o->error,p->offset,"duplicate field of a scheme");
        if (tag(o,p,"TPBinder")) {
            if (!ports[count].levels) return false;
            ports[count].binder=ports[count].names[0]=name_of(o,child(p,0));
        }
        ++count;
    }
    if (line && tag(o,row,"TRulePolyParts")) {
        CeTree *written=child(row,2);
        if (written->len!=count-hidden) return false;
        Slot *ordered=ce_alloc(o->arena,count*sizeof(*ordered));
        memcpy(ordered,ports,hidden*sizeof(*ordered));
        for (size_t j=0;j<written->len;++j) {
            CeTree *p=child(written,j);
            if (!tag(o,p,"RPName")) return false;
            const char *key=name_of(o,child(p,0));
            size_t k=hidden;
            while (k<count && !same(ports[k].name,key)) ++k;
            if (k==count) return false;
            ordered[hidden+j]=ports[k];
            ordered[hidden+j].position=hidden+j;
            ports[k].name=NULL;
        }
        ports=ordered;
    }
    IndexType *x=applied?scheme_head(&scope,child(row,3),NULL,child(row,4),true):
                         scheme_type(&scope,line?child(body,0):body,true);
    if (!x) return ce_error(o->error,row->offset,"wrong or unknown result of a sort scheme");
    distinct_parameters(o,t,ports,hidden,count,x);
    const char *name=name_of(o,child(row,0));
    Constructor *c=begin_constructor(o,t,row,name,t->universe,count);
    if (!c) return false;
    c->args=ports;
    c->sort=index_sort(o->arena,t,x,NULL,NULL);
    c->telescope=ce_alloc(o->arena,sizeof(*c->telescope));
    *c->telescope=(Telescope){.result=x,.hidden=hidden,.scheme=true,
        .text=index_signature(o->arena,c->args,count,index_text(o->arena,t,x,NULL,NULL,true))};
    return true;
}

static bool scheme_judgment(GsltReader *o, Theory *t, CeTree *row) {
    const char *observe=tag(o,row,"JStepPoly")?"~>":tag(o,row,"JPathPoly")?"~>*":
                        tag(o,row,"JEquationPoly")?"=":NULL;
    if (!observe && !tag(o,row,"JInputsPoly") && !tag(o,row,"JOutputsPoly")) return false;
    const char *name=name_of(o,child(row,0));
    if (!name || judgment(t,name)) return ce_error(o->error,row->offset,"duplicate judgment");
    CeTree *params=child(row,1), *left=child(row,2), *right=row->len==4?child(row,3):NULL;
    Judgment *j=t->judgments+t->njudgments++;
    j->name=name;
    j->observation=observe;
    j->inputs=params->len+left->len;
    j->arity=j->inputs+(right?right->len:0);
    j->ports=ce_alloc(o->arena,j->arity*sizeof(*j->ports));
    SortScope scope={.o=o,.t=t};
    if (!sort_fields(&scope,params,j->ports) || !params->len) return false;
    for (size_t i=params->len;i<j->arity;++i) {
        CeTree *p=i<j->inputs?child(left,i-params->len):child(right,i-j->inputs);
        if (!tag(o,p,"JSort")) return false;
        const char *key=ce_format(o->arena,"index%zu",i-params->len);
        for (size_t k=0;k<i;) {
            if (!same(j->ports[k].name,key)) { ++k; continue; }
            key=ce_format(o->arena,"%s_",key);
            k=0;
        }
        if (!scheme_port(&scope,j->ports+i,i,key,child(p,0),false)) return false;
    }
    if (observe && (left->len!=1 || !right || right->len!=1 ||
        (same(observe,"=") && !same(j->ports[j->inputs-1].wire,j->ports[j->inputs].wire))))
        return ce_error(o->error,row->offset,"a computed judgment needs two compatible endpoint ports");
    index_mode(o->arena,j);
    j->telescope->hidden=params->len;
    j->telescope->scheme=true;
    return true;
}
