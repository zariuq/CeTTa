/* Family and operation declarations have one representation for the
 * emitted telescope, the rule compiler and instantiated object ports.
 * An index application is a tree. Substitution selects entire arguments
 * at their declaration positions and never searches rendered text. */
static IndexType *index_type(CeArena *a, IndexForm form, const char *name, size_t count) {
    IndexType *x=ce_alloc(a,sizeof(*x));
    *x=(IndexType){.form=form,.name=name,.count=count};
    if (count) x->args=ce_alloc(a,count*sizeof(*x->args));
    return x;
}

/* A nullary family supplied as a term is written ("Nat"). At the
 * top of a sort its name suffices, as in every ordinary declaration. */
static const char *sort_value(const Theory *t, const char *value) {
    if (!value || value[0]!='(' || value[1]!='"') return value;
    size_t n=strlen(value);
    if (n<5 || strcmp(value+n-2,"\")")) return value;
    for (size_t i=0;i<t->nterms;++i) {
        const Constructor *c=t->terms+i;
        if (!c->arity && ((c->telescope && c->telescope->family) || c->sort_code) &&
            strlen(c->name)==n-4 && !memcmp(c->name,value+2,n-4)) return c->name;
    }
    return value;
}

static const char *index_text(CeArena *a, const Theory *t, const IndexType *x,
                              const char *const *values, const char *const *locals, bool value) {
    if (x->form==INDEX_PORT || x->form==INDEX_LOCAL) {
        const char *const *args=x->form==INDEX_PORT ? values : locals;
        const char *term=args?args[x->position]:NULL;
        if (!term) return x->name;
        const char *base=value?term:sort_value(t,term);
        return base!=term?quote(a,base):base;
    }
    if (x->form==INDEX_FUNCTION || x->form==INDEX_SECTION) {
        const char *domain=index_text(a,t,x->args[0],values,locals,x->quoted_operands);
        const char *body=index_text(a,t,x->args[1],values,locals,x->quoted_operands);
        return x->form==INDEX_FUNCTION?ce_format(a,"(Arrow %s %s)",domain,body):
            ce_format(a,"(Pi %s (%s. %s))",domain,x->name,body);
    }
    bool builtin=x->form==INDEX_BUILTIN;
    const char *term=builtin?x->name:quote(a,x->name);
    if (!x->count && !value) return term;
    for (size_t i=0;i<x->count;++i)
        term=ce_format(a,"%s %s",term,index_text(a,t,x->args[i],values,locals,!builtin));
    return ce_format(a,"(%s)",term);
}

static const char *index_sort(CeArena *a, const Theory *t, const IndexType *x,
                              const char *const *values, const char *const *locals) {
    if (x->form==INDEX_HEAD && !x->count) return x->name;
    if (x->form==INDEX_PORT || x->form==INDEX_LOCAL) {
        const char *const *args=x->form==INDEX_PORT ? values : locals;
        return args && args[x->position]?sort_value(t,args[x->position]):x->name;
    }
    return index_text(a,t,x,values,locals,false);
}

const char *gslt_instance_sort(CeArena *a, const Theory *t, const Constructor *c,
                               const char *const *values) {
    return c->telescope?index_sort(a,t,c->telescope->result,values,NULL):c->sort;
}

static bool index_arrow(const IndexType *type) {
    return type->form==INDEX_FUNCTION || type->form==INDEX_SECTION;
}

/* Preserve the element family at the actual arguments of a telescope.
 * The element can itself be another collection. In particular it may
 * mention an earlier variable, which is not a closed object to parse. */
static Constructor *collection_instance(GsltReader *o, Theory *t, const IndexType *type,
                                        const char *const *values) {
    if (!type || type->form!=INDEX_BUILTIN || type->count!=1) return NULL;
    Collection kind=collection_kind(type->name,false);
    if (!kind) return NULL;
    collection_instance(o,t,type->args[0],values);
    const char *element=index_sort(o->arena,t,type->args[0],values,NULL);
    return structural_collection(o,t,kind,element,true);
}

static const char *open_indices(CeArena *a, const CeAtom *x, const char *const *values, size_t count,
                                size_t lift) {
    if (x->kind==CE_ATOM_LIST) {
        const char *text="(";
        for (size_t i=0;i<x->len;++i) {
            const char *part=open_indices(a,x->items[i],values,count,lift);
            if (!part) return NULL;
            text=ce_format(a,"%s%s%s",text,i?" ":"",part);
        }
        return ce_format(a,"%s)",text);
    }
    if (x->kind==CE_ATOM_TEXT) return (char *)ce_quoted(a,x->text).data;
    const char *name=atom_text(x);
    if (!name || name[0]!='^') return name;
    char *end=NULL;
    errno=0;
    unsigned long k=strtoul(name+1,&end,10);
    if (errno || *end || end==name+1 || k>SIZE_MAX-lift) return NULL;
    return k<count ? values[count-1-k] : ce_format(a,"^%zu",(size_t)k-count+lift);
}

/* Bound indices inside a fibre are relative to the field's context.
 * Quoted global labels are never interpreted as index references. */
const char *gslt_open_indices(CeArena *a, const Theory *t, const char *sort,
                              const char *const *values, size_t count, size_t lift) {
    if (!t->indexed || !sort || !strchr(sort,'^')) return sort;
    CeError error={0};
    CeAtom *x=NULL;
    if (!ce_atom_read(a,ce_cstr(a,sort),&x,&error)) return NULL;
    return sort_value(t,open_indices(a,x,values,count,lift));
}

static const char *const *lift_values(CeArena *a, const Theory *t, Slot slot,
                                      const char *const *values, size_t depth) {
    if (!depth || !values) return values;
    const char **changed=NULL;
    for (size_t i=0;i<slot.position;++i) if (values[i] && strchr(values[i],'^')) {
        if (!changed) {
            changed=ce_alloc(a,slot.position*sizeof(*changed));
            memcpy(changed,values,slot.position*sizeof(*changed));
        }
        changed[i]=gslt_open_indices(a,t,values[i],NULL,0,depth);
    }
    return changed?changed:values;
}

Slot gslt_instance_slot(CeArena *a, const Theory *t, Slot slot,
                        const char *const *values, const char *const *locals) {
    IndexType *type=slot.type;
    if (!type) return slot;
    slot.actual=values;
    slot.wire=index_text(a,t,type,values,NULL,false);
    slot.levels=0;
    for (IndexType *p=type;index_arrow(p);p=p->args[1]) ++slot.levels;
    if (slot.levels) {
        const char **bound=values && !locals?ce_alloc(a,slot.levels*sizeof(*bound)):NULL;
        slot.domains=ce_alloc(a,slot.levels*sizeof(*slot.domains));
        slot.names=ce_alloc(a,slot.levels*sizeof(*slot.names));
        for (size_t i=0;i<slot.levels;++i) {
            if (bound) for (size_t j=0;j<i;++j) bound[j]=ce_format(a,"^%zu",i-1-j);
            IndexType *domain=type->args[0];
            if (!i && domain->form==INDEX_BUILTIN && same(domain->name,"Multi")) {
                slot.variadic=true;
                domain=domain->args[0];
            }
            slot.domains[i]=index_sort(a,t,domain,bound?lift_values(a,t,slot,values,i):values,bound?bound:locals);
            slot.names[i]=type->name;
            type=type->args[1];
        }
        if (bound) {
            for (size_t i=0;i<slot.levels;++i) bound[i]=ce_format(a,"^%zu",slot.levels-1-i);
            locals=bound;
            values=lift_values(a,t,slot,values,slot.levels);
        }
        slot.binder=slot.names[0];
    }
    slot.sort=index_sort(a,t,type,values,locals);
    return slot;
}

typedef struct {
    GsltReader *o;
    Theory *theory;
    Slot *ports;
    size_t declared;
    const char **local, **printed;
    size_t bound;
    bool judgment;
} IndexScope;

static IndexType *index_name(IndexScope *s, const char *name, size_t count) {
    CeArena *a=s->o->arena;
    for (size_t i=s->bound;i--;) if (same(s->local[i],name)) {
        if (count) return NULL;
        IndexType *x=index_type(a,INDEX_LOCAL,s->printed[i],0);
        x->position=i;
        return x;
    }
    for (size_t i=s->declared;i--;) if (same(s->ports[i].name,name)) {
        if (count) return NULL;
        IndexType *x=index_type(a,INDEX_PORT,name,0);
        x->position=i;
        return x;
    }
    return index_type(a,INDEX_HEAD,sort_code_name(s->theory,name),count);
}

static IndexType *inductive_type(IndexScope *s, CeTree *type) {
    GsltReader *o=s->o;
    if (tag(o,type,"ITArrow")) {
        IndexType *x=index_type(o->arena,INDEX_FUNCTION,NULL,2);
        x->quoted_operands=!s->judgment;
        for (size_t i=0;i<2;++i)
            if (!(x->args[i]=inductive_type(s,child(type,i)))) return NULL;
        return x;
    }
    CeTree *head=type;
    size_t n=0;
    while (tag(o,head,"ITApp")) { ++n; head=child(head,0); }
    if (!tag(o,head,"ITName")) return NULL;
    const char *name=name_of(o,child(head,0));
    IndexType *x=!name?NULL:exported_name(o,child(head,0))?
        index_type(o->arena,INDEX_HEAD,sort_code_name(s->theory,name),n):index_name(s,name,n);
    if (!x) return NULL;
    /* A unary structural type and an indexed family can share a
     * spelling. A family such as Vec A n has two arguments. */
    if (n==1 && x->form==INDEX_HEAD && collection_kind(name,false) && !known_sort(s->theory,x->name)) {
        x->form=INDEX_BUILTIN;
        x->name=name;
    }
    for (size_t i=n;i--;) {
        if (!(x->args[i]=inductive_type(s,child(type,1)))) return NULL;
        type=child(type,0);
    }
    return x;
}

/* Locals scope only over the remaining domains and the result of this
 * section. Renaming a shadowing binder does not change a reference to
 * a field in the surrounding telescope. */
static const char *index_binder(IndexScope *s, const char *name) {
    for (;;) {
        bool used=false;
        for (size_t i=0;i<s->declared;++i) used|=same(name,s->ports[i].name);
        for (size_t i=0;i<s->bound;++i) used|=same(name,s->printed[i]);
        if (!used) return name;
        name=ce_format(s->o->arena,"%s_",name);
    }
}

static IndexType *section_type(IndexScope scope, CeTree *row) {
    GsltReader *o=scope.o;
    CeTree *binders=child(row,1);
    scope.local=ce_alloc(o->arena,binders->len*sizeof(*scope.local));
    scope.printed=ce_alloc(o->arena,binders->len*sizeof(*scope.printed));
    IndexType *type=NULL, **at=&type;
    for (size_t i=0;i<binders->len;++i) {
        CeTree *binding=child(binders,i);
        const char *key=name_of(o,child(binding,0));
        if (!key) return NULL;
        const char *name=index_binder(&scope,key);
        IndexType *pi=*at=index_type(o->arena,INDEX_SECTION,name,2);
        pi->quoted_operands=!scope.judgment;
        if (!(pi->args[0]=inductive_type(&scope,child(binding,1)))) return NULL;
        scope.local[i]=key;
        scope.printed[i]=name;
        ++scope.bound;
        at=pi->args+1;
    }
    *at=inductive_type(&scope,child(row,2));
    return *at?type:NULL;
}

static bool index_global(IndexScope *s, CeTree *families, const char *name) {
    if (!families) return false;
    for (size_t i=0;i<families->len;++i) {
        CeTree *row=child(families,i), *terms=child(row,4);
        if (ce_is(child(row,0)->spelling,name)) return !exported_name(s->o,child(row,0));
        for (size_t j=0;j<terms->len;++j)
            if (ce_is(child(child(terms,j),0)->spelling,name)) return true;
    }
    return constructor(s->theory,name)!=NULL;
}

static bool index_fields(IndexScope *scope, CeTree *families, CeTree *rows) {
    if (!rows) return true;
    GsltReader *o=scope->o;
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        if (tag(o,row,"OPSimple")) row=child(row,0);
        const char *name=name_of(o,child(row,0));
        if (!name || index_global(scope,families,name))
            return ce_error(o->error,row->offset,"a parameter shadows a family or constructor");
        Slot *p=scope->ports+scope->declared;
        p->position=scope->declared;
        p->name=name;
        for (size_t j=0;j<scope->declared;++j) if (same(name,scope->ports[j].name))
            return ce_error(o->error,row->offset,"duplicate telescope parameter %s",name);
        p->type=tag(o,row,"OPLocals")?section_type(*scope,row):inductive_type(scope,child(row,1));
        if (!p->type) return ce_error(o->error,row->offset,"cannot form the domain of %s",name);
        *p=gslt_instance_slot(o->arena,scope->theory,*p,NULL,NULL);
        ++scope->declared;
    }
    return true;
}

static const char *index_signature(CeArena *a, const Slot *ports, size_t count, const char *result) {
    const char *text=ce_format(a,"(result %s)",result);
    for (size_t i=count;i--;) text=ce_format(a,"(Pi %s (%s. %s))",ports[i].wire,ports[i].name,text);
    return text;
}

static bool index_constructor(GsltReader *o, Theory *t, CeTree *families, CeTree *row,
                              CeTree *params, CeTree *fields, CeTree *result, size_t block,
                              const char *family, size_t indices) {
    const char *name=name_of(o,child(row,0));
    size_t hidden=params?params->len:0;
    IndexScope scope={.o=o,.theory=t};
    scope.ports=ce_alloc(o->arena,(hidden+fields->len)*sizeof(*scope.ports));
    if (!name || !index_fields(&scope,families,params) || !index_fields(&scope,families,fields)) return false;
    IndexType *x=inductive_type(&scope,result);
    if (!x) return ce_error(o->error,result->offset,"cannot form the result of %s",name);
    if (family) {
        if (x->form!=INDEX_HEAD || !same(x->name,sort_code_name(t,family)) || x->count!=hidden+indices)
            return ce_error(o->error,result->offset,"wrong family or index arity in %s",name);
        for (size_t i=0;i<hidden;++i)
            if (x->args[i]->form!=INDEX_PORT || x->args[i]->position!=i)
                return ce_error(o->error,result->offset,"constructor %s changes family parameter %zu",name,i);
    }
    const char *category=x->form==INDEX_HEAD && !t->operations_only?x->name:"Type";
    Constructor *c=begin_constructor(o,t,row,name,category,scope.declared);
    if (!c) return false;
    c->introduced=block;
    c->args=scope.ports;
    c->sort=index_sort(o->arena,t,x,NULL,NULL);
    c->telescope=ce_alloc(o->arena,sizeof(*c->telescope));
    c->telescope->result=x;
    c->telescope->family=families && !family;
    c->telescope->text=index_signature(o->arena,c->args,c->arity,index_text(o->arena,t,x,NULL,NULL,false));
    if (t->universe && c->telescope->family) {
        Constructor *code=constructor(t,sort_code_name(t,c->name));
        if (!code || !code->sort_code || code->arity!=c->arity) return false;
        code->args=c->args;
        code->telescope=ce_alloc(o->arena,sizeof(*code->telescope));
        code->telescope->family=true;
        code->telescope->result=index_type(o->arena,INDEX_HEAD,t->universe,0);
        code->telescope->text=index_signature(o->arena,c->args,c->arity,quote(o->arena,t->universe));
    }
    return true;
}

static bool index_block(GsltReader *o, Theory *t, CeTree *b, size_t block) {
    bool operations=tag(o,b,"BOperations");
    CeTree *rows=child(b,operations?1:0);
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        if (operations) {
            if (!index_constructor(o,t,NULL,row,NULL,child(row,1),child(row,2),block,NULL,0)) return false;
            continue;
        }
        CeTree *params=child(row,1), *indices=child(row,2), *terms=child(row,4);
        const char *family=name_of(o,child(row,0));
        if (!family || !index_constructor(o,t,rows,row,params,indices,child(row,3),block,NULL,0)) return false;
        for (size_t j=0;j<terms->len;++j) {
            CeTree *member=child(terms,j);
            if (!tag(o,member,"IConstructor")) {
                /* An ordinary replacement can expose a nondependent
                 * member at the same sort and declaration position. */
                size_t at=t->nterms;
                if (params->len || indices->len || !declaration(o,t,member) || t->nterms!=at+1 ||
                    !same(t->terms[at].sort,sort_code_name(t,family))) return false;
                t->terms[at].introduced=block;
                continue;
            }
            if (!index_constructor(o,t,rows,member,params,child(member,1),child(member,2),
                                   block,family,indices->len)) return false;
        }
    }
    return true;
}

/* Validate all declarations after installing the heads, so mutually
 * visible family declarations can refer to each other. Each domain
 * was parsed before adding its own binder. */
typedef struct IndexLocal {
    const char *sort;
    size_t position;
    struct IndexLocal *prior;
} IndexLocal;

static const char *index_type_of(GsltReader *, Theory *, Slot *, IndexLocal *, IndexType *);

/* A freestanding Operations block is an interface. Infer the required
 * families from its telescope, checking every occurrence. Joining the
 * block to a presentation checks the complete telescope against the
 * actual family declarations instead. */
static const char *required_family(GsltReader *o, Theory *t, Slot *ports, IndexLocal *scope, IndexType *x) {
    if (same(x->name,"Type")) return NULL;
    RequiredFamily **entry=&t->required;
    while (*entry && !same((*entry)->name,x->name)) entry=&(*entry)->next;
    if (!*entry) {
        *entry=ce_alloc(o->arena,sizeof(**entry));
        **entry=(RequiredFamily){.name=x->name,.arity=x->count,
                                 .domains=ce_alloc(o->arena,x->count*sizeof(const char *))};
    }
    RequiredFamily *family=*entry;
    if (family->arity!=x->count) return NULL;
    for (size_t i=0;i<x->count;++i) {
        const char *kind=index_type_of(o,t,ports,scope,x->args[i]);
        if (!kind || (family->domains[i] && !same(kind,family->domains[i]))) return NULL;
        family->domains[i]=kind;
    }
    return "Type";
}

static const char *index_type_of(GsltReader *o, Theory *t, Slot *ports, IndexLocal *scope, IndexType *x) {
    if (x->form==INDEX_PORT) return ports[x->position].sort;
    if (x->form==INDEX_LOCAL) {
        for (IndexLocal *it=scope;it;it=it->prior) if (it->position==x->position) return it->sort;
        return NULL;
    }
    if (x->form!=INDEX_HEAD) return NULL;
    Constructor *c=constructor(t,x->name);
    if (!c && t->operations_only) return required_family(o,t,ports,scope,x);
    if (!c || x->count!=c->arity || c->element) return NULL;
    const char **values=ce_alloc(o->arena,c->arity*sizeof(*values));
    for (size_t i=0;i<x->count;++i) {
        Slot p=gslt_instance_slot(o->arena,t,c->args[i],values,NULL);
        if (p.levels || !same(p.sort,index_type_of(o,t,ports,scope,x->args[i]))) return NULL;
        values[i]=index_text(o->arena,t,x->args[i],NULL,NULL,true);
    }
    return gslt_instance_sort(o->arena,t,c,values);
}

static bool index_domain(GsltReader *o, Theory *t, Slot *ports, IndexLocal *scope, IndexType *x) {
    if (x->form==INDEX_BUILTIN)
        return x->count==1 && collection_kind(x->name,false) &&
               index_domain(o,t,ports,scope,x->args[0]);
    if (index_arrow(x)) {
        if (!index_domain(o,t,ports,scope,x->args[0])) return false;
        IndexLocal local={index_sort(o->arena,t,x->args[0],NULL,NULL),scope?scope->position+1:0,scope};
        return index_domain(o,t,ports,x->form==INDEX_SECTION?&local:scope,x->args[1]);
    }
    if (x->form==INDEX_HEAD) {
        if (t->operations_only && !known_sort(t,x->name) && !constructor(t,x->name))
            return required_family(o,t,ports,scope,x)!=NULL;
        if (!known_sort(t,x->name)) return false;
        Constructor *head=constructor(t,x->name);
        if (!head || !head->telescope || !head->telescope->family) return !x->count;
        if (head->arity!=x->count) return false;
    }
    const char *sort=index_type_of(o,t,ports,scope,x);
    if (!sort) return false;
    if (same(sort,sort_code_name(t,"Type")) || same(sort,t->universe)) return true;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->telescope && c->telescope->family && same(c->sort,sort)) return true;
    }
    return false;
}

static bool index_domains(GsltReader *o, Theory *t, Slot *ports, size_t arity) {
    for (size_t i=0;i<arity;++i) if (!index_domain(o,t,ports,NULL,ports[i].type)) return false;
    return true;
}

static bool indexed_declarations(GsltReader *o, Theory *t, const ModuleValue *body) {
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->telescope && !c->telescope->scheme && (!index_domains(o,t,c->args,c->arity) ||
            !index_domain(o,t,c->args,NULL,c->telescope->result)))
            return ce_error(o->error,body->where->offset,"ill-sorted declaration of %s",c->name);
    }
    if (t->required) {
        size_t n=t->nsorts;
        for (RequiredFamily *p=t->required;p;p=p->next) ++n;
        const char **sorts=ce_alloc(o->arena,n*sizeof(*sorts));
        memcpy(sorts,t->sorts,t->nsorts*sizeof(*sorts));
        t->sorts=sorts;
        /* There are no scalar declarations in an operation interface. */
        t->scalar=ce_alloc(o->arena,n*sizeof(*t->scalar));
        for (RequiredFamily *p=t->required;p;p=p->next) t->sorts[t->nsorts++]=p->name;
    }
    return true;
}

static void index_mode(CeArena *a, Judgment *j) {
    const char *inputs="", *outputs="";
    for (size_t i=0;i<j->arity;++i) {
        const char **part=i<j->inputs?&inputs:&outputs;
        *part=ce_format(a,"%s %zu",*part,i);
    }
    if (!j->arity) {
        j->mode=ce_format(a,"(mode %s (in) (out) (sorts))\n",j->name);
        return;
    }
    j->telescope=ce_alloc(a,sizeof(*j->telescope));
    j->telescope->text=index_signature(a,j->ports,j->arity,quote(a,j->name));
    const char *observer=j->observation?ce_format(a," (observe %s)",j->observation):"";
    j->mode=ce_format(a,"(mode %s (in%s) (out%s) (telescope %s)%s)\n",
                      j->name,inputs,outputs,j->telescope->text,observer);
}

static bool index_judgment(GsltReader *o, Theory *t, CeTree *row) {
    const char *name=name_of(o,child(row,0));
    if (!name || judgment(t,name)) return ce_error(o->error,row->offset,"duplicate judgment");
    CeTree *left=child(row,1), *right=row->len==3?child(row,2):NULL;
    Judgment *j=t->judgments+t->njudgments++;
    j->name=name;
    j->inputs=left->len;
    j->arity=left->len+(right?right->len:0);
    j->ports=ce_alloc(o->arena,j->arity*sizeof(*j->ports));
    IndexScope scope={.o=o,.theory=t,.ports=j->ports,.judgment=true};
    t->indexed=true;
    if (!index_fields(&scope,NULL,left) || !index_fields(&scope,NULL,right)) return false;
    if (!index_domains(o,t,j->ports,j->arity))
        return ce_error(o->error,row->offset,"ill-sorted judgment telescope in %s",name);
    index_mode(o->arena,j);
    return true;
}
