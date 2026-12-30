/* Every use of a sort scheme gets fresh arguments. A constraint from
 * a field, a conclusion, a premise or an explicit annotation can fix
 * one of them. Only the sort codes unify here. The original patterns,
 * scopes and constructor identities continue through the ordinary
 * higher-order elaborator. */
typedef struct SchemeUse {
    CeTree *at;
    IndexType **holes;
    const char **values;
    size_t count;
    struct SchemeUse *next;
} SchemeUse;

typedef struct SortName {
    const char *name;
    IndexType *type;
    struct SortName *outer;
    bool bound;
} SortName;

static size_t prefix_count(const Telescope *t) {
    return t?t->hidden:0;
}

static bool nullary_at_source(const Constructor *head) {
    return head && head->arity==prefix_count(head->telescope);
}

static const char **actuals_in(SchemeUse *list, const CeTree *at) {
    for (SchemeUse *s=list;s;s=s->next) if (s->at==at) return s->values;
    return NULL;
}

static const char **sort_actuals(Frame *f, CeTree *at) {
    return actuals_in(f->instances,at);
}

const char *const *gslt_sort_arguments(const Rule *rule, const CeTree *at) {
    return actuals_in(rule->instances,at);
}

static IndexType *walk_sort(IndexType *x) {
    if (x && x->form==INDEX_META && x->args[0]) return x->args[0]=walk_sort(x->args[0]);
    return x;
}

static bool contains_sort(IndexType *x, IndexType *hole) {
    x=walk_sort(x);
    if (!x || x==hole || x->form==INDEX_META) return x==hole;
    for (size_t i=0;i<x->count;++i) if (contains_sort(x->args[i],hole)) return true;
    return false;
}

/* A sort instantiated only at a produced term still needs a witness.
 * A declaration of a formal alone is not an occurrence in the match. */
static void use_sort_arguments(Frame *f, CeTree *at, bool binds) {
    if (!f->row || !f->sorts.count) return;
    for (SchemeUse *s=f->instances;s;s=s->next) if (s->at==at) {
        for (size_t i=0;i<f->sorts.count;++i)
            for (size_t k=0;k<s->count;++k) if (contains_sort(s->holes[k],f->parameters[i]))
                (binds?f->bound_sorts:f->needed_sorts)[i]=true;
        break;
    }
}

static bool same_type(IndexType *x, IndexType *y) {
    x=walk_sort(x);
    y=walk_sort(y);
    if (!x || !y) return false;
    if (x==y) return true;
    if (x->form==INDEX_META) {
        if (contains_sort(y,x)) return false;
        x->args[0]=y;
        return true;
    }
    if (y->form==INDEX_META) return same_type(y,x);
    if (x->form!=y->form || x->count!=y->count || (x->name!=y->name && !same(x->name,y->name))) return false;
    for (size_t i=0;i<x->count;++i) if (!same_type(x->args[i],y->args[i])) return false;
    return true;
}

/* Instantiate only references to earlier ports. A missing reference
 * in a partially elaborated object telescope cannot be guessed. */
static IndexType *specialize(CeArena *a, IndexType *x, IndexType **args, size_t count) {
    if (!x) return NULL;
    if (x->form==INDEX_PORT) return x->position<count?args[x->position]:NULL;
    if (!x->count) return x;
    IndexType *y=index_type(a,x->form,x->name,x->count);
    y->quoted_operands=x->quoted_operands;
    for (size_t i=0;i<x->count;++i)
        if (!(y->args[i]=specialize(a,x->args[i],args,count))) return NULL;
    return y;
}

static bool resolved_sort(IndexType *x) {
    if (!x || x->form==INDEX_META) return false;
    for (size_t i=0;i<x->count;++i) {
        x->args[i]=walk_sort(x->args[i]);
        if (!resolved_sort(x->args[i])) return false;
    }
    return true;
}

static IndexType *clause_type(Frame *f, CeTree *type) {
    return specialize(f->o->arena,scheme_type(&f->sorts,type,false),f->parameters,f->sorts.count);
}

static bool clause_slot(Frame *f, CeTree *type, Slot *slot) {
    GsltReader *o=f->o;
    if (!f->theory->universe) return slot_profile(o,f->theory,type,NULL,slot);
    slot->type=clause_type(f,type);
    if (!slot->type) return ce_error(o->error,type->offset,"ill-sorted declaration in %s",f->rule);
    *slot=gslt_instance_slot(o->arena,f->theory,*slot,NULL,NULL);
    return true;
}

static const char *clause_sort(Frame *f, CeTree *type) {
    if (!f->theory->universe) return value_sort(f->o,f->theory,type,NULL);
    Slot s={0};
    return clause_slot(f,type,&s) && !s.levels?s.sort:NULL;
}

static bool clause_sorts(Frame *f, CeTree *head, CeTree *names) {
    GsltReader *o=f->o;
    f->sorts=(SortScope){.o=o,.t=f->theory};
    if (!head || !(tag(o,head,"CSorts") || tag(o,head,"CBoth") || strstr(label(o,head),"Poly"))) return true;
    if (!f->theory->universe || !sort_fields(&f->sorts,child(head,1),NULL)) return false;
    f->parameters=ce_alloc(o->arena,f->sorts.count*sizeof(*f->parameters));
    f->bound_sorts=ce_alloc(o->arena,f->sorts.count*sizeof(*f->bound_sorts));
    f->needed_sorts=ce_alloc(o->arena,f->sorts.count*sizeof(*f->needed_sorts));
    for (size_t i=0;i<f->sorts.count;++i) {
        const char *token=f->sorts.parameters[i];
        for (;;) {
            bool taken=false;
            for (size_t j=0;names && j<names->len;++j)
                if (ce_is(child(child(names,j),0)->spelling,token)) taken=true;
            for (size_t j=0;j<i;++j) if (same(f->parameters[j]->name+1,token)) taken=true;
            if (!taken) break;
            token=ce_format(o->arena,"%s_",token);
        }
        f->parameters[i]=index_type(o->arena,INDEX_PORT,ce_format(o->arena,"$%s",token),0);
    }
    return true;
}

static IndexType *sort_arrow(CeArena *a, IndexType *from, IndexType *to) {
    if (!from || !to) return NULL;
    IndexType *x=index_type(a,INDEX_FUNCTION,NULL,2);
    x->args[0]=from;
    x->args[1]=to;
    return x;
}

static IndexType *new_hole(Frame *f) {
    return index_type(f->o->arena,INDEX_META,NULL,1);
}

static IndexType **open_scheme(Frame *f, CeTree *at, CeTree *annotations, size_t n) {
    if (annotations && annotations->len!=n) return NULL;
    CeArena *a=f->o->arena;
    SchemeUse *s=ce_alloc(a,sizeof(*s));
    *s=(SchemeUse){.at=at,.count=n,.next=f->instances,.holes=ce_alloc(a,n*sizeof(*s->holes))};
    f->instances=s;
    for (size_t i=0;i<n;++i) {
        s->holes[i]=annotations?clause_type(f,child(annotations,i)):new_hole(f);
        if (!s->holes[i]) return NULL;
    }
    return s->holes;
}

static IndexType *field_sort(Frame *f, Slot slot, IndexType **args, size_t n) {
    CeArena *a=f->o->arena;
    if (slot.type) return specialize(a,slot.type,args,n);
    IndexType *x;
    if (slot.collection) {
        x=index_type(a,INDEX_BUILTIN,collection_type(slot.collection->kind),1);
        x->args[0]=field_sort(f,slot.collection->args[0],args,n);
    } else x=index_type(a,INDEX_HEAD,slot.sort,0);
    for (size_t i=slot.levels;i--;) x=sort_arrow(a,index_type(a,INDEX_HEAD,slot.domains[i],0),x);
    return x;
}

static IndexType *sort_of(SortName *names, const char *key) {
    for (SortName *x=names;x;x=x->outer) if (same(x->name,key)) return x->type;
    return NULL;
}

/* Parameters inferred from uses join the constraints for sort codes.
 * An application may have a dependent result, so delay choosing its
 * arrow until the whole terms of the clause have been read. */
typedef struct Implicit {
    CeTree *at;
    const char *name;
    IndexType *type, *function;
    SortName *capture, *fixed;
    bool known, given, installed, mentions;
    struct Implicit *next;
} Implicit;

typedef struct PendingCall {
    IndexType *head, *arrow;
    struct PendingCall *next;
} PendingCall;

static bool in_scope(SortName *names, const char *name) {
    for (;names;names=names->outer) if (same(names->name,name)) return true;
    return false;
}

static bool missing_name(Frame *f, SortName *bound, CeTree *p) {
    GsltReader *o=f->o;
    bool bare=tag(o,p,"PVar");
    if (bare || tag(o,p,"PApplyFormal")) {
        const char *name=name_of(o,child(p,0));
        Constructor *head=constructor(f->theory,name);
        if (!lookup(f,name) && !in_scope(bound,name) && (!bare || !nullary_at_source(head))) return true;
    }
    CollectionPattern cp=collection_pattern(o,p);
    if (cp.rest) {
        const char *tail=name_of(o,cp.rest);
        if (!lookup(f,tail) && !in_scope(bound,tail)) return true;
    }
    bool fresh=tag(o,p,"JPFresh") || tag(o,p,"JPFreshWith");
    if (tag(o,p,"PMulti")) {
        CeTree *names=child(p,0);
        for (size_t i=0;i<names->len;++i) {
            SortName *x=ce_alloc(o->arena,sizeof(*x));
            *x=(SortName){name_of(o,child(names,i)),NULL,bound,true};
            bound=x;
        }
        return missing_name(f,bound,child(p,1));
    }
    if (fresh || tag(o,p,"PBinder")) {
        SortName x={name_of(o,child(p,fresh?1:0)),NULL,bound,true};
        for (size_t i=fresh?3:1;i<p->len;++i)
            if (missing_name(f,&x,child(p,i))) return true;
        return false;
    }
    for (size_t i=0;i<p->len;++i) if (missing_name(f,bound,child(p,i))) return true;
    return false;
}

static bool unambiguous_variable(Frame *, CeTree *, const char *);

#include "inferred_scope.inc"

static IndexType *implicit_type(Frame *f, SortName *scope, CeTree *at, bool scalar) {
    if (!f->inference) return NULL;
    const char *name=name_of(f->o,at);
    if (!name || !unambiguous_variable(f,at,name)) return NULL;
    Implicit **entry=&f->implicit;
    while (*entry && !same((*entry)->name,name)) entry=&(*entry)->next;
    if (!*entry) {
        *entry=ce_alloc(f->o->arena,sizeof(**entry));
        **entry=(Implicit){.at=at,.name=name,.type=new_hole(f)};
    }
    if (!scalar) {
        /* An explicit use ?k[x] constrains the whole function. The
         * bare k under a binder constrains only the resulting body. */
        if (!(*entry)->function) (*entry)->function=new_hole(f);
        return (*entry)->function;
    }
    note_place(f,*entry,scope);
    return (*entry)->type;
}

/* Earlier arguments appearing in an index denote terms. Quoted heads,
 * free variables and local binders must remain distinct. */
static IndexType *index_argument_type(Frame *f, SortName *names, CeTree *p) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    bool variable=tag(o,p,"PVar");
    if (!variable && !call_pattern(o,p)) return NULL;
    const char *name=name_of(o,child(p,0));
    Constructor *head=constructor(f->theory,name);
    if (variable && (!head || head->arity || in_scope(names,name)))
        return index_type(a,INDEX_PORT,ce_format(a,"$%s",name),0);
    if (!head || prefix_count(head->telescope)) return NULL;
    CeTree *args=p->len>1?child(p,1):NULL;
    size_t count=args?args->len:0;
    IndexType *value=index_type(a,INDEX_HEAD,name,count);
    for (size_t i=0;i<count;++i)
        if (!(value->args[i]=index_argument_type(f,names,child(child(args,i),0)))) return NULL;
    return value;
}

static bool unique_hole(IndexType *x, IndexType **only) {
    x=walk_sort(x);
    if (x->form==INDEX_META) {
        if (*only && *only!=x) return false;
        *only=x;
        return true;
    }
    for (size_t i=0;i<x->count;++i) if (!unique_hole(x->args[i],only)) return false;
    return true;
}

static bool resolve_names(Frame *f, SortName *declared) {
    for (Implicit *x=f->implicit;x;x=x->next) x->type=walk_sort(x->type);
    if (!scope_inference(f)) return false;
    for (Implicit *x=f->implicit;x;x=x->next) {
        if (x->function && !same_type(x->type,x->function))
            return ce_error(f->o->error,x->at->offset,"arguments do not match the scope of %s in %s",x->name,f->rule);
    }
    /* The bare occurrence in a conclusion can supply a dependent
     * section for a use in a premise. Relate the two occurrences
     * before choosing an ordinary nondependent arrow for that use. */
    for (PendingCall *use=f->pending;use;use=use->next) {
        IndexType *head=walk_sort(use->head);
        /* In a section each use has its own result index. The checked
         * application pass instantiates it using the actual arguments. */
        if (head->form!=INDEX_SECTION && !same_type(head,use->arrow))
            return ce_error(f->o->error,0,"inconsistent function application in %s",f->rule);
    }
    if (f->sorts.count==1) {
        IndexType *only=NULL;
        bool free=true;
        for (SortName *x=declared;x;x=x->outer)
            if (contains_sort(x->type,f->parameters[0])) free=false;
        for (Implicit *x=f->implicit;x;x=x->next)
            if (!unique_hole(x->type,&only)) free=false;
        if (free && only && !same_type(only,f->parameters[0])) return false;
    }
    for (Implicit *x=f->implicit;x;x=x->next) {
        /* Resolving the sole unused parameter can fill the whole type
         * of a name, as well as a field inside another type. */
        x->type=walk_sort(x->type);
        if (!resolved_sort(x->type))
            return ce_error(f->o->error,x->at->offset,"missing sort or binder dependencies for %s",x->name);
    }
    return true;
}

/* A structural collection field and a literal that constructs an
 * operation have different result types. In either case the tail is
 * a whole collection of the member type. */
static IndexType *pattern_type(Frame *, SortName *, CeTree *);

static bool fits_field(Frame *f, SortName *names, IndexType *field, CeTree *p) {
    IndexType *actual=pattern_type(f,names,p);
    IndexType *want=walk_sort(field);
    CollectionPattern cp=collection_pattern(f->o,p);
    if (cp.kind && actual && want && want->form==INDEX_HEAD && !want->count) {
        Constructor *head=literal_at(f->theory,f->block,cp.kind,want->name);
        if (head) return same_type(actual->args[0],field_sort(f,head->args[0],NULL,0));
    }
    return same_type(field,actual);
}

static IndexType *pattern_type(Frame *f, SortName *names, CeTree *p) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    if (tag(o,p,"PVar")) {
        const char *name=name_of(o,child(p,0));
        IndexType *type=sort_of(names,name);
        if (type) return type;
        Constructor *head=constructor(f->theory,name);
        if (!nullary_at_source(head)) return implicit_type(f,names,child(p,0),true);
        if (head->sort_code || head->introduced>f->block) return NULL;
        /* Each written occurrence has its own sort arguments. Two
         * nullary calls can have different instances in a single rule. */
        size_t hidden=prefix_count(head->telescope);
        if (hidden) return specialize(a,head->telescope->result,open_scheme(f,p,NULL,hidden),hidden);
        return head->telescope?head->telescope->result:index_type(a,INDEX_HEAD,head->sort,0);
    }
    if (tag(o,p,"PIndex")) {
        size_t index;
        if (!binder_index(child(p,0),&index)) return NULL;
        for (SortName *x=names;x;x=x->outer) if (x->bound && !index--) return x->type;
        return NULL;
    }
    if (tag(o,p,"PBinder") || tag(o,p,"PBinderAnon")) {
        const char *key=p->len==2?name_of(o,child(p,0)):NULL;
        SortName x={key,new_hole(f),names,true};
        if (key && f->inference && f->result_terms)
            f->locals=take_scope(a,&x,1,f->locals);
        return sort_arrow(a,x.type,pattern_type(f,&x,child(p,p->len-1)));
    }
    if (tag(o,p,"PSubst") && !tag(o,child(p,0),"PVar")) {
        IndexType *fun=pattern_type(f,names,child(p,0));
        IndexType *arg=pattern_type(f,names,child(p,1)), *out=new_hole(f);
        return same_type(fun,sort_arrow(a,arg,out))?out:NULL;
    }
    if (tag(o,p,"PApplyFormal")) {
        IndexType *fun=sort_of(names,name_of(o,child(p,0)));
        if (!fun) fun=implicit_type(f,names,child(p,0),false);
        if (!fun) return NULL;
        CeTree *args=child(p,1);
        IndexType **domains=ce_alloc(a,args->len*sizeof(*domains));
        for (size_t i=0;i<args->len;++i)
            if (!(domains[i]=pattern_type(f,names,child(child(args,i),0)))) return NULL;
        IndexType *result=new_hole(f), *arrow=result;
        for (size_t i=args->len;i--;) arrow=sort_arrow(a,domains[i],arrow);
        PendingCall *use=ce_alloc(a,sizeof(*use));
        *use=(PendingCall){fun,arrow,f->pending};
        f->pending=use;
        return result;
    }
    CollectionPattern cp=collection_pattern(o,p);
    if (cp.kind) {
        IndexType *x=index_type(a,INDEX_BUILTIN,collection_type(cp.kind),1);
        x->args[0]=new_hole(f);
        for (size_t i=0;cp.members && i<cp.members->len;++i)
            if (!same_type(x->args[0],pattern_type(f,names,child(child(cp.members,i),0)))) return NULL;
        if (cp.rest) {
            IndexType *rest=sort_of(names,name_of(o,cp.rest));
            if (!rest && f->inference) {
                for (SortName *b=names;b;b=b->outer) if (b->bound) return NULL;
                rest=implicit_type(f,names,cp.rest,true);
            }
            if (!same_type(x,rest)) return NULL;
        }
        return x;
    }
    bool explicit_args=tag(o,p,"PInstance");
    if (!explicit_args && !call_pattern(o,p)) return NULL;
    Constructor *head=constructor(f->theory,name_of(o,child(p,0)));
    if (!head || head->sort_code) return NULL;
    CeTree *args=p->len>1?child(p,p->len-1):NULL;
    size_t n=prefix_count(head->telescope);
    if ((args?args->len:0)+n!=head->arity) return NULL;
    IndexType **actual=n?open_scheme(f,p,explicit_args?child(p,1):NULL,n):NULL;
    if (n?!actual:explicit_args) return NULL;
    bool dependent=head->telescope && !head->telescope->scheme;
    if (dependent) actual=ce_alloc(a,head->arity*sizeof(*actual));
    for (size_t i=n;i<head->arity;++i) {
        IndexType *need=field_sort(f,head->args[i],actual,dependent?i:n);
        CeTree *arg=child(child(args,i-n),0);
        if (head->kind && head->element) {
            IndexType *element=need;
            need=index_type(a,INDEX_BUILTIN,collection_type(head->kind),1);
            need->args[0]=element;
        }
        if (!fits_field(f,names,need,arg)) return NULL;
        if (dependent) actual[i]=index_argument_type(f,names,arg);
    }
    return head->telescope?specialize(a,head->telescope->result,actual,dependent?head->arity:n):
        index_type(a,INDEX_HEAD,head->sort,0);
}

static Judgment *signed_meaning(struct Sign *, const char *, size_t);
static const char *sign_text(GsltReader *, CeTree *);

static bool call_types(Frame *f, SortName *names, CeTree *call, bool negative) {
    GsltReader *o=f->o;
    bool infix=tag(o,call,"JSigned");
    CeTree *args=child(call,call->len-1);
    if (infix && args->len<2) return false;
    size_t count=args->len-(infix?1:0);
    Judgment *j=infix?signed_meaning(f->signs,sign_text(o,child(args,1)),count):
                      judgment(f->theory,name_of(o,child(call,call->len-2)));
    if (!j) return false;
    size_t n=prefix_count(j->telescope);
    if ((negative && !infix?j->inputs:j->arity)!=n+count) return false;
    IndexType **actual=n?open_scheme(f,call,NULL,n):NULL;
    if (n && !actual) return false;
    bool dependent=j->telescope && !j->telescope->scheme;
    if (dependent) actual=ce_alloc(o->arena,j->arity*sizeof(*actual));
    for (size_t i=n;i<(negative?j->inputs:j->arity);++i) {
        size_t k=i-n;
        CeTree *p=infix?child(args,k?k+1:0):child(child(args,k),0);
        f->answer_slot=!negative && i>=j->inputs;
        if (!fits_field(f,names,field_sort(f,j->ports[i],actual,dependent?i:n),p)) return false;
        if (dependent) actual[i]=index_argument_type(f,names,p);
    }
    return true;
}

static bool endpoints_typed(Frame *f, SortName *names, CeTree *p, bool equality, bool annotated) {
    IndexType *left=pattern_type(f,names,child(p,p->len-2));
    f->answer_slot=tag(f->o,p,"JPStep") || tag(f->o,p,"JPStepBetween") ||
                   tag(f->o,p,"JPPath") || tag(f->o,p,"JPPathBetween");
    IndexType *right=pattern_type(f,names,child(p,p->len-1));
    if (!left || !right) return false;
    if (annotated) {
        bool scoped=tag(f->o,p,"PrScopedStep") || tag(f->o,p,"PrScopedPath") || tag(f->o,p,"PrScopedPathBetween");
        return same_type(left,clause_type(f,child(p,scoped?1:0))) &&
               same_type(right,clause_type(f,child(p,p->len-3)));
    }
    /* Directional rules may have two different known endpoint sorts.
     * An equality always constrains the two endpoints. */
    return (!equality && resolved_sort(walk_sort(left)) && resolved_sort(walk_sort(right))) || same_type(left,right);
}

static bool premise_types(Frame *f, SortName *names, CeTree *p) {
    GsltReader *o=f->o;
    premise_place(f,p,names);
    if (tag(o,p,"JPCall")) return call_types(f,names,child(p,0),false);
    if (tag(o,p,"JPAbsent")) return call_types(f,names,child(p,1),true);
    if (tag(o,p,"PrAbsent")) return call_types(f,names,p,true);
    if (tag(o,p,"PrQuery") || tag(o,p,"PrNamedQuery")) return call_types(f,names,p,false);
    /* A name can be fresh for an object of a different sort. The
     * occurrence it tests can itself determine scheme parameters. */
    if (tag(o,p,"PrFresh")) return pattern_type(f,names,child(p,1))!=NULL;
    if (tag(o,p,"PrStep") || tag(o,p,"PrPath")) return endpoints_typed(f,names,p,false,false);
    if (tag(o,p,"PrForAll")) {
        IndexType *x=walk_sort(sort_of(names,name_of(o,child(p,0))));
        if (!x || x->form!=INDEX_BUILTIN || x->count!=1) return false;
        SortName field={name_of(o,child(p,1)),x->args[0],names,false};
        return premise_types(f,&field,child(p,2));
    }
    bool both=tag(o,p,"JPFreshWith");
    if (both || tag(o,p,"JPFresh") || tag(o,p,"JPWith")) {
        SortName local={0};
        if (both || tag(o,p,"JPFresh")) {
            local=(SortName){name_of(o,child(p,1)),clause_type(f,child(p,2)),names,true};
            if (!local.type) return false;
            names=&local;
        }
        if ((both || tag(o,p,"JPWith")) && !call_types(f,names,child(p,both?4:1),false)) return false;
        CeTree *rows=child(p,p->len-1);
        for (size_t i=0;i<rows->len;++i) if (!premise_types(f,names,child(rows,i))) return false;
        return true;
    }
    if (tag(o,p,"PrScopedStep") || tag(o,p,"PrScopedPath") || tag(o,p,"PrScopedPathBetween")) {
        CeTree *scope=child(p,0);
        for (size_t i=scope->len;i--;) {
            SortName *argument=ce_alloc(o->arena,sizeof(*argument));
            *argument=(SortName){NULL,clause_type(f,child(scope,i)),names,true};
            if (!argument->type) return false;
            names=argument;
        }
    }
    return p->len>=3 && endpoints_typed(f,names,p,true,true);
}

static bool uses_scheme(Frame *f, CeTree *p) {
    GsltReader *o=f->o;
    if (tag(o,p,"PInstance")) return true;
    if (call_pattern(o,p) || tag(o,p,"PVar")) {
        Constructor *head=constructor(f->theory,name_of(o,child(p,0)));
        if (head && prefix_count(head->telescope) && (!tag(o,p,"PVar") || nullary_at_source(head))) return true;
    } else if (tag(o,p,"JApply") || tag(o,p,"PrQuery") || tag(o,p,"PrNamedQuery") || tag(o,p,"PrAbsent")) {
        Judgment *j=judgment(f->theory,name_of(o,child(p,p->len-2)));
        if (j && prefix_count(j->telescope)) return true;
    } else if (tag(o,p,"JSigned")) return true;
    for (size_t i=0;i<p->len;++i) if (uses_scheme(f,child(p,i))) return true;
    return false;
}

static bool solve_actuals(Frame *f, CeTree *row, CeTree *params, CeTree *ps) {
    if ((!f->theory->universe || (!uses_scheme(f,row) && !(ps && uses_scheme(f,ps)))) &&
        (!f->inference || !missing_name(f,NULL,row))) return true;
    GsltReader *o=f->o;
    SortName *names=NULL;
    for (size_t i=0;params && i<params->len;++i) {
        CeTree *p=child(params,i);
        if (p->len!=2) return false;
        SortName *x=ce_alloc(o->arena,sizeof(*x));
        *x=(SortName){name_of(o,child(p,0)),clause_type(f,child(p,1)),names,false};
        if (!x->name || !x->type) return false;
        names=x;
    }
    for (size_t i=0;ps && i<ps->len;++i) if (!premise_types(f,names,child(ps,i)))
        return ce_error(o->error,child(ps,i)->offset,"ill-sorted premise at a scheme in %s",f->rule);
    f->result_terms=true;
    f->asking=NULL;
    if (f->inference?!call_types(f,names,child(row,row->len-1),false):
        !endpoints_typed(f,names,row,f->equation,false))
        return ce_error(o->error,row->offset,"incompatible sort arguments in %s",f->rule);
    if (!resolve_names(f,names)) return false;
    for (SchemeUse *s=f->instances;s;s=s->next) {
        s->values=ce_alloc(o->arena,s->count*sizeof(*s->values));
        for (size_t i=0;i<s->count;++i) {
            IndexType *x=walk_sort(s->holes[i]);
            if (!resolved_sort(x))
                return ce_error(o->error,s->at->offset,"undetermined sort argument in %s",f->rule);
            s->values[i]=index_text(o->arena,f->theory,x,NULL,NULL,true);
        }
    }
    if (f->row) f->row->instances=f->instances;
    return true;
}
