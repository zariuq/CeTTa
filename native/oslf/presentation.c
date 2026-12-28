/* Compile the trees of the shared .module grammar. The only step engine
 * used by the checker is the Transform calculus with its own binders. */
#define _XOPEN_SOURCE 700
#include "internal.h"
#include "evidence.h"
#include "language.h"
#include <stdlib.h>

#define child(t,i) ((t)->children[(i)])

static bool tag(Oslf *o, CeTree *t, const char *name) {
    return ce_tree_label(&o->grammar,t,name);
}
static const char *label(Oslf *o, CeTree *t) {
    return t->production < 0 ? "token" : (char *)o->grammar.productions[t->production].label.data;
}
static const char *name_of(Oslf *o, CeTree *t) {
    CeText s = t->spelling;
    if (s.len && s.data[0] == '"') {
        size_t pos = 0;
        CeText value;
        if (!ce_quoted_value(&o->arena,s,&pos,&value,&o->error) || pos != s.len) return NULL;
        s = value;
    } else if (s.len >= 4 && !memcmp(s.data,"«",2) && !memcmp(s.data+s.len-2,"»",2)) {
        s = ce_text(&o->arena,s.data+2,s.len-4);
    }
    if (!s.len || memchr(s.data,0,s.len)) {
        ce_error(&o->error,t->offset,"empty name or embedded zero");
        return NULL;
    }
    return (char *)ce_text(&o->arena,s.data,s.len).data;
}

static bool parse(Oslf *o, CeText source, CeTree **root) {
    CeTokens tokens = {0};
    CeForest forest = {.root=-1};
    CeGrammar *g = &o->grammar;
    bool ok = ce_lex(g,source,&tokens,&o->error) &&
        ce_parse(g,&tokens,g->entries[0],&forest,&o->error) &&
        ce_tree_from_forest(g,&forest,&tokens,&o->arena,root,&o->error);
    ce_forest_free(&forest);
    ce_tokens_free(&tokens);
    return ok;
}

static bool named_clauses(Oslf *o, CeTree *row) {
    return tag(o,row,"RwPlain") || tag(o,row,"RwIf") ||
           tag(o,row,"EqNamed") || tag(o,row,"EqNamedIf");
}

static bool declaration(Oslf *o, Theory *t, CeTree *row) {
    if (tag(o,row,"TPriorities")) return true;
    bool algebra=tag(o,row,"TDeclCoreModUnit") || tag(o,row,"TDeclModUnit");
    bool wrapped=tag(o,row,"TDeclCoreWrapped") || tag(o,row,"TDeclWrapped");
    if (!algebra && !wrapped && !tag(o,row,"TDecl") && !tag(o,row,"TDeclCore") && !tag(o,row,"TDeclQuoted"))
        return ce_error(&o->error,row->offset,"constructor needs a reading for %s",label(o,row));
    const char *name = name_of(o,child(row,0)), *sort = name_of(o,child(row,3));
    if (!name || !known_sort(t,sort) || constructor(t,name))
        return ce_error(&o->error,row->offset,"duplicate constructor or unknown result sort");
    CeTree *params = child(row,1);
    if (wrapped && params->len!=1)
        return ce_error(&o->error,row->offset,"expected a single wrapped collection");
    Constructor *c = &t->terms[t->nterms++];
    *c = (Constructor){.name=name, .sort=sort, .representative=name, .arity=params->len,
        .args=ce_alloc(&o->arena,params->len * sizeof(Slot)),
        .reactive=ce_alloc(&o->arena,params->len * sizeof(bool))};
    for (size_t i=0; i<params->len; ++i) {
        CeTree *param = child(params,i), *type = child(param,param->len-1);
        Slot *slot = &c->args[i];
        slot->name = name_of(o,child(param,param->len-2));
        if (tag(o,param,"TPAnon") || tag(o,param,"TPBinder")) {
            if (tag(o,param,"TPBinder") && !(slot->binder=name_of(o,child(param,0)))) return false;
            if (tag(o,type,"TyArrow")) {
                if (!tag(o,child(type,0),"TyBase")) return ce_error(&o->error,type->offset,"expected a binder domain");
                slot->domain = name_of(o,child(child(type,0),0));
                type = child(type,1);
            } else slot->domain = sort;
            if (!known_sort(t,slot->domain)) return ce_error(&o->error,param->offset,"unknown binder sort");
        } else if (!tag(o,param,"TPSimple"))
            return ce_error(&o->error,param->offset,"expected an argument or single abstraction");
        Collection kind=COLLECTION_NONE;
        if (tag(o,type,"TyColl") && params->len==1 && !slot->domain &&
            (kind=collection_kind(name_of(o,child(type,0)),false))) {
            type = child(type,1);
            t->collections=true;
        } else if (wrapped) return ce_error(&o->error,param->offset,"expected a wrapped collection");
        if (!tag(o,type,"TyBase")) return ce_error(&o->error,type->offset,"unknown argument form in %s",name);
        slot->sort = name_of(o,child(type,0));
        if (!slot->name || !known_sort(t,slot->sort)) return ce_error(&o->error,param->offset,"unknown parameter sort in %s",name);
        for (size_t j=0; j<i; ++j) if (same(c->args[j].name,slot->name))
            return ce_error(&o->error,param->offset,"duplicate parameter of %s",name);
        if (wrapped) {
            const char *s=ce_format(&o->arena,"(%s %s)",collection_type(kind),quote(&o->arena,slot->sort));
            c->wrapped=collection_at(t,kind,s);
            if (!c->wrapped) {
                c->wrapped=ce_alloc(&o->arena,sizeof(Constructor));
                *c->wrapped=(Constructor){.name=s,.sort=s,.element=slot->sort,.arity=1,.args=slot,
                                         .kind=kind,.structural=true,.representative=s};
            }
        } else if (kind) {
            if (collection_at(t,kind,sort))
                return ce_error(&o->error,param->offset,"ambiguous bare %s at sort %s",collection_word(kind),sort);
            c->kind=kind;
            c->element=slot->sort;
            if (kind==BAG && (!t->bag || algebra)) t->bag=c;
        }
    }
    if (algebra) {
        CeTree *mods=child(row,4);
        size_t i=mods->len==3 && same(name_of(o,child(child(mods,0),0)),"bare");
        if (!same(c->element,c->sort) || mods->len!=i+2 ||
            !same(name_of(o,child(child(mods,i),0)),"flatten") ||
            !same(name_of(o,child(child(mods,i+1),0)),"unit") ||
            !(c->unit=name_of(o,child(row,5))))
            return ce_error(&o->error,row->offset,"expected a flat collection with a unit of its own sort");
    }
    return true;
}

static bool read_signature(Oslf *o, Theory *t, CeTree *body) {
    CeArena *a=&o->arena;
    CeTree *rest=child(body,body->len-1);
    size_t ns=0, nt=0, nr=0;
    for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        if (tag(o,b,"BTypes")) ns+=child(b,0)->len;
        else if (tag(o,b,"BTerms")) nt+=child(b,0)->len;
        else if (tag(o,b,"BRewrites") || tag(o,b,"BEquations")) {
            CeTree *rows=child(b,0);
            for (size_t j=0;j<rows->len;++j) {
                CeTree *row=child(rows,j);
                nr+=named_clauses(o,row) ? child(row,0)->len : 1;
            }
        }
        else return ce_error(&o->error,b->offset,"uninterpreted declaration block %s",label(o,b));
    }
    t->sorts=ce_alloc(a,ns*sizeof(*t->sorts));
    t->terms=ce_alloc(a,nt*sizeof(*t->terms));
    t->rules=ce_alloc(a,nr*sizeof(*t->rules));
    t->simple_effects=true;
    for (unsigned pass=0;pass<2;++pass) for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        CeTree *rows=child(b,0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (pass==0 && tag(o,b,"BTypes")) {
                if (!tag(o,row,"SRow") && !(tag(o,row,"SCarrier") && same(name_of(o,child(row,1)),"String")))
                    return ce_error(&o->error,row->offset,"unknown carrier");
                const char *name=name_of(o,child(row,0));
                if (!name || known_sort(t,name)) return ce_error(&o->error,row->offset,"duplicate or invalid sort");
                t->sorts[t->nsorts++]=name;
                if (tag(o,row,"SCarrier")) {
                    if (t->string_sort) return ce_error(&o->error,row->offset,"multiple string carriers");
                    t->string_sort=name;
                }
            }
            if (pass==1 && tag(o,b,"BTerms") && !declaration(o,t,row)) return false;
        }
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!c->unit) continue;
        Constructor *u=constructor(t,c->unit);
        if (!u || u->arity || !same(u->sort,c->sort))
            return ce_error(&o->error,body->offset,"ill-sorted unit");
        t->simple_effects=false;
    }
    return true;
}

#include "laws.inc"

static const char *signature(Oslf *o, Theory *t) {
    CeArena *a = &o->arena;
    const char *s = "(step one)\n(native-binder lam)\n";
    if (t->received) {
        const char *marker=quote(a,t->received), *sort=quote(a,t->quotation->sort);
        s=ce_format(a,"%s(result-sort %s %s)\n(congruence %s 0 %s)\n",s,marker,sort,marker,sort);
    }
    for (size_t j=0; j<t->nterms; ++j) {
        Constructor *c = &t->terms[j];
        const char *n = quote(a,c->name);
        s = ce_format(a,"%s(result-sort %s %s)\n",s,n,quote(a,c->sort));
        if (c->element) {
            const char *laws=c->unit?ce_format(a," flatten (unit (%s))",quote(a,c->unit)):"";
            s = ce_format(a,"%s(collection %s %s (rest (%s %s)) (sort %s)%s)\n",
                          s,n,collection_word(c->kind),collection_type(c->kind),quote(a,c->element),quote(a,c->sort),laws);
            continue;
        }
        for (size_t i=0; i<c->arity; ++i) {
            Slot p = c->args[i];
            const char *type = c->wrapped?c->wrapped->sort:quote(a,p.sort);
            if (p.domain) type = ce_format(a,"(Arrow %s %s) (body %s)",quote(a,p.domain),type,quote(a,p.domain));
            s = ce_format(a,"%s(congruence %s %zu %s)\n",s,n,i,type);
        }
    }
    return s;
}

typedef struct Var {
    struct Var *next;
    struct Var *equal;
    const char *name, *sort, *domain;
    bool bound, used;
    size_t port;
} Var;
typedef struct {
    Oslf *o;
    Theory *theory;
    Var *vars;
    const char *rule;
    bool equation;
    size_t ports;
} Frame;

typedef struct { const char *text, *sort; RuleView *view; } Term;
static Var *lookup(Frame *f, const char *name) {
    for (Var *v=f->vars; v; v=v->next) if (same(v->name,name)) return v;
    return NULL;
}

static bool variable(Frame *f, CeTree *n, const char *sort, const char *domain, bool bind, Term *out) {
    Oslf *o = f->o;
    const char *name = name_of(o,n);
    if (!name) return false;
    Var *v = lookup(f,name);
    if (v && v->equal) v=v->equal;
    if (!v && bind && sort) {
        v = ce_alloc(&o->arena,sizeof(*v));
        *v = (Var){.name=name,.sort=sort,.next=f->vars};
        f->vars = v;
    }
    if (!v || (!v->bound && !bind) || (sort && !same(v->sort,sort)) ||
        (v->bound && (v->domain || (bind && domain)) && !same(v->domain,domain)))
        return ce_error(&o->error,n->offset,"%s has an unbound or inconsistently sorted variable %s",f->rule,name);
    if (bind) { v->bound = true; v->domain = domain; }
    else v->used = true;
    out->sort = v->sort;
    out->view=NULL;
    if (!v->domain && !f->equation) {
        if (!v->port) v->port=++f->ports;
        out->view=ce_alloc(&o->arena,sizeof(*out->view));
        *out->view=(RuleView){.port=v->port};
    }
    /* A root value under a fresh binder is weakened by the native
     * binder. Only a capture made under that binder is a function. */
    out->text = ce_format(&o->arena,v->domain ? "(@apply $%s x0)" : "$%s",v->name);
    return true;
}

typedef struct {
    Collection kind;
    CeTree *members, *rest;
} CollectionPattern;

static CollectionPattern collection_pattern(Oslf *o, CeTree *p) {
    static const struct { Collection kind; const char *items,*withRest,*only,*empty; } shapes[]={
        {BAG,"PBag","PBagRest","PRestOnly","PEmpty"},
        {SET,"PSet","PSetRest","PSetRestOnly","PSetEmpty"},
        {VECTOR,"PVec","PVecRest","PVecRestOnly","PVecEmpty"}
    };
    for (size_t i=0;i<sizeof(shapes)/sizeof(*shapes);++i) {
        Collection k=shapes[i].kind;
        if (tag(o,p,shapes[i].items)) return (CollectionPattern){k,child(p,0),NULL};
        if (tag(o,p,shapes[i].withRest)) return (CollectionPattern){k,child(p,0),child(p,1)};
        if (tag(o,p,shapes[i].only)) return (CollectionPattern){k,NULL,child(p,0)};
        if (tag(o,p,shapes[i].empty)) return (CollectionPattern){k,NULL,NULL};
    }
    return (CollectionPattern){0};
}

/* Source abstractions denote native binder applications. The body formal
 * is captured at that scope and may be instantiated only at its domain. */
static bool pattern(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    Oslf *o=f->o;
    CeArena *a=&o->arena;
    Theory *t=f->theory;
    out->view=NULL;
    if (tag(o,p,"PVar")) return variable(f,child(p,0),expected,NULL,bind,out);
    if (tag(o,p,"PInstantiate") && !bind && same(name_of(o,child(p,1)),"0") && tag(o,child(p,2),"PVar")) {
        const char *name = name_of(o,child(child(p,2),0));
        Var *v = lookup(f,name);
        Term arg;
        if (!v || !v->domain || (expected && !same(v->sort,expected)))
            return ce_error(&o->error,p->offset,"unscoped or mistyped substitution in %s",f->rule);
        if (!pattern(f,child(p,0),v->domain,false,&arg)) return false;
        v->used = true;
        out->sort = v->sort;
        if (same(o->reflect,f->rule) && t->received)
            arg.text=ce_format(a,"(%s %s)",quote(a,t->received),arg.text);
        out->text = ce_format(a,"(@apply (x0. (@apply $%s x0)) %s)",name,arg.text);
        return true;
    }
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !call_pattern(o,p))
        return ce_error(&o->error,p->offset,"no Transform reading for %s in %s",label(o,p),f->rule);
    Constructor *c=cp.kind ? collection_at(t,cp.kind,expected) : constructor(t,name_of(o,child(p,0)));
    if (!c || (expected && !same(expected,c->sort)))
        return ce_error(&o->error,p->offset,"ambiguous or unknown constructor or wrong sort in %s",f->rule);
    CeTree *args=cp.kind?cp.members:p->len>1?child(p,1):NULL;
    size_t n=args?args->len:0;
    if (!cp.kind && n!=c->arity) return ce_error(&o->error,p->offset,"arity of %s in %s",c->name,f->rule);
    if (c->kind && !cp.kind) {
        /* A named carrier applied to its own collection picks that sort
         * explicitly in a language with several bare carriers. */
        CeTree *members=child(child(args,0),0);
        if (collection_pattern(o,members).kind!=c->kind)
            return ce_error(&o->error,p->offset,"collection argument expected for %s",c->name);
        return pattern(f,members,c->sort,bind,out);
    }
    if (c->transparent) return pattern(f,child(child(args,0),0),c->sort,bind,out);
    if (!f->equation) {
        if (bind) c->inspected=true;
        else c->constructed=true;
        out->view=ce_alloc(a,sizeof(*out->view));
        *out->view=(RuleView){.head=c,.arity=n,.parts=ce_alloc(a,n*sizeof(RuleView *))};
    }
    const char *s = ce_format(a,"(%s",c->structural?c->name:quote(a,c->representative));
    for (size_t i=0; i<n; ++i) {
        Slot slot=c->args[cp.kind?0:i];
        CeTree *arg=child(child(args,i),0);
        Term part;
        if (slot.domain) {
            if ((!tag(o,arg,"PBinderAnon") && !tag(o,arg,"PBinder")) ||
                !tag(o,child(arg,arg->len-1),"PVar"))
                return ce_error(&o->error,arg->offset,"expected a scoped body formal");
            CeTree *formal=child(child(arg,arg->len-1),0);
            if (tag(o,arg,"PBinder") && same(name_of(o,child(arg,0)),name_of(o,formal)))
                return ce_error(&o->error,arg->offset,"a bound occurrence is not a body formal");
            if (!variable(f,formal,slot.sort,slot.domain,bind,&part)) return false;
            s=ce_format(a,"%s (x0. %s)",s,part.text);
        } else {
            if (!pattern(f,arg,c->wrapped?c->wrapped->sort:slot.sort,bind,&part)) return false;
            s=ce_format(a,"%s %s",s,part.text);
        }
        if (out->view) out->view->parts[i]=slot.domain?NULL:part.view;
    }
    if (cp.rest) {
        Term rest;
        if (!variable(f,cp.rest,ce_format(a,"%s(%s)",collection_type(cp.kind),c->element),NULL,bind,&rest)) return false;
        s=ce_format(a,"%s (@rest %s)",s,rest.text);
    }
    out->text=ce_format(a,"%s)",s);
    out->sort=c->sort;
    return true;
}

static bool declare_var(Frame *f, CeTree *binding) {
    Oslf *o=f->o;
    const char *name=name_of(o,child(binding,0));
    CeTree *tp=child(binding,1);
    Collection kind=tag(o,tp,"TyColl")?collection_kind(name_of(o,child(tp,0)),false):COLLECTION_NONE;
    if (kind) tp=child(tp,1);
    if (!tag(o,tp,"TyBase") || !name || lookup(f,name))
        return ce_error(&o->error,binding->offset,"invalid variable declaration in %s",f->rule);
    const char *sort=name_of(o,child(tp,0));
    if (!known_sort(f->theory,sort)) return ce_error(&o->error,tp->offset,"unknown variable sort in %s",f->rule);
    Var *v=ce_alloc(&o->arena,sizeof(*v));
    *v=(Var){.name=name,.sort=kind ? ce_format(&o->arena,"%s(%s)",collection_type(kind),sort) : sort,.next=f->vars};
    f->vars=v;
    return true;
}

/* A single step between corresponding variables, with every other slot
 * independently arbitrary, earns a reactive position. A repeated variable
 * or a constrained sibling is a real premise and cannot be dropped. */
static bool congruence(Frame *f, Rule *r, CeTree *right, CeTree *ps) {
    Oslf *o=f->o;
    CeTree *left=r->source;
    if (ps && ps->len==1 && tag(o,child(ps,0),"PrStep") && tag(o,left,"PBagRest") &&
        tag(o,right,"PBagRest") && child(left,0)->len==1 && child(right,0)->len==1 &&
        ce_tree_equal(&o->grammar,child(left,1),child(right,1))) {
        CeTree *x=child(child(child(left,0),0),0), *y=child(child(child(right,0),0),0);
        Constructor *bag=collection_at(f->theory,BAG,r->from);
        if (bag && same(bag->element,bag->sort) && tag(o,x,"PVar") && tag(o,y,"PVar") &&
            !ce_tree_equal(&o->grammar,x,y) && !ce_tree_equal(&o->grammar,child(y,0),child(left,1)) &&
            ce_tree_equal(&o->grammar,x,child(child(ps,0),0)) && ce_tree_equal(&o->grammar,y,child(child(ps,0),1))) {
            r->context=true;
            bag->each=true;
            r->owner=bag;
            r->to=r->from;
            r->text=ce_format(&o->arena,"(context %s each)\n",quote(&o->arena,bag->name));
            return true;
        }
    }
    if (!ps || ps->len!=1 || !tag(o,child(ps,0),"PrStep") ||
        !tag(o,left,"PCall") || !tag(o,right,"PCall") ||
        !ce_tree_equal(&o->grammar,child(left,0),child(right,0))) return false;
    Constructor *c=constructor(f->theory,name_of(o,child(left,0)));
    CeTree *xs=child(left,1), *ys=child(right,1), *pr=child(ps,0);
    if (!c || xs->len!=c->arity || ys->len!=c->arity) return false;
    size_t index=c->arity;
    const char **names=ce_alloc(&o->arena,(c->arity+1)*sizeof(*names));
    size_t total=0;
    for (size_t i=0; i<c->arity; ++i) {
        CeTree *x=child(child(xs,i),0), *y=child(child(ys,i),0);
        if (c->args[i].domain) {
            if (!tag(o,x,"PBinderAnon") || !tag(o,y,"PBinderAnon")) return false;
            x=child(x,0); y=child(y,0);
        }
        if (!tag(o,x,"PVar") || !tag(o,y,"PVar")) return false;
        names[total++]=name_of(o,child(x,0));
        if (ce_tree_equal(&o->grammar,x,y)) continue;
        if (index!=c->arity || !ce_tree_equal(&o->grammar,x,child(pr,0)) ||
            !ce_tree_equal(&o->grammar,y,child(pr,1))) return false;
        names[total++]=name_of(o,child(y,0));
        Var *dst=lookup(f,names[total-1]);
        if (dst && !same(dst->sort,c->args[i].sort)) return false;
        index=i;
    }
    if (index==c->arity) return false;
    for (size_t i=0;i<total;++i) for (size_t j=0;j<i;++j)
        if (same(names[i],names[j])) return false;
    c->reactive[index]=true;
    r->context=true;
    r->owner=c; r->slot=index;
    r->to=r->from;
    const char *domain=c->args[index].domain;
    r->text=ce_format(&o->arena,"(context %s %zu%s)\n",quote(&o->arena,c->name),index,
        domain ? ce_format(&o->arena," (body %s)",quote(&o->arena,domain)) : "");
    return true;
}

static const char *at_sorts(CeArena *a, const char *from, const char *to) {
    return same(from,to) ? quote(a,from) : ce_format(a,"(sorts %s %s)",quote(a,from),quote(a,to));
}

/* The builtin diagonal relation may supply an output formal. The output
 * inherits the scope of its producer, never the scope of its next use. */
static bool equality_output(Frame *f, CeTree *args) {
    Oslf *o=f->o;
    if (args->len!=2) return ce_error(&o->error,args->offset,"eq needs two arguments");
    CeTree *x=child(child(args,0),0), *y=child(child(args,1),0);
    if (tag(o,x,"PVar") && tag(o,y,"PVar")) {
        Var *u=lookup(f,name_of(o,child(x,0))), *v=lookup(f,name_of(o,child(y,0)));
        if ((!u || !u->bound) && v && v->bound) { u=v; y=x; }
        if (u && u->equal) u=u->equal;
        const char *id=name_of(o,child(y,0));
        v=lookup(f,id);
        if (id && u && u->bound && !u->domain && (!v || same(v->sort,u->sort))) {
            if (v && v->bound) {
                if (v==u || v->equal==u) return true;
            } else {
                Term value;
                if (!variable(f,child(y,0),u->sort,NULL,true,&value)) return false;
                lookup(f,id)->equal=u;
                return true;
            }
        }
    }
    return ce_error(&o->error,args->offset,"eq needs a root input and an output of its sort");
}

static bool compile_row(Oslf *o, Theory *t, LawBook *book, CeTree *row, bool equation, CeTree *clause) {
    CeArena *a=&o->arena;
    CeTree *bindings=NULL, *ps=NULL;
    if (tag(o,row,"RwCore") || tag(o,row,"RwNamedCore") || tag(o,row,"EqCore") || tag(o,row,"EqNamedCore"))
        bindings=child(row,1);
    else if (clause) {
        if (tag(o,row,"RwIf") || tag(o,row,"EqNamedIf")) ps=child(row,1);
        if (tag(o,clause,"CDeclares") || tag(o,clause,"CQuotedDeclares")) bindings=child(clause,1);
        else if (!tag(o,clause,"CName") && !tag(o,clause,"CQuoted"))
            return ce_error(&o->error,clause->offset,"no reading for %s",label(o,clause));
    }
    else if (tag(o,row,"RwCoreIf") || tag(o,row,"RwNamedCoreIf")) {
        bindings=child(row,1); ps=child(row,2);
    } else return ce_error(&o->error,row->offset,"no reading for %s",label(o,row));
    const char *name=name_of(o,child(clause ? clause : row,0));
    if (!name) return false;
    for (size_t i=0;i<t->nrules;++i)
        if (same(t->rules[i].name,name)) return ce_error(&o->error,row->offset,"duplicate rule %s",name);
    Rule *r=&t->rules[t->nrules++];
    r->name=name; r->equation=equation;
    r->declaration=row;
    r->source=child(row,row->len-2);
    if (equation && book->rows) {
        if (!match_law(o,book,t,r)) return false;
        if (r->law) return true;
    }
    if (!equation && t==&o->guest && (o->reflect || o->allocate) &&
        !check_reading(o,book,t,r,bindings,ps)) return false;
    CeTree *target=child(row,row->len-1);
    Frame f={.o=o,.theory=t,.rule=name,.equation=equation};
    if (bindings) for (size_t i=0;i<bindings->len;++i)
        if (!declare_var(&f,child(bindings,i))) return false;
    Term left, right;
    if (!pattern(&f,r->source,NULL,true,&left)) return false;
    r->from=left.sort;
    if (!equation) {
        /* Coverage of a constructor by an unconditional linear rule.
         * No tests on fields, no repetition and no binder slots. */
        CeTree *p=r->source;
        if (tag(o,p,"PCall") || tag(o,p,"PConst") || tag(o,p,"PApp") || tag(o,p,"PAppQuoted")) {
            Constructor *root=constructor(t,name_of(o,child(p,0)));
            root->redex=true;
            bool total=!ps;
            for (size_t i=0;total && i<root->arity;++i) {
                CeTree *arg=child(child(child(p,1),i),0);
                total=tag(o,arg,"PVar");
                for (size_t j=0;total && j<i;++j)
                    total=!ce_tree_equal(&o->grammar,arg,child(child(child(p,1),j),0));
            }
            root->covered |= total;
        } else t->simple_effects=false;
    }
    if (congruence(&f,r,target,ps)) return true;
    if (ps || equation) t->simple_effects=false;
    r->conditional=ps!=NULL;
    const char *when="";
    if (ps) {
        when=" (when";
        for (size_t i=0;i<ps->len;++i) {
            CeTree *pr=child(ps,i);
            if (tag(o,pr,"PrStep")) {
                Term x,y;
                CeTree *endpoint=child(pr,1);
                if (!pattern(&f,child(pr,0),NULL,false,&x)) return false;
                bool infer=tag(o,endpoint,"PVar") && !lookup(&f,name_of(o,child(endpoint,0)));
                if (!pattern(&f,endpoint,infer?x.sort:NULL,true,&y)) return false;
                when=ce_format(a,"%s (step %s %s %s)",when,at_sorts(a,x.sort,y.sort),x.text,y.text);
            } else if (tag(o,pr,"PrFresh")) {
                Term point,subject;
                if (!variable(&f,child(pr,0),NULL,NULL,false,&point) ||
                    !pattern(&f,child(pr,1),NULL,false,&subject)) return false;
                when=ce_format(a,"%s (fresh %s %s %s)",when,quote(a,subject.sort),point.text,subject.text);
            } else if (tag(o,pr,"PrQuery") || tag(o,pr,"PrNamedQuery")) {
                const char *pred=name_of(o,child(pr,0)), *types="", *values="";
                if (!pred) return false;
                CeTree *args=child(pr,1);
                if (same(pred,"eq")) {
                    if (!equality_output(&f,args)) return false;
                    continue;
                }
                bool provided=definition_site(o,t,r,pred,args);
                const char **sorts=ce_alloc(a,args->len*sizeof(*sorts));
                RuleView **arguments=ce_alloc(a,args->len*sizeof(*arguments));
                for (size_t j=0;j<args->len;++j) {
                    Term arg;
                    CeTree *argument=child(child(args,j),0);
                    bool output=tag(o,argument,"PVar") || (provided && j==2);
                    if (!pattern(&f,argument,NULL,output,&arg)) return false;
                    sorts[j]=arg.sort;
                    arguments[j]=arg.view;
                    types=ce_format(a,"%s %s",types,quote(a,arg.sort));
                    values=ce_format(a,"%s %s",values,arg.text);
                }
                External *external=relation_named(t,pred);
                if (external && !same(types,external->types))
                    return ce_error(&o->error,pr->offset,"ambiguous relation signature for %s",pred);
                if (!external) {
                    external=ce_alloc(a,sizeof(*external));
                    *external=(External){.name=pred,.types=types,.sorts=sorts,.arity=args->len,.declared=true,
                                         .next=t->relations};
                    t->relations=external;
                }
                QueryView *query=ce_alloc(a,sizeof(*query));
                *query=(QueryView){external,arguments,r->queries};
                r->queries=query;
                when=ce_format(a,"%s (relation %s (sorts%s)%s)",when,quote(a,pred),types,values);
            } else return ce_error(&o->error,pr->offset,"no premise reading for %s",label(o,pr));
        }
        when=same(when," (when")?"":ce_format(a,"%s)",when);
    }
    if (!pattern(&f,target,equation ? left.sort : NULL,false,&right)) return false;
    r->to=right.sort;
    r->input=left.view;
    r->output=right.view;
    if (t->ports<f.ports) t->ports=f.ports;
    if (equation) {
        ++t->nequations;
        /* A retract A(B x) = x. The reduction is confined to inert
         * constructors which the rewrite patterns never inspect. */
        if (tag(o,r->source,"PCall") && tag(o,target,"PVar") && child(r->source,1)->len==1) {
            CeTree *inner=child(child(child(r->source,1),0),0);
            if (tag(o,inner,"PCall") && child(inner,1)->len==1 &&
                ce_tree_equal(&o->grammar,child(child(child(inner,1),0),0),target)) {
                Constructor *outer=constructor(t,name_of(o,child(r->source,0)));
                const char *inside=name_of(o,child(inner,0));
                if (same(inside,outer->name) || outer->cancel) return ce_error(&o->error,row->offset,"overlapping retraction");
                outer->cancel=inside;
                r->projected=true;
                r->text=ce_format(a,"(equation %s (at %s %s = %s))\n",
                    quote(a,name),quote(a,left.sort),left.text,right.text);
                return true;
            }
        }
        /* Erase a unary identity recursively in subjects and rule patterns.
         * Keep its law visible in the image. */
        if (tag(o,r->source,"PCall") && tag(o,target,"PVar") && child(r->source,1)->len==1 &&
            ce_tree_equal(&o->grammar,child(child(child(r->source,1),0),0),target)) {
            Constructor *c=constructor(t,name_of(o,child(r->source,0)));
            if (c->args[0].domain || c->transparent) return ce_error(&o->error,row->offset,"invalid identity equation");
            c->transparent=true;
            r->text=ce_format(a,"(equation %s (at %s %s = %s))\n",
                quote(a,name),quote(a,left.sort),left.text,right.text);
            r->projected=true;
            return true;
        }
        if (!tag(o,r->source,"PConst") || !tag(o,target,"PConst"))
            return ce_error(&o->error,row->offset,"equation %s requires a canonical form beyond constant aliases",name);
        const char *old=constructor(t,name_of(o,child(target,0)))->representative;
        const char *rep=constructor(t,name_of(o,child(r->source,0)))->representative;
        /* Keep the specified unit as the representative, including when
         * aliases are chained or the equation is oriented towards it.
         * Searching the reverse unit law would generate arbitrary copies
         * of a component which should instead disappear on insertion. */
        for (size_t i=0;i<t->nterms;++i) if (same(old,t->terms[i].unit)) {
            const char *swap=old; old=rep; rep=swap;
            break;
        }
        for (size_t i=0;i<t->nterms;++i)
            if (same(t->terms[i].representative,old)) t->terms[i].representative=rep;
        r->projected=true;
    }
    r->text=ce_format(a,"(%s %s (at %s %s %s %s%s))\n",
        equation?"equation":"rewrite",quote(a,name),at_sorts(a,left.sort,right.sort),
        left.text,equation?"=":"~>",right.text,when);
    /* A bare multiset with no unit or flattening has the same extensional
     * matching in either orientation, including the shared remainder. */
    bool inverse=!ps && !equation;
    if (t->collections) for (size_t i=0;i<t->nterms;++i) {
        Constructor *entry=t->terms+i;
        if (entry->wrapped || entry->unit || entry->kind==SET || t->nequations) inverse=false;
    }
    for (Var *v=f.vars;v;v=v->next) if (!v->used || v->domain) inverse=false;
    if (inverse) r->inverse=ce_format(a,"(rewrite %s (at %s %s ~> %s))\n",
        quote(a,name),at_sorts(a,right.sort,left.sort),right.text,left.text);
    return true;
}

#include "imports.inc"

static bool read_theory(Oslf *o, Theory *t, Source *source, const char *selected) {
    CeArena *a=&o->arena;
    CeTree *entry=child(source->root,source->root->len-1), *args=NULL;
    bool applied=tag(o,entry,"MEntry");
    const char *declared=applied || tag(o,entry,"MChosen") ? path_text(o,child(entry,0)) : NULL;
    if (!selected) selected=declared;
    if (!selected) return ce_error(&o->error,entry->offset,"select a theory with #Theory");
    if (applied && same(selected,declared)) args=child(entry,1);
    if (t==&o->guest && !read_strategies(o,source->root,selected)) return false;
    CeTree *body=select_body(o,source,selected,args,0);
    if (!body) return false;
    t->name=selected;
    if (!read_signature(o,t,body)) return false;
    LawBook book={0};
    if (t==&o->guest && (o->reflect || o->allocate) && !load_laws(o,&book)) return false;
    CeTree *rest=child(body,body->len-1);
    for (unsigned pass=2;pass<4;++pass) for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        if (!tag(o,b,pass==2?"BEquations":"BRewrites")) continue;
        CeTree *rows=child(b,0);
        if (pass==2 && rows->len && t->bag && t->bag->unit && !book.rows && !load_laws(o,&book)) return false;
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            CeTree *heads=named_clauses(o,row) ? child(row,0) : NULL;
            for (size_t k=0;k<(heads ? heads->len : 1);++k)
                if (!compile_row(o,t,&book,row,pass==2,heads ? child(heads,k) : NULL)) return false;
        }
    }
    if (!structural_coverage(o,t,body)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->unit) c->unit=constructor(t,c->unit)->representative;
    }
    if (t==&o->guest && !finish_reading(o,t)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!c->cancel) continue;
        if (t->nequations!=1) return ce_error(&o->error,body->offset,"retraction needs an isolated equation");
        Constructor *inner=constructor(t,c->cancel);
        if (c->inspected || inner->inspected)
            return ce_error(&o->error,body->offset,"rule inspects a retract");
        for (size_t j=0;j<t->nrules;++j) {
            Rule *rule=&t->rules[j];
            if (rule->equation) continue;
            if (rule->owner==c || rule->owner==inner)
                return ce_error(&o->error,body->offset,"retraction requires inert constructors");
        }
    }
    t->program=t->reverse=t->signature=signature(o,t);
    t->inverse_complete=true;
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->projected) continue;
        t->program=ce_format(a,"%s%s",t->program,r->text);
        if (r->inverse) t->reverse=ce_format(a,"%s%s",t->reverse,r->inverse);
        else if (r->equation) t->reverse=ce_format(a,"%s%s",t->reverse,r->text);
        else t->inverse_complete=false;
    }
    return true;
}

/* The generated predicate language is itself a .module. Use the same
 * declaration reader for its argument sorts and binder telescopes. */
bool oslf_read_predicate_module(Oslf *o, Theory *predicates) {
    char *data=NULL;
    size_t bytes=0;
    FILE *buffer=open_memstream(&data,&bytes);
    if (!buffer) return ce_error(&o->error,0,"cannot open predicate module");
    oslf_print_vocabulary(o,buffer);
    bool ok=!fclose(buffer);
    CeText text=ok ? ce_text(&o->arena,(unsigned char *)data,bytes) : (CeText){0};
    free(data);
    if (!ok) return ce_error(&o->error,0,"cannot write predicate module");
    Source source={0};
    if (!parse(o,text,&source.root)) return false;
    CeTree *entry=child(source.root,3);
    const char *name=path_text(o,child(entry,0));
    CeTree *body=select_body(o,&source,name,child(entry,1),0);
    return body && read_signature(o,predicates,body);
}

bool oslf_load(Oslf *o, const char *file) {
    CeText grammar=ce_text(&o->arena,module_grammar,sizeof(module_grammar)-1);
    CeText logic=ce_text(&o->arena,logic_module,sizeof(logic_module)-1);
    Source vocabulary={0}, *catalog=NULL, *guest;
    char *path=ce_format(&o->arena,"%s",file);
    char *selected=strrchr(path,'#');
    if (selected) *selected++=0;
    return ce_grammar_read(&o->grammar,grammar,&o->error) && ce_grammar_finish(&o->grammar,&o->error) &&
        parse(o,logic,&vocabulary.root) && read_theory(o,&o->logic,&vocabulary,NULL) &&
        (guest=load_source(o,&catalog,path,0)) &&
        read_theory(o,&o->guest,guest,selected) && oslf_tables(o);
}

void oslf_json(FILE *out, const char *text) {
    fputc('"',out);
    for (const unsigned char *p=(const unsigned char *)text; *p; ++p) {
        if (*p=='"' || *p=='\\') fputc('\\',out);
        if (*p<32) fprintf(out,"\\u%04x",*p);
        else fputc(*p,out);
    }
    fputc('"',out);
}

/* A position and the original redex uniquely specify both the one-hole
 * context and its pattern. Paths never identify two equal occurrences. */
static void holes(Oslf *o, CeTree *p, const char *sort, const char *path, bool *first, FILE *out) {
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !call_pattern(o,p)) return;
    Constructor *c=cp.kind?collection_at(&o->guest,cp.kind,sort):constructor(&o->guest,name_of(o,child(p,0)));
    CeTree *args=cp.kind?cp.members:p->len>1?child(p,1):NULL;
    if (!c || !args) return;
    if (!cp.kind && c->kind) {
        holes(o,child(child(args,0),0),c->sort,path,first,out);
        return;
    }
    for (size_t i=0;i<args->len;++i) {
        const char *sub=ce_format(&o->arena,"%s%s%zu",path,*path?",":"",i);
        if (!*first) fputc(',',out);
        *first=false;
        fprintf(out,"{\"path\":[%s],\"sort\":",sub);
        Slot slot=c->args[cp.kind?0:i];
        const char *parameter=c->wrapped?c->wrapped->sort:slot.sort;
        oslf_json(out,cp.kind?c->sort:parameter);
        if (cp.kind) {
            fputs(",\"element\":",out);
            oslf_json(out,c->element);
        }
        if (slot.domain) {
            fputs(",\"binder\":",out);
            oslf_json(out,slot.domain);
        }
        if (slot.binder) { fputs(",\"binder_name\":",out); oslf_json(out,slot.binder); }
        fputc('}',out);
        holes(o,child(child(args,i),0),parameter,sub,first,out);
    }
}

void oslf_print_reading(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    if (o->via) { fputs(",\"relation_step\":",out); oslf_json(out,o->via); }
    if (o->tables) fputs(",\"tables\":true",out);
    if (o->allocate) {
        fputs(",\"allocation\":{\"relation\":",out); oslf_json(out,o->allocate);
        fputs(",\"supply\":",out); oslf_json(out,t->allocation.reserve->sort);
        fputs(",\"atom\":",out); oslf_json(out,t->allocation.reserve->args[1].sort);
        fputs(",\"binder\":",out); oslf_json(out,t->allocation.fresh->name);
        fprintf(out,",\"root\":%s,\"parallel\":%s,\"choice\":\"private-ordinal\"}",
                t->allocation.root?"true":"false",t->allocation.among?"true":"false");
    }
    if (o->reflect) {
        fputs(",\"reflection\":{\"rule\":",out); oslf_json(out,o->reflect);
        fputs(",\"quote\":",out); oslf_json(out,t->quotation->name);
        fputs(",\"drop\":",out); oslf_json(out,t->drop->name);
        fputs(",\"received\":",out); oslf_json(out,t->received);
        fputs(",\"quote_scope\":\"closed\"}",out);
    }
}

void oslf_print_image(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    fputs("{\"format\":\"oslf-native-types/1\",\"theory\":",out);
    oslf_json(out,t->name);
    oslf_print_reading(o,out);
    if (t->string_sort) { fputs(",\"string_sort\":",out); oslf_json(out,t->string_sort); }
    fputs(",\"relations\":[",out);
    for (External *r=t->relations;r;r=r->next) {
        if (r!=t->relations) fputc(',',out);
        fputs("{\"name\":",out); oslf_json(out,r->name);
        fputs(",\"sorts\":[",out);
        for (size_t j=0;j<r->arity;++j) {
            if (j) fputc(',',out);
            oslf_json(out,r->sorts[j]);
        }
        fputs("]",out);
        if (r->via) { fputs(",\"via\":",out); oslf_json(out,r->via->name); }
        if (r->negative) { fputs(",\"complement_of\":",out); oslf_json(out,r->negative->name); }
        if (r->supplied && !r->negative) {
            fputs(",\"rows\":[",out);
            for (Tuple *row=r->first;row;row=row->next) {
                if (row!=r->first) fputc(',',out);
                oslf_json(out,row->values+!!row->values[0]);
            }
            fputc(']',out);
        }
        fputc('}',out);
    }
    fputc(']',out);
    if (t->collections) {
        fputs(",\"spatial\":[",out);
        bool first=true;
        for (size_t j=0;j<t->nterms;++j) {
            Constructor *c=&t->terms[j], *op=c->wrapped?c->wrapped:c;
            if (!op->kind) continue;
            if (!first) fputc(',',out);
            first=false;
            fputs("{\"operator\":",out); oslf_json(out,c->name);
            fputs(",\"element\":",out); oslf_json(out,op->element);
            fputs(",\"carrier\":",out); oslf_json(out,op->sort);
            fprintf(out,",\"collection\":\"%s\",\"multiplicity\":%s,\"ordered\":%s,\"flatten\":%s",
                    collection_word(op->kind),op->kind==SET?"false":"true",
                    op->kind==VECTOR?"true":"false",op->unit?"true":"false");
            if (op->unit) { fputs(",\"unit\":",out); oslf_json(out,op->unit); }
            fputc('}',out);
        }
        fputc(']',out);
    }
    if (t->laws) {
        fputs(",\"structural\":{",out);
        fprintf(out,"\"step_shape_admitted\":%s",t->structural_steps?"true":"false");
        if (t->restriction) {
            fputs(",\"restriction\":",out); oslf_json(out,t->restriction->name);
            fprintf(out,",\"extrusion\":%s,\"exchange\":%s,\"vacuity\":%s",
                    has_laws(t,EXTRUDE)?"true":"false",has_laws(t,EXCHANGE)?"true":"false",
                    has_laws(t,RESTRICT_ZERO|EXTRUDE)?"true":"false");
        }
        if (t->replicate) {
            fputs(",\"replicate\":",out); oslf_json(out,t->replicate->name);
            if (t->structural_steps && has_laws(t,REPEAT_LAWS))
                fprintf(out,",\"guarded_copy_bound\":%zu",t->demand);
        }
        if (t->bodies.call) {
            fputs(",\"definition_relation\":",out);
            oslf_json(out,t->bodies.relation);
        }
        fputc('}',out);
    }
    fputs(",\"sorts\":[",out);
    for (size_t i=0;i<t->nsorts;++i) {
        if (i) fputc(',',out);
        oslf_json(out,t->sorts[i]);
    }
    fputs("],\"constructors\":[",out);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (i) fputc(',',out);
        fputs("\n  {\"head\":",out); oslf_json(out,c->name);
        fputs(",\"result\":",out); oslf_json(out,c->sort);
        if (!same(c->name,c->representative)) {
            fputs(",\"representative\":",out);
            oslf_json(out,c->representative);
        }
        if (c->covered) fputs(",\"unconditional_coverage\":true",out);
        if (c->unit) { fputs(",\"unit\":",out); oslf_json(out,c->unit); }
        if (c->cancel) { fputs(",\"retracts\":",out); oslf_json(out,c->cancel); }
        if (c->transparent) fputs(",\"identity\":true",out);
        fputs(",\"arguments\":[",out);
        for (size_t j=0;j<c->arity;++j) {
            if (j) fputc(',',out);
            fputs("{\"name\":",out); oslf_json(out,c->args[j].name);
            fputs(",\"sort\":",out); oslf_json(out,c->wrapped?c->wrapped->sort:c->args[j].sort);
            if (c->args[j].domain) { fputs(",\"binds\":",out); oslf_json(out,c->args[j].domain); }
            if (c->args[j].binder) { fputs(",\"binder_name\":",out); oslf_json(out,c->args[j].binder); }
            if (c->element) fprintf(out,",\"collection\":\"%s\"",collection_word(c->kind));
            fprintf(out,",\"reactive\":%s}",(c->reactive[j]||c->each)?"true":"false");
        }
        fputs("]}",out);
    }
    fputs("],\"rules\":[",out);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (i) fputc(',',out);
        fputs("\n  {\"name\":",out); oslf_json(out,r->name);
        fputs(",\"kind\":",out); oslf_json(out,r->context?"congruence":r->equation?"equation":"transition");
        fputs(",\"source\":",out); oslf_json(out,r->from);
        fputs(",\"target\":",out); oslf_json(out,r->to);
        if (r->law) { fputs(",\"structural_law\":",out); oslf_json(out,r->law); }
        char *data=NULL;
        size_t bytes=0;
        FILE *row=open_memstream(&data,&bytes);
        if (row) {
            ce_tree_encode(&o->grammar,r->declaration,row);
            if (!fclose(row)) { fputs(",\"declaration\":",out); oslf_json(out,data); }
            free(data);
        }
        if (!r->projected) { fputs(",\"transform\":",out); oslf_json(out,r->text); }
        if (r->inverse) { fputs(",\"inverse\":",out); oslf_json(out,r->inverse); }
        fputs(",\"holes\":[",out);
        bool first=true;
        if (!r->context && !r->equation) holes(o,r->source,r->from,"",&first,out);
        fputs("]}",out);
    }
    fputs("],\"formers\":[\"reach\",\"built\",\"everyBuilt\"",out);
    for (size_t i=0;i<o->logic.nterms;++i) {
        fputc(',',out); oslf_json(out,o->logic.terms[i].name);
    }
    fprintf(out,"],\"coverage\":{\"exact_inverse\":%s,\"equations\":%zu,"
                "\"adequacy_claimed\":false},\"transform\":", t->inverse_complete?"true":"false",t->nequations);
    oslf_json(out,t->program);
    fputs(",\"inverse_transform\":",out);
    oslf_json(out,t->reverse);
    oslf_transform_facts(t->program,out);
    fputs("}\n",out);
}
