/* The shared .module presentation retains formation data before lowering
 * to higher-order Transform steps. */
#define _XOPEN_SOURCE 700
#include "presentation.h"
#include "lowering.h"
#include "structural.h"
#include <errno.h>
#include <stdlib.h>

#define child(t,i) ((t)->children[(i)])

static bool tag(GsltReader *o, CeTree *t, const char *name) {
    return ce_tree_label(o->grammar,t,name);
}
static const char *label(GsltReader *o, CeTree *t) {
    return t->production < 0 ? "token" : (char *)o->grammar->productions[t->production].label.data;
}
static const char *name_of(GsltReader *o, CeTree *t) {
    CeText s = t->spelling;
    if (s.len && s.data[0] == '"') {
        size_t pos = 0;
        CeText value;
        if (!ce_quoted_value(o->arena,s,&pos,&value,o->error) || pos != s.len) return NULL;
        s = value;
    } else if (s.len >= 4 && !memcmp(s.data,"«",2) && !memcmp(s.data+s.len-2,"»",2)) {
        s = ce_text(o->arena,s.data+2,s.len-4);
    }
    if (!s.len || memchr(s.data,0,s.len)) {
        ce_error(o->error,t->offset,"empty name or embedded zero");
        return NULL;
    }
    return (char *)ce_text(o->arena,s.data,s.len).data;
}


static bool parse(GsltReader *o, CeText source, CeTree **root) {
    return cetta_gslt_parse(o->grammar,o->arena,source,root,o->error);
}

/* A lexical precedence category Exp2 denotes Exp when the authored
 * coercion declaration covers level 2. Bound the interval, never
 * allocate one sort per possible level. */
static const char *base_sort(GsltReader *o, Theory *t, CeTree *token) {
    const char *name=name_of(o,token);
    if (!name) return NULL;
    for (Precedence *p=t->levels;p;p=p->next) {
        size_t n=strlen(p->sort);
        if (strncmp(name,p->sort,n) || name[n]<'1' || name[n]>'9') continue;
        char *end;
        errno=0;
        unsigned long value=strtoul(name+n,&end,10);
        if (!errno && !*end && value<=p->through) return p->sort;
    }
    return name;
}

static bool precedence(GsltReader *o, Theory *t, CeTree *row) {
    const char *name=name_of(o,child(row,0)), *number=name_of(o,child(row,1));
    if (!name || !number) return false;
    char *end;
    errno=0;
    unsigned long through=strtoul(number,&end,10);
    if (*end || errno) return ce_error(o->error,row->offset,"invalid precedence level");
    Precedence *p=ce_alloc(o->arena,sizeof(*p));
    *p=(Precedence){name,through,t->levels};
    t->levels=p;
    return true;
}

#include "formation.inc"

static bool slot_profile(GsltReader *o, Theory *t, CeTree *type, const char *implicit, Slot *slot) {
    size_t levels=0;
    for (CeTree *p=type;tag(o,p,"TyArrow");p=child(p,1)) ++levels;
    slot->levels=levels?levels:(implicit!=NULL);
    if (slot->levels) {
        slot->domains=ce_alloc(o->arena,slot->levels*sizeof(*slot->domains));
        if (!levels) slot->domains[0]=implicit;
    }
    for (size_t i=0;i<levels;++i) {
        CeTree *domain=child(type,0);
        slot->domains[i]=value_sort(o,t,domain,NULL);
        if (!slot->domains[i]) return ce_error(o->error,domain->offset,"unknown binder sort at position %zu",i);
        type=child(type,1);
    }
    slot->sort=value_sort(o,t,type,&slot->collection);
    return slot->sort || ce_error(o->error,type->offset,"unknown argument sort");
}

#include "constructors.inc"

#include "imports.inc"
#include "clauses.inc"
#include "priorities.inc"

static bool read_signature(GsltReader *o, Theory *t, const ModuleValue *body) {
    CeArena *a=o->arena;
    size_t ns=0, nt=0, nr=0, nj=0, ni=0;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (tag(o,b,"BTypes") || tag(o,b,"BExports")) ns+=child(b,0)->len;
        else if (tag(o,b,"BTerms")) nt+=constructor_count(o,child(b,0));
        else if (tag(o,b,"BRewrites") || tag(o,b,"BEquations")) {
            size_t n=clause_count(o,child(b,0));
            nr+=n;
            if (o->declared && tag(o,b,"BEquations")) t->nequations+=n;
        }
        else if (tag(o,b,"BJudgments")) nj+=child(b,0)->len;
        else if (tag(o,b,"BFormation")) continue;
        else if (tag(o,b,"BInferences")) ni+=clause_count(o,child(b,0));
        else return ce_error(o->error,b->offset,"uninterpreted declaration block %s",label(o,b));
    }
    t->sorts=ce_alloc(a,(ns+nt)*sizeof(*t->sorts));
    t->exports=ce_alloc(a,ns*sizeof(*t->exports));
    t->terms=ce_alloc(a,nt*sizeof(*t->terms));
    t->rules=ce_alloc(a,nr*sizeof(*t->rules));
    /* Each judgment can induce at most one negative test. */
    t->judgments=ce_alloc(a,2*nj*sizeof(*t->judgments));
    t->inferences=ce_alloc(a,(ni+nj)*sizeof(*t->inferences));
    t->simple_effects=true;
    for (unsigned pass=0;pass<3;++pass) for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        CeTree *rows=child(b,0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (pass==0 && tag(o,b,"BExports")) {
                const char *name=name_of(o,child(row,row->len-1));
                if (!name) return false;
                if (!known_sort(t,name)) t->sorts[t->nsorts++]=name;
                t->exports[t->nexports++]=name;
            }
            if (pass==0 && tag(o,b,"BTypes")) {
                if (!tag(o,row,"SRow") && !tag(o,row,"SCarrier"))
                    return ce_error(o->error,row->offset,"unknown carrier");
                const char *name=name_of(o,child(row,0));
                if (!name || known_sort(t,name)) return ce_error(o->error,row->offset,"duplicate or invalid sort");
                t->sorts[t->nsorts++]=name;
                if (tag(o,row,"SCarrier")) {
                    const char *kind=name_of(o,child(row,1));
                    const char **slot=same(kind,"String")?&t->string_sort:same(kind,"Int")?&t->integer_sort:NULL;
                    if (!slot) return ce_error(o->error,row->offset,"unknown carrier");
                    if (*slot) return ce_error(o->error,row->offset,"multiple %s carriers",kind);
                    *slot=name;
                }
            }
            /* A constructor introduces its result sort. Parameters
             * must still refer to declared or introduced sorts. */
            if (pass==0 && tag(o,b,"BTerms") && tag(o,row,"TCoercions") && !precedence(o,t,row))
                return false;
            if (pass==1 && tag(o,b,"BTerms")) {
                const char *name=introduced_sort(o,t,row);
                if (!name) continue;
                if (!known_sort(t,name)) t->sorts[t->nsorts++]=name;
            }
            if (pass==2 && tag(o,b,"BTerms")) {
                size_t start=t->nterms;
                if (!declaration(o,t,row)) return false;
                for (size_t k=start;k<t->nterms;++k) t->terms[k].introduced=i;
            }
        }
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!c->unit) continue;
        Constructor *u=constructor(t,c->unit);
        if (!u || u->arity || !same(u->sort,c->sort))
            return ce_error(o->error,body->where->offset,"ill-sorted unit");
        t->simple_effects=false;
    }
    return check_priorities(o,t,body);
}

#include "laws.inc"

static const char *signature(GsltReader *o, Theory *t) {
    CeArena *a = o->arena;
    const char *s = "(step one)\n(native-binder lam)\n", *collections="";
    if (t->received) {
        const char *marker=quote(a,t->received), *sort=quote(a,t->quotation->sort);
        s=ce_format(a,"%s(result-sort %s %s)\n(congruence %s 0 %s)\n",s,marker,sort,marker,sort);
    }
    for (size_t j=0; j<t->nterms; ++j) {
        Constructor *c = &t->terms[j];
        const char *n = quote(a,c->name);
        bool result=conversion(t,c->sort)!=NULL, telescope_needed=result;
        for (size_t i=0;i<c->arity;++i) if (needs_formation(t,c->args[i])) telescope_needed=true;
        if (telescope_needed && !c->element)
            s=ce_format(a,"%s(telescope %s %s)\n",s,n,telescope(a,t,c));
        else s=ce_format(a,"%s(result-sort %s %s)\n",s,n,quote(a,c->sort));
        if (c->element) {
            const char *laws=c->unit?ce_format(a," flatten (unit (%s))",quote(a,c->unit)):"";
            collections=ce_format(a,"%s(collection %s %s (rest (%s %s)) (sort %s)%s)\n",
                collections,n,collection_word(c->kind),collection_type(c->kind),wire_sort(a,t,c->element),quote(a,c->sort),laws);
            continue;
        }
        for (size_t i=0; i<c->arity; ++i) {
            Slot p = c->args[i];
            if (result || needs_formation(t,p)) continue;
            const char *type=c->wrapped?c->wrapped->sort:slot_type(a,p,0,t);
            if (p.levels) type=ce_format(a,"%s (body %s)",type,wire_sort(a,t,p.domains[0]));
            s = ce_format(a,"%s(congruence %s %zu %s)\n",s,n,i,type);
        }
    }
    return *collections?ce_format(a,"%s%s",s,collections):s;
}

/* A capture keeps its typed dependencies, innermost first. The emitted
 * names are distinct within one telescope, even if hints shadow. */
typedef struct RuleBinder {
    const char *sort, *hint, *token;
    Constructor *owner;
    size_t depth;
    struct RuleBinder *outer;
    bool reopened;
} RuleBinder;

typedef struct Site {
    const char *name;
    RuleBinder *scope;
    struct Site *next;
    const char *sort;
} Site;

typedef struct Var {
    struct Var *next;
    struct Var *equal;
    const char *name, *sort;
    RuleBinder *capture;
    const Slot *formal;
    const char *token;
    bool bound, used, pending_sort, offered, declared, support_only, one_sided;
    Collection collection;
    const char *element;
    struct Member *local;
    size_t input_rests, output_rests, uses;
    size_t port;
} Var;
typedef struct Member {
    const char *name, *token, *sort;
    size_t surrounding, variables;
    RuleBinder *scope;
    struct Member *outer;
} Member;
typedef struct Offer {
    Var *variable;
    struct Offer *next;
} Offer;
/* A value used only in support tests can be replaced there by a new
 * bound name. It still needs an inhabitant at the original type, in
 * the rule or inside the single member test that requires it. */
typedef struct Support {
    Var *value;
    RuleBinder *dependency;
    RuleBinder *place;
    struct Support *next;
} Support;
typedef struct Exclusion {
    const char *binder, *variable;
    CeTree *premise;
    struct Exclusion *next;
    size_t inside;
    bool seen;
} Exclusion;
typedef struct {
    GsltReader *o;
    Theory *theory;
    Var *vars, *world, *issued;
    Rule *row;
    RuleBinder *scope;
    Member *members;
    struct Guard *guard;
    Support *support;
    const char *witnesses;
    size_t tests;
    Site *sites;
    struct Sign *signs;
    const char *rule;
    bool equation, scoped, inference, result, request, sites_changed;
    size_t ports, block;
    CeTree *conditions, *excluding;
    Exclusion *exclusions;
} Frame;

typedef struct {
    const char *text, *sort;
    RuleView *view;
    Var *variable;
    /* A literal at the root has no chosen operator in the source.
     * Keep its rendered members separate until the carrier is chosen. */
    const char *members;
} Term;

/* Quantifiers and opened binder scopes surround a single typed premise.
 * The variables offered before it are shared by all of its members. */
typedef struct Guard {
    CeTree *source;
    const char *open, *close, *verb, *text;
    Term left, right;
    Offer *offers;
    size_t test;
} Guard;
static Var *lookup(Frame *f, const char *name) {
    for (Var *v=f->vars; v; v=v->next) if (same(v->name,name)) return v;
    return NULL;
}

static Support *tested_value(Frame *f, const Var *v) {
    if (!v) return NULL;
    for (Support *s=f->support;s;s=s->next) if (s->value==v) return s;
    return NULL;
}

static Support *tested_binder(Frame *f, const char *name) {
    for (Support *s=f->support;s;s=s->next)
        if (s->dependency && same(s->dependency->hint,name)) return s;
    return NULL;
}

static void require_shared(Frame *, Var *);
#include "binding.inc"
#include "reservation.inc"

typedef struct {
    Collection kind;
    CeTree *members, *rest;
} CollectionPattern;

static CollectionPattern collection_pattern(GsltReader *o, CeTree *p) {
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

static bool pattern(Frame *, CeTree *, const char *, bool, Term *);

static bool open_field(Frame *f, CeTree **body, Constructor *owner, Slot slot) {
    GsltReader *o=f->o;
    CeTree *arg=*body;
    /* A fixed telescope can open several consecutive domains at once.
     * The order of the domains is independent of the written grouping. */
    for (size_t d=0;d<slot.levels;) {
        CeTree *names=NULL;
        size_t n=1;
        bool single=tag(o,arg,"PBinder");
        if (tag(o,arg,"PMulti")) {
            names=child(arg,0);
            n=names->len;
        } else if (tag(o,arg,"PMultiAnon")) {
            if (!binder_index(child(arg,0),&n)) n=0;
        } else if (!single && tag(o,arg,"PVar")) {
            /* A body variable in a fixed abstraction field receives
             * the remaining domains from its declaration. */
            while (d<slot.levels) f->scope=local_binder(f,slot.domains[d++],NULL,owner);
            break;
        } else if (!single && !tag(o,arg,"PBinderAnon")) {
            return ce_error(o->error,arg->offset,"expected an abstraction in %s",f->rule);
        }
        if (!n || n>slot.levels-d)
            return ce_error(o->error,arg->offset,"binder group does not fit the field in %s",f->rule);
        for (size_t j=0;j<n;++j) {
            CeTree *key=names?child(names,j):single?child(arg,0):NULL;
            const char *hint=key?name_of(o,key):NULL;
            if (key && !hint) return false;
            f->scope=local_binder(f,slot.domains[d++],hint,owner);
        }
        arg=child(arg,arg->len-1);
    }
    *body=arg;
    return true;
}

#include "sites.inc"

static bool slot_pattern(Frame *f, CeTree *arg, Constructor *owner, Slot slot, bool bind, Term *part) {
    GsltReader *o=f->o;
    if (!slot.levels) return pattern(f,arg,slot.sort,bind,part);
    if (f->inference && tag(o,arg,"PVar")) {
        const char *name=name_of(o,child(arg,0));
        Var *v=lookup(f,name);
        if (!scope_name(f->scope,name) && v && v->formal && same_slot(*v->formal,slot)) {
            *part=(Term){.text=ce_format(o->arena,"$%s",v->token),.sort=slot.sort};
            return true;
        }
    }
    RuleBinder *outside=f->scope;
    f->scoped=true;
    if (!open_field(f,&arg,owner,slot)) return false;
    if (!pattern(f,arg,slot.sort,bind,part)) return false;
    while (f->scope!=outside) {
        part->text=ce_format(o->arena,"(%s. %s)",f->scope->token,part->text);
        f->scope=f->scope->outer;
    }
    part->view=NULL;
    return true;
}

/* Explicit higher-order arguments are themselves terms in the current
 * context. Their order is part of the inference, even at equal sorts. */
static bool formal_application(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(p,0));
    Var *v=lookup(f,name);
    CeTree *args=child(p,1);
    size_t count=v && v->formal?v->formal->levels:v && v->capture?v->capture->depth:0;
    Support *fresh=tested_value(f,v);
    if (!v || (!v->bound && !bind && !f->result && !fresh) || count!=args->len || !count || (expected && !same(expected,v->sort)))
        return ce_error(o->error,p->offset,"unbound or mistyped application of %s in %s",name,f->rule);
    if (!v->bound && f->result) {
        v->bound=true;
        v->offered=true;
    }
    /* A pattern can introduce a higher-order unknown only over a
     * selection of distinct local binders. Occurrences in a premise
     * can then supply arbitrary well-typed arguments in that order. */
    bool capture=!v->bound && !fresh;
    RuleBinder **selected=capture?ce_alloc(o->arena,count*sizeof(*selected)):NULL;
    const char *function=ce_format(o->arena,"$%s",v->token?v->token:name);
    if (fresh) {
        Frame local=*f;
        if (!fresh->place || !v->formal) return ce_error(o->error,p->offset,"expected a simple function result");
        function=fresh->place->token;
        for (size_t i=0;i<count;++i)
            local.scope=local_binder(&local,v->formal->domains[i],NULL,NULL);
        for (RuleBinder *b=local.scope;b!=f->scope;b=b->outer)
            function=ce_format(o->arena,"(%s. %s)",b->token,function);
    }
    const char *text=ce_format(o->arena,"(@apply %s",function);
    for (size_t i=0;i<count;++i) {
        const char *domain=v->formal?v->formal->domains[i]:scope_at(v->capture,i)->sort;
        Term value;
        CeTree *arg=child(child(args,i),0);
        if (capture) {
            size_t index;
            RuleBinder *b=tag(o,arg,"PVar")?scope_name(f->scope,name_of(o,child(arg,0))):
                tag(o,arg,"PIndex") && binder_index(child(arg,0),&index)?scope_at(f->scope,index):NULL;
            if (!bound_term(f,arg,b,domain,&value)) return false;
            for (size_t j=0;j<i;++j) if (selected[j]==b)
                return ce_error(o->error,arg->offset,"repeated binder dependency for %s",name);
            selected[i]=b;
        } else if (!pattern(f,arg,domain,false,&value)) return false;
        text=ce_format(o->arena,"%s %s",text,value.text);
    }
    if (capture) { v->bound=true; f->scoped=true; }
    else v->used=true;
    ++v->uses;
    *out=(Term){.sort=v->sort,.text=ce_format(o->arena,"%s)",text)};
    return true;
}

/* Only bare, undeclared names can be mistaken for a printed constant.
 * The left argument of a freshness condition is always a name. */
static bool unambiguous_variable(Frame *f, CeTree *at, const char *name) {
    for (size_t i=0;i<f->theory->nterms;++i) {
        Constructor *c=&f->theory->terms[i];
        if (c->introduced>=f->block || !same(c->word,name)) continue;
        for (size_t j=0;f->conditions && j<f->conditions->len;++j) {
            CeTree *p=child(f->conditions,j);
            if (tag(f->o,p,"PrFresh") && ce_is(child(p,0)->spelling,name)) return true;
        }
        return ce_error(f->o->error,at->offset,
            "undeclared name %s in %s is written like constructor %s",name,f->rule,c->name);
    }
    return true;
}

/* Source abstractions denote native binder applications. The body formal
 * is captured at that scope and may be instantiated only at its domain. */
static bool pattern(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Theory *t=f->theory;
    *out=(Term){0};
    Constructor *literal=NULL;
    if (tag(o,p,"PVar")) {
        const char *name=name_of(o,child(p,0));
        RuleBinder *b=scope_name(f->scope,name);
        Member *m=member_named(f,name);
        Var *v=lookup(f,name);
        if (m && (!b || b->depth<=m->surrounding)) {
            if (expected && !same(m->sort,expected))
                return ce_error(o->error,p->offset,"wrong sort for collection member %s",name);
            *out=(Term){.sort=m->sort,.text=m->token};
            return true;
        }
        if (b && !(b->reopened && v && v->declared)) return bound_term(f,p,b,expected,out);
        if (v) {
            /* A captured remainder can also be returned as a value. At
             * that occurrence its sort is the structural collection. */
            if (v->collection) structural_collection(o,t,v->collection,v->element,true);
            return variable(f,child(p,0),expected,bind,out);
        }
        literal=constructor(t,name);
        if (literal && !literal->arity && literal->introduced>f->block)
            return ce_error(o->error,p->offset,"constant %s is declared after its use in %s",name,f->rule);
        if (!literal || literal->arity) {
            if (!unambiguous_variable(f,p,name)) return false;
            return variable(f,child(p,0),expected,bind,out);
        }
    }
    if (tag(o,p,"PApplyFormal")) return formal_application(f,p,expected,bind,out);
    if (tag(o,p,"PIndex")) {
        size_t index;
        if (!binder_index(child(p,0),&index)) return ce_error(o->error,p->offset,"invalid binder index");
        return bound_term(f,p,scope_at(f->scope,index),expected,out);
    }
    if (!bind && (tag(o,p,"PInstantiate") || tag(o,p,"PSubst"))) {
        bool written=tag(o,p,"PInstantiate");
        size_t index=0;
        CeTree *body=child(p,written?2:0), *arg=child(p,written?0:1);
        const char *hint=NULL;
        if (!written && tag(o,body,"PBinder")) {
            hint=name_of(o,child(body,0));
            body=child(body,1);
        }
        if (!tag(o,body,"PVar") || (written && !binder_index(child(p,1),&index)))
            return ce_error(o->error,p->offset,"expected a captured body and an index for substitution");
        if (index && o->declared) return false;
        const char *name=name_of(o,child(body,0));
        Var *v=lookup(f,name);
        RuleBinder *slot=!v?NULL:hint?scope_name(v->capture,hint):scope_at(v->capture,index);
        if (!slot || scope_name(f->scope,name) || (hint && scope_name(slot->outer,hint)))
            return ce_error(o->error,p->offset,"unscoped or mistyped substitution in %s",f->rule);
        /* When other arguments also change names, the declaration
         * compiler must construct their explicit substitution spine. */
        if (o->declared && hint)
            for (RuleBinder *b=v->capture;b;b=b->outer)
                if (b!=slot && !scope_name(f->scope,b->hint) && !tested_binder(f,b->hint)) return false;
        Term value;
        if (!pattern(f,arg,slot->sort,false,&value)) return false;
        v->used=true;
        if (f->issued && value.view && value.view->port==f->issued->port) {
            Rule *rule=f->row;
            Constructor **opens=ce_alloc(a,(rule->nopens+1)*sizeof(*opens));
            if (rule->nopens) memcpy(opens,rule->opens,rule->nopens*sizeof(*opens));
            rule->opens=opens;
            rule->opens[rule->nopens++]=slot->owner;
        }
        if (same(o->reflect,f->rule) && t->received)
            value.text=ce_format(a,"(%s %s)",quote(a,t->received),value.text);
        return application(f,p,v,expected,slot,value.text,out);
    }
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !literal && !call_pattern(o,p))
        return ce_error(o->error,p->offset,"no Transform reading for %s in %s",label(o,p),f->rule);
    Constructor *c=cp.kind?collection_at(t,cp.kind,expected):literal?literal:constructor(t,name_of(o,child(p,0)));
    if (!c || (expected && !same(expected,c->sort)))
        return ce_error(o->error,p->offset,"ambiguous or unknown constructor or wrong sort in %s",f->rule);
    CeTree *args=cp.kind?cp.members:p->len>1?child(p,1):NULL;
    size_t n=args?args->len:0;
    if (!cp.kind && n!=c->arity) return ce_error(o->error,p->offset,"arity of %s in %s",c->name,f->rule);
    if (c->kind && !cp.kind) {
        /* A named carrier applied to its own collection picks that sort
         * explicitly in a language with several bare carriers. */
        CeTree *members=child(child(args,0),0);
        if (collection_pattern(o,members).kind!=c->kind)
            return ce_error(o->error,p->offset,"collection argument expected for %s",c->name);
        return pattern(f,members,c->sort,bind,out);
    }
    if (c->transparent) return pattern(f,child(child(args,0),0),c->sort,bind,out);
    if ((!f->equation || o->declared) && !f->inference) {
        if (!f->equation) {
            if (bind) c->inspected=true;
            else c->constructed=true;
        }
        out->view=ce_alloc(a,sizeof(*out->view));
        *out->view=(RuleView){.head=c,.arity=n,.parts=ce_alloc(a,n*sizeof(RuleView *))};
    }
    const char *s="";
    for (size_t i=0; i<n; ++i) {
        Slot slot=c->args[cp.kind?0:i];
        CeTree *arg=child(child(args,i),0);
        Term part;
        if (c->wrapped) slot.sort=c->wrapped->sort;
        if (!slot_pattern(f,arg,c,slot,bind,&part)) return false;
        s=ce_format(a,"%s %s",s,part.text);
        if (out->view) out->view->parts[i]=part.view;
    }
    if (cp.rest && !tested_value(f,lookup(f,name_of(o,cp.rest)))) {
        Term rest;
        if (!variable(f,cp.rest,structural_sort(a,t,cp.kind,c->element),bind,&rest)) return false;
        Var *tail=lookup(f,name_of(o,cp.rest));
        tail->collection=cp.kind;
        tail->element=c->element;
        if (bind) ++tail->input_rests;
        else ++tail->output_rests;
        s=ce_format(a,"%s (@rest %s)",s,rest.text);
    }
    if (cp.kind && !expected) out->members=s;
    out->text=ce_format(a,"(%s%s)",c->structural?c->name:quote(a,c->representative),s);
    out->sort=c->sort;
    return true;
}

static bool declare_var(Frame *f, CeTree *binding) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(binding,0));
    CeTree *tp=child(binding,1);
    if (tag(o,tp,"TyArrow")) {
        if (!name || lookup(f,name))
            return ce_error(o->error,binding->offset,"invalid variable declaration in %s",f->rule);
        Slot *formal=ce_alloc(o->arena,sizeof(*formal));
        if (!slot_profile(o,f->theory,tp,NULL,formal)) return false;
        Var *v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=formal->sort,.formal=formal,.token=name,.declared=true,.next=f->vars};
        f->vars=v;
        return true;
    }
    Collection kind=tag(o,tp,"TyColl")?collection_kind(name_of(o,child(tp,0)),false):COLLECTION_NONE;
    if (kind) tp=child(tp,1);
    if (!name || lookup(f,name))
        return ce_error(o->error,binding->offset,"invalid variable declaration in %s",f->rule);
    const char *sort=value_sort(o,f->theory,tp,NULL);
    if (!sort) return ce_error(o->error,tp->offset,"unknown variable sort in %s",f->rule);
    Var *v=ce_alloc(o->arena,sizeof(*v));
    *v=(Var){.name=name,.sort=kind?structural_sort(o->arena,f->theory,kind,sort):sort,
             .collection=kind,.element=kind?sort:NULL,.declared=true,.next=f->vars};
    f->vars=v;
    return true;
}

/* An assignment to the whole telescope must exist, even if a parameter
 * occurs nowhere in the two terms. Reuse a closed constant or an actual
 * root capture of that sort. A body captured below a binder supplies
 * no such witness. A collection always contains the empty value. */
static bool needs_witness(const Frame *f, const Var *v) {
    if (v->bound || v->support_only) return false;
    if (v->formal) return true;
    Theory *t=f->theory;
    for (size_t i=0;i<t->nterms;++i)
        if (!t->terms[i].arity && same(t->terms[i].sort,v->sort)) return false;
    for (Var *u=f->vars;u;u=u->next)
        if (u->bound && !u->formal && !u->capture && !u->pending_sort && !u->offered && same(u->sort,v->sort))
            return false;
    return true;
}

/* A value offered to a premise and one offered to a conclusion have
 * the same type. A collection rest already has its structural type. */
static const char *variable_domain(Frame *f, const Var *v) {
    CeArena *a=f->o->arena;
    const char *type=v->formal?slot_type(a,*v->formal,0,f->theory):
                     v->collection?v->sort:wire_sort(a,f->theory,v->sort);
    for (size_t i=v->capture?v->capture->depth:0;i--;)
        type=ce_format(a,"(Arrow %s %s)",wire_sort(a,f->theory,scope_at(v->capture,i)->sort),type);
    return type;
}

static const char *residual_domains(Frame *f) {
    CeArena *a=f->o->arena;
    const char *goals="";
    /* Variables were pushed in reverse declaration order. */
    for (Var *v=f->vars;v;v=v->next) if (v->offered || needs_witness(f,v)) {
        const char *type=variable_domain(f,v);
        goals=v->offered?ce_format(a," (inhabited %s $%s)%s",type,v->name,goals)
                        :ce_format(a," (inhabited %s)%s",type,goals);
    }
    return f->witnesses?ce_format(a,"%s%s",f->witnesses,goals):goals;
}

#include "collection_rules.inc"

/* A single step between corresponding variables, with every other slot
 * independently arbitrary, earns a reactive position. A repeated variable
 * or a constrained sibling is a real premise and cannot be dropped. */
static bool congruence(Frame *f, Rule *r, CeTree *right, CeTree *ps) {
    GsltReader *o=f->o;
    CeTree *left=r->source;
    if (!ps || ps->len!=1 || !tag(o,child(ps,0),"PrStep")) return false;
    CeTree *result=child(child(ps,0),1);
    if (!tag(o,result,"PVar")) return false;
    const char *output=name_of(o,child(result,0));
    for (Var *v=f->vars;v;v=v->next)
        if (!same(v->name,output) && needs_witness(f,v)) return false;
    if (collection_frame(f,r,right,child(ps,0))) return true;
    if (!call_pattern(o,left) || !call_pattern(o,right) || left->len!=2 || right->len!=2 ||
        !ce_tree_equal(o->grammar,child(left,0),child(right,0))) return false;
    Constructor *c=constructor(f->theory,name_of(o,child(left,0)));
    CeTree *xs=child(left,1), *ys=child(right,1), *pr=child(ps,0);
    if (!c || c->kind || xs->len!=c->arity || ys->len!=c->arity) return false;
    size_t index=c->arity;
    const char **names=ce_alloc(o->arena,(c->arity+1)*sizeof(*names));
    size_t total=0;
    for (size_t i=0; i<c->arity; ++i) {
        CeTree *x=child(child(xs,i),0), *y=child(child(ys,i),0);
        if (c->args[i].levels>1) return false;
        if (c->args[i].levels) {
            bool unnamed=tag(o,x,"PBinderAnon") && tag(o,y,"PBinderAnon");
            bool named=tag(o,x,"PBinder") && tag(o,y,"PBinder") &&
                ce_tree_equal(o->grammar,child(x,0),child(y,0));
            if (!named && !unnamed) return false;
            x=child(x,x->len-1); y=child(y,y->len-1);
        }
        if (!tag(o,x,"PVar") || !tag(o,y,"PVar")) return false;
        names[total++]=name_of(o,child(x,0));
        Var *input=lookup(f,names[total-1]);
        if (!input || (c->args[i].levels && !input->capture)) return false;
        if (ce_tree_equal(o->grammar,x,y)) {
            if (o->declared && c->args[i].levels) return false;
            continue;
        }
        if (index!=c->arity || !ce_tree_equal(o->grammar,x,child(pr,0)) ||
            !ce_tree_equal(o->grammar,y,child(pr,1))) return false;
        names[total++]=name_of(o,child(y,0));
        Var *dst=lookup(f,names[total-1]);
        Site *site=site_of(f,names[total-1]);
        if (c->args[i].levels && site && !site->scope) return false;
        if (!dst && constructor(f->theory,names[total-1])) return false;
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
    const char *domain=c->args[index].levels?c->args[index].domains[0]:NULL;
    r->text=ce_format(o->arena,"(context %s %zu%s)\n",quote(o->arena,c->name),index,
        domain ? ce_format(o->arena," (body %s)",wire_sort(o->arena,f->theory,domain)) : "");
    return true;
}

static const char *at_sorts(CeArena *a, Theory *t, const char *from, const char *to) {
    const char *source=wire_sort(a,t,from);
    return same(from,to)?source:ce_format(a,"(sorts %s %s)",source,wire_sort(a,t,to));
}

/* The builtin diagonal relation may supply an output formal. The output
 * inherits the scope of its producer, never the scope of its next use. */
static bool equality_output(Frame *f, CeTree *args) {
    GsltReader *o=f->o;
    if (args->len!=2) return ce_error(o->error,args->offset,"eq needs two arguments");
    CeTree *x=child(child(args,0),0), *y=child(child(args,1),0);
    if (tag(o,x,"PVar") && tag(o,y,"PVar")) {
        Var *u=lookup(f,name_of(o,child(x,0))), *v=lookup(f,name_of(o,child(y,0)));
        if ((!u || !u->bound) && v && v->bound) { u=v; y=x; }
        if (u && u->equal) u=u->equal;
        const char *id=name_of(o,child(y,0));
        v=lookup(f,id);
        if (id && u && u->bound && !u->capture && (!v || same(v->sort,u->sort))) {
            if (v && v->bound) {
                if (v==u || v->equal==u) return true;
            } else {
                Term value;
                if (!variable(f,child(y,0),u->sort,true,&value)) return false;
                lookup(f,id)->equal=u;
                return true;
            }
        }
    }
    return ce_error(o->error,args->offset,"eq needs a root input and an output of its sort");
}

#include "judgments.inc"
#include "endpoints.inc"
#include "guards.inc"

/* A single unguarded cancellation has a direct Transform instruction.
 * Both fields must be unary with opposite types. The syntax of the
 * operand and the declared type distinguish this from a general law. */
static bool cancellation(Frame *f, CeTree *expanded, CeTree *end) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    if (!tag(o,end,"PVar") || !call_pattern(o,expanded) || expanded->len!=2 ||
        child(expanded,1)->len!=1) return false;
    CeTree *nested=child(child(child(expanded,1),0),0);
    if (!call_pattern(o,nested) || nested->len!=2 || child(nested,1)->len!=1 ||
        !ce_tree_equal(o->grammar,child(child(child(nested,1),0),0),end)) return false;
    Constructor *outer=constructor(t,name_of(o,child(expanded,0)));
    Constructor *inner=constructor(t,name_of(o,child(nested,0)));
    Var *v=lookup(f,name_of(o,child(end,0)));
    return outer && inner && outer!=inner && outer->arity==1 && inner->arity==1 &&
        !outer->args[0].levels && !inner->args[0].levels && !outer->element && !inner->element &&
        !outer->wrapped && !inner->wrapped && v && v->declared && !v->formal && !v->collection &&
        same(v->sort,outer->sort) && same(inner->sort,outer->args[0].sort) &&
        same(outer->sort,inner->args[0].sort);
}

static bool compile_row(GsltReader *o, Theory *t, LawBook *book, CeTree *row, CeTree *head,
                        size_t block, bool equation) {
    CeArena *a=o->arena;
    CeTree *bindings=NULL, *ps=NULL;
    CeTree *step, one;
    if (head) {
        if (tag(o,row,"RwIf") || tag(o,row,"EqNamedIf")) ps=child(row,1);
        else if (tag(o,row,"RwLet")) {
            step=step_premise(o,row);
            if (!step) return false;
            one=(CeTree){.children=&step,.len=1};
            ps=&one;
        }
    } else if (tag(o,row,"RwCore") || tag(o,row,"RwNamedCore") || tag(o,row,"EqCore") || tag(o,row,"EqNamedCore"))
        bindings=child(row,1);
    else if (tag(o,row,"RwCoreIf") || tag(o,row,"RwNamedCoreIf") ||
             tag(o,row,"EqCoreIf") || tag(o,row,"EqNamedCoreIf")) {
        bindings=child(row,1); ps=child(row,2);
    } else return ce_error(o->error,row->offset,"no reading for %s",label(o,row));
    const char *name=head?clause_head(o,head,&bindings):name_of(o,child(row,0));
    if (!name) return false;
    if (equation && ps && !o->declared)
        return ce_error(o->error,row->offset,"a conditional equation needs a conditional conversion reading");
    for (size_t i=0;i<t->nrules;++i)
        if (same(t->rules[i].name,name)) return ce_error(o->error,row->offset,"duplicate rule %s",name);
    Rule *r=&t->rules[t->nrules++];
    r->name=name; r->equation=equation;
    r->declaration=row;
    r->source=child(row,row->len-2);
    if (equation && !head && !ps && book->rows) {
        if (!match_law(o,book,t,r)) return false;
        if (r->law) return true;
    }
    if (!equation && same(o->reflect,name) &&
        !check_reflection(o,book,t,r,bindings,ps)) return false;
    CeTree *target=child(row,row->len-1);
    Frame f={.o=o,.theory=t,.rule=name,.equation=equation,.row=r,.block=block,.conditions=ps};
    if (bindings) for (size_t i=0;i<bindings->len;++i)
        if (!declare_var(&f,child(bindings,i))) return false;
    if (!local_exclusions(&f)) return false;
    if (!locate_captures(&f,target)) return false;
    Term left, right;
    if (!pattern(&f,r->source,NULL,true,&left)) return false;
    r->from=left.sort;
    if (equation && conversion(t,left.sort))
        return ce_error(o->error,row->offset,"equation needs a typed conversion judgment");
    Constructor *covered=NULL;
    if (!equation) {
        /* Coverage of a constructor by an unconditional linear rule.
         * No tests on fields, no repetition and no binder slots. */
        CeTree *p=r->source;
        if (call_pattern(o,p) || (tag(o,p,"PVar") && left.view && left.view->head)) {
            Constructor *root=constructor(t,name_of(o,child(p,0)));
            root->redex=true;
            bool total=!ps;
            for (size_t i=0;total && i<root->arity;++i) {
                CeTree *arg=child(child(child(p,1),i),0);
                total=tag(o,arg,"PVar") && left.view && i<left.view->arity && left.view->parts[i] &&
                      !left.view->parts[i]->head;
                for (size_t j=0;total && j<i;++j)
                    total=!ce_tree_equal(o->grammar,arg,child(child(child(p,1),j),0));
            }
            if (total) covered=root;
        } else t->simple_effects=false;
    }
    if (!equation && congruence(&f,r,target,ps)) {
        r->step_premise=true;
        return true;
    }
    if (o->declared && ps && left.members) return false;
    if (ps || equation) t->simple_effects=false;
    r->conditional=ps!=NULL;
    /* A law can be used in either direction. A test can count on a
     * capture only when both sides supply the parameter. */
    if (equation && o->declared) {
        bool both=left.members && collection_pattern(o,target).kind;
        if (!pattern(&f,target,both || undecided(left.variable)?NULL:left.sort,false,&right)) return false;
        for (Var *v=f.vars;v;v=v->next)
            v->one_sided=v->bound && (!uses_name(o,r->source,v->name) || !uses_name(o,target,v->name));
    }
    Guard *guards=ps?ce_alloc(a,ps->len*sizeof(*guards)):NULL;
    size_t count=0;
    if (!compile_guards(&f,guards,&count)) return false;
    f.result=!equation;
    if (!(equation && o->declared) && !pattern(&f,target,equation ? left.sort : NULL,false,&right)) return false;
    for (Exclusion *x=f.exclusions;x;x=x->next) {
        /* A private reply in another test can have the same spelling
         * as the local binder. It does not declare a rule parameter. */
        Var *v=lookup(&f,x->binder);
        if (!x->seen || (v && !v->local))
            return ce_error(o->error,x->premise->offset,"missing or ambiguous local binder %s in %s",x->binder,name);
    }
    bool linked=false;
    if (!resolve_ends(&f,&left,&right,&linked)) return false;
    const char *domains=residual_domains(&f);
    if (*domains) {
        if (equation && !o->declared)
            return ce_error(o->error,row->offset,"an equation requires a witness for an unused parameter");
        r->conditional=true;
        t->needs_domains=true;
        t->simple_effects=false;
    } else if (covered) covered->covered=true;
    r->input=left.view;
    r->output=right.view;
    r->keeps_rest=true;
    for (Var *v=f.vars;v;v=v->next) if (v->input_rests) {
        r->takes_rest=true;
        if (v->input_rests!=1 || v->output_rests!=1 || v->uses!=2) r->keeps_rest=false;
    }
    if (f.issued && !reserve_result(&f)) return false;
    if (t->ports<f.ports) t->ports=f.ports;
    if (equation && o->declared && t->nequations==1 && !ps && !*domains &&
        (cancellation(&f,r->source,target) || cancellation(&f,target,r->source))) {
        for (size_t j=0;j<t->njudgments;++j) if (t->judgments[j].formation) return false;
        r->text=ce_format(a,"(equation %s %s = %s)\n",quote(a,name),left.text,right.text);
        return true;
    }
    /* A declaration retains the authored law, including its conditions.
     * Only the observer needs evidence that one representative suffices.
     * In particular it must never erase a guarded identity. */
    if (equation && !o->declared) {
        ++t->nequations;
        /* A retract A(B x) = x. The reduction is confined to inert
         * constructors which the rewrite patterns never inspect. */
        if (!ps && tag(o,r->source,"PCall") && tag(o,target,"PVar") && child(r->source,1)->len==1) {
            CeTree *inner=child(child(child(r->source,1),0),0);
            if (tag(o,inner,"PCall") && child(inner,1)->len==1 &&
                ce_tree_equal(o->grammar,child(child(child(inner,1),0),0),target)) {
                Constructor *outer=constructor(t,name_of(o,child(r->source,0)));
                const char *inside=name_of(o,child(inner,0));
                if (same(inside,outer->name) || outer->cancel) return ce_error(o->error,row->offset,"overlapping retraction");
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
            ce_tree_equal(o->grammar,child(child(child(r->source,1),0),0),target)) {
            Constructor *c=constructor(t,name_of(o,child(r->source,0)));
            if (c->args[0].levels || c->transparent) return ce_error(o->error,row->offset,"invalid identity equation");
            c->transparent=true;
            r->text=ce_format(a,"(equation %s (at %s %s = %s))\n",
                quote(a,name),quote(a,left.sort),left.text,right.text);
            r->projected=true;
            return true;
        }
        if (!tag(o,r->source,"PConst") || !tag(o,target,"PConst"))
            return ce_error(o->error,row->offset,"equation %s requires a canonical form beyond constant aliases",name);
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
    if (!write_readings(&f,r,left,right,linked,guards,count,domains)) return false;
    /* A bare multiset with no unit or flattening has the same extensional
     * matching in either orientation, including the shared remainder. */
    bool inverse=!r->conditional && !equation && !f.scoped;
    if (t->collections) for (size_t i=0;i<t->nterms;++i) {
        Constructor *entry=t->terms+i;
        if (entry->wrapped || entry->unit || entry->kind==SET || t->nequations) inverse=false;
    }
    for (Var *v=f.vars;v;v=v->next) if (!v->used || v->capture) inverse=false;
    if (inverse && !r->nforms) r->inverse=ce_format(a,"(rewrite %s (at %s %s ~> %s))\n",
        quote(a,name),at_sorts(a,t,right.sort,left.sort),right.text,left.text);
    if (inverse && r->nforms && left.variable && left.variable==right.variable)
        r->inverse=r->text;
    return true;
}

static bool read_theory(GsltReader *o, Theory *t, Source *source, const char *selected, bool signature_only) {
    CeArena *a=o->arena;
    CeTree *entry=ordinary_entry(o,source->root), *args=NULL;
    if (!entry) return false;
    if (!selected) {
        if (tag(o,entry,"MEntry") || tag(o,entry,"MChosen")) {
            selected=path_text(o,child(entry,0));
            if (entry->len==2) args=child(entry,1);
        } else {
            CeTree *theories=child(source->root,2);
            if (theories->len!=1) return ce_error(o->error,entry->offset,"select a theory with #Theory");
            selected=name_of(o,child(child(theories,0),0));
        }
        if (!selected) return false;
    }
    if (tag(o,entry,"MEntry") && same(path_text(o,child(entry,0)),selected))
        args=child(entry,1);
    if (!read_strategies(o,source->root,selected)) return false;
    ModuleValue *body=select_body(o,source,selected,args);
    if (!body) return false;
    t->name=selected;
    t->instances=o->instances;
    if (!read_signature(o,t,body)) return false;
    if (!judgment_signatures(o,t,body)) return false;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (tag(o,b,"BFormation") && !formation_block(o,t,child(b,0))) return false;
    }
    name_carriers(o,t);
    if (signature_only) return true;
    LawBook book={0};
    if (o->reflect && !load_laws(o,&book)) return false;
    for (unsigned pass=2;pass<4;++pass) for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,pass==2?"BEquations":"BRewrites")) continue;
        CeTree *rows=child(b,0);
        if (!o->declared && pass==2 && rows->len && t->bag && t->bag->unit &&
            !book.rows && !load_laws(o,&book)) return false;
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            CeTree *heads=clause_row(o,row)?child(row,0):NULL;
            for (size_t k=0;k<(heads?heads->len:1);++k)
                if (!compile_row(o,t,&book,row,heads?child(heads,k):NULL,i,pass==2)) return false;
        }
    }
    sorted_labels(o,t);
    if (!structural_coverage(o,t,body->where)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->unit) c->unit=constructor(t,c->unit)->representative;
    }
    if (!finish_reading(o,t)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!c->cancel) continue;
        if (t->nequations!=1) return ce_error(o->error,body->where->offset,"retraction needs an isolated equation");
        Constructor *inner=constructor(t,c->cancel);
        if (c->inspected || inner->inspected)
            return ce_error(o->error,body->where->offset,"rule inspects a retract");
        for (size_t j=0;j<t->nrules;++j) {
            Rule *rule=&t->rules[j];
            if (rule->equation) continue;
            if (rule->owner==c || rule->owner==inner)
                return ce_error(o->error,body->where->offset,"retraction requires inert constructors");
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
    if (!compile_judgments(o,t,body)) return false;
    name_carriers(o,t);
    return true;
}

/* Project the closed, declared-step target from the same syntax tree.
 * A context contributes a frame. Its source name is not a transition. */
bool cetta_gslt_declared_program(CeGrammar *g, CeArena *arena, CeTree *root, const char *entry,
                                 GsltProgram *out) {
    CeError error={0};
    GsltReader reader={.grammar=g,.arena=arena,.error=&error,.declared=true};
    if (!root || !entry || !tag(&reader,root,"MFile") || child(root,0)->len) return false;
    Source source={.root=root};
    Theory t={0};
    if (!read_theory(&reader,&t,&source,*entry?entry:NULL,false) || error.message[0]) return false;
    *out=(GsltProgram){.text=t.program,.rules=t.ninferences,.frames=reader.additional_frames};
    for (size_t i=0;i<t.nrules;++i) {
        if (t.rules[i].equation) continue;
        if (t.rules[i].context) ++out->frames;
        else ++out->rules;
    }
    return true;
}

bool cetta_gslt_read(GsltReader *o, Theory *t, GsltInput input) {
    if (!o || !o->arena || !o->grammar || !o->error || !t) return false;
    Catalog catalog={.sources=input.sources,.count=input.count};
    const char *path=input.path, *selected=input.theory;
    if (catalog.sources) {
        if (path || !catalog.count || catalog.count>SIZE_MAX/sizeof(*catalog.names))
            return ce_error(o->error,0,"expected a closed catalog of named module texts");
        if (!index_sources(o,&catalog)) return false;
        path=catalog.names[0];
    } else if (!path || !*path || catalog.count) {
        return ce_error(o->error,0,"expected a module source");
    }
    o->instances=NULL;
    Source *source=load_source(o,&catalog,path,0);
    if (!source) return false;
    selected=selected && *selected?ce_format(o->arena,"%s",selected):NULL;
    return read_theory(o,t,source,selected,input.signature_only);
}

bool cetta_gslt_operands(GsltReader *o, Theory *t, CeTree *p, const char *sort, GsltOperands *out) {
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !call_pattern(o,p)) return false;
    Constructor *head=cp.kind?collection_at(t,cp.kind,sort):constructor(t,name_of(o,child(p,0)));
    CeTree *args=cp.kind?cp.members:p->len>1?child(p,1):NULL;
    if (!head || !args) return false;
    *out=(GsltOperands){head,args,cp.kind!=COLLECTION_NONE};
    return true;
}
