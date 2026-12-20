/* A projection of the locked native graph supplies selected facts to CeTTa's
 * ordinary tc_decide. Only its admitted commit can issue a public result.
 * Names here are schema constructors. Actual type and constant declarations
 * are distinguished by resident object identity, including on branches. */
#include "hol_physical.h"
#include "../tcalc/tcalc_core.h"
#include <stdlib.h>
#include <string.h>

typedef enum {
    REQUEST, CURSOR, NAMED, THEOREM, TYPE_OF, TYPE_APP, FUN, BOOL, EQUALITY,
    APP, CONST, CLASS, TYPED_RESULT, CURSOR_NEXT, SINGLE, UNION, EMPTY, PARENTS,
    MISSING, TAG_COUNT
} Tag;

static const char *const names[TAG_COUNT]={
    "request","cursor","syntax","theorem","type-of","type-app","fun","bool","equality",
    "app","const","alpha-class","issued","cursor-next","singleton","union","empty","parents","missing"
};
enum { MAX_FACTS=40 };
typedef struct {
    HolKernel *kernel;
    HolGraphRule rule;
    uint32_t pc;
    const uint32_t *ids;
    const HolRef *refs;
    size_t count, used, resident;
    HolPhysicalPublish publish;
    void *owner;
    TcTerms *terms;
    TcTerm tags[TAG_COUNT], facts[MAX_FACTS], patterns[MAX_FACTS];
    TcOccurrence selected[MAX_FACTS];
    uint32_t locals;
    bool failed, matched, published;
    HolStatus status;
} Firing;

static TcTerm checked(Firing *s,TcTerm t) { if (!t) s->failed=true; return t; }
static TcTerm integer(Firing *s,int64_t n) { return checked(s,tc_integer(s->terms,n)); }
static TcTerm var(Firing *s) { return checked(s,tc_local(s->terms,s->locals++)); }
/* These codes never leave the firing and are never converted back to pointers. */
static TcTerm addr(Firing *s,const void *p) { return integer(s,(intptr_t)p); }
static TcTerm form(Firing *s,const TcTerm *items,uint32_t n) {
    for (uint32_t i=0;i<n;++i) if (!items[i]) { s->failed=true; return 0; }
    return checked(s,tc_expression(s->terms,items,n));
}
#define FACT(s,key,...) form((s),(TcTerm[]){(s)->tags[key],__VA_ARGS__}, \
    sizeof((TcTerm[]){0,__VA_ARGS__})/sizeof(TcTerm))

static void select_fact(Firing *s,TcTerm pattern,TcTerm fact) {
    if (s->used>=MAX_FACTS || !pattern || !fact) { s->failed=true; return; }
    size_t i=s->used++;
    s->patterns[i]=pattern;
    size_t j=0;
    while (j<s->resident && s->facts[j]!=fact) ++j;
    if (j==s->resident) s->facts[s->resident++]=fact;
    s->selected[i]=j;
}

static HolTerm *child(HolTerm *t,int side) {
    return t && t->kind==HOL_TM_COMB ? (side ? t->u.node.r : t->u.node.l) : NULL;
}
static TcTerm app_fact(Firing *s,HolTerm *t) {
    return child(t,0) ? FACT(s,APP,addr(s,t),addr(s,child(t,0)),addr(s,child(t,1)),addr(s,t->type)) : s->tags[MISSING];
}
static TcTerm type_of_fact(Firing *s,HolTerm *t) {
    return t ? FACT(s,TYPE_OF,addr(s,t),addr(s,t->type)) : s->tags[MISSING];
}
static TcTerm decl_key(Firing *s,HolDecl *decl) {
    if (decl==s->kernel->d_fun) return s->tags[FUN];
    if (decl==s->kernel->d_bool) return s->tags[BOOL];
    if (decl==s->kernel->d_eq) return s->tags[EQUALITY];
    return addr(s,decl);
}
static TcTerm type_fact(Firing *s,HolType *t) {
    if (!t || t->kind!=HOL_TY_APP) return s->tags[MISSING];
    if (t->nargs==0) return FACT(s,TYPE_APP,addr(s,t),decl_key(s,t->op));
    if (t->nargs==2) return FACT(s,TYPE_APP,addr(s,t),decl_key(s,t->op),addr(s,t->args[0]),addr(s,t->args[1]));
    return s->tags[MISSING];
}

/* Eight literal syntax/type reads from HOLNativePhysical. The native kernel
   stores named binders, so every term is intrinsically locally closed. */
static void spine(Firing *s,TcTerm root,TcTerm left,TcTerm right,TcTerm domain,HolTerm *actual) {
    HolTerm *partial=child(actual,0), *constant=child(partial,0);
    HolTerm *lhs=child(partial,1), *rhs=child(actual,1);
    HolType *ann=constant ? constant->type : NULL, *mid=partial ? partial->type : NULL;
    TcTerm p=var(s), c=var(s), a=var(s), m=var(s), b=var(s);
    select_fact(s,FACT(s,APP,root,p,right,b),app_fact(s,actual));
    select_fact(s,FACT(s,APP,p,c,left,m),app_fact(s,partial));
    select_fact(s,FACT(s,CONST,c,s->tags[EQUALITY],a),
                constant && constant->kind==HOL_TM_CONST ?
                    FACT(s,CONST,addr(s,constant),decl_key(s,constant->u.leaf.decl),addr(s,ann)) : s->tags[MISSING]);
    select_fact(s,FACT(s,TYPE_APP,a,s->tags[FUN],domain,m),type_fact(s,ann));
    select_fact(s,FACT(s,TYPE_APP,m,s->tags[FUN],domain,b),type_fact(s,mid));
    select_fact(s,FACT(s,TYPE_APP,b,s->tags[BOOL]),type_fact(s,actual ? actual->type : NULL));
    select_fact(s,FACT(s,TYPE_OF,left,domain),type_of_fact(s,lhs));
    select_fact(s,FACT(s,TYPE_OF,right,domain),type_of_fact(s,rhs));
}

static TcTerm grants(Firing *s,const HolThm *t) { return t->deps ? addr(s,t->deps) : s->tags[EMPTY]; }
static TcTerm hypotheses(Firing *s,const HolThm *t) { return t->nhyps ? addr(s,t->hyps) : s->tags[EMPTY]; }

static void theorem(Firing *s,uint32_t id,const HolThm *th,TcTerm h,TcTerm c,TcTerm hs,TcTerm ds) {
    select_fact(s,FACT(s,THEOREM,h,c,hs,ds),
                FACT(s,THEOREM,integer(s,id),addr(s,th->concl),hypotheses(s,th),grants(s,th)));
}

static TcStoreStatus import_atom(void *ctx,TcDecideScope *scope,TcTerms *t,TcOccurrence id,TcTerm *out) {
    (void)scope; (void)t;
    const Firing *s=ctx;
    if (id>=s->resident) return TC_STORE_INVALIDATED;
    *out=s->facts[id]; return TC_STORE_READY;
}
typedef struct { Firing *f; size_t at; } Cursor;
static TcStoreStatus open_cursor(void *ctx,const TcTerms *t,TcTerm p,void **out) {
    (void)t; (void)p;
    Cursor *c=malloc(sizeof *c);
    if (!c) return TC_STORE_NO_MEMORY;
    *c=(Cursor){ctx,0}; *out=c; return TC_STORE_READY;
}
static TcStoreStatus next_cursor(void *cursor,TcOccurrence *out) {
    Cursor *c=cursor;
    if (c->at==c->f->resident) return TC_STORE_END;
    *out=c->at++; return TC_STORE_READY;
}

/* Alpha classes in the two selected ports are computed on the actual named
   HOL DAGs by the compiled HOL alpha-order judgment. Class equality allows a
   differently spelled binder as the middle; the emitted endpoints stay named. */
static HolStatus classes(Firing *s,TcTerm left,TcTerm right,HolTerm *a,HolTerm *b) {
    int ord=1;
    if (a && b) {
        if (a==b) ord=0;
        else if (hk_alphaorder(s->kernel,a,b,&ord)<0) return s->kernel->status;
    }
    TcTerm cls=var(s);
    select_fact(s,FACT(s,CLASS,left,cls),a ? FACT(s,CLASS,addr(s,a),addr(s,a)) : s->tags[MISSING]);
    select_fact(s,FACT(s,CLASS,right,cls),b ? FACT(s,CLASS,addr(s,b),addr(s,ord==0 ? a : b)) : s->tags[MISSING]);
    return HOL_OK;
}

/* The equations of the rule describe a union of premise contexts. Verify
   the actual sorted hypothesis and declaration sets returned by HOL against
   both inputs. Hypothesis identity is alpha-equivalence; grants retain
   declaration identity even when their written propositions coincide. */
static bool supports(Firing *s,const HolThm *p,const HolThm *q,const HolThm *v) {
    uint32_t i=0,j=0,n=0;
    while (i<p->nhyps || j<q->nhyps) {
        int cmp=i==p->nhyps ? 1 : j==q->nhyps ? -1 : 0;
        if (i<p->nhyps && j<q->nhyps && p->hyps[i]!=q->hyps[j] &&
            hk_alphaorder(s->kernel,p->hyps[i],q->hyps[j],&cmp)<0) { s->status=s->kernel->status; return false; }
        HolTerm *expected=cmp<=0 ? p->hyps[i] : q->hyps[j];
        if (cmp<=0) ++i;
        if (cmp>=0) ++j;
        if (n>=v->nhyps) return false;
        int same=0;
        if (expected!=v->hyps[n] && hk_alphaorder(s->kernel,expected,v->hyps[n],&same)<0) {
            s->status=s->kernel->status; return false;
        }
        if (same) return false;
        ++n;
    }
    if (n!=v->nhyps) return false;
    i=j=n=0;
    uint32_t np=p->deps ? p->deps->n : 0, nq=q->deps ? q->deps->n : 0, nv=v->deps ? v->deps->n : 0;
    while (i<np || j<nq) {
        HolDecl *a=i<np ? p->deps->ax[i] : NULL, *b=j<nq ? q->deps->ax[j] : NULL;
        HolDecl *grant=!b || (a && a->serial<=b->serial) ? a : b;
        if (a==grant) ++i;
        if (b==grant) ++j;
        if (n>=nv || grant!=v->deps->ax[n++]) return false;
    }
    return n==nv;
}

static bool tuple(const TcTerms *t,TcTerm x,TcTerm head,uint32_t fields) {
    return tc_kind(t,x)==TC_EXPRESSION && tc_length(t,x)==fields+1 && tc_item(t,x,0)==head;
}

static bool address_is(const TcTerms *t,TcTerm term,const void *ptr) {
    return tc_kind(t,term)==TC_INTEGER && tc_value(t,term)==(intptr_t)ptr;
}
static bool set_is(const Firing *s,const TcTerms *t,TcTerm key,const void *value) {
    return value ? address_is(t,key,value) : key==s->tags[EMPTY];
}

static TcCommitStatus accept(void *ctx,const TcTerms *t,const TcOccurrence *taken,size_t nt,
                             const TcTerm *made,size_t n) {
    Firing *s=ctx;
    s->matched=true;
    s->status=HOL_DISAGREEMENT;
    if (nt!=2 || taken[0]!=0 || taken[1]!=1 || n!=2 ||
        !tuple(t,made[0],s->tags[CURSOR_NEXT],1) ||
        tc_value(t,tc_item(t,made[0],1))!=(int64_t)s->pc+1 ||
        !tuple(t,made[1],s->tags[TYPED_RESULT],5) ||
        tc_value(t,tc_item(t,made[1],1))!=s->pc) return TC_COMMIT_REFUSED;
    HolRef out=0;
    HolKernel *k=s->kernel;
    if (s->rule==HGR_ASSUME) s->status=hol_ASSUME(k,s->refs[0],&out);
    else if (s->rule==HGR_EQ_MP) s->status=hol_EQ_MP(k,s->refs[0],s->refs[1],&out);
    else s->status=hol_TRANS(k,s->refs[0],s->refs[1],&out);
    if (s->status!=HOL_OK) {
        if (s->status!=HOL_NOMEM && s->status!=HOL_LIMIT && s->status!=HOL_INTERRUPTED)
            s->status=HOL_DISAGREEMENT;
        return TC_COMMIT_REFUSED;
    }
    const HolThm *v=hk_ref_get(k,out,HOL_KIND_THM,NULL);
    TcTerm target=tc_item(t,made[1],2), hs=tc_item(t,made[1],3), ds=tc_item(t,made[1],4);
    TcTerm parents=tc_item(t,made[1],5);
    bool ok=v && address_is(t,target,v->concl) && tuple(t,parents,s->tags[PARENTS],(uint32_t)s->count);
    for (size_t i=0;ok && i<s->count;++i) ok=tc_value(t,tc_item(t,parents,(uint32_t)i+1))==s->ids[i];
    if (ok && s->rule==HGR_ASSUME) {
        ok=tuple(t,hs,s->tags[SINGLE],1) && tc_item(t,hs,1)==target && ds==s->tags[EMPTY] &&
           v->nhyps==1 && v->hyps[0]==v->concl && (!v->deps || !v->deps->n);
    } else if (ok) {
        const HolThm *p=hk_ref_get(k,s->refs[0],HOL_KIND_THM,NULL), *q=hk_ref_get(k,s->refs[1],HOL_KIND_THM,NULL);
        ok=p && q && tuple(t,hs,s->tags[UNION],2) && tuple(t,ds,s->tags[UNION],2) &&
           set_is(s,t,tc_item(t,hs,1),p->nhyps ? p->hyps : NULL) && set_is(s,t,tc_item(t,hs,2),q->nhyps ? q->hyps : NULL) &&
           set_is(s,t,tc_item(t,ds,1),p->deps) && set_is(s,t,tc_item(t,ds,2),q->deps) && supports(s,p,q,v);
    }
    if (!ok || s->failed) {
        hk_ref_drop(k,out);
        if (s->failed) s->status=HOL_NOMEM;
        else if (s->status==HOL_OK) s->status=HOL_DISAGREEMENT;
        return TC_COMMIT_REFUSED;
    }
    s->publish(s->owner,out);
    s->published=true;
    return TC_COMMIT_DONE;
}

HolStatus hol_physical_fire(HolKernel *k, HolGraphRule rule, uint32_t pc,
                            const uint32_t *ids, const HolRef *refs, size_t count,
                            HolPhysicalPublish publish, void *owner, bool *matched) {
    if (!matched) return HOL_MALFORMED;
    *matched=false;
    if (!k || !pc || !ids || !refs || !publish) return HOL_MALFORMED;
    const bool assume=rule==HGR_ASSUME, trans=rule==HGR_TRANS;
    if ((!assume && !trans && rule!=HGR_EQ_MP) || count!=(assume ? 1u : 2u)) return HOL_MALFORMED;
    hk_begin_call(k);
    Firing frame={.kernel=k,.rule=rule,.pc=pc,.ids=ids,.refs=refs,.count=count,
                  .publish=publish,.owner=owner};
    Firing *s=&frame;
    s->terms=tc_terms_new();
    if (!s->terms) return HOL_NOMEM;
    TcProgram *program=tc_program_new(s->terms);
    HolRef pinned=0;
    HolStatus st=HOL_NOMEM;
    if (!program) goto finish;
    for (size_t i=0;i<TAG_COUNT;++i) s->tags[i]=checked(s,tc_symbol(s->terms,names[i],strlen(names[i])));
    TcTerm first=var(s), second=var(s), at=var(s), next=var(s), subj=var(s);
    TcTerm kind=integer(s,rule), p_id=integer(s,ids[0]);
    select_fact(s,assume ? FACT(s,REQUEST,kind,first) : FACT(s,REQUEST,kind,first,second),
                assume ? FACT(s,REQUEST,kind,p_id) : FACT(s,REQUEST,kind,p_id,integer(s,ids[1])));
    select_fact(s,FACT(s,CURSOR,at,next),FACT(s,CURSOR,integer(s,pc),integer(s,(int64_t)pc+1)));
    TcTerm hs,ds,parents;
    if (assume) {
        HolTerm *actual=hk_ref_get(k,refs[0],HOL_KIND_TERM,NULL);
        if (!actual) { st=k->status; goto finish; }
        TcTerm ty=var(s);
        select_fact(s,FACT(s,NAMED,first,subj),FACT(s,NAMED,p_id,addr(s,actual)));
        select_fact(s,FACT(s,TYPE_OF,subj,ty),type_of_fact(s,actual));
        select_fact(s,FACT(s,TYPE_APP,ty,s->tags[BOOL]),type_fact(s,actual->type));
        hs=FACT(s,SINGLE,subj); ds=s->tags[EMPTY]; parents=FACT(s,PARENTS,first);
    } else {
        const HolThm *p=hk_ref_get(k,refs[0],HOL_KIND_THM,NULL);
        const HolThm *q=hk_ref_get(k,refs[1],HOL_KIND_THM,NULL);
        if (!p || !q) { st=k->status; goto finish; }
        TcTerm a=var(s), b=var(s), hp=var(s), hq=var(s), dp=var(s), dq=var(s), domain=var(s);
        theorem(s,ids[0],p,first,a,hp,dp); theorem(s,ids[1],q,second,b,hq,dq);
        TcTerm middle=var(s);
        if (trans) {
            TcTerm left=var(s), right=var(s), other=var(s);
            HolTerm *l=child(child(p->concl,0),1), *m=child(p->concl,1);
            HolTerm *m2=child(child(q->concl,0),1), *r=child(q->concl,1);
            spine(s,a,left,middle,domain,p->concl); spine(s,b,other,right,domain,q->concl);
            st=classes(s,middle,other,m,m2);
            if (st!=HOL_OK) goto finish;
            /* Stage just the possible result syntax. Its equality constant, both
               types, and both endpoints must still match in the third spine. */
            HolTerm *result=NULL;
            if (l && r && l->type==r->type) {
                result=hk_tm_eq(k,l,r);
                if (!result || !(pinned=hk_ref_new(k,HOL_KIND_TERM,result,0))) { st=k->status; goto finish; }
            }
            spine(s,subj,left,right,domain,result);
        } else {
            spine(s,a,middle,subj,domain,p->concl);
            st=classes(s,middle,b,child(child(p->concl,0),1),q->concl);
            if (st!=HOL_OK) goto finish;
        }
        hs=FACT(s,UNION,hp,hq); ds=FACT(s,UNION,dp,dq); parents=FACT(s,PARENTS,first,second);
    }
    TcTerm makes[]={FACT(s,CURSOR_NEXT,next),FACT(s,TYPED_RESULT,at,subj,hs,ds,parents)};
    TcRule clause={.name=assume ? "hol.assume" : trans ? "hol.trans" : "hol.eq_mp",
                   .take=s->patterns,.takes=2,.read=s->patterns+2,.reads=(uint32_t)s->used-2,
                   .make=makes,.makes=2,.locals=s->locals};
    st=HOL_NOMEM;
    if (s->failed || !tc_program_add_rule(program,&clause)) goto finish;
    const TcStoreOps ops={.store=s,.open=open_cursor,.next=next_cursor,.close=free,.import=import_atom,.commit=accept};
    const TcInterpretation how={.step=TC_STEP_ONE,.ask=TC_ASK_AFTER_TELLS,.store=TC_STORE_MULTISET,
                                .matches=TC_MATCHES_SYMMETRIC,.backend=TC_BACKEND_C};
    const TcTerm *made=NULL;
    size_t nmade=0;
    TcDecision decision=tc_decide(program,0,&how,&ops,s->selected,s->used,s->terms,&made,&nmade);
    *matched=s->matched;
    switch (decision) {
    case TC_DECIDED_ADMITTED: st=HOL_OK; break;
    case TC_DECIDED_DECLINED: st=HOL_REFUSED; break;
    case TC_DECIDED_STORE_REFUSED: st=s->status; break;
    case TC_DECIDED_NO_MEMORY: st=HOL_NOMEM; break;
    case TC_DECIDED_INTERRUPTED: st=HOL_INTERRUPTED; break;
    default: st=HOL_MALFORMED; break;
    }
finish:
    if (st==HOL_OK && !s->published) st=HOL_DISAGREEMENT;
    if (pinned) hk_ref_drop(k,pinned);
    if (program) tc_program_free(program);
    tc_terms_free(s->terms);
    return st;
}
