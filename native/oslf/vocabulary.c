/* The positive sorted fragment as a reusable module. Each constructor
 * contributes its predicate lifting, each directed edge both predicate
 * transformers and their converses. No negative variable occurrence can
 * be built through these fixed-point binders. */
#include "internal.h"

static void modal_pair(FILE *out, CeArena *arena, const char *label,
                       const char *from, const char *to, bool backward) {
    const char *ops[2]={backward?"before":"dia",backward?"alwaysBefore":"box"};
    for (size_t j=0;j<2;++j) {
        const char *name=ce_format(arena,"%s:%s",ops[j],label);
        fprintf(out,"      %s . property:Pred%s |- : Pred%s;\n",
                quote(arena,name),backward?from:to,backward?to:from);
    }
}

static void spatial_pair(FILE *out, CeArena *arena, const char *name,
                         const char *element, const char *carrier) {
    for (size_t dual=0;dual<2;++dual) {
        const char *empty=dual?"nonEmpty":"empty", *single=dual?"everySingle":"single";
        const char *split=dual?"everySplit":"split";
        fprintf(out,"      %s . |- : Pred%s;\n",quote(arena,ce_format(arena,"%s:%s",empty,name)),carrier);
        fprintf(out,"      %s . p:Pred%s |- : Pred%s;\n",
                quote(arena,ce_format(arena,"%s:%s",single,name)),element,carrier);
        fprintf(out,"      %s . p:Pred%s, q:Pred%s |- : Pred%s;\n",
                quote(arena,ce_format(arena,"%s:%s",split,name)),carrier,carrier,carrier);
    }
}

void oslf_print_vocabulary(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    CeArena a={0};
    const char **pieces=ce_alloc(&a,t->nterms*sizeof(*pieces));
    const char **sorts=ce_alloc(&a,(t->nsorts+t->nterms)*sizeof(*sorts));
    size_t count=t->nsorts;
    for (size_t i=0;i<count;++i) sorts[i]=t->sorts[i];
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *inner=t->terms[i].wrapped;
        if (!inner) continue;
        for (size_t j=0;j<i;++j) if (inner==t->terms[j].wrapped) pieces[i]=pieces[j];
        if (pieces[i]) continue;
        const char *kind=inner->kind==BAG?"Bag":inner->kind==SET?"Set":"Vec";
        const char *name=ce_format(&a,"%sOf%s",kind,inner->element);
        for (size_t j=0;j<count;) {
            if (!same(name,sorts[j])) { ++j; continue; }
            name=ce_format(&a,"Wrapped%s",name);
            j=0;
        }
        pieces[i]=name;
        sorts[count++]=name;
    }
    fputs("Module NativeTypes {\n  Theory Predicates() {\n    Types {\n",out);
    for (size_t i=0;i<count;++i) {
        fprintf(out,"      Pred%s;\n",sorts[i]);
        if (i<t->nsorts) fprintf(out,"      Obj%s;\n",sorts[i]);
    }
    fputs("    }\n    Terms {\n",out);
    for (size_t i=0;i<count;++i) {
        const char *s=sorts[i];
        fprintf(out,"      \"top:%s\" . |- : Pred%s;\n      \"bot:%s\" . |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"and:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"or:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"mu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"nu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        bool bound=false;
        for (size_t j=0;j<t->nterms && !bound;++j) {
            Constructor *c=&t->terms[j];
            for (size_t k=0;k<c->arity;++k) if (same(c->args[k].domain,s)) bound=true;
        }
        if (bound) {
            fprintf(out,"      \"bound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
            fprintf(out,"      \"notBound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
        }
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->element) {
            spatial_pair(out,&a,c->name,c->element,c->sort);
            continue;
        }
        /* Each wrapped collection is one argument, with its own
         * predicate sort shared by all wrappers of that type. */
        if (c->wrapped) spatial_pair(out,&a,c->name,c->wrapped->element,pieces[i]);
        for (size_t kind=0;kind<2;++kind) {
            const char *prefix=kind?"built":"everyBuilt";
            fprintf(out,"      %s . ",quote(&a,ce_format(&a,"%s:%s",prefix,c->name)));
            for (size_t j=0;j<c->arity;++j) {
                if (j) fputs(", ",out);
                Slot p=c->args[j];
                if (p.domain) {
                    fputc('^',out);
                    if (p.binder) fprintf(out,"%s.",p.binder);
                    fprintf(out,"%s:[Obj%s -> Pred%s]",p.name,p.domain,p.sort);
                } else fprintf(out,"%s:Pred%s",p.name,c->wrapped?pieces[i]:p.sort);
            }
            fprintf(out," |- : Pred%s;\n",c->sort);
        }
    }
    for (External *r=t->relations;r;r=r->next) if (r->arity==1)
        for (size_t dual=0;dual<2;++dual)
            fprintf(out,"      %s . |- : Pred%s;\n",
                    quote(&a,ce_format(&a,"%s:%s",dual?"notInRelation":"inRelation",r->name)),r->sorts[0]);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->equation) continue;
        modal_pair(out,&a,r->name,r->from,r->to,false);
        modal_pair(out,&a,r->name,r->from,r->to,true);
    }
    fputs("    }\n  }\n  theory Predicates()\n}\n",out);
    ce_arena_free(&a);
}
