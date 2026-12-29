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

/* Both liftings follow the same telescope. Predicate parameters bind
 * object positions. A judgment argument instead binds the values of
 * those objects and has no predicate variables. */
static const char *field_sort(Slot p, const char *wrapped) {
    return wrapped?wrapped:p.collection?p.collection->alias:p.sort;
}

static void field(FILE *out, const Theory *t, Slot p, const char *name, const char *wrapped, bool value) {
    if (p.levels) {
        fputc('^',out);
        if (p.binder) fprintf(out,"%s.",p.binder);
    }
    fprintf(out,"%s:",name);
    if (p.levels) {
        fputc('[',out);
        for (size_t i=0;i<p.levels;++i) fprintf(out,"%s%s -> ",value?"Val":"Obj",named_sort(t,p.domains[i]));
    }
    fprintf(out,"%s%s",value?"Val":"Pred",field_sort(p,wrapped));
    if (p.levels) fputc(']',out);
}

/* A grammar line preserves positional fields and multiple binder names
 * that a single explicit abstraction field cannot spell. */
static void fields(FILE *out, const Theory *t, const Constructor *c, bool value) {
    const char *wrapped=c->wrapped?c->wrapped->alias:NULL;
    const char *type=value?"Val":"Pred";
    bool compact=false;
    for (size_t j=0;j<c->arity;++j) {
        Slot p=c->args[j];
        if (strchr(p.name,':') || (p.levels>1 && p.names)) compact=true;
    }
    if (compact) fprintf(out,"%s%s ::=",type,c->sort);
    for (size_t j=0;j<c->arity;++j) {
        Slot p=c->args[j];
        if (!compact) {
            if (j) fputs(", ",out);
            field(out,t,p,p.name,wrapped,value);
            continue;
        }
        fputc(' ',out);
        if (!strchr(p.name,':')) fprintf(out,"%s:",p.name);
        for (size_t d=0;d<p.levels;++d) {
            const char *hint=p.names?p.names[d]:d?NULL:p.binder;
            fprintf(out,"^%s:%s%s.",hint?hint:"_",value?"Val":"Obj",named_sort(t,p.domains[d]));
        }
        fprintf(out,"%s%s",type,field_sort(p,wrapped));
    }
    if (!compact) fprintf(out," |- : %s%s",type,c->sort);
    fputs(";\n",out);
}

/* Abstract a judgment over one current value. The variable may occur
 * in several ports and beneath further binders. This also covers a
 * nullary judgment or a constant family of judgments. */
static void judgment_terms(FILE *out, CeArena *arena, Theory *t) {
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        fprintf(out,"      %s . ",quote(arena,ce_format(arena,"value:%s",c->name)));
        if (c->element)
            fprintf(out,"members:%s(Val%s) |- : Val%s;\n",collection_type(c->kind),named_sort(t,c->element),c->sort);
        else fields(out,t,c,true);
    }
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        fprintf(out,"      \"values:%s\" . members:%s(Val%s) |- : Val%s;\n",
                c->alias,collection_type(c->kind),named_sort(t,c->element),c->alias);
    for (size_t i=0;i<t->njudgments;++i) {
        Judgment *j=t->judgments+i;
        fprintf(out,"      %s . ",quote(arena,ce_format(arena,"judges:%s",j->name)));
        for (size_t p=0;p<j->arity;++p) {
            if (p) fputs(", ",out);
            field(out,t,j->ports[p],ce_format(arena,"arg%zu",p),NULL,true);
        }
        fputs(" |- : Judgment;\n",out);
    }
}

void oslf_print_vocabulary(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    CeArena a={0};
    const char **sorts=ce_alloc(&a,(t->nsorts+t->ncarriers)*sizeof(*sorts));
    size_t count=t->nsorts;
    for (size_t i=0;i<count;++i) sorts[i]=t->sorts[i];
    for (Constructor *op=t->carriers;op;op=op->next_carrier) sorts[count++]=op->sort;
    fputs("Module NativeTypes {\n  Theory Predicates() {\n    Types {\n",out);
    if (t->njudgments) fputs("      Judgment;\n",out);
    for (size_t i=0;i<count;++i) {
        const char *name=named_sort(t,sorts[i]);
        fprintf(out,"      Pred%s;\n",name);
        if (i<t->nsorts || declared_binding_sort(t,sorts[i])) fprintf(out,"      Obj%s;\n",name);
        if (t->njudgments) {
            const char *carrier=same(sorts[i],t->string_sort)?" = String":
                                same(sorts[i],t->integer_sort)?" = Int":"";
            fprintf(out,"      Val%s%s;\n",name,carrier);
        }
    }
    fputs("    }\n    Terms {\n",out);
    if (t->njudgments) judgment_terms(out,&a,t);
    for (size_t i=0;i<count;++i) {
        const char *s=named_sort(t,sorts[i]);
        fprintf(out,"      \"top:%s\" . |- : Pred%s;\n      \"bot:%s\" . |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"and:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"or:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"mu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"nu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        if (t->njudgments) {
            fprintf(out,"      \"holds:%s\" . ^x.claim:[Val%s -> Judgment] |- : Pred%s;\n",s,s,s);
            fprintf(out,"      \"notHolds:%s\" . ^x.claim:[Val%s -> Judgment] |- : Pred%s;\n",s,s,s);
        }
        if (declared_binding_sort(t,sorts[i])) {
            fprintf(out,"      \"bound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
            fprintf(out,"      \"notBound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
        }
    }
    for (Constructor *op=t->carriers;op;op=op->next_carrier)
        if (op->in_field) spatial_pair(out,&a,op->alias,named_sort(t,op->element),op->alias);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->element) {
            spatial_pair(out,&a,c->name,named_sort(t,c->element),c->sort);
            continue;
        }
        /* Each wrapped collection is one argument, with its own
         * predicate sort shared by all wrappers of that type. */
        const char *wrapped=c->wrapped?c->wrapped->alias:NULL;
        if (wrapped) spatial_pair(out,&a,c->name,named_sort(t,c->wrapped->element),wrapped);
        for (size_t kind=0;kind<2;++kind) {
            const char *prefix=kind?"built":"everyBuilt";
            fprintf(out,"      %s . ",quote(&a,ce_format(&a,"%s:%s",prefix,c->name)));
            fields(out,t,c,false);
        }
    }
    for (External *r=t->relations;r;r=r->next) if (r->arity==1)
        for (size_t dual=0;dual<2;++dual)
            fprintf(out,"      %s . |- : Pred%s;\n",
                    quote(&a,ce_format(&a,"%s:%s",dual?"notInRelation":"inRelation",r->name)),r->sorts[0]);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->equation) continue;
        for (size_t j=0;j<(r->nforms?r->nforms:1);++j) {
            RuleSorts pair=r->nforms?r->forms[j]:(RuleSorts){r->from,r->to,r->name};
            modal_pair(out,&a,pair.label,named_sort(t,pair.from),named_sort(t,pair.to),false);
            modal_pair(out,&a,pair.label,named_sort(t,pair.from),named_sort(t,pair.to),true);
        }
    }
    fputs("    }\n  }\n  theory Predicates()\n}\n",out);
    ce_arena_free(&a);
}
