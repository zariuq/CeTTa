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
                gslt_quoted_label(arena,name),backward?from:to,backward?to:from);
    }
}

static void field(FILE *, const Theory *, Slot, const char *, const char *, bool);

static void spatial_pair(FILE *out, CeArena *arena, const Theory *t, const Constructor *c,
                         const char *name, const char *carrier) {
    for (size_t dual=0;dual<2;++dual) {
        const char *empty=dual?"nonEmpty":"empty", *single=dual?"everySingle":"single";
        const char *split=dual?"everySplit":"split";
        fprintf(out,"      %s . |- : Pred%s;\n",gslt_quoted_label(arena,ce_format(arena,"%s:%s",empty,name)),carrier);
        fprintf(out,"      %s . ",gslt_quoted_label(arena,ce_format(arena,"%s:%s",single,name)));
        field(out,t,c->args[0],"p",NULL,false);
        fprintf(out," |- : Pred%s;\n",carrier);
        fprintf(out,"      %s . p:Pred%s, q:Pred%s |- : Pred%s;\n",
                gslt_quoted_label(arena,ce_format(arena,"%s:%s",split,name)),carrier,carrier,carrier);
    }
}

/* Both liftings follow the same telescope. Predicate parameters bind
 * object positions. A judgment argument instead binds the values of
 * those objects and has no predicate variables. */
static const char *type_family(const Theory *t, const IndexType *x, const char *sort) {
    if (t->all_objects && x && (x->form==INDEX_PORT || x->form==INDEX_LOCAL)) return t->all_objects;
    return family_sort(t,sort);
}

static const char *field_sort(const Theory *t, Slot p, const char *wrapped) {
    const IndexType *type=p.type;
    for (size_t i=0;type && i<p.levels;++i) type=type->args[1];
    return wrapped?wrapped:p.collection?p.collection->alias:type_family(t,type,p.sort);
}

static const char *domain_sort(const Theory *t, Slot p, size_t i) {
    const IndexType *type=p.type;
    for (size_t j=0;type && j<i;++j) type=type->args[1];
    return type_family(t,type?type->args[0]:NULL,p.domains[i]);
}

static bool binding_family(const Theory *t, const char *sort) {
    if (declared_binding_sort(t,sort)) return true;
    if (!t->all_objects) return false;
    for (size_t i=0;i<t->nterms;++i) for (size_t j=0;j<t->terms[i].arity;++j) {
        Slot p=t->terms[i].args[j];
        for (size_t k=0;k<p.levels;++k) if (same(sort,domain_sort(t,p,k))) return true;
    }
    return false;
}

static void field(FILE *out, const Theory *t, Slot p, const char *name, const char *wrapped, bool value) {
    if (p.variadic) fprintf(out,"^[%s].",p.binder?p.binder:"");
    else if (p.levels) {
        fputc('^',out);
        if (p.binder) fprintf(out,"%s.",p.binder);
    }
    fprintf(out,"%s:",name);
    if (p.levels) {
        fputc('[',out);
        for (size_t i=0;i<p.levels;++i)
            fprintf(out,"%s%s%s -> ",value?"Val":"Obj",domain_sort(t,p,i),p.variadic && !i?"*":"");
    }
    const FunctionSort *inner=p.levels && !wrapped?function_sort(t,p.sort):NULL;
    if (inner && !inner->alias && inner->slot.variadic) {
        fprintf(out,"%s%s* -> ",value?"Val":"Obj",domain_sort(t,inner->slot,0));
        fprintf(out,"%s%s",value?"Val":"Pred",field_sort(t,inner->slot,NULL));
    } else fprintf(out,"%s%s",value?"Val":"Pred",field_sort(t,p,wrapped));
    if (p.levels) fputc(']',out);
}

/* A grammar line preserves positional fields and multiple binder names
 * that a single explicit abstraction field cannot spell. */
static void fields(FILE *out, const Theory *t, const Constructor *c, bool value) {
    const char *wrapped=c->wrapped?c->wrapped->alias:NULL;
    const char *type=value?"Val":"Pred";
    const char *result=type_family(t,c->telescope?c->telescope->result:NULL,c->sort);
    bool compact=false;
    for (size_t j=0;j<c->arity;++j) {
        Slot p=c->args[j];
        if (strchr(p.name,':') || (p.levels>1 && p.names)) compact=true;
    }
    if (compact) fprintf(out,"%s%s ::=",type,result);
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
            if (!d && p.variadic) fprintf(out,"^%s:%s%s*.",hint?hint:"block",value?"Val":"Obj",domain_sort(t,p,d));
            else fprintf(out,"^%s:%s%s.",hint?hint:"_",value?"Val":"Obj",domain_sort(t,p,d));
        }
        fprintf(out,"%s%s",type,field_sort(t,p,wrapped));
    }
    if (!compact) fprintf(out," |- : %s%s",type,result);
    fputs(";\n",out);
}

static void member_values(FILE *out, const Theory *t, Constructor *c, const char *result) {
    Slot slot=c->args[0];
    fprintf(out,"members:%s(",collection_type(c->kind));
    for (size_t i=0;i<slot.levels;++i)
        fprintf(out,"Val%s%s -> ",domain_sort(t,slot,i),slot.variadic && !i?"*":"");
    fprintf(out,"Val%s) |- : Val%s;\n",field_sort(t,slot,NULL),result);
}

/* Abstract a judgment over one current value. The variable may occur
 * in several ports and beneath further binders. This also covers a
 * nullary judgment or a constant family of judgments. */
static void judgment_terms(FILE *out, CeArena *arena, Theory *t) {
    for (size_t i=0;i<t->noperators;++i) {
        Constructor *c=t->sort_operators+i;
        fprintf(out,"      \"code:%s\" . ",c->name);
        for (size_t j=0;j<c->arity;++j)
            fprintf(out,"%sarg%zu:Val%s",j?", ":"",j,c->args[j].sort);
        fprintf(out," |- : Val%s;\n",c->sort);
    }
    for (const FunctionSort *p=t->functions;p;p=p->next) if (p->alias) {
        fprintf(out,"      \"valueAs:%s\" . ",p->alias);
        field(out,t,p->slot,"body",NULL,true);
        fprintf(out," |- : Val%s;\n",p->alias);
    }
    if (t->decimal_sort)
        fprintf(out,"      \"valueAs:%s\" . decimal:Double |- : Val%s;\n",t->decimal_sort,t->decimal_sort);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        fprintf(out,"      %s . ",gslt_quoted_label(arena,ce_format(arena,"value:%s",c->name)));
        if (c->element) member_values(out,t,c,c->sort);
        else fields(out,t,c,true);
    }
    for (Constructor *c=t->carriers;c;c=c->next_carrier) {
        fprintf(out,"      \"values:%s\" . ",c->alias);
        member_values(out,t,c,c->alias);
    }
    for (size_t i=0;i<t->njudgments;++i) {
        Judgment *j=t->judgments+i;
        fprintf(out,"      %s . ",gslt_quoted_label(arena,ce_format(arena,"judges:%s",j->name)));
        for (size_t p=0;p<j->arity;++p) {
            if (p) fputs(", ",out);
            field(out,t,j->ports[p],ce_format(arena,"arg%zu",p),NULL,true);
        }
        fputs(" |- : Judgment;\n",out);
    }
}

/* A value carries its full instance. A domain must supply the parameters
 * and indices before introducing its variable. The domain of the total
 * space takes one explicit code. */
static void questions(FILE *out, CeArena *arena, Theory *t, const char *sort) {
    const char *s=named_sort(t,sort);
    fprintf(out,"      \"is:%s\" . t:Val%s |- : Pred%s;\n",s,s,s);
    fprintf(out,"      \"isNot:%s\" . t:Val%s |- : Pred%s;\n",s,s,s);
    fprintf(out,"      \"at:%s\" . t:Val%s, p:Pred%s |- : Sentence;\n",s,s,s);
    fprintf(out,"      \"equal:%s\" . a:Val%s, b:Val%s |- : Sentence;\n",s,s,s);
    bool total=same(sort,t->all_objects);
    if (total && !domain_kind(t)) return;
    if (*sort=='(' && strpbrk(sort,"$^")) return;
    Constructor *head=constructor(t,sort);
    size_t n=total?1:gslt_sort_head(head)?head->arity:0;
    static const char *const ops[]={"implies","inhabited","forall","exists","countOf","typed","untyped"};
    for (size_t k=0;k<sizeof(ops)/sizeof(*ops);++k) {
        const char *op=ops[k];
        bool test=same(op,"typed") || same(op,"untyped");
        if (test && !t->indexed) continue;
        fprintf(out,"      \"%s:%s\" . ",op,s);
        if (same(op,"countOf"))
            fprintf(out,"n:%s, ",t->integer_sort?ce_format(arena,"Val%s",t->integer_sort):"Threshold");
        for (size_t j=0;j<n;++j) {
            if (total) fprintf(out,"code:Val%s",domain_kind(t));
            else field(out,t,head->args[j],ce_format(arena,"index%zu",j),NULL,true);
            if (j+1<n || !test) fputs(", ",out);
        }
        if (test) fprintf(out," |- : Pred%s;\n",s);
        else if (same(op,"implies")) fprintf(out,"p:Pred%s, q:Pred%s |- : Sentence;\n",s,s);
        else if (same(op,"inhabited")) fprintf(out,"p:Pred%s |- : Sentence;\n",s);
        else fprintf(out,"^x.p:[Val%s -> Sentence] |- : Sentence;\n",s);
    }
}

static void token_terms(FILE *out, Oslf *o) {
    Theory *t=&o->guest;
    for (size_t j=0;j<t->nsorts;++j) {
        const GsltToken *p=token_at(t,t->sorts[j]);
        if (!p) continue;
        fprintf(out,"      token Val%s",named_sort(t,p->sort));
        if (!p->source) {
            fputs(same(p->sort,"Char")?" char":" letter (letter | digit | [\"_'\"])*",out);
        } else for (size_t i=0;i<p->source->len;++i) {
            CeTree *item=p->source->children[i];
            CeProduction prod=o->grammar.productions[item->production];
            CeText text=item->len?item->children[0]->spelling:o->grammar.symbols[prod.rhs[0]].name;
            fputc(' ',out);
            fwrite(text.data,1,text.len,out);
        }
        fputs(" ;\n",out);
    }
}

void oslf_print_vocabulary(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    CeArena a={0};
    size_t functions=0;
    for (const FunctionSort *p=t->functions;p;p=p->next) if (p->alias) ++functions;
    const char **sorts=ce_alloc(&a,(t->nsorts+t->ncarriers+functions+1)*sizeof(*sorts));
    size_t count=t->nsorts;
    for (size_t i=0;i<count;++i) sorts[i]=t->sorts[i];
    if (t->all_objects) sorts[count++]=t->all_objects;
    for (Constructor *op=t->carriers;op;op=op->next_carrier) sorts[count++]=op->sort;
    for (const FunctionSort *p=t->functions;p;p=p->next) if (p->alias) sorts[count++]=p->name;
    fputs("Module NativeTypes {\n  Theory Predicates() {\n    Types {\n",out);
    if (t->njudgments) fputs("      Judgment;\n",out);
    fputs("      Sentence;\n",out);
    if (!t->integer_sort) fputs("      Threshold = Int;\n",out);
    for (size_t i=0;i<count;++i) {
        const char *name=named_sort(t,sorts[i]);
        fprintf(out,"      Pred%s;\n",name);
        if (i<t->nsorts || same(name,t->all_objects) || binding_family(t,sorts[i])) fprintf(out,"      Obj%s;\n",name);
        if (!token_at(t,sorts[i])) {
            const char *kind=scalar_kind(t,sorts[i]);
            const char *carrier=same(kind,"String")?" = String":
                                same(kind,"Integer")?" = Int":same(kind,"Bool")?" = Bool":"";
            fprintf(out,"      Val%s%s;\n",name,carrier);
        }
    }
    fputs("    }\n    Terms {\n",out);
    token_terms(out,o);
    judgment_terms(out,&a,t);
    fputs("      \"both:Law\" . p:Sentence, q:Sentence |- : Sentence;\n"
          "      \"either:Law\" . p:Sentence, q:Sentence |- : Sentence;\n"
          "      \"negate:Law\" . p:Sentence |- : Sentence;\n",out);
    for (External *r=t->relations;r;r=r->next) {
        fprintf(out,"      %s . ",gslt_quoted_label(&a,ce_format(&a,"rel:%s",r->name)));
        for (size_t j=0;j<r->arity;++j)
            fprintf(out,"%sarg%zu:Val%s",j?", ":"",j,named_sort(t,r->sorts[j]));
        fputs(" |- : Sentence;\n",out);
    }
    for (size_t i=0;i<t->njudgments;++i) {
        Judgment *j=t->judgments+i;
        if (relation_named(t,j->name)) continue;
        fprintf(out,"      %s . ",gslt_quoted_label(&a,ce_format(&a,"rel:%s",j->name)));
        for (size_t k=0;k<j->arity;++k) {
            if (k) fputs(", ",out);
            field(out,t,j->ports[k],ce_format(&a,"arg%zu",k),NULL,true);
        }
        fputs(" |- : Sentence;\n",out);
    }
    for (size_t i=0;i<count;++i) {
        const char *s=named_sort(t,sorts[i]);
        fprintf(out,"      \"top:%s\" . |- : Pred%s;\n      \"bot:%s\" . |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"and:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"or:%s\" . p:Pred%s, q:Pred%s |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"mu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        fprintf(out,"      \"nu:%s\" . ^x.body:[Pred%s -> Pred%s] |- : Pred%s;\n",s,s,s,s);
        questions(out,&a,t,sorts[i]);
        if (t->njudgments) {
            fprintf(out,"      \"holds:%s\" . ^x.claim:[Val%s -> Judgment] |- : Pred%s;\n",s,s,s);
            fprintf(out,"      \"notHolds:%s\" . ^x.claim:[Val%s -> Judgment] |- : Pred%s;\n",s,s,s);
        }
        if (t->all_objects && !same(t->all_objects,s)) {
            fprintf(out,"      \"as:%s\" . p:Pred%s |- : Pred%s;\n",s,s,t->all_objects);
            bool wrapped=function_sort(t,sorts[i]) || same(s,t->decimal_sort);
            fprintf(out,"      \"%s:%s\" . x:Val%s |- : Val%s;\n",wrapped?"inject":"valueAs",s,s,t->all_objects);
        }
        if (binding_family(t,sorts[i])) {
            fprintf(out,"      \"bound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
            fprintf(out,"      \"notBound:%s\" . x:Obj%s |- : Pred%s;\n",s,s,s);
        }
    }
    for (Constructor *op=t->carriers;op;op=op->next_carrier)
        if (op->in_field) spatial_pair(out,&a,t,op,op->alias,op->alias);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->element) {
            spatial_pair(out,&a,t,c,c->name,c->sort);
            continue;
        }
        /* Each wrapped collection is one argument, with its own
         * predicate sort shared by all wrappers of that type. */
        const char *wrapped=c->wrapped?c->wrapped->alias:NULL;
        if (wrapped) spatial_pair(out,&a,t,c->wrapped,c->name,wrapped);
        for (size_t kind=0;kind<2;++kind) {
            const char *prefix=kind?"built":"everyBuilt";
            fprintf(out,"      %s . ",gslt_quoted_label(&a,ce_format(&a,"%s:%s",prefix,c->name)));
            fields(out,t,c,false);
        }
    }
    for (External *r=t->relations;r;r=r->next) if (r->arity==1)
        for (size_t dual=0;dual<2;++dual)
            fprintf(out,"      %s . |- : Pred%s;\n",
                    gslt_quoted_label(&a,ce_format(&a,"%s:%s",dual?"notInRelation":"inRelation",r->name)),r->sorts[0]);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->equation) continue;
        for (size_t j=0;j<(r->nforms?r->nforms:1);++j) {
            RuleSorts pair=r->nforms?r->forms[j]:(RuleSorts){r->from,r->to,r->name};
            modal_pair(out,&a,pair.label,family_sort(t,pair.from),family_sort(t,pair.to),false);
            modal_pair(out,&a,pair.label,family_sort(t,pair.from),family_sort(t,pair.to),true);
        }
    }
    fputs("    }\n  }\n  theory Predicates()\n}\n",out);
    ce_arena_free(&a);
}
